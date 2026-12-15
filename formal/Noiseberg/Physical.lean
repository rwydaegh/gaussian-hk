import Mathlib.Tactic.Tauto
import Noiseberg.PhysicalSlots
import Noiseberg.ChannelLaw

/-! Identification of the actual channel observations and the independent
residuals required for the likelihood scores. -/
namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory States
noncomputable section

/-- Each receiver omits the other receiver's noise and reorders the four
transmitted amplitudes. Both operations preserve the requisite product law. -/
theorem physicalInput_product (s : Option Phase) (r : Rx) :
    MeasurePreserving (fun w i => physicalInput r i w) (physicalLaw s)
      (Measure.pi (physicalInputLaw s r)) := by
  have hm : Measurable (fun w i => physicalInput r i w) :=
    Measurable.of_eval (fun i => physicalInput_measurable r i)
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hm
    (.univ_pi hS)]
  cases r
  · have he : (fun w i => physicalInput .one i w) ⁻¹' Set.univ.pi S =
        ((S 0 ×ˢ S 2) ×ˢ (S 1 ×ˢ S 3)) ×ˢ (S 4 ×ˢ Set.univ) := by
      ext w
      simp [Set.mem_pi, Fin.forall_fin_succ, physicalInput]
      tauto
    rw [he]
    simp [physicalLaw, Measure.prod_prod, Fin.prod_univ_succ, physicalInputLaw, other]
    ac_rfl
  · have he : (fun w i => physicalInput .two i w) ⁻¹' Set.univ.pi S =
        ((S 1 ×ˢ S 3) ×ˢ (S 0 ×ˢ S 2)) ×ˢ (Set.univ ×ˢ S 4) := by
      ext w
      simp [Set.mem_pi, Fin.forall_fin_succ, physicalInput]
      tauto
    rw [he]
    simp [physicalLaw, Measure.prod_prod, Fin.prod_univ_succ, physicalInputLaw, other]
    ac_rfl

theorem physicalInput_hasLaw (s : Option Phase) (r : Rx) (i : Fin 5) :
    HasLaw (physicalInput r i) (physicalInputLaw s r i) (physicalLaw s) :=
  ((measurePreserving_eval (physicalInputLaw s r) i).comp (physicalInput_product s r)).hasLaw

theorem physicalInput_indep (s : Option Phase) (r : Rx) :
    iIndepFun (physicalInput r) (physicalLaw s) :=
  (iIndepFun_iff_hasLaw_pi_pi (physicalInput_hasLaw s r)).mpr (physicalInput_product s r).hasLaw

theorem physicalObs_eq_sum (a : ℝ) (r : Rx) (k : ℕ) (hk : k ≤ 3) (w : SentScalar) :
    physicalObs a r k w =
      ∑ i ∈ stageSlots k, physicalGain a i * physicalInput r i w := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [physicalObs, stageSlots, Finset.sum_filter, Fin.sum_univ_succ, physicalGain] <;> ring

theorem physicalObs_sub (a : ℝ) (r : Rx) (i : Fin 5) (hi : i.val < 3) (w : SentScalar) :
    physicalObs a r i.val w - physicalGain a i * physicalInput r i w =
      physicalObs a r (i.val + 1) w := by
  fin_cases i <;> simp [physicalObs, physicalGain] at hi ⊢ <;> ring

/-- The transmitter scales do not include the cross gains. -/
private def txScale (s : Phase) (r : Rx) (i : Fin 5) : ℝ :=
  ![Real.sqrt (common s r).1, Real.sqrt (common s (other r)).1,
    Real.sqrt (privateLayer s r).1, Real.sqrt (privateLayer s (other r)).1, 1] i

private theorem txScale_law (s : Phase) (r : Rx) (i : Fin 5) :
    physicalInputLaw (some s) r i =
      (inputLaw (stageLayer s r i).2).map (fun x => txScale s r i * x) := by
  fin_cases i <;> simp [physicalInputLaw, commonLaw, privateLaw, layerLaw, txScale,
    stageLayer, cross, Measure.map_id']

private theorem rxScale_sq (s : Phase) (r : Rx) (a : ℝ) (ha : a ^ 2 = 1 / 2) (i : Fin 5) :
    (physicalGain a i * txScale s r i) ^ 2 = ((stageLayer s r i).1 : ℝ) := by
  have hc (j : Rx) : 0 ≤ ((common s j).1 : ℝ) := by exact_mod_cast (layer_nonneg s j).1
  have hp (j : Rx) : 0 ≤ ((privateLayer s j).1 : ℝ) := by exact_mod_cast (layer_nonneg s j).2
  fin_cases i <;> simp [physicalGain, txScale, stageLayer, cross, mul_pow, ha,
    Real.sq_sqrt (hc _), Real.sq_sqrt (hp _)] <;> ring

private theorem received_indep (s : Phase) (r : Rx) (a : ℝ) :
    iIndepFun (fun i w => physicalGain a i * physicalInput r i w) (physicalLaw (some s)) :=
  (physicalInput_indep (some s) r).comp (fun i x => physicalGain a i * x)
    (fun _ => measurable_const_mul _)

theorem physicalObs_hasLaw (s : Phase) (r : Rx) (a : ℝ) (ha : a ^ 2 = 1 / 2)
    (k : ℕ) (hk : k ≤ 3) :
    HasLaw (physicalObs a r k) (scaledOutputLaw s r k) (physicalLaw (some s)) := by
  rw [funext (physicalObs_eq_sum a r k hk)]
  apply stage_hasLaw_scaled s r k hk (received_indep s r a)
    (fun i => physicalGain a i * txScale s r i) (rxScale_sq s r a ha)
  intro i
  have h := (hasLaw_map (measurable_const_mul (physicalGain a i)).aemeasurable).fun_comp
    (physicalInput_hasLaw (some s) r i)
  rw [txScale_law, Measure.map_map (measurable_const_mul _) (measurable_const_mul _)] at h
  simpa only [Function.comp_def, mul_assoc] using h

/-- The decoder tests the transmitted amplitude. To recover it from the
received slot we divide only by the channel gain, never by a layer power. -/
theorem physical_stage (s : Phase) (r : Rx) (a : ℝ) (ha : a ^ 2 = 1 / 2)
    (i : Fin 5) (hi : i.val < 3) :
    HasLaw (physicalInput r i) (physicalInputLaw (some s) r i) (physicalLaw (some s)) ∧
    HasLaw (physicalObs a r i.val) (scaledOutputLaw s r i.val) (physicalLaw (some s)) ∧
    HasLaw (fun w => physicalObs a r i.val w - physicalGain a i * physicalInput r i w)
      (scaledOutputLaw s r (i.val + 1)) (physicalLaw (some s)) ∧
    IndepFun (physicalInput r i)
      (fun w => physicalObs a r i.val w - physicalGain a i * physicalInput r i w)
      (physicalLaw (some s)) := by
  rw [funext (physicalObs_sub a r i hi)]
  refine ⟨physicalInput_hasLaw _ _ _, physicalObs_hasLaw s r a ha _ hi.le,
    physicalObs_hasLaw s r a ha _ hi, ?_⟩
  have hn : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have hg : physicalGain a i ≠ 0 := by fin_cases i <;> simp [physicalGain, hn]
  have h := stage_indep (received_indep s r a) (fun j =>
    ((physicalInput_measurable r j).const_mul _).aemeasurable) i
  have h' := h.comp (measurable_id.div_const (physicalGain a i)) measurable_id
  rw [funext (physicalObs_eq_sum a r (i.val + 1) hi)]
  simpa only [Function.comp_def, id_eq, mul_div_cancel_left₀ _ hg] using h'

end
end Noiseberg.Coding
