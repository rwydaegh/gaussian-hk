import Noiseberg.ChannelLawDef
import Noiseberg.ChannelLawStep
import Noiseberg.InputLaw
import Noiseberg.OutputMGF
import Noiseberg.SumLaw

/-! Identification of the actual residual laws at all four receiver stages. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory

theorem stageLayer_nonneg (s : Phase) (r : Rx) (i : Fin 5) :
    ∀ x, 0 ≤ inputDensityRatio (stageLayer s r i).2 x := by
  rcases stageLayer_mem s r i with h | h
  · exact input_layer_nonneg s r h
  · simp [h, inputDensityRatio]

theorem stageLayer_probability (s : Phase) (r : Rx) (i : Fin 5) :
    IsProbabilityMeasure (inputLaw (stageLayer s r i).2) :=
  inputLaw_probability _ (stageLayer_nonneg s r i)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independent standardized layers, including unit Gaussian noise in slot four.
The coefficients include the channel gains and may be negative or zero. -/
theorem stage_hasLaw (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) {X : Fin 5 → Ω → ℝ}
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (inputLaw (stageLayer s r i).2) μ)
    (c : Fin 5 → ℝ) (hc : ∀ i, c i ^ 2 = ((stageLayer s r i).1 : ℝ)) :
    HasLaw (fun ω => ∑ i ∈ stageSlots k, c i * X i ω) (scaledOutputLaw s r k) μ := by
  have := outputLaw_probability s r k
  refine hasLaw_scaled_sum_quartic (ν := outputLaw s r k) (stageSlots k) c
    (fun i => ((stageLayer s r i).1 : ℝ)) (fun i => inputFactor (stageLayer s r i).2)
    (fun i _ => hc i) (stageVar_eq s r k hk) hi (fun i => (hl i).aemeasurable)
    (fun _ _ => inputFactor_continuous _) ?_ ?_
  · intro i _ t
    rw [← mgf_id_map (hl i).aemeasurable, (hl i).map_eq]
    exact inputLaw_mgf _ (stageLayer_nonneg s r i) t
  · intro t
    rw [outputLaw_mgf s r k hk t, stageProduct_eq s r k hk t]

/-- Already scaled layers need no inverse scaling. Transfer the sum from
the canonical product of standardized laws using independence on both sides. -/
theorem stage_hasLaw_scaled (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) {X : Fin 5 → Ω → ℝ}
    (hi : iIndepFun X μ) (c : Fin 5 → ℝ) (hc : ∀ i, c i ^ 2 = ((stageLayer s r i).1 : ℝ))
    (hl : ∀ i, HasLaw (X i) ((inputLaw (stageLayer s r i).2).map (fun x => c i * x)) μ) :
    HasLaw (fun ω => ∑ i ∈ stageSlots k, X i ω) (scaledOutputLaw s r k) μ := by
  let π := fun i => inputLaw (stageLayer s r i).2
  have hπ : ∀ i, IsProbabilityMeasure (π i) := stageLayer_probability s r
  have h₁ : iIndepFun (fun i (ω : Fin 5 → ℝ) => ω i) (Measure.pi π) :=
    iIndepFun_pi (μ := π) (X := fun _ => @id ℝ) (fun _ => aemeasurable_id)
  have h₂ : iIndepFun (fun i (ω : Fin 5 → ℝ) => c i * ω i) (Measure.pi π) :=
    iIndepFun_pi (μ := π) (X := fun i x => c i * x)
      (fun i => (measurable_const_mul _).aemeasurable)
  have h₃ (i : Fin 5) : HasLaw (fun ω : Fin 5 → ℝ => c i * ω i)
      ((π i).map (fun x => c i * x)) (Measure.pi π) :=
    (hasLaw_map (measurable_const_mul (c i)).aemeasurable).fun_comp
      (measurePreserving_eval π i).hasLaw
  refine HasLaw.comp_of_hasLaw_comp (f := fun x : Fin 5 → ℝ => ∑ i ∈ stageSlots k, x i)
    (by fun_prop) (h₂.hasLaw_pi h₃) (hi.hasLaw_pi hl) ?_
  exact stage_hasLaw s r k hk h₁ (fun i => (measurePreserving_eval π i).hasLaw) c hc

end Noiseberg.States

#print axioms Noiseberg.States.stage_hasLaw_scaled
