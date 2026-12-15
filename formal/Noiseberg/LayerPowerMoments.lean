import Noiseberg.LayerPower
import Noiseberg.LayerPowerBase

/-! Scale the standardized input moments, then superpose the independent layers. -/
open MeasureTheory Noiseberg.States

namespace Noiseberg.Coding
noncomputable section

theorem layerLaw_moments (s : Phase) (r : Rx) {t : ℚ × ℚ}
    (ht : t ∈ levels s r) (hp : 0 ≤ t.1) :
    MemLp id 4 (layerLaw t) ∧ (∫ x, x ∂layerLaw t) = 0 ∧
      (∫ x, x ^ 2 ∂layerLaw t) = (t.1 : ℝ) := by
  have h := input_layer_nonneg s r ht
  have hm : Measurable (fun x : ℝ => Real.sqrt t.1 * x) := measurable_const.mul measurable_id
  unfold layerLaw
  refine ⟨?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
      ((inputLaw_memLp_four t.2 h).const_mul _)
  · rw [integral_map (f := fun x : ℝ => x) hm.aemeasurable measurable_id.aestronglyMeasurable]
    rw [integral_const_mul, inputLaw_mean _ h, mul_zero]
  · rw [integral_map (f := fun x : ℝ => x ^ 2) hm.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable]
    simp only [mul_pow, integral_const_mul, inputLaw_secondMoment _ h, mul_one]
    exact Real.sq_sqrt (by exact_mod_cast hp)

abbrev layerPair (r : Rx) (s : Option Phase) := (commonLaw r s).prod (privateLaw r s)

theorem layerPair_moments (r : Rx) (s : Option Phase) :
    MemLp pairEnergy 2 (layerPair r s) ∧
      (∫ t, pairEnergy t ∂layerPair r s) = phaseValue (phasePower r) s := by
  have h : MemLp id 4 (commonLaw r s) ∧ MemLp id 4 (privateLaw r s) ∧
      (∫ x, x ∂commonLaw r s) = 0 ∧
      (∫ x, x ^ 2 ∂commonLaw r s) + (∫ x, x ^ 2 ∂privateLaw r s) =
        phaseValue (phasePower r) s := by
    cases s with
    | none =>
      have hd : MemLp id 4 (Measure.dirac (0 : ℝ)) := memLp_dirac (by simp)
      exact ⟨hd, hd, by simp [commonLaw], by simp [commonLaw, privateLaw, phaseValue]⟩
    | some s =>
      obtain ⟨hc, hz, hc2⟩ := layerLaw_moments s r (t := common s r)
        (by simp [levels]) (layer_nonneg s r).1
      obtain ⟨hp, _, hp2⟩ := layerLaw_moments s r (t := privateLayer s r)
        (by simp [levels]) (layer_nonneg s r).2
      exact ⟨hc, hp, hz, by simp only [commonLaw, privateLaw, hc2, hp2,
        phaseValue, phasePower, power, Rat.cast_add]⟩
  obtain ⟨hx, hy, hz, hm⟩ := h
  exact ⟨pairEnergy_memLp hx hy, (pairEnergy_integral hx hy hz).trans hm⟩

end
end Noiseberg.Coding
