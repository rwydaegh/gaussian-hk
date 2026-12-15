import Noiseberg.InputLaw
import Noiseberg.Schedule

/-! Distributions of the transmitted amplitudes. Both idle coordinates and
zero-power layers transmit the constant zero. -/

open MeasureTheory Noiseberg.States

namespace Noiseberg.Coding
noncomputable section

def layerLaw (t : ℚ × ℚ) : Measure ℝ :=
  (inputLaw t.2).map (fun x : ℝ => Real.sqrt t.1 * x)

def commonLaw (r : Rx) : Option Phase → Measure ℝ
  | none => Measure.dirac 0
  | some s => layerLaw (common s r)

def privateLaw (r : Rx) : Option Phase → Measure ℝ
  | none => Measure.dirac 0
  | some s => layerLaw (privateLayer s r)

theorem layerLaw_silent : layerLaw (0, 0) = Measure.dirac 0 := by
  simp [layerLaw, Measure.map_const]

theorem layerLaw_probability (s : Phase) (r : Rx) {t : ℚ × ℚ} (ht : t ∈ levels s r) :
    IsProbabilityMeasure (layerLaw t) := by
  have := inputLaw_probability t.2 (input_layer_nonneg s r ht)
  unfold layerLaw
  infer_instance

instance commonLaw_probability (r : Rx) (s : Option Phase) :
    IsProbabilityMeasure (commonLaw r s) := by
  cases s with
  | none => simp only [commonLaw]; infer_instance
  | some s => exact layerLaw_probability s r (t := common s r) (by simp [levels])

instance privateLaw_probability (r : Rx) (s : Option Phase) :
    IsProbabilityMeasure (privateLaw r s) := by
  cases s with
  | none => simp only [privateLaw]; infer_instance
  | some s => exact layerLaw_probability s r (t := privateLayer s r) (by simp [levels])

abbrev commonWordLaw (r : Rx) (n : ℕ) :=
  Measure.pi (fun i : Fin n => commonLaw r (phaseAt i))

abbrev privateWordLaw (r : Rx) (n : ℕ) :=
  Measure.pi (fun i : Fin n => privateLaw r (phaseAt i))

end
end Noiseberg.Coding
