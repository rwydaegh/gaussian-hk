import Noiseberg.LogDensity
import Noiseberg.OutputPoly

/-! Normalization, second moment and strict positivity for every standardized output. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory

variable (s : Phase) (r : Rx) (i : ℕ)

theorem outputPoly_mass :
    (∫ x, 1 + (outputPoly s r i).eval (x ^ 2) ∂gaussianReal 0 1) = 1 := by
  unfold outputPoly
  cases h : rowIndex s r i with
  | none => simp
  | some j => exact Dense.outputMass r j (rowIndex_le h)

theorem outputPoly_second :
    (∫ x, (1 + (outputPoly s r i).eval (x ^ 2)) * x ^ 2 ∂gaussianReal 0 1) = 1 := by
  unfold outputPoly
  cases h : rowIndex s r i with
  | none => simpa using gaussian_even_moment 1
  | some j => exact Dense.outputSecondMoment r j (rowIndex_le h)

theorem outputPoly_floor :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℝ, m ≤ 1 + (outputPoly s r i).eval (z ^ 2) := by
  unfold outputPoly
  cases h : rowIndex s r i with
  | none => exact ⟨1, zero_lt_one, by simp⟩
  | some j =>
    have hj := rowIndex_le h
    exact ⟨_, Dense.outputFloorPos r j hj, Dense.outputFloor r j hj⟩

/-- Raw standardized density. Scaling by σ gives scaledPolyLaw definitionally. -/
noncomputable def outputLaw : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (1 + (outputPoly s r i).eval (z ^ 2)))

theorem outputLaw_eq_scaledPolyLaw : outputLaw s r i = scaledPolyLaw (outputPoly s r i) 1 := by
  simp [outputLaw, scaledPolyLaw]

theorem outputLaw_probability : IsProbabilityMeasure (outputLaw s r i) := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  rw [outputLaw_eq_scaledPolyLaw]
  exact scaledPolyLaw_probability _ hm hf 1 (outputPoly_mass s r i)

theorem integral_outputLaw (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂outputLaw s r i) =
      ∫ x, (1 + (outputPoly s r i).eval (x ^ 2)) * f x ∂gaussianReal 0 1 := by
  obtain ⟨_, hm, hfloor⟩ := outputPoly_floor s r i
  rw [outputLaw_eq_scaledPolyLaw, integral_scaledPolyLaw _ hm hfloor 1 f hf]
  simp only [one_mul]

end Noiseberg.States
