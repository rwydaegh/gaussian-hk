import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Rat.Cast.Lemmas

/-! The quartic factor of a standardized layer's moment-generating function. -/
namespace Noiseberg

noncomputable def inputFactor (b : ℚ) (u : ℝ) : ℝ :=
  1 + (b : ℝ) * u + (if b < 0 then (b : ℝ) ^ 2 else 0) * u ^ 2

@[simp] theorem inputFactor_zero (b : ℚ) : inputFactor b 0 = 1 := by
  simp [inputFactor]

@[simp] theorem inputFactor_gaussian (u : ℝ) : inputFactor 0 u = 1 := by
  simp [inputFactor]

theorem inputFactor_continuous (b : ℚ) : Continuous (inputFactor b) :=
  (continuous_const.add (continuous_const.mul continuous_id)).add
    (continuous_const.mul (continuous_id.pow 2))

end Noiseberg
