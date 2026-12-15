import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Lower certificates for the logarithmic part of the receiver increments.
Reduce a variance ratio by powers of two and of 65/64, then round the
atanh argument down. Every omitted term is nonnegative. -/

namespace Noiseberg

noncomputable def logLowerSix (z : ℝ) : ℝ :=
  2 * (z + z^3/3 + z^5/5 + z^7/7 + z^9/9 + z^11/11)

theorem logLowerSix_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    logLowerSix z ≤ Real.log ((1 + z) / (1 - z)) := by
  have hl := Real.sum_range_le_log_div hz hz' 6
  norm_num [Finset.sum_range_succ] at hl
  unfold logLowerSix
  linarith only [hl]

theorem logLowerUnit : 15504186535965254150854045/10^27 ≤ Real.log (65/64) := by
  have h := logLowerSix_bound (z := 1/129) (by norm_num) (by norm_num)
  rw [show (1 + (1/129 : ℝ)) / (1 - 1/129) = 65/64 by norm_num] at h
  exact le_trans (by norm_num [logLowerSix]) h

private theorem logLowerUnitMul {z : ℝ} (j : ℕ) (hz : 0 ≤ z) (hz' : z < 1) :
    j * (15504186535965254150854045/10^27 : ℝ) + logLowerSix z ≤
      Real.log ((65/64)^j * ((1+z)/(1-z))) := by
  have hz1 := sub_pos.mpr hz'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left logLowerUnit (by positivity))
    (logLowerSix_bound hz hz')

theorem logLowerTwo : 693147180559945309417232074/10^27 ≤ Real.log 2 := by
  have h := logLowerUnitMul (z := 5481431589214254956938153/10^27) 44 (by norm_num) (by norm_num)
  refine le_trans ?_ (h.trans (Real.log_le_log (by norm_num) ?_))
  · norm_num [logLowerSix]
  · norm_num

/-- The first two integers are exponents, the last two are downward-rounded
numerators for the residual atanh argument and the log ratio, respectively. -/
theorem outputLogRow {x y : ℝ} (i j m n : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hm : (m : ℝ)/10^27 < 1)
    (harg : 2^i * (65/64)^j * (1 + (m : ℝ)/10^27) / (1 - (m : ℝ)/10^27) ≤ x / y)
    (hval : (n : ℝ)/10^27 ≤ i * (693147180559945309417232074/10^27 : ℝ) +
      j * (15504186535965254150854045/10^27 : ℝ) + logLowerSix ((m : ℝ)/10^27)) :
    (n : ℝ)/10^27 ≤ Real.log x - Real.log y := by
  have hz1 := sub_pos.mpr hm
  rw [mul_div_assoc, mul_assoc] at harg
  rw [← Real.log_div hx.ne' hy.ne']
  refine le_trans ?_ (Real.log_le_log (by positivity) harg)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [add_assoc] at hval
  exact hval.trans (add_le_add (mul_le_mul_of_nonneg_left logLowerTwo (by positivity))
    (logLowerUnitMul j (by positivity) hm))

end Noiseberg
