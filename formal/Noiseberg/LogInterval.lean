import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite enclosures for natural logarithms. On [1,2], the atanh argument
`(x-1)/(x+1)` lies in [0,1/3]. The same tail bound works throughout this interval. -/

namespace Noiseberg

/-- Twice the first `n` terms of the atanh series. -/
noncomputable def logSeries (z : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1)

/-- The finite sum is a lower bound. Only the upper endpoint needs a tail term. -/
theorem logSeries_bounds {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) (n : ℕ) :
    let s := logSeries ((x - 1) / (x + 1)) n
    s ≤ Real.log x ∧ Real.log x ≤ s + 2 * ((1/3 : ℝ) ^ (2*n+1) / (1 - (1/3 : ℝ)^2)) := by
  let z := (x - 1) / (x + 1)
  have hp : 0 < x + 1 := by linarith
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) hp.le
  have hz' : z ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  have hz1 : z < 1 := by linarith
  have he : (1 + z) / (1 - z) = x := by
    apply (div_eq_iff (sub_pos.mpr hz1).ne').mpr
    unfold z
    field_simp
    ring
  have hlo := Real.sum_range_le_log_div hz hz1 n
  have hhi := Real.log_div_le_sum_range_add hz hz1 n
  rw [he] at hlo hhi
  have ht : z ^ (2*n+1) / (1 - z^2) ≤ (1/3 : ℝ) ^ (2*n+1) / (1 - (1/3 : ℝ)^2) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hz hz' _) (by norm_num)
      (sub_le_sub_left (pow_le_pow_left₀ hz hz' 2) 1)
  change logSeries z n ≤ _ ∧ _ ≤ logSeries z n + _
  unfold logSeries
  constructor
  · linarith only [hlo]
  · linarith only [hhi, ht]

/-- The order and error budget used by the Sprint 71 verifier. -/
theorem logSeries_bounds_80 {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    let s := logSeries ((x - 1) / (x + 1)) 80
    s ≤ Real.log x ∧ Real.log x ≤ s + 1 / 10^74 := by
  obtain ⟨hl, hu⟩ := logSeries_bounds hx hx' 80
  exact ⟨hl, hu.trans (add_le_add_right (by norm_num) _)⟩

/-- Horner evaluation, starting at index `k` with `n` terms left. -/
def logHorner (w : ℚ) (k : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => logHorner w (k+1) n * w + 2 / (2 * k + 1)

/-- Exact rational approximation to `log x` for `1 ≤ x ≤ 2`. -/
def logSmall (x : ℚ) (n : ℕ) : ℚ :=
  let z := (x - 1) / (x + 1)
  logHorner (z^2) 0 n * z

private theorem logHorner_eq (z : ℚ) (k n : ℕ) :
    (logHorner (z^2) k n : ℝ) * (z : ℝ)^(2*k+1) =
      2 * ∑ i ∈ Finset.range n, (z : ℝ)^(2*(k+i)+1) / (2 * ((k+i : ℕ) : ℝ) + 1) := by
  induction n generalizing k with
  | zero => simp [logHorner]
  | succ n ih =>
    have shift (i : ℕ) : k + (i + 1) = k + 1 + i := by
      rw [add_comm i 1, ← add_assoc]
    rw [logHorner, Finset.sum_range_succ']
    let term (j : ℕ) := (z : ℝ)^(2*j+1) / (2 * (j : ℝ) + 1)
    have shiftSum : (∑ i ∈ Finset.range n, term (k + (i + 1))) =
        ∑ i ∈ Finset.range n, term (k + 1 + i) :=
      Finset.sum_congr rfl fun i _ => congrArg term (shift i)
    unfold term at shiftSum
    rw [shiftSum, Nat.add_zero]
    rw [mul_add (2 : ℝ), ← ih (k+1)]
    push_cast
    ring

theorem logSmall_eq (x : ℚ) (n : ℕ) :
    (logSmall x n : ℝ) = logSeries (((x : ℝ) - 1) / (x + 1)) n := by
  unfold logSmall logSeries
  simpa using logHorner_eq ((x - 1) / (x + 1)) 0 n

/-- Rational comparisons suffice to certify both endpoints for a reduced argument. -/
theorem logSmall_cert {x lo hi : ℚ} (hx : 1 ≤ x) (hx' : x ≤ 2)
    (hl : lo ≤ logSmall x 80) (hu : logSmall x 80 + 1 / 10^74 ≤ hi) :
    (lo : ℝ) ≤ Real.log x ∧ Real.log x ≤ (hi : ℝ) := by
  have bounds := logSeries_bounds_80 (x := (x : ℝ)) (by exact_mod_cast hx) (by exact_mod_cast hx')
  rw [← logSmall_eq] at bounds
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hu'
  exact ⟨le_trans (by exact_mod_cast hl) bounds.1, bounds.2.trans hu'⟩


/-- Extend point enclosures by powers of two. The min and max account for
negative exponents, which occur when the input is below one. -/
theorem logScale_bounds {x y a b c d : ℝ} (k : ℤ)
    (hy : 0 < y) (hx : x = y * 2^k)
    (h : a ≤ Real.log y ∧ Real.log y ≤ b)
    (htwo : c ≤ Real.log 2 ∧ Real.log 2 ≤ d) :
    a + min (k * c) (k * d) ≤ Real.log x ∧ Real.log x ≤ b + max (k * c) (k * d) := by
  rw [hx, Real.log_mul hy.ne' (by positivity), Real.log_zpow]
  rcases le_total 0 (k : ℝ) with hk | hk
  · exact ⟨add_le_add h.1 ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left htwo.1 hk)),
      add_le_add h.2 ((mul_le_mul_of_nonneg_left htwo.2 hk).trans (le_max_right _ _))⟩
  · exact ⟨add_le_add h.1 ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left htwo.2 hk)),
      add_le_add h.2 ((mul_le_mul_of_nonpos_left htwo.1 hk).trans (le_max_left _ _))⟩

/-- An interval input requires just the lower estimate at its left endpoint
and the upper estimate at its right endpoint. -/
theorem logInterval_bounds {x l u a b : ℝ} (hl : 0 < l) (hx : l ≤ x) (hx' : x ≤ u)
    (ha : a ≤ Real.log l) (hb : Real.log u ≤ b) :
    a ≤ Real.log x ∧ Real.log x ≤ b :=
  ⟨ha.trans (Real.log_le_log hl hx), (Real.log_le_log (hl.trans_le hx) hx').trans hb⟩

/-! The short certificates in `direct/short_logs.py` reduce the argument further
using powers of `65/64`. This makes five terms enough for the fixed ceiling. -/

/-- Upper estimate of `log ((1+z)/(1-z))` on `[0,1/129]`. -/
noncomputable def logUpperFive (z : ℝ) : ℝ :=
  2 * (z + z^3/3 + z^5/5 + z^7/7 + z^9/9) + 2 / 10^23

theorem logUpperFive_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/129) :
    Real.log ((1 + z) / (1 - z)) ≤ logUpperFive z := by
  have ht : z^11 / (1 - z^2) ≤ (1/129 : ℝ)^11 / (1 - (1/129 : ℝ)^2) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hz hz' _) (by norm_num)
      (sub_le_sub_left (pow_le_pow_left₀ hz hz' 2) 1)
  have he : z^11 / (1 - z^2) ≤ 1 / 10^23 := ht.trans (by norm_num)
  have hu := Real.log_div_le_sum_range_add hz (by linarith) 5
  norm_num [Finset.sum_range_succ] at hu
  unfold logUpperFive
  linarith only [hu, he]

theorem logUpperUnit : Real.log (65/64) ≤ 1550418653596525415088/10^23 := by
  have h := logUpperFive_bound (z := 1/129) (by norm_num) le_rfl
  rw [show (1 + (1/129 : ℝ)) / (1 - 1/129) = 65/64 by norm_num] at h
  exact h.trans (by norm_num [logUpperFive])

private theorem logUpperUnitMul {z : ℝ} (j : ℕ) (hz : 0 ≤ z) (hz' : z ≤ 1/129) :
    Real.log ((65/64)^j * ((1+z)/(1-z))) ≤
      j * (1550418653596525415088/10^23 : ℝ) + logUpperFive z := by
  have hz1 : 0 < 1-z := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left logUpperUnit (by positivity))
    (logUpperFive_bound hz hz')

theorem logUpperTwo : Real.log 2 ≤ 69314718055994530941840/10^23 := by
  have h := logUpperUnitMul (z := 548143158921425495694/10^23) 44 (by norm_num) (by norm_num)
  refine (Real.log_le_log (by norm_num : (0 : ℝ) < 2) ?_).trans (h.trans ?_)
  · norm_num
  · norm_num [logUpperFive]

/-- A row of the short logarithm table. Both exponents are nonnegative.
The last two columns give the atanh argument and upper bound in units of `10⁻²³`. -/
theorem logUpperRow {x : ℝ} (i j m n : ℕ) (hx : 0 < x)
    (hm : (m : ℝ)/10^23 ≤ 1/129)
    (harg : x ≤ 2^i * (65/64)^j * (1 + (m : ℝ)/10^23) / (1 - (m : ℝ)/10^23))
    (hval : i * (69314718055994530941840/10^23 : ℝ) +
      j * (1550418653596525415088/10^23 : ℝ) + logUpperFive ((m : ℝ)/10^23) ≤ (n : ℝ)/10^23) :
    Real.log x ≤ (n : ℝ)/10^23 := by
  have hz1 : 0 < 1 - (m : ℝ)/10^23 := by linarith
  rw [mul_div_assoc, mul_assoc] at harg
  refine (Real.log_le_log hx harg).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [add_assoc] at hval
  exact (add_le_add (mul_le_mul_of_nonneg_left logUpperTwo (by positivity))
    (logUpperUnitMul j (by positivity) hm)).trans hval

end Noiseberg
