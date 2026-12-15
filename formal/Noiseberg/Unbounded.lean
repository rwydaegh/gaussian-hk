import Noiseberg.PrivateSquare

/-!
Extending the private-square argument to unbounded total powers. Moving the
second log tangent from N₀ to (101/100)N₀ lets its slope absorb the extra
η log N. The numerical upper bound on N₀ concerns only the fixed base point.
-/

namespace Noiseberg

open Real

/-- The extra η log N can be absorbed at a cost independent of N.
The shifted tangent has smaller slope because β+η ≤ (101/100)β. -/
theorem shifted_output_tangent {N N₀ β η : ℝ} (hN : 0 < N) (hN₀ : 0 < N₀)
    (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) :
    (β + η) * log N ≤
      β * (log N₀ + (N - N₀) / N₀) + η * log N₀ + 1 / 100 := by
  have hc : (0 : ℝ) < 101 / 100 := by norm_num
  have hβη : 0 ≤ β + η := by linarith
  have hs : β + η ≤ 101 / 100 * β := by linarith
  have hratio : (β + η) * (N / (101 / 100 * N₀)) ≤ β * (N / N₀) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hc hN₀) hN₀]
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hN hN₀).le]
  have ht := log_le_sub_one_of_pos (div_pos hN (mul_pos hc hN₀))
  rw [log_div hN.ne' (mul_pos hc hN₀).ne', log_mul hc.ne' hN₀.ne'] at ht
  rw [sub_div, div_self hN₀.ne']
  linarith only [hratio, mul_le_mul_of_nonneg_left ht hβη,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hc) hβη, hβ', hη]

/-- Every mixed-square state is below the base plane by more than 6/25.
The total powers p and q have no upper bound. -/
theorem privateSquare_unbounded {p q u v β η p₀ q₀ : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hvq : v ≤ q) (hv' : v ≤ 2)
    (hN₀ : 1 + p₀ / 2 + q₀ ≤ 1 + 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) (hq : 0 ≤ q₀) :
    privateScore p q u v 1 β η - privatePlane p q β η p₀ q₀ < -(6 / 25) := by
  have hp' := hu.trans hup
  have hq' := hv.trans hvq
  have hp₀ : 0 ≤ p₀ := by linarith
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  have hA₀ : 0 < 1 + p₀ + q₀ / 2 := by positivity
  have hN₀' : 0 < 1 + p₀ / 2 + q₀ := by positivity
  have htA : log (1 + p + q / 2) ≤ log (1 + p₀ + q₀ / 2) +
      (1 + p + q / 2 - (1 + p₀ + q₀ / 2)) / (1 + p₀ + q₀ / 2) := by
    have h := log_le_sub_one_of_pos (div_pos hA hA₀)
    rw [log_div hA.ne' hA₀.ne'] at h
    rw [sub_div, div_self hA₀.ne']
    linarith only [h]
  have hvd : 0 ≤ β * p * (1 / ((1 + p₀) * (2 + p₀))) := by
    have hβ₀ : 0 ≤ β := by linarith
    positivity
  dsimp only [privateScore, privatePlane]
  rw [one_mul, show 1 + q + p / 2 = 1 + p / 2 + q by ring]
  linarith only [privateSquare_power_log hu hu' hv hv' hβ',
    mul_le_mul_of_nonneg_left (privateRowD_le hu hup hv hvq) hη,
    mul_le_mul_of_nonneg_left htA (show 0 ≤ 1 + η by positivity),
    shifted_output_tangent hN hN₀' hβ hβ' hη hη',
    mul_le_mul_of_nonneg_left (log_le_log hN₀' hN₀) hη,
    hvd, privateSquare_margin hβ hβ' hη hη' hp]

/-- The two axis bounds imply the same bound on the entire nonnegative cone.
L can include a nonnegative slack above the original base plane. -/
theorem privateScore_reduce_unbounded {p q u v β η p₀ q₀ L : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (hN₀ : 1 + p₀ / 2 + q₀ ≤ 1 + 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) (hq : 0 ≤ q₀)
    (hl : privatePlane p q β η p₀ q₀ ≤ L)
    (h₁ : privateScore p q u 0 1 β η ≤ L) (h₂ : privateScore p q 0 v 1 β η ≤ L) :
    privateScore p q u v 1 β η ≤ L := by
  by_contra! h
  rcases privateScore_axis_or_square hu hup hv hvq hη (by linarith) hβ'
      (h₁.trans h.le) (h₂.trans h.le) with hzero | hzero | ⟨hu', hv'⟩
  · subst u
    exact h.not_ge h₂
  · subst v
    exact h.not_ge h₁
  · have hs := privateSquare_unbounded hu hup hu' hv hvq hv' hN₀ hβ hβ' hη hη' hp hq
    linarith only [h, hl, hs]

end Noiseberg
