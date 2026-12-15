import Noiseberg.Plane
import Noiseberg.PrivateSquare

/-! Conversion between the bit rates in the Gaussian HK region and the
doubled natural logarithms in the private-power comparison. -/

namespace Noiseberg

open Real

private theorem scale_cBits (s : ℝ) :
    2 * log 2 * cBits s = log (1 + s) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold cBits InfoTheory.log2
  field_simp

private theorem scale_rowS {c u d v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (hv : 0 ≤ v) :
    2 * log 2 * (cBits ((c + u + 1 / 2 * d) / (1 + 1 / 2 * v)) +
      cBits (v / (1 + 1 / 2 * u))) =
    log (1 + (c + u) + (d + v) / 2) + log ((1 + v / (1 + u / 2)) / (1 + v / 2)) := by
  have hv' : 0 < 1 + v / 2 := by positivity
  rw [mul_add, scale_cBits, scale_cBits, one_div_mul_eq_div, one_div_mul_eq_div,
    one_div_mul_eq_div, show 1 + (c + u + d / 2) / (1 + v / 2) =
      (1 + (c + u) + (d + v) / 2) / (1 + v / 2) by
        field_simp
        ring,
    log_div (by positivity) hv'.ne', log_div (by positivity) hv'.ne']
  ring

private theorem scale_rowD {c u d v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (hv : 0 ≤ v) :
    2 * log 2 * (cBits ((u + 1 / 2 * d) / (1 + 1 / 2 * v)) +
      cBits ((v + 1 / 2 * c) / (1 + 1 / 2 * u))) =
    log (((1 + u + (d + v) / 2) * (1 + v + (c + u) / 2)) /
      ((1 + u / 2) * (1 + v / 2))) := by
  have hu' : 0 < 1 + u / 2 := by positivity
  have hv' : 0 < 1 + v / 2 := by positivity
  rw [mul_add, scale_cBits, scale_cBits]
  simp only [one_div_mul_eq_div]
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- The three weighted HK rows agree at every split, including zero powers. -/
theorem rows_eq_privateScore {a b c u d v : ℝ} (β η : ℝ)
    (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hd : 0 ≤ d) (hv : 0 ≤ v) :
    2 * log 2 * (rowS a b c u d v + β * rowT a b c u d v + η * rowD a b c u d v) =
      privateScore (c + u) (d + v) u v 1 β η := by
  unfold rowS rowT rowD privateScore
  rw [ha, hb, mul_add, mul_add, mul_left_comm (2 * log 2) β,
    mul_left_comm (2 * log 2) η, add_comm (cBits (u / (1 + 1 / 2 * v))),
    scale_rowS hc hu hd hv, scale_rowS hd hv hc hu, scale_rowD hc hu hd hv, one_mul]

/-- A centered affine bound in doubled nats gives a bit-rate plane after
rescaling both slopes. The intercept is charged at the power budgets. -/
theorem hasPlane_of_privateScore {a b P Q G β η l k B : ℝ}
    (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hbound : ∀ p q u v : ℝ, 0 ≤ u → u ≤ p → 0 ≤ v → v ≤ q →
      privateScore p q u v 1 β η ≤ B + l * (p - P) + k * (q - Q))
    (hG : B ≤ 2 * log 2 * ((1 + β + η) * G)) :
    HasPlane a b P Q G := by
  have hs : 0 < 2 * log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  refine ⟨β, η, l / (2 * log 2), k / (2 * log 2), hβ, hη,
    div_nonneg hl hs.le, div_nonneg hk hs.le, ?_⟩
  intro c u d v hc hu hd hv
  apply le_of_mul_le_mul_left _ hs
  rw [rows_eq_privateScore β η ha hb hc hu hd hv]
  refine (hbound (c + u) (d + v) u v hu (le_add_of_nonneg_left hc) hv
    (le_add_of_nonneg_left hd)).trans ?_
  rw [mul_add, mul_add, ← mul_assoc (2 * log 2) (l / _),
    ← mul_assoc (2 * log 2) (k / _), mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  exact add_le_add (add_le_add hG le_rfl) le_rfl

end Noiseberg
