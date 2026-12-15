import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The private square in the finite Gaussian comparison (Sprint 71).
Here X = 1/(1+u/2) and Y = 1/(1+v/2). The bound on the product follows
from an explicit decomposition of its slack. No extremum argument is needed.
-/

namespace Noiseberg

open Real

/-- The two private factors have product at most 3/2 on the upper square. -/
theorem privateSquare_product {X Y : ℝ} (hX : 1 / 2 ≤ X) (hX' : X ≤ 1)
    (hY : 1 / 2 ≤ Y) (hY' : Y ≤ 1) :
    (Y + 2 * X * (1 - Y)) * (X + 2 * Y * (1 - X)) ≤ 3 / 2 := by
  have hx := sub_nonneg.mpr hX'
  have hy := sub_nonneg.mpr hY'
  have hxy : (1 - X) * (1 - Y) ≤ (1 / 2 : ℝ) * (1 / 2) :=
    mul_le_mul (by linarith) (by linarith) hy (by norm_num)
  have hc : 0 ≤ 1 / 2 - (1 - X) * (1 - Y) := by linarith only [hxy]
  have hx2 : 0 ≤ 2 * X - 1 := by linarith
  have hy2 : 0 ≤ 2 * Y - 1 := by linarith
  apply sub_nonneg.mp
  calc
    0 ≤ 2 * ((1 - X) * (1 - Y)) + (2 * X - 1) * (2 * Y - 1) *
        (1 / 2 - (1 - X) * (1 - Y)) := by positivity
    _ = 3 / 2 - (Y + 2 * X * (1 - Y)) * (X + 2 * Y * (1 - X)) := by ring

/-- The second log is nonnegative, so its weight can be increased to one. -/
theorem privateSquare_log {X Y β : ℝ} (hX : 1 / 2 ≤ X) (hX' : X ≤ 1)
    (hY : 1 / 2 ≤ Y) (hY' : Y ≤ 1) (hβ : β ≤ 1) :
    log (Y + 2 * X * (1 - Y)) + β * log (X + 2 * Y * (1 - X)) ≤
      log (3 / 2) := by
  have hB : 1 ≤ Y + 2 * X * (1 - Y) := by
    linarith only [mul_nonneg (show 0 ≤ 2 * X - 1 by linarith) (sub_nonneg.mpr hY')]
  have hC : 1 ≤ X + 2 * Y * (1 - X) := by
    linarith only [mul_nonneg (show 0 ≤ 2 * Y - 1 by linarith) (sub_nonneg.mpr hX')]
  have hB' := lt_of_lt_of_le zero_lt_one hB
  have hC' := lt_of_lt_of_le zero_lt_one hC
  refine le_trans (add_le_add le_rfl (mul_le_of_le_one_left (log_nonneg hC) hβ)) ?_
  rw [← log_mul hB'.ne' hC'.ne']
  exact log_le_log (mul_pos hB' hC') (privateSquare_product hX hX' hY hY')

/-- The change of coordinates takes the private interval [0,2] into [1/2,1]. -/
theorem privateSquare_recip {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) :
    1 / 2 ≤ 1 / (1 + u / 2) ∧ 1 / (1 + u / 2) ≤ 1 := by
  have hd : 0 < 1 + u / 2 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    linarith
  · rw [div_le_iff₀ hd]
    linarith

theorem privateFactor_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + v / (1 + u / 2)) / (1 + v / 2) =
      1 / (1 + v / 2) + 2 * (1 / (1 + u / 2)) * (1 - 1 / (1 + v / 2)) := by
  have hu' : 0 < 1 + u / 2 := by positivity
  have hv' : 0 < 1 + v / 2 := by positivity
  field_simp
  ring

/-- The weighted private increments in the original power coordinates. -/
theorem privateSquare_power_log {u v β : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hβ : β ≤ 1) :
    log ((1 + v / (1 + u / 2)) / (1 + v / 2)) +
      β * log ((1 + u / (1 + v / 2)) / (1 + u / 2)) ≤ log (3 / 2) := by
  obtain ⟨hX, hX'⟩ := privateSquare_recip hu hu'
  obtain ⟨hY, hY'⟩ := privateSquare_recip hv hv'
  rw [privateFactor_eq hu hv, privateFactor_eq hv hu]
  exact privateSquare_log hX hX' hY hY' hβ

/-- Bound the D row by the sum of the two output logs. This holds on the
entire feasible power domain, even outside the private square. -/
theorem privateRowD_le {p q u v : ℝ} (hu : 0 ≤ u) (hup : u ≤ p)
    (hv : 0 ≤ v) (hvq : v ≤ q) :
    log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2))) ≤
      log (1 + p + q / 2) + log (1 + p / 2 + q) := by
  have hp := hu.trans hup
  have hq := hv.trans hvq
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  rw [← log_mul hA.ne' hN.ne']
  apply log_le_log (by positivity)
  have hden : 1 ≤ (1 + u / 2) * (1 + v / 2) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine (div_le_self (by positivity) hden).trans ?_
  exact mul_le_mul (by linarith) (by linarith) (by positivity) hA.le

private theorem log_tangent_bound {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + (x - a) / a := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at h
  rw [sub_div, div_self ha.ne']
  linarith

/-- The symbolic surplus estimate from the independent finite audit.
A₀ and N₀ are the base outputs. V₀ and Vd₀ are the base private increment
and its nonnegative slope. The subtracted expression is the output and
private tangent, written before grouping the two prices. -/
theorem privateSquare_surplus {p q u v β η H A₀ N₀ p₀ V₀ Vd₀ : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hvq : v ≤ q) (hv' : v ≤ 2)
    (hH : p + q ≤ H) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hη : 0 ≤ η)
    (hA₀ : 0 < A₀) (hN₀ : 0 < N₀) (hVd : 0 ≤ Vd₀) :
    let A := 1 + p + q / 2
    let N := 1 + p / 2 + q
    let S := log A + log ((1 + v / (1 + u / 2)) / (1 + v / 2))
    let T := log N + log ((1 + u / (1 + v / 2)) / (1 + u / 2))
    let D := log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2)))
    let plane := (1 + η) * (log A₀ + (A - A₀) / A₀) +
      β * (log N₀ + (N - N₀) / N₀ + V₀ + Vd₀ * (p - p₀))
    S + β * T + η * D - plane ≤ log (3 / 2) - β * V₀ + β * p₀ * Vd₀ + η * log (1 + H) := by
  dsimp only
  have hp := hu.trans hup
  have hq := hv.trans hvq
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  have hNH : log (1 + p / 2 + q) ≤ log (1 + H) :=
    log_le_log hN (by linarith)
  linarith only [privateSquare_power_log hu hu' hv hv' hβ',
    mul_le_mul_of_nonneg_left (privateRowD_le hu hup hv hvq) hη,
    mul_le_mul_of_nonneg_left (log_tangent_bound hA hA₀) (show 0 ≤ 1 + η by positivity),
    mul_le_mul_of_nonneg_left (log_tangent_bound hN hN₀) hβ,
    mul_le_mul_of_nonneg_left hNH hη, mul_nonneg (mul_nonneg hβ hVd) hp]

/-- Doubled-nat Gaussian objective with general weights on the S and T rows.
The two weights make the interchange of senders explicit. -/
noncomputable def privateScore (p q u v a b η : ℝ) : ℝ :=
  a * (log (1 + p + q / 2) + log ((1 + v / (1 + u / 2)) / (1 + v / 2))) +
  b * (log (1 + q + p / 2) + log ((1 + u / (1 + v / 2)) / (1 + u / 2))) +
  η * log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2)))

theorem privateScore_swap (p q u v a b η : ℝ) :
    privateScore p q u v a b η = privateScore q p v u b a η := by
  unfold privateScore
  rw [mul_comm (1 + u + q / 2) (1 + v + p / 2), mul_comm (1 + u / 2) (1 + v / 2)]
  ring

private theorem log_gain {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ y * (1 + t)) : log x ≤ log y + t := by
  have hh : (x - y) / y ≤ t := (div_le_iff₀ hy).mpr (by linarith)
  exact (log_tangent_bound hx hy).trans (add_le_add le_rfl hh)

/-- Replacing v by zero loses at most v/(2+v) in the D row. -/
private theorem axis_D {p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2))) ≤
      log (((1 + u + q / 2) * (1 + 0 + p / 2)) / ((1 + u / 2) * (1 + 0 / 2))) +
        v / (2 + v) := by
  apply log_gain (by positivity) (by positivity)
  rw [← div_mul_div_comm, ← div_mul_div_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (1 + v + p / 2) / (1 + v / 2) =
      1 + p / 2 + (1 - p / 2) * (v / (2 + v)) := by
    have h₁ : 0 < 1 + v / 2 := by positivity
    have h₂ : 0 < 2 + v := by positivity
    field_simp
    ring
  rw [he]
  simp only [add_zero, zero_div, div_one]
  linarith only [mul_nonneg hp (show 0 ≤ v / (2 + v) by positivity)]

/-- If u is at least two, the gain in the second private increment on
setting v to zero is at least v/(2(2+v)). -/
private theorem axis_C {u v : ℝ} (hu : 2 ≤ u) (hv : 0 ≤ v) :
    log ((1 + u / (1 + v / 2)) / (1 + u / 2)) ≤
      log ((1 + u) / (1 + u / 2)) + -(v / (2 + v) / 2) := by
  have hu₀ : 0 ≤ u := by linarith
  apply log_gain (by positivity) (by positivity)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : u / (1 + v / 2) = u * (1 - v / (2 + v)) := by
    have h₁ : 0 < 1 + v / 2 := by positivity
    have h₂ : 0 < 2 + v := by positivity
    field_simp
    ring
  rw [he]
  linarith only [mul_nonneg (show 0 ≤ u - 1 by linarith) (show 0 ≤ v / (2 + v) by positivity)]

/-- A direct endpoint comparison, valid even at a cap. The displacement
v/(2+v) is exactly 1-Y. Thus no derivative at a boundary is required. -/
theorem privateScore_drop_v {p q u v a b η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 2 ≤ u) (hv : 0 < v) (ha : 0 ≤ a) (hη : 0 ≤ η) (hb : 2 * η < b) :
    privateScore p q u v a b η < privateScore p q u 0 a b η := by
  have hu₀ : 0 ≤ u := by linarith
  have hb₀ : 0 ≤ b := by linarith
  have hB : log ((1 + v / (1 + u / 2)) / (1 + v / 2)) ≤ 0 := by
    apply log_nonpos (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 1 + v / 2), one_mul]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hv.le (by norm_num) (by linarith))
  have hs : 0 < v / (2 + v) := by positivity
  have hd := axis_D hp hq hu₀ hv.le
  unfold privateScore
  simp only [add_zero, zero_div, div_one, log_one] at hd ⊢
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha hB,
    mul_le_mul_of_nonneg_left (axis_C hu hv.le) hb₀, mul_le_mul_of_nonneg_left hd hη,
    mul_pos (sub_pos.mpr hb) hs]

theorem privateScore_drop_u {p q u v a b η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 < u) (hv : 2 ≤ v) (hb : 0 ≤ b) (hη : 0 ≤ η) (ha : 2 * η < a) :
    privateScore p q u v a b η < privateScore p q 0 v a b η := by
  rw [privateScore_swap p q u v, privateScore_swap p q 0 v]
  exact privateScore_drop_v hq hp hv hu hb hη ha

/-- At fixed totals any maximizer lies on a private axis or in the square.
The only comparisons used are with feasible points having one private power zero. -/
theorem privateScore_axis_or_square {p q u v β η : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (hη : 0 ≤ η) (hβ : 2 * η < β) (hβ' : β ≤ 1)
    (h₁ : privateScore p q u 0 1 β η ≤ privateScore p q u v 1 β η)
    (h₂ : privateScore p q 0 v 1 β η ≤ privateScore p q u v 1 β η) :
    u = 0 ∨ v = 0 ∨ (u ≤ 2 ∧ v ≤ 2) := by
  have hp := hu.trans hup
  have hq := hv.trans hvq
  rcases hu.eq_or_lt with h | hu'
  · exact Or.inl h.symm
  rcases hv.eq_or_lt with h | hv'
  · exact Or.inr (Or.inl h.symm)
  refine Or.inr (Or.inr ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩)
  · exact (privateScore_drop_v hp hq h.le hv' zero_le_one hη hβ).not_ge h₁
  · exact (privateScore_drop_u hp hq hu' h.le (by linarith) hη (hβ.trans_le hβ')).not_ge h₂

/-- A coarse rational estimate suffices on the private square. The main log
difference is at most 2 log(87/100), and 2000001 is less than 2^21. -/
theorem privateSquare_margin {β η p₀ : ℝ} (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) :
    log (3 / 2) - β * log ((1 + p₀) / (1 + p₀ / 2)) +
      β * p₀ * (1 / ((1 + p₀) * (2 + p₀))) + η * log (1 + 2000000) < -(1 / 4) := by
  have hp₀ : 0 ≤ p₀ := by linarith
  have hd : 0 < 1 + p₀ / 2 := by positivity
  let r := (1 + p₀) / (1 + p₀ / 2)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 199 / 100 ≤ r := by
    unfold r
    rw [le_div_iff₀ hd]
    linarith
  have hr₂ : r ≤ 2 := by
    unfold r
    rw [div_le_iff₀ hd]
    linarith
  have hlog : log r ≤ 1 := by linarith only [log_le_sub_one_of_pos hr, hr₂]
  have hmain : log (3 / 2) - log r ≤ -(26 / 100) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 3 / 2)
      (show 3 / 2 ≤ (87 / 100 : ℝ) ^ 2 * r by linarith only [hr₁])
    rw [log_mul (by norm_num) hr.ne', log_pow] at h
    simp only [Nat.cast_ofNat] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 87 / 100)]
  have hbudget : log (1 + 2000000) ≤ 21 := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 1 + 2000000)
      (show (1 : ℝ) + 2000000 ≤ 2 ^ 21 by norm_num)
    rw [log_pow] at h
    simp only [Nat.cast_ofNat] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hderiv : β * p₀ * (1 / ((1 + p₀) * (2 + p₀))) ≤ 1 / 100000 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (1 + p₀) * (2 + p₀))]
    linarith only [mul_le_of_le_one_left hp₀ hβ', mul_le_mul_of_nonneg_right hp hp₀, hp]
  have hw : log (3 / 2) - β * log r ≤ -(26 / 100) + 1 / 1000 := by
    linarith only [hmain, hβ, mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hβ')]
  have he : η * log (1 + 2000000) ≤ 21 / 3000 := by
    exact (mul_le_mul_of_nonneg_left hbudget hη).trans (by linarith only [hη'])
  exact lt_of_le_of_lt (add_le_add (add_le_add hw hderiv) he) (by norm_num)

/-- Tangent of the first cap at the base totals. -/
noncomputable def privatePlane (p q β η p₀ q₀ : ℝ) : ℝ :=
  let A₀ := 1 + p₀ + q₀ / 2
  let N₀ := 1 + p₀ / 2 + q₀
  let V₀ := log ((1 + p₀) / (1 + p₀ / 2))
  let Vd₀ := 1 / ((1 + p₀) * (2 + p₀))
  (1 + η) * (log A₀ + (1 + p + q / 2 - A₀) / A₀) +
    β * (log N₀ + (1 + p / 2 + q - N₀) / N₀ + V₀ + Vd₀ * (p - p₀))

/-- For the finite audit, every feasible state in the square falls strictly
below the base tangent by more than 1/4 in the priced doubled-nat objective.
Only coarse bounds on the base point and weights are needed. -/
theorem privateSquare_finite {p q u v β η p₀ q₀ : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hvq : v ≤ q) (hv' : v ≤ 2)
    (hH : p + q ≤ 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) (hq : 0 ≤ q₀) :
    privateScore p q u v 1 β η - privatePlane p q β η p₀ q₀ < -(1 / 4) := by
  have hp₀ : 0 ≤ p₀ := by linarith
  dsimp only [privateScore, privatePlane]
  rw [one_mul, show 1 + q + p / 2 = 1 + p / 2 + q by ring]
  refine lt_of_le_of_lt ?_ (privateSquare_margin hβ hβ' hη hη' hp)
  exact privateSquare_surplus (A₀ := 1 + p₀ + q₀ / 2) (N₀ := 1 + p₀ / 2 + q₀)
    hu hup hu' hv hvq hv' hH (by linarith) hβ' hη (by positivity) (by positivity) (by positivity)

/-- Pointwise reduction to two axes. Given both axis bounds at these totals,
the same bound applies at every feasible private split. The comparison allows
any nonnegative slack on top of the plane. -/
theorem privateScore_reduce {p q u v β η p₀ q₀ L : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (hH : p + q ≤ 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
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
  · linarith only [h, hl, privateSquare_finite hu hup hu' hv hvq hv' hH hβ hβ' hη hη' hp hq]

/-- For the base private increment, applying the log tangent leaves only
the square (p - p₀)^2 after clearing positive denominators. -/
theorem privateIncrement_tangent {p p₀ : ℝ} (hp : 0 ≤ p) (hp₀ : 0 ≤ p₀) :
    log ((1 + p) / (1 + p / 2)) ≤ log ((1 + p₀) / (1 + p₀ / 2)) +
      1 / ((1 + p₀) * (2 + p₀)) * (p - p₀) := by
  apply log_gain (by positivity) (by positivity)
  have h₁ : 0 < 1 + p / 2 := by positivity
  have h₂ : 0 < 1 + p₀ / 2 := by positivity
  have h₃ : 0 < 1 + p₀ := by positivity
  have h₄ : 0 < 2 + p₀ := by positivity
  field_simp
  linarith only [sq_nonneg (p - p₀)]

/-- Tangent at any nonnegative point for the cap with u = p, v = 0.
The row weights are arbitrary, so the swapped cap follows as well. -/
theorem privateScore_weighted_cap {p q a b η p₀ q₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) :
    let A₀ := 1 + p₀ + q₀ / 2
    let N₀ := 1 + p₀ / 2 + q₀
    privateScore p q p 0 a b η ≤
      (a + η) * (log A₀ + (1 + p + q / 2 - A₀) / A₀) +
      b * (log N₀ + (1 + p / 2 + q - N₀) / N₀ + log ((1 + p₀) / (1 + p₀ / 2)) +
        1 / ((1 + p₀) * (2 + p₀)) * (p - p₀)) := by
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  have hA₀ : 0 < 1 + p₀ + q₀ / 2 := by positivity
  have hN₀ : 0 < 1 + p₀ / 2 + q₀ := by positivity
  have hd : 0 < 1 + p / 2 := by positivity
  dsimp only [privateScore]
  simp only [add_zero, zero_div, div_one, mul_one, log_one,
    mul_div_cancel_right₀ _ hd.ne', show 1 + q + p / 2 = 1 + p / 2 + q by ring]
  linarith only [mul_le_mul_of_nonneg_left (log_tangent_bound hA hA₀)
      (show 0 ≤ a + η by positivity),
    mul_le_mul_of_nonneg_left (log_tangent_bound hN hN₀) hb,
    mul_le_mul_of_nonneg_left (privateIncrement_tangent hp hp₀) hb]

/-- The state with all of the first power private and none of the second
is below the same plane for arbitrary nonnegative totals. -/
theorem privateScore_base_cap {p q β η p₀ q₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) :
    privateScore p q p 0 1 β η ≤ privatePlane p q β η p₀ q₀ := by
  exact privateScore_weighted_cap hp hq zero_le_one hβ hη hp₀ hq₀

/-- At the reverse cap the output weights are β+η and 1, and the private
increment is evaluated at the second power. The contact point can differ
from the base point of the supporting plane. -/
theorem privateScore_reverse_cap {p q β η p₁ q₁ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) :
    let N₁ := 1 + q₁ + p₁ / 2
    let A₁ := 1 + q₁ / 2 + p₁
    privateScore p q 0 q 1 β η ≤
      (β + η) * (log N₁ + (1 + q + p / 2 - N₁) / N₁) +
      (log A₁ + (1 + q / 2 + p - A₁) / A₁ + log ((1 + q₁) / (1 + q₁ / 2)) +
        1 / ((1 + q₁) * (2 + q₁)) * (q - q₁)) := by
  dsimp only
  rw [privateScore_swap]
  simpa only [one_mul] using privateScore_weighted_cap hq hp hβ zero_le_one hη hq₁ hp₁

end Noiseberg
