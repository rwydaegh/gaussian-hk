import Noiseberg.States
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Floors for the input density ratios in the finite schedule. -/

namespace Noiseberg

/-- The rational floor used in the receiver calculation. In the negative
branch, the leading coefficient of the residual quadratic must be positive. -/
def inputDensityFloor (b : ℚ) : ℚ :=
  if b < 0 then
    let a₂ := b + 862 * b ^ 2
    let a₁ := -6 * b - (420 + 28 * 424) * b ^ 2
    let a₀ := 1 + 3 * b + (105 - 424 ^ 2) * b ^ 2
    a₀ - a₁ ^ 2 / (4 * a₂)
  else 1 - 6 * b

noncomputable section

/-- Probabilists' fourth Hermite polynomial. -/
def inputHe4 (x : ℝ) : ℝ := x ^ 4 - 6 * x ^ 2 + 3

/-- Probabilists' eighth Hermite polynomial. -/
def inputHe8 (x : ℝ) : ℝ :=
  x ^ 8 - 28 * x ^ 6 + 210 * x ^ 4 - 420 * x ^ 2 + 105

/-- Density ratio to a standard Gaussian before scaling the layer. -/
def inputDensityRatio (b : ℚ) (x : ℝ) : ℝ :=
  if b < 0 then 1 + (b : ℝ) * inputHe4 x + (b : ℝ) ^ 2 * inputHe8 x
  else 1 + (b : ℝ) * inputHe4 x

private theorem quadratic_floor (u v w t : ℝ) (hu : 0 < u) :
    w - v ^ 2 / (4 * u) ≤ u * t ^ 2 + v * t + w := by
  apply sub_nonneg.mp
  rw [show u * t ^ 2 + v * t + w - (w - v ^ 2 / (4 * u)) =
      (2 * u * t + v) ^ 2 / (4 * u) by field_simp; ring]
  positivity

/-- Subtracting a square reduces the eighth-degree inequality to a
quadratic in the squared observation. -/
theorem inputDensityRatio_ge_floor (b : ℚ) (x : ℝ)
    (hb : b < 0 → 0 < b + 862 * b ^ 2) :
    (inputDensityFloor b : ℝ) ≤ inputDensityRatio b x := by
  unfold inputDensityRatio inputDensityFloor
  by_cases hn : b < 0
  · simp only [ite_eq_left hn]
    push_cast
    have hu : 0 < (b : ℝ) + 862 * (b : ℝ) ^ 2 := by exact_mod_cast hb hn
    refine (quadratic_floor _ _ _ (x ^ 2) hu).trans ?_
    unfold inputHe4 inputHe8
    apply sub_nonneg.mp
    convert sq_nonneg ((b : ℝ) * (x ^ 4 - 14 * x ^ 2 - 424)) using 1
    ring
  · simp only [ite_eq_right hn]
    push_cast
    have h : 0 ≤ (b : ℝ) := by exact_mod_cast le_of_not_gt hn
    unfold inputHe4
    apply sub_nonneg.mp
    convert mul_nonneg h (sq_nonneg (x ^ 2 - 3)) using 1
    ring

open States

/-- Each layer in the unfiltered schedule, including silent slots, satisfies
the sign test for the quadratic and has a positive floor at most one. -/
theorem input_layer_floor (s : Phase) (r : Rx) {t : ℚ × ℚ} (ht : t ∈ levels s r) :
    2 / 5 < inputDensityFloor t.2 ∧ inputDensityFloor t.2 ≤ 1 ∧
    ∀ x : ℝ, (inputDensityFloor t.2 : ℝ) ≤ inputDensityRatio t.2 x := by
  have hc : t.2 = 0 ∨ t.2 = a * m1 ∨ t.2 = a * m2 ∨ t.2 = a := by
    simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      cases s <;> cases r <;> simp [common, privateLayer, States.cross, other]
  have h : 2 / 5 < inputDensityFloor t.2 ∧ inputDensityFloor t.2 ≤ 1 ∧
      (t.2 < 0 → 0 < t.2 + 862 * t.2 ^ 2) := by
    rcases hc with h | h | h | h <;> rw [h] <;> norm_num [inputDensityFloor, a, m1, m2]
  exact ⟨h.1, h.2.1, fun x => inputDensityRatio_ge_floor _ x h.2.2⟩

private theorem floor_sublist {l u : List ℚ} (hs : u.Sublist l)
    (h : ∀ b ∈ l, 0 ≤ b ∧ b ≤ 1) :
    0 ≤ l.prod ∧ l.prod ≤ u.prod ∧ u.prod ≤ 1 := by
  induction hs with
  | slnil => simp
  | cons b _ ih =>
    simp only [List.prod_cons, List.forall_mem_cons] at h ⊢
    obtain ⟨hl, hm, hu⟩ := ih h.2
    exact ⟨mul_nonneg h.1.1 hl, (mul_le_of_le_one_left hl h.1.2).trans hm, hu⟩
  | cons_cons b _ ih =>
    simp only [List.prod_cons, List.forall_mem_cons] at h ⊢
    obtain ⟨hl, hm, hu⟩ := ih h.2
    exact ⟨mul_nonneg h.1.1 hl, mul_le_mul_of_nonneg_left hm h.1.1,
      (mul_le_of_le_one_left (hl.trans hm) h.1.2).trans hu⟩

private theorem terms_sublist_levels (s : Phase) (r : Rx) (k : ℕ) :
    (terms s r k).Sublist (levels s r) :=
  List.filter_sublist.trans (List.drop_sublist _ _)

/-- Removing decoded layers and silent slots only increases the product of
the floors. This covers every decoding stage at both receivers. -/
theorem input_floor_product (s : Phase) (r : Rx) (k : ℕ) :
    2 / 5 < ((terms s r k).map (fun t => inputDensityFloor t.2)).prod ∧
    ((terms s r k).map (fun t => inputDensityFloor t.2)).prod ≤ 1 := by
  have full : 2 / 5 < ((levels s r).map (fun t => inputDensityFloor t.2)).prod := by
    cases s <;> cases r <;>
      norm_num [levels, common, privateLayer, States.cross, other, inputDensityFloor, a, m1, m2]
  have h := (terms_sublist_levels s r k).map (fun t => inputDensityFloor t.2)
  have hl : ∀ b ∈ (levels s r).map (fun t => inputDensityFloor t.2), 0 ≤ b ∧ b ≤ 1 := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    have hr := input_layer_floor s r ht
    exact ⟨(by norm_num : (0 : ℚ) ≤ 2 / 5).trans hr.1.le, hr.2.1⟩
  obtain ⟨_, hm, hu⟩ := floor_sublist h hl
  exact ⟨full.trans_le hm, hu⟩

end
end Noiseberg

#print axioms Noiseberg.input_layer_floor
#print axioms Noiseberg.input_floor_product
