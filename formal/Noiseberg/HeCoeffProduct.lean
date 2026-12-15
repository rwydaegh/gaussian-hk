import Noiseberg.InputLawFactor
import Noiseberg.States
import Mathlib.Tactic.LinearCombination

/-! Multiply the MGF factors in powers of t⁴. At each step we check both
coefficients above degree four, so no truncation enters the identity. -/
namespace Noiseberg.HeCoeff

open Noiseberg.States

private structure Row where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  ok : Bool

private def linear (V : ℚ) (s : ℚ × ℚ) := s.2 * (s.1 / V) ^ 2

private def quadratic (V : ℚ) (s : ℚ × ℚ) :=
  if s.2 < 0 then linear V s ^ 2 else 0

private def prepend (u v : ℚ) (q : Row) : Row :=
  ⟨q.a + u, q.b + u*q.a + v, q.c + u*q.b + v*q.a, q.d + u*q.c + v*q.b,
    q.ok && decide (u*q.d + v*q.c = 0 ∧ v*q.d = 0)⟩

private def product (V : ℚ) : List (ℚ × ℚ) → Row
  | [] => ⟨0, 0, 0, 0, true⟩
  | s :: ss => prepend (linear V s) (quadratic V s) (product V ss)

private def row (r : Rx) (i : ℕ) :=
  product (outputVar .E r i) (terms .E r i)

/-- Coefficient of t^(4k) in the standardized E-phase MGF after removing
the standard Gaussian factor. -/
def g (r : Rx) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => (row r i).a
  | 2 => (row r i).b
  | 3 => (row r i).c
  | 4 => (row r i).d
  | _ => 0

private noncomputable def value (q : Row) (t : ℝ) :=
  1 + (q.a : ℝ)*t^4 + (q.b : ℝ)*t^8 + (q.c : ℝ)*t^12 + (q.d : ℝ)*t^16

private lemma multiply (u v : ℚ) (q : Row) (h : (prepend u v q).ok = true) (t : ℝ) :
    (1 + (u : ℝ)*t^4 + (v : ℝ)*t^8) * value q t = value (prepend u v q) t := by
  simp only [prepend, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₅ := congrArg (fun z : ℚ => (z : ℝ)) h.2.1
  have h₆ := congrArg (fun z : ℚ => (z : ℝ)) h.2.2
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_zero] at h₅ h₆
  simp only [value, prepend, Rat.cast_add, Rat.cast_mul]
  linear_combination t^20 * h₅ + t^24 * h₆

private lemma factor_eq (V : ℚ) (s : ℚ × ℚ) (t : ℝ) :
    inputFactor s.2 (((s.1 : ℝ) / (V : ℝ))^2 * t^4) =
      1 + (linear V s : ℝ)*t^4 + (quadratic V s : ℝ)*t^8 := by
  by_cases h : s.2 < 0 <;> simp only [inputFactor, quadratic, linear, h, ↓reduceIte,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_zero] <;> ring

private lemma product_value (V : ℚ) (ss : List (ℚ × ℚ)) (h : (product V ss).ok = true)
    (t : ℝ) :
    (ss.map (fun s => inputFactor s.2 (((s.1 : ℝ) / (V : ℝ))^2 * t^4))).prod =
      value (product V ss) t := by
  induction ss with
  | nil => simp [product, value]
  | cons s ss ih =>
    have hh : (product V ss).ok = true := (Bool.and_eq_true _ _ |>.mp h).1
    rw [List.map_cons, List.prod_cons, factor_eq, ih hh, product, multiply _ _ _ h]

private lemma checked (r : Rx) (i : ℕ) (hi : i ≤ 2) : (row r i).ok = true := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem product_eq (r : Rx) (i : ℕ) (hi : i ≤ 2) (t : ℝ) :
    ((terms .E r i).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar .E r i : ℝ))^2 * t^4))).prod =
    1 + (g r i 1 : ℝ) * t^4 + (g r i 2 : ℝ) * t^8 +
      (g r i 3 : ℝ) * t^12 + (g r i 4 : ℝ) * t^16 :=
  product_value _ _ (checked r i hi) t

/-- Receiver two's private layer is silent, so slots two and three agree. -/
theorem product_eq_three (t : ℝ) :
    ((terms .E .two 3).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar .E .two 3 : ℝ))^2 * t^4))).prod =
    1 + (g .two 2 1 : ℝ) * t^4 + (g .two 2 2 : ℝ) * t^8 +
      (g .two 2 3 : ℝ) * t^12 + (g .two 2 4 : ℝ) * t^16 := by
  have ht : terms .E .two 3 = terms .E .two 2 := by decide +kernel
  have hv : outputVar .E .two 3 = outputVar .E .two 2 := by decide +kernel
  rw [ht, hv, product_eq .two 2 le_rfl]

end Noiseberg.HeCoeff
