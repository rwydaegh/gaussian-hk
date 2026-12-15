import Noiseberg.DensePoly
import Noiseberg.DenseWitness
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Direct global lower bounds for the six E-state output density ratios.
We bound a polynomial in t = x² by Horner evaluation on [0,T] and [T,∞).
The two quadratic cases use the exact square centered at t = 3. -/

namespace Noiseberg.Dense

open Polynomial Noiseberg.States

/-- On [0,T], multiplication by t sends a lower bound v to min(0,Tv). -/
private def near (T : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + min 0 ((T : ℤ) * near T p)

private def atCut (T : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + (T : ℤ) * atCut T p

/-- At T every proper suffix must be nonnegative. The constant term
of the full polynomial has no sign restriction. -/
private def safe (T : ℕ) : List ℤ → Bool
  | [] => true
  | _ :: p => decide (0 ≤ atCut T p) && safe T p

private noncomputable def value (p : List ℤ) (t : ℝ) : ℝ :=
  ((raw p).map (Rat.castHom ℝ)).eval t

private lemma value_cons (a : ℤ) (p : List ℤ) (t : ℝ) :
    value (a :: p) t = (a : ℝ) + t * value p t := by
  simp [value, raw]

private lemma near_le (T : ℕ) (p : List ℤ) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    (near T p : ℝ) ≤ value p t := by
  induction p with
  | nil => simp [value, raw, near]
  | cons a p ih =>
    rw [value_cons, near, Int.cast_add, Int.cast_min, Int.cast_zero, Int.cast_mul, Int.cast_natCast]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left ih ht))
    rcases le_total 0 (near T p : ℝ) with h | h
    · exact (min_le_left _ _).trans (mul_nonneg ht h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hT h)

private lemma atCut_le (T : ℕ) (p : List ℤ) (hp : safe T p = true)
    {t : ℝ} (hT : (T : ℝ) ≤ t) : (atCut T p : ℝ) ≤ value p t := by
  induction p with
  | nil => simp [value, raw, atCut]
  | cons a p ih =>
    simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [value_cons, atCut, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hn : (0 : ℝ) ≤ atCut T p := by exact_mod_cast hp.1
    exact add_le_add le_rfl (mul_le_mul hT (ih hp.2) hn ((Nat.cast_nonneg _).trans hT))

private lemma fromLower (p : List ℤ) (d : ℕ) (m : ℚ) (L : ℤ) (t : ℝ)
    (hL : (L : ℝ) ≤ value p t) (hm : m ≤ 1 + (L : ℚ) / d) :
    (m : ℝ) ≤ 1 + ((poly p d).map (Rat.castHom ℝ)).eval t := by
  have hm' := (Rat.cast_le (K := ℝ)).mpr hm
  push_cast at hm'
  refine hm'.trans (add_le_add le_rfl ?_)
  simpa [poly, value, div_eq_inv_mul] using div_le_div_of_nonneg_right hL (Nat.cast_nonneg d)

private lemma bySplit {p : List ℤ} {d : ℕ} {m : ℚ} (T : ℕ) (hs : safe T p = true)
    (hl : m ≤ 1 + (near T p : ℚ) / d) (hr : m ≤ 1 + (atCut T p : ℚ) / d) (x : ℝ) :
    (m : ℝ) ≤ 1 + ((poly p d).map (Rat.castHom ℝ)).eval (x ^ 2) := by
  rcases le_total (x ^ 2) (T : ℝ) with h | h
  · exact fromLower p d m _ _ (near_le T p (sq_nonneg x) h) hl
  · exact fromLower p d m _ _ (atCut_le T p hs h) hr

private lemma bySquare {p : List ℤ} {d : ℕ} {m : ℚ} (g : ℤ)
    (hp : p = [3*g, -6*g, g]) (hg : 0 ≤ g) (hm : m ≤ 1 + ((-6*g : ℤ) : ℚ) / d)
    (x : ℝ) : (m : ℝ) ≤ 1 + ((poly p d).map (Rat.castHom ℝ)).eval (x ^ 2) := by
  apply fromLower p d m _ _ _ hm
  rw [hp, value_cons, value_cons, value_cons]
  have h := mul_nonneg (show (0 : ℝ) ≤ g by exact_mod_cast hg) (sq_nonneg (x ^ 2 - 3))
  simp [value, raw]
  linarith only [h]

/-- Every distinct non-Gaussian output has the floor used in the original
rational receiver calculation. The proof holds for every real argument. -/
theorem outputFloor (r : Rx) (i : ℕ) (hi : i ≤ 2) (x : ℝ) :
    (floor r i : ℝ) ≤ 1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hi' with rfl | rfl | rfl
  · refine bySplit 3000 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySplit 135 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySquare (coeffs .one 2)[2]! ?_ ?_ ?_ x <;> decide +kernel
  · refine bySplit 800 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySplit 100 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySquare (coeffs .two 2)[2]! ?_ ?_ ?_ x <;> decide +kernel

end Noiseberg.Dense

#print axioms Noiseberg.Dense.outputFloor
