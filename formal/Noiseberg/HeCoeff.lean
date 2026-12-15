import Noiseberg.HeCoeffProduct
import Noiseberg.DensePoly
import Noiseberg.DenseWitness
import Noiseberg.HermiteMGF

/-! Exact identification of the six dense perturbation tables with the
Hermite coefficients of the product MGF. All row checks reduce in the kernel. -/

namespace Noiseberg.HeCoeff

open Noiseberg.States Polynomial

private noncomputable def horner (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: as => (a : ℝ) + x * horner x as

private theorem horner_zeros (x : ℝ) (n : ℕ) :
    horner x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, horner, ih]

private def normalized (c : List ℤ) (d n : ℕ) :=
  c.map (fun a => (a : ℚ) / d) ++ List.replicate n 0

private theorem eval_normalized (x : ℝ) (c : List ℤ) (d n : ℕ) :
    ((Dense.poly c d).map (Rat.castHom ℝ)).eval x = horner x (normalized c d n) := by
  induction c with
  | nil => simp [normalized, Dense.poly, Dense.raw, horner_zeros]
  | cons a c ih =>
    rw [show normalized (a :: c) d n = ((a : ℚ) / d) :: normalized c d n from rfl,
      horner, ← ih]
    simp only [Dense.poly, Dense.raw, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      eval_add, eval_mul, eval_C, eval_X, Rat.coe_castHom, Rat.cast_div, Rat.cast_inv]
    ring

private theorem even_step (n : ℕ) (x : ℝ) :
    he (n+4) x = (x^2 - (2*(n : ℝ) + 5)) * he (n+2) x -
      ((n : ℝ)+1) * ((n : ℝ)+2) * he n x := by
  rw [he_step (n+2), he_step (n+1)]
  push_cast
  linear_combination ((n : ℝ) + 2) * he_step n x

private theorem h2 (x : ℝ) : he 2 x = x^2 - 1 := by
  rw [he_step 0, he_one, he_zero]
  norm_num
  ring

private theorem h4 (x : ℝ) :
    he 4 x = x^4 - 6 * x^2 + 3 := by
  rw [even_step 0, h2, he_zero]
  norm_num
  ring

private theorem h6 (x : ℝ) :
    he 6 x = x^6 - 15 * x^4 + 45 * x^2 - 15 := by
  rw [even_step 2, h4, h2]
  norm_num
  ring

private theorem h8 (x : ℝ) :
    he 8 x = x^8 - 28 * x^6 + 210 * x^4 - 420 * x^2 + 105 := by
  rw [even_step 4, h6, h4]
  norm_num
  ring

private theorem h10 (x : ℝ) :
    he 10 x = x^10 - 45 * x^8 + 630 * x^6 - 3150 * x^4 + 4725 * x^2 - 945 := by
  rw [even_step 6, h8, h6]
  norm_num
  ring

private theorem h12 (x : ℝ) :
    he 12 x = x^12 - 66 * x^10 + 1485 * x^8 - 13860 * x^6 + 51975 * x^4 - 62370 * x^2 + 10395 := by
  rw [even_step 8, h10, h8]
  norm_num
  ring

private theorem h14 (x : ℝ) :
    he 14 x = x^14 - 91 * x^12 + 3003 * x^10 - 45045 * x^8 + 315315 * x^6 - 945945 * x^4 + 945945 * x^2 - 135135 := by
  rw [even_step 10, h12, h10]
  norm_num
  ring

private theorem h16 (x : ℝ) :
    he 16 x = x^16 - 120 * x^14 + 5460 * x^12 - 120120 * x^10 + 1351350 * x^8 - 7567560 * x^6 + 18918900 * x^4 - 16216200 * x^2 + 2027025 := by
  rw [even_step 12, h14, h12]
  norm_num
  ring

/-- Ascending coefficients in x² of a He₄ + b He₈ + c He₁₂ + d He₁₆. -/
private def monomials (a b c d : ℚ) : List ℚ :=
  [3 * a + 105 * b + 10395 * c + 2027025 * d,
   -6 * a - 420 * b - 62370 * c - 16216200 * d,
   a + 210 * b + 51975 * c + 18918900 * d,
   -28 * b - 13860 * c - 7567560 * d,
   b + 1485 * c + 1351350 * d,
   -66 * c - 120120 * d,
   c + 5460 * d,
   -120 * d,
   d]

private theorem horner_monomials (a b c d : ℚ) (x : ℝ) :
    1 + horner (x^2) (monomials a b c d) =
      1 + (a : ℝ) * he 4 x + (b : ℝ) * he 8 x + (c : ℝ) * he 12 x + (d : ℝ) * he 16 x := by
  rw [h4, h8, h12, h16]
  simp only [monomials, horner]
  push_cast
  ring

private theorem table_eq (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    normalized (Dense.coeffs r i) (Dense.den r i) (9 - (Dense.coeffs r i).length) =
      monomials (g r i 1) (g r i 2) (g r i 3) (g r i 4) := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem dense_eq (r : Rx) (i : ℕ) (hi : i ≤ 2) (x : ℝ) :
    1 + ((Dense.poly (Dense.coeffs r i) (Dense.den r i)).map (Rat.castHom ℝ)).eval (x^2) =
      1 + (g r i 1 : ℝ) * he 4 x + (g r i 2 : ℝ) * he 8 x +
        (g r i 3 : ℝ) * he 12 x + (g r i 4 : ℝ) * he 16 x := by
  rw [eval_normalized _ _ _ (9 - (Dense.coeffs r i).length), table_eq r i hi, horner_monomials]

end Noiseberg.HeCoeff

#print axioms Noiseberg.HeCoeff.product_eq
#print axioms Noiseberg.HeCoeff.product_eq_three
#print axioms Noiseberg.HeCoeff.dense_eq
