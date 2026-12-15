import Noiseberg.DensePoly
import Noiseberg.RationalEntropy

/-! Correctness of dense integer convolution and Horner evaluation for
polynomials with a common rational denominator. -/

namespace Noiseberg.Dense

open Polynomial MeasureTheory ProbabilityTheory

theorem raw_add (p q : List ℤ) : raw (add p q) = raw p + raw q := by
  induction p generalizing q with
  | nil => simp [add, raw]
  | cons a p ih =>
    cases q with
    | nil => simp [add, raw]
    | cons b q =>
      simp only [add, raw, ih, Int.cast_add, map_add]
      ring

theorem raw_scale (a : ℤ) (p : List ℤ) :
    raw (p.map (a * ·)) = C (a : ℚ) * raw p := by
  induction p with
  | nil => simp [raw]
  | cons b p ih =>
    simp only [List.map_cons, raw, ih, Int.cast_mul, map_mul]
    ring

theorem raw_mul (p q : List ℤ) : raw (mul p q) = raw p * raw q := by
  induction p with
  | nil => simp [mul, raw]
  | cons a p ih =>
    rw [mul, raw_add, raw_scale, raw, ih, raw]
    simp only [Int.cast_zero, map_zero]
    ring

theorem raw_power (c : List ℤ) (k : ℕ) : raw (power c k) = raw c ^ k := by
  induction k with
  | zero => simp [power, raw]
  | succ k ih => rw [power, raw_mul, ih, pow_succ']

private theorem weighted_integral (c : List ℤ) (i : ℕ) :
    (∫ x, x ^ (2 * i) * ((raw c).map (Rat.castHom ℝ)).eval (x ^ 2) ∂gaussianReal 0 1) =
      (Nat.doubleFactorial (2 * i - 1) : ℝ) * (weighted c i : ℝ) := by
  induction c generalizing i with
  | nil => simp [raw, weighted]
  | cons a c ih =>
    let p := (raw c).map (Rat.castHom ℝ)
    have h : Integrable (fun x ↦ x ^ (2 * (i + 1)) * p.eval (x ^ 2)) (gaussianReal 0 1) := by
      convert gaussian_integrable_eval_sq (X ^ (i + 1) * p) using 1
      funext x
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
    have he (x : ℝ) :
        x ^ (2 * i) * ((raw (a :: c)).map (Rat.castHom ℝ)).eval (x ^ 2) =
          a * x ^ (2 * i) + x ^ (2 * (i + 1)) * p.eval (x ^ 2) := by
      simp only [raw, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul,
        eval_C, eval_X, Rat.coe_castHom, Rat.cast_intCast, p]
      ring
    simp_rw [he]
    rw [integral_add ((gaussian_integrable_pow (2 * i)).const_mul _) h,
      integral_const_mul, gaussian_even_moment, ih (i + 1), weighted, Nat.mul_succ,
      show 2 * i + 2 - 1 = 2 * i + 1 by omega, Nat.doubleFactorial_add_one]
    push_cast
    ring

theorem moment_eq (c : List ℤ) (d k : ℕ) :
    moment c d k = gaussianRatMoment (poly c d) k := by
  apply Rat.cast_injective (α := ℝ)
  rw [← gaussian_integral_rat_eval_sq_pow]
  have hw := weighted_integral (power c k) 0
  simp only [Nat.mul_zero, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, pow_zero,
    one_mul, raw_power, Polynomial.map_pow, eval_pow] at hw
  simp only [poly, Polynomial.map_mul, map_C, eval_mul, eval_C, mul_pow, integral_const_mul,
    hw, moment, Rat.coe_castHom]
  push_cast
  ring

end Noiseberg.Dense

#print axioms Noiseberg.Dense.moment_eq
