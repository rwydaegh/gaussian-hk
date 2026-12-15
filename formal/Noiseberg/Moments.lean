import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Raw moments of the standard normal law and the finite coefficient sum
used for polynomials in the squared observation. -/

namespace Noiseberg

open MeasureTheory ProbabilityTheory

theorem gaussian_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x ↦ x) (by simp) n

private theorem gaussian_moment_deriv (n : ℕ) :
    (∫ x, x ^ n ∂gaussianReal 0 1) =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 := by
  simpa only [mgf_fun_id_gaussianReal, zero_mul, zero_add, NNReal.coe_one, one_mul, Pi.pow_apply]
    using (iteratedDeriv_mgf_zero (X := fun x ↦ x) (μ := gaussianReal 0 1) (by simp) n).symm

/-- Differentiate the identity M'(t) = t M(t) another n + 1 times at zero.
Only the term differentiating the first factor once contributes. -/
theorem gaussian_moment_step (n : ℕ) :
    (∫ x, x ^ (n + 2) ∂gaussianReal 0 1) =
      (n + 1 : ℝ) * ∫ x, x ^ n ∂gaussianReal 0 1 := by
  have hd : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
      fun t ↦ t * Real.exp (t ^ 2 / 2) := by
    funext t
    rw [deriv_exp (by fun_prop), deriv_div_const, deriv_fun_pow (by fun_prop)]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'']
    ring
  rw [gaussian_moment_deriv, gaussian_moment_deriv, iteratedDeriv_succ', hd,
    iteratedDeriv_fun_mul (by fun_prop) (by fun_prop),
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]

/-- At j = 0 the natural subtraction yields 0 and the factor is 0‼ = 1. -/
theorem gaussian_even_moment (j : ℕ) :
    (∫ x, x ^ (2 * j) ∂gaussianReal 0 1) = (Nat.doubleFactorial (2 * j - 1) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, gaussian_moment_step, ih, show 2 * j + 2 - 1 = 2 * j + 1 by omega,
      Nat.doubleFactorial_add_one]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem gaussian_odd_moment (j : ℕ) :
    (∫ x, x ^ (2 * j + 1) ∂gaussianReal 0 1) = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * j.succ + 1 = 2 * j + 1 + 2 by omega, gaussian_moment_step, ih, mul_zero]

theorem gaussian_integrable_eval_sq (p : Polynomial ℝ) :
    Integrable (fun x ↦ p.eval (x ^ 2)) (gaussianReal 0 1) := by
  simp_rw [Polynomial.eval_eq_sum_range, ← pow_mul]
  exact integrable_finsetSum _ fun i _ ↦ (gaussian_integrable_pow (2 * i)).const_mul (p.coeff i)

theorem gaussian_integral_eval_sq (p : Polynomial ℝ) :
    (∫ x, p.eval (x ^ 2) ∂gaussianReal 0 1) =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ) := by
  simp_rw [Polynomial.eval_eq_sum_range, ← pow_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, gaussian_even_moment]
  · exact fun i _ ↦ (gaussian_integrable_pow (2 * i)).const_mul (p.coeff i)

theorem gaussian_integrable_eval_sq_pow (p : Polynomial ℝ) (k : ℕ) :
    Integrable (fun x ↦ p.eval (x ^ 2) ^ k) (gaussianReal 0 1) := by
  simpa only [Polynomial.eval_pow] using gaussian_integrable_eval_sq (p ^ k)

/-- Each moment of the perturbation is a finite sum. The entropy enclosure uses
k = 2 through 8, including the moment that controls its remainder. -/
theorem gaussian_integral_eval_sq_pow (p : Polynomial ℝ) (k : ℕ) :
    (∫ x, p.eval (x ^ 2) ^ k ∂gaussianReal 0 1) =
      ∑ i ∈ Finset.range ((p ^ k).natDegree + 1),
        (p ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ) := by
  simpa only [Polynomial.eval_pow] using gaussian_integral_eval_sq (p ^ k)

end Noiseberg

#print axioms Noiseberg.gaussian_integral_eval_sq_pow
#print axioms Noiseberg.gaussian_integrable_eval_sq_pow
#print axioms Noiseberg.gaussian_odd_moment
