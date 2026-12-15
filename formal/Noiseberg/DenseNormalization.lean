import Noiseberg.DenseMoments
import Noiseberg.DenseWitness

/-! The six standardized polynomial perturbations preserve mass, mean and
second moment. Prepending a zero multiplies a polynomial in x² by x². -/

namespace Noiseberg.Dense

open Polynomial MeasureTheory ProbabilityTheory Noiseberg.States

private theorem integral_of_zero_moment (c : List ℤ) (d : ℕ) (hz : moment c d 1 = 0) :
    (∫ x, ((poly c d).map (Rat.castHom ℝ)).eval (x ^ 2) ∂gaussianReal 0 1) = 0 := by
  rw [moment_eq] at hz
  simpa only [pow_one, hz, Rat.cast_zero] using gaussian_integral_rat_eval_sq_pow (poly c d) 1

private theorem zero_checks (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    moment (coeffs r i) (den r i) 1 = 0 ∧ moment (0 :: coeffs r i) (den r i) 1 = 0 := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem outputMass (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    (∫ x, 1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)
      ∂gaussianReal 0 1) = 1 := by
  rw [integral_add (integrable_const _) (gaussian_integrable_eval_sq _),
    integral_of_zero_moment _ _ (zero_checks r i hi).1]
  simp

private theorem firstMoment (p : Polynomial ℝ) :
    Integrable (fun x ↦ p.eval (x ^ 2) * x) (gaussianReal 0 1) ∧
    (∫ x, p.eval (x ^ 2) * x ∂gaussianReal 0 1) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc, ← pow_mul, ← pow_succ]
  constructor
  · exact integrable_finsetSum _ fun i _ ↦
      (gaussian_integrable_pow (2 * i + 1)).const_mul (p.coeff i)
  · rw [integral_finsetSum]
    · simp [integral_const_mul, gaussian_odd_moment]
    · exact fun i _ ↦ (gaussian_integrable_pow (2 * i + 1)).const_mul (p.coeff i)

theorem outputMean (r : Rx) (i : ℕ) :
    (∫ x, (1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)) * x
      ∂gaussianReal 0 1) = 0 := by
  simpa only [eval_add, eval_one] using
    (firstMoment (1 + (poly (coeffs r i) (den r i)).map (Rat.castHom ℝ))).2

theorem outputSecondMoment (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    (∫ x, (1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)) * x ^ 2
      ∂gaussianReal 0 1) = 1 := by
  have he (x : ℝ) :
      (1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)) * x ^ 2 =
        x ^ 2 + ((poly (0 :: coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2) := by
    simp only [poly, raw, Int.cast_zero, map_zero, zero_add, Polynomial.map_mul, map_X,
      eval_mul, eval_X]
    ring
  simp_rw [he]
  rw [integral_add (gaussian_integrable_pow 2) (gaussian_integrable_eval_sq _),
    integral_of_zero_moment _ _ (zero_checks r i hi).2, add_zero]
  simpa using gaussian_even_moment 1

end Noiseberg.Dense

#print axioms Noiseberg.Dense.outputMass
#print axioms Noiseberg.Dense.outputMean
#print axioms Noiseberg.Dense.outputSecondMoment
