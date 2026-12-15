import Noiseberg.Moments
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Rat.BigOperators

/-! Exact rational evaluation of moments of a polynomial in a squared standard normal. -/

namespace Noiseberg

open MeasureTheory ProbabilityTheory

/-- Apply the even standard normal moments to a finite coefficient table,
starting at the constant term. -/
def gaussianRatSum (n : ℕ) (c : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, c i * (Nat.doubleFactorial (2 * i - 1) : ℚ)

/-- Rational coefficient formula for the kth moment of the perturbation. -/
noncomputable def gaussianRatMoment (p : Polynomial ℚ) (k : ℕ) : ℚ :=
  gaussianRatSum ((p ^ k).natDegree + 1) (p ^ k).coeff

/-- Casting the polynomial first or the resulting moment last gives the
same real coefficient sum. -/
theorem gaussian_rat_moment_cast (p : Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ Finset.range (((p.map (Rat.castHom ℝ)) ^ k).natDegree + 1),
      ((p.map (Rat.castHom ℝ)) ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ)) =
      (gaussianRatMoment p k : ℝ) := by
  rw [← Polynomial.map_pow, Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
  simp only [gaussianRatMoment, gaussianRatSum, Polynomial.coeff_map, Rat.coe_castHom,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

/-- For rational input coefficients the entire finite calculation can take
place in ℚ, with just one final cast into ℝ. -/
theorem gaussian_integral_rat_eval_sq_pow (p : Polynomial ℚ) (k : ℕ) :
    (∫ x, (p.map (Rat.castHom ℝ)).eval (x ^ 2) ^ k ∂gaussianReal 0 1) =
      (gaussianRatMoment p k : ℝ) := by
  rw [gaussian_integral_eval_sq_pow, gaussian_rat_moment_cast]

/-- A certificate may pad the table with zeros up to any known degree bound. -/
theorem gaussianRatMoment_eq_sum (p : Polynomial ℚ) (k n : ℕ) (c : ℕ → ℚ)
    (hd : (p ^ k).natDegree < n)
    (hc : ∀ i < n, c i = (p ^ k).coeff i) :
    gaussianRatMoment p k = gaussianRatSum n c := by
  unfold gaussianRatMoment gaussianRatSum
  calc
    _ = ∑ i ∈ Finset.range n, (p ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℚ) := by
      refine Finset.sum_subset (Finset.range_mono hd) ?_
      intro i _ hi
      have h : (p ^ k).natDegree < i := by
        simp only [Finset.mem_range] at hi
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hc i (Finset.mem_range.mp hi)]

end Noiseberg

#print axioms Noiseberg.gaussian_integral_rat_eval_sq_pow
#print axioms Noiseberg.gaussianRatMoment_eq_sum
