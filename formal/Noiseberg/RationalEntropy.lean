import Noiseberg.EntropyIntegral
import Noiseberg.RationalMoments

/-! Rational endpoints for twice the Gaussian relative entropy. -/

namespace Noiseberg

/-- The order-seven lower endpoint from a table of rational moments. -/
def entropyRatLo (M : ℕ → ℚ) : ℚ :=
  M 2 - M 3 / 3 + M 4 / 6 - M 5 / 10 + M 6 / 15 - M 7 / 21

/-- The upper endpoint uses the eighth moment and a positive density floor. -/
def entropyRatHi (M : ℕ → ℚ) (m : ℚ) : ℚ :=
  entropyRatLo M + M 8 / (28 * m)

/-- The table need only agree with the first eight moments. The first
moment checks normalization, and the density floor must hold globally. -/
theorem gaussian_rat_entropy_of_moments (p : Polynomial ℚ) (M : ℕ → ℚ) {m : ℚ}
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hf : ∀ x : ℝ, (m : ℝ) ≤ 1 + (p.map (Rat.castHom ℝ)).eval (x ^ 2))
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → gaussianRatMoment p k = M k)
    (hzero : M 1 = 0) :
    gaussianEntropy2 (p.map (Rat.castHom ℝ)) ∈
      Set.Icc (entropyRatLo M : ℝ) (entropyRatHi M m : ℝ) := by
  have hcast (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 8) :
      gaussianPolyMoment (p.map (Rat.castHom ℝ)) k = (M k : ℝ) := by
    rw [gaussianPolyMoment_eq_integral, gaussian_integral_rat_eval_sq_pow, hM k hl hu]
  have h₀ : gaussianPolyMoment (p.map (Rat.castHom ℝ)) 1 = 0 := by
    rw [hcast 1 le_rfl (by decide), hzero, Rat.cast_zero]
  have hb := gaussian_entropy_bound _ (m := m) (by exact_mod_cast hm) (by exact_mod_cast hm1) hf h₀
  unfold entropyRatHi entropyRatLo
  push_cast
  simpa (disch := decide) only [entropySum7, hcast] using hb

/-- Apply the rational enclosure directly to the coefficients of p. -/
theorem gaussian_rat_entropy_bound (p : Polynomial ℚ) {m : ℚ}
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hf : ∀ x : ℝ, (m : ℝ) ≤ 1 + (p.map (Rat.castHom ℝ)).eval (x ^ 2))
    (hzero : gaussianRatMoment p 1 = 0) :
    gaussianEntropy2 (p.map (Rat.castHom ℝ)) ∈
      Set.Icc (entropyRatLo (gaussianRatMoment p) : ℝ)
        (entropyRatHi (gaussianRatMoment p) m : ℝ) :=
  gaussian_rat_entropy_of_moments p _ hm hm1 hf (fun _ _ _ ↦ rfl) hzero

end Noiseberg

#print axioms Noiseberg.gaussian_rat_entropy_bound
