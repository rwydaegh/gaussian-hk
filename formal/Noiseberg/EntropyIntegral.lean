import Noiseberg.EntropyTaylor
import Noiseberg.Moments

/-! Gaussian entropy bounds in terms of finite polynomial coefficient sums. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The kth moment of a perturbation polynomial evaluated at the squared
standard normal observation, written as a finite sum. -/
def gaussianPolyMoment (p : Polynomial ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range ((p ^ k).natDegree + 1),
    (p ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ)

theorem gaussianPolyMoment_eq_integral (p : Polynomial ℝ) (k : ℕ) :
    gaussianPolyMoment p k = ∫ x, p.eval (x ^ 2) ^ k ∂gaussianReal 0 1 :=
  (gaussian_integral_eval_sq_pow p k).symm

/-- The order-seven approximation after the linear term cancels. -/
def entropySum7 (M : ℕ → ℝ) : ℝ :=
  M 2 - M 3 / 3 + M 4 / 6 - M 5 / 10 + M 6 / 15 - M 7 / 21

/-- Twice the relative entropy in nats when the density ratio is
`1 + p.eval (x ^ 2)` with respect to the standard Gaussian law. -/
def gaussianEntropy2 (p : Polynomial ℝ) : ℝ :=
  ∫ x, 2 * (1 + p.eval (x ^ 2)) * Real.log (1 + p.eval (x ^ 2)) ∂gaussianReal 0 1

private theorem entropy_poly_integral (p : Polynomial ℝ) :
    Integrable (fun x => entropyPoly7 (p.eval (x ^ 2))) (gaussianReal 0 1) ∧
    (∫ x, entropyPoly7 (p.eval (x ^ 2)) ∂gaussianReal 0 1) =
      entropySum7 (gaussianPolyMoment p) := by
  have hp := gaussian_integrable_eval_sq_pow p
  have i₃ := (hp 3).div_const 3
  have i₄ := (hp 4).div_const 6
  have i₅ := (hp 5).div_const 10
  have i₆ := (hp 6).div_const 15
  have i₇ := (hp 7).div_const 21
  have s₃ := (hp 2).sub' i₃
  have s₄ := s₃.fun_add i₄
  have s₅ := s₄.sub' i₅
  have s₆ := s₅.fun_add i₆
  refine ⟨s₆.sub' i₇, ?_⟩
  unfold entropyPoly7 entropySum7
  rw [integral_sub s₆ i₇, integral_add s₅ i₆, integral_sub s₄ i₅, integral_add s₃ i₄,
    integral_sub (hp 2) i₃]
  simp only [integral_div, gaussianPolyMoment_eq_integral]

/-- A positive floor controls the error by an integrable eighth power.
This also proves integrability of the logarithmic expression itself. -/
theorem gaussian_entropy_integrable (p : Polynomial ℝ) {m : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) (hf : ∀ x : ℝ, m ≤ 1 + p.eval (x ^ 2)) :
    Integrable (fun x => 2 * (1 + p.eval (x ^ 2)) * Real.log (1 + p.eval (x ^ 2)))
      (gaussianReal 0 1) := by
  have hp := gaussian_integrable_eval_sq p
  have ip := (entropy_poly_integral p).1
  have il := hp.const_mul 2
  have hr : AEMeasurable (fun x => 1 + p.eval (x ^ 2)) (gaussianReal 0 1) :=
    aemeasurable_const.add hp.aemeasurable
  have ht := fun x => entropyTaylor7 hm hm1 (hf x)
  have ir : Integrable (fun x => 2 * (1 + p.eval (x ^ 2)) * Real.log (1 + p.eval (x ^ 2)) -
      2 * p.eval (x ^ 2) - entropyPoly7 (p.eval (x ^ 2))) (gaussianReal 0 1) := by
    refine ((gaussian_integrable_eval_sq_pow p 8).div_const (28 * m)).mono_nonneg ?_
      (ae_of_all _ fun x => (ht x).1) (ae_of_all _ fun x => (ht x).2)
    exact ((((hr.const_mul 2).mul hr.log).sub il.aemeasurable).sub ip.aemeasurable).aestronglyMeasurable
  simpa only [sub_add_cancel] using (ir.fun_add ip).fun_add il

/-- The zero first moment is an explicit finite normalization test.
The two endpoints use only moments through degree eight. -/
theorem gaussian_entropy_bound (p : Polynomial ℝ) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hf : ∀ x : ℝ, m ≤ 1 + p.eval (x ^ 2)) (hzero : gaussianPolyMoment p 1 = 0) :
    gaussianEntropy2 p ∈ Set.Icc (entropySum7 (gaussianPolyMoment p))
      (entropySum7 (gaussianPolyMoment p) + gaussianPolyMoment p 8 / (28 * m)) := by
  have he := gaussian_entropy_integrable p hm hm1 hf
  have il := (gaussian_integrable_eval_sq p).const_mul 2
  obtain ⟨ip, heq⟩ := entropy_poly_integral p
  have ie := (he.sub' il).sub' ip
  have it := (gaussian_integrable_eval_sq_pow p 8).div_const (28 * m)
  have ht := fun x => entropyTaylor7 hm hm1 (hf x)
  have hi := integral_mono ie it fun x => (ht x).2
  have lo := integral_mono (integrable_fun_zero _ _ _) ie fun x => (ht x).1
  rw [gaussianPolyMoment_eq_integral] at hzero
  simp only [pow_one] at hzero
  rw [integral_sub (he.sub' il) ip, integral_sub he il, integral_const_mul, hzero,
    mul_zero, sub_zero, heq, integral_div, ← gaussianPolyMoment_eq_integral] at hi
  rw [integral_zero, integral_sub (he.sub' il) ip, integral_sub he il,
    integral_const_mul, hzero, mul_zero, sub_zero, heq] at lo
  exact ⟨sub_nonneg.mp lo, sub_le_iff_le_add'.mp hi⟩

end
end Noiseberg

#print axioms Noiseberg.gaussian_entropy_integrable
#print axioms Noiseberg.gaussian_entropy_bound
