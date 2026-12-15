import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exponential moments of the probabilists' Hermite polynomials. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory Real
noncomputable section

/-- Probabilists' normalization, so the first three polynomials are 1, x, x² - 1. -/
def he : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => x * he (n+1) x - (n+1 : ℝ) * he n x

@[simp] theorem he_zero (x : ℝ) : he 0 x = 1 := by rw [he]
@[simp] theorem he_one (x : ℝ) : he 1 x = x := by rw [he]
theorem he_step (n : ℕ) (x : ℝ) :
    he (n+2) x = x * he (n+1) x - (n+1 : ℝ) * he n x := by rw [he]

/-- Extra powers of x let us take a derivative without leaving this family. -/
private def weight (k j : ℕ) (t x : ℝ) := x^j * he k x * exp (t*x)

private lemma weight_step (k j : ℕ) (t : ℝ) :
    weight (k+2) j t = fun x ↦ weight (k+1) (j+1) t x - (k+1 : ℝ) * weight k j t x := by
  funext x
  simp only [weight, he_step, pow_succ]
  ring

private lemma weight_one (j : ℕ) (t : ℝ) :
    weight 1 j t = weight 0 (j+1) t := by
  funext x
  simp only [weight, he_one, he_zero, mul_one, pow_succ]

private lemma weight_zero_integrable (j : ℕ) (t : ℝ) :
    Integrable (weight 0 j t) (gaussianReal 0 1) := by
  unfold weight
  simp only [he_zero, mul_one]
  exact integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (μ := gaussianReal 0 1) (X := fun x ↦ x) (v := t) (by simp) j

private lemma weight_integrable (k j : ℕ) (t : ℝ) :
    Integrable (weight k j t) (gaussianReal 0 1) := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => exact weight_zero_integrable j t
  | one => rw [weight_one]; exact weight_zero_integrable _ t
  | more k hk hk' =>
    rw [weight_step]
    exact (hk' (j+1)).sub ((hk j).const_mul _)

private def G (k j : ℕ) (t : ℝ) := ∫ x, weight k j t x ∂gaussianReal 0 1

private lemma G_one (j : ℕ) : G 1 j = G 0 (j+1) := by
  funext t
  unfold G
  rw [weight_one]

private lemma G_step (k j : ℕ) :
    G (k+2) j = fun t ↦ G (k+1) (j+1) t - (k+1 : ℝ) * G k j t := by
  funext t
  unfold G
  rw [weight_step, integral_sub (weight_integrable _ _ t) ((weight_integrable _ _ t).const_mul _),
    integral_const_mul]

private lemma G_zero_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (G 0 j) (G 0 (j+1) t) t := by
  unfold G weight
  simp only [he_zero, mul_one]
  exact hasDerivAt_integral_pow_mul_exp_real (μ := gaussianReal 0 1)
    (X := fun x ↦ x) (t := t) (by simp) j

private lemma G_deriv (k j : ℕ) (t : ℝ) :
    HasDerivAt (G k j) (G k (j+1) t) t := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => exact G_zero_deriv j t
  | one => rw [G_one, G_one]; exact G_zero_deriv _ t
  | more k hk hk' =>
    rw [G_step, G_step]
    exact (hk' (j+1)).sub ((hk j).const_mul _)

private lemma gauss_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s^2/2)) (exp (t^2/2) * t) t := by
  convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1
  simp

private lemma G_zero : G 0 0 = fun t ↦ exp (t^2 / 2) := by
  have heq : G 0 0 = mgf (fun x ↦ x) (gaussianReal 0 1) := by
    funext t
    simp only [G, weight, he_zero, pow_zero, one_mul, mgf]
  rw [heq, mgf_fun_id_gaussianReal]
  simp

private lemma G_eval (k : ℕ) : G k 0 = fun t ↦ exp (t^2 / 2) * t^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [G_zero]
  | one =>
    rw [G_one]
    funext t
    have hd := G_deriv 0 0 t
    rw [G_zero] at hd
    simpa only [pow_one] using hd.unique (gauss_deriv t)
  | more k hk hk' =>
    rw [G_step, hk]
    funext t
    have hd := G_deriv (k+1) 0 t
    rw [hk'] at hd
    rw [hd.unique ((gauss_deriv t).mul ((hasDerivAt_id' t).pow (k+1)))]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, mul_one, pow_succ]
    ring

theorem he_mgf_integrable (k : ℕ) (t : ℝ) :
    Integrable (fun x ↦ exp (t*x) * he k x) (gaussianReal 0 1) := by
  have h := weight_integrable k 0 t
  unfold weight at h
  simpa only [pow_zero, one_mul, mul_comm (he k _)] using h

theorem he_mgf (k : ℕ) (t : ℝ) :
    (∫ x, exp (t*x) * he k x ∂gaussianReal 0 1) = exp (t^2 / 2) * t^k := by
  simpa only [G, weight, pow_zero, one_mul, mul_comm (he k _)] using congrFun (G_eval k) t

theorem he_integrable (k : ℕ) : Integrable (he k) (gaussianReal 0 1) := by
  simpa using he_mgf_integrable k 0

theorem he_integral_succ (k : ℕ) : (∫ x, he (k+1) x ∂gaussianReal 0 1) = 0 := by
  simpa using he_mgf (k+1) 0

theorem he_continuous (k : ℕ) : Continuous (he k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [show he 0 = fun _ ↦ (1 : ℝ) from funext he_zero] using
      (continuous_const (X := ℝ) (y := (1 : ℝ)))
  | one => rw [show he 1 = id from funext he_one]; exact continuous_id
  | more k hk hk' =>
    rw [show he (k+2) = fun x ↦ x * he (k+1) x - (k+1 : ℝ) * he k x from funext (he_step k)]
    exact (continuous_id.mul hk').sub (continuous_const.mul hk)

end
end Noiseberg
