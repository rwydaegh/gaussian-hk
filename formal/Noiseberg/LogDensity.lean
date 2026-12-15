import Noiseberg.EntropyIntegral

/-! Log likelihoods for a scaled Gaussian with a polynomial density ratio.
The integrals first use the standard Gaussian as reference measure. -/

namespace Noiseberg

open MeasureTheory ProbabilityTheory Polynomial
noncomputable section

/-- Density at x when the standardized observation z = x / σ has density
ratio 1 + p(z²) relative to a standard Gaussian. -/
def scaledPolyPDF (p : Polynomial ℝ) (σ x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (x / σ) * (1 + p.eval ((x / σ) ^ 2)) / σ

private theorem measurable_ratio (p : Polynomial ℝ) :
    Measurable (fun z : ℝ => 1 + p.eval (z ^ 2)) :=
  measurable_const.add (p.continuous.measurable.comp (measurable_id.pow_const 2))

theorem measurable_scaledPolyPDF (p : Polynomial ℝ) (σ : ℝ) :
    Measurable (scaledPolyPDF p σ) :=
  (((measurable_gaussianPDFReal 0 1).mul (measurable_ratio p)).comp
    (measurable_id.div_const σ)).div_const σ

variable (p : Polynomial ℝ) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m)
  (hf : ∀ z : ℝ, m ≤ 1 + p.eval (z ^ 2))

include hσ hm hf

theorem scaledPolyPDF_pos (x : ℝ) : 0 < scaledPolyPDF p σ x :=
  div_pos (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (hm.trans_le (hf _))) hσ

omit hm hf in
/-- Uniform envelope for averaging a residual density over any independent
input law. Each monomial is bounded using a single term of the exponential series. -/
theorem bounded_scaledPolyPDF : ∃ B : ℝ, ∀ x, scaledPolyPDF p σ x ≤ B := by
  let q := 1 + p
  let M := ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * (2 ^ i * (i.factorial : ℝ))
  have hb (t : ℝ) (ht : 0 ≤ t) : q.eval t * Real.exp (-t / 2) ≤ M := by
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : t ^ i * Real.exp (-t / 2) ≤ 2 ^ i * (i.factorial : ℝ) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hx := (div_le_iff₀ (by positivity : 0 < (i.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (t / 2) (by positivity) i)
      calc
        t ^ i = 2 ^ i * (t / 2) ^ i := by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        _ ≤ 2 ^ i * (Real.exp (t / 2) * (i.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        _ = _ := by ring
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) hi (by positivity) (abs_nonneg _)
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * M / σ, fun x => ?_⟩
  apply div_le_div_of_nonneg_right _ hσ.le
  rw [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_one, mul_assoc,
    mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hb ((x / σ) ^ 2) (sq_nonneg _)
  simpa only [q, eval_add, eval_one] using h

theorem log_scaledPolyPDF_mul (z : ℝ) :
    Real.log (scaledPolyPDF p σ (σ * z)) =
      Real.log (1 + p.eval (z ^ 2)) - (Real.log (σ ^ 2) + Real.log (2 * Real.pi) + z ^ 2) / 2 := by
  have hw := hm.trans_le (hf z)
  have hg := gaussianPDFReal_pos 0 1 z one_ne_zero
  rw [scaledPolyPDF, mul_div_cancel_left₀ z hσ.ne', Real.log_div (mul_pos hg hw).ne' hσ.ne',
    Real.log_mul hg.ne' hw.ne', gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_one,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_pow, Nat.cast_ofNat]
  ring

/-- A fixed positive floor controls the negative log ratio. The positive
log ratio grows at most as fast as the ratio itself. Both bounds are
polynomial in the squared observation, so every integer moment exists. -/
theorem weighted_log_scaledPolyPDF_pow_integrable (k : ℕ) :
    Integrable (fun z => (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)) ^ k)
      (gaussianReal 0 1) := by
  let c := Real.log (σ ^ 2) + Real.log (2 * Real.pi)
  let B : Polynomial ℝ := C (|Real.log m| + |c|) + (1 + p) + X
  have hb (z : ℝ) : |Real.log (scaledPolyPDF p σ (σ * z))| ≤ B.eval (z ^ 2) := by
    have hw := hm.trans_le (hf z)
    rw [log_scaledPolyPDF_mul p hσ hm hf z]
    simp only [B, eval_add, eval_C, eval_one, eval_X]
    change |Real.log (1 + p.eval (z ^ 2)) - (c + z ^ 2) / 2| ≤ _
    apply abs_le.mpr
    constructor
    · linarith only [Real.log_le_log hm (hf z), neg_le_abs (Real.log m), le_abs_self c,
        abs_nonneg c, hw, sq_nonneg z]
    · linarith only [Real.log_le_self hw.le, neg_le_abs c, abs_nonneg c,
        abs_nonneg (Real.log m), sq_nonneg z]
  refine (gaussian_integrable_eval_sq ((1 + p) * B ^ k)).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((measurable_ratio p).mul (((measurable_scaledPolyPDF p σ).comp
      (measurable_const_mul σ)).log.pow_const k)).aestronglyMeasurable
  · have hw := (hm.trans_le (hf z)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_pow, eval_mul, eval_add, eval_one,
      eval_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb z) k) hw

theorem weighted_log_scaledPolyPDF_integrable :
    Integrable (fun z => (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)))
      (gaussianReal 0 1) := by
  simpa only [pow_one] using weighted_log_scaledPolyPDF_pow_integrable p hσ hm hf 1

theorem weighted_log_scaledPolyPDF_sq_integrable :
    Integrable (fun z => (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)) ^ 2)
      (gaussianReal 0 1) :=
  weighted_log_scaledPolyPDF_pow_integrable p hσ hm hf 2

/-- The expected log density is minus differential entropy in nats. The
correction gaussianEntropy2 is twice the divergence from the matching Gaussian. -/
theorem integral_weighted_log_scaledPolyPDF
    (h₀ : (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1)
    (h₂ : (∫ z, (1 + p.eval (z ^ 2)) * z ^ 2 ∂gaussianReal 0 1) = 1) :
    (∫ z, (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)) ∂gaussianReal 0 1) =
      (gaussianEntropy2 p - Real.log (σ ^ 2) - Real.log (2 * Real.pi) - 1) / 2 := by
  let c := Real.log (σ ^ 2) + Real.log (2 * Real.pi)
  have he := gaussian_entropy_integrable p (lt_min hm zero_lt_one) (min_le_right _ _)
    (fun z => (min_le_left _ _).trans (hf z))
  have hi := ((integrable_const (1 : ℝ)).fun_add (gaussian_integrable_eval_sq p)).mul_const c
  have hj : Integrable (fun z => (1 + p.eval (z ^ 2)) * z ^ 2) (gaussianReal 0 1) := by
    convert gaussian_integrable_eval_sq ((1 + p) * X) using 1
    funext z
    rw [eval_mul, eval_add, eval_one, eval_X]
  calc
    _ = ∫ z, (2 * (1 + p.eval (z ^ 2)) * Real.log (1 + p.eval (z ^ 2)) -
          (1 + p.eval (z ^ 2)) * c - (1 + p.eval (z ^ 2)) * z ^ 2) / 2 ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [log_scaledPolyPDF_mul p hσ hm hf]
      unfold c
      ring
    _ = _ := by
      rw [integral_div, integral_sub (he.sub' hi) hj, integral_sub he hi, integral_mul_const, h₀, h₂]
      unfold gaussianEntropy2 c
      ring

/-- The weighted standard Gaussian, pushed forward by z ↦ σ z. -/
def scaledPolyLaw (p : Polynomial ℝ) (σ : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (1 + p.eval (z ^ 2)))).map
    (fun z => σ * z)

omit hm hf in
/-- The logarithm used above is the logarithm of the Lebesgue density
of the scaled law. The factor 1 / σ comes from the change of variables. -/
theorem scaledPolyLaw_eq_withDensity :
    scaledPolyLaw p σ = volume.withDensity (fun x => ENNReal.ofReal (scaledPolyPDF p σ x)) := by
  let r (x : ℝ) := ENNReal.ofReal (1 + p.eval ((x / σ) ^ 2))
  have hr : Measurable r := (measurable_ratio p).ennreal_ofReal.comp (measurable_id.div_const σ)
  have he : scaledPolyLaw p σ = ((gaussianReal 0 1).map (fun z => σ * z)).withDensity r := by
    ext s hs
    rw [scaledPolyLaw, Measure.map_apply (measurable_const_mul σ) hs,
      withDensity_apply _ ((measurable_const_mul σ) hs), withDensity_apply _ hs,
      setLIntegral_map hs hr (measurable_const_mul σ)]
    simp only [r, mul_div_cancel_left₀ _ hσ.ne']
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg _) * 1 ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    simp [hσ.ne']
  rw [he, gaussianReal_map_const_mul, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) hr]
  congr 1
  funext x
  unfold r
  rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    scaledPolyPDF, div_eq_inv_mul x, gaussianPDFReal_inv_mul hσ.ne', abs_of_pos hσ]
  congr 1
  field_simp

omit hσ in
theorem integral_scaledPolyLaw (σ : ℝ) (f : ℝ → ℝ) (hfm : Measurable f) :
    (∫ x, f x ∂scaledPolyLaw p σ) =
      ∫ z, (1 + p.eval (z ^ 2)) * f (σ * z) ∂gaussianReal 0 1 := by
  rw [scaledPolyLaw, integral_map (measurable_const_mul σ).aemeasurable hfm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_ratio p).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hm.trans_le (hf _)).le, smul_eq_mul]

omit hσ in
theorem scaledPolyLaw_probability (σ : ℝ)
    (h₀ : (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1) :
    IsProbabilityMeasure (scaledPolyLaw p σ) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [integral_const, smul_eq_mul, mul_one, h₀] using
    integral_scaledPolyLaw p hm hf σ (fun _ => 1) measurable_const

omit hσ hm hf in
/-- The two moment assumptions reduce to finite coefficient sums. -/
theorem weighted_gaussian_moments (h₀ : gaussianPolyMoment p 1 = 0)
    (h₂ : gaussianPolyMoment (p * X) 1 = 0) :
    (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1 ∧
    (∫ z, (1 + p.eval (z ^ 2)) * z ^ 2 ∂gaussianReal 0 1) = 1 := by
  rw [gaussianPolyMoment_eq_integral] at h₀ h₂
  simp only [pow_one] at h₀ h₂
  constructor
  · rw [integral_add (integrable_const _) (gaussian_integrable_eval_sq p), h₀]
    simp
  · have hs : (∫ z, z ^ 2 ∂gaussianReal 0 1) = 1 := by
      simpa using gaussian_moment_step 0
    have e (z : ℝ) : (1 + p.eval (z ^ 2)) * z ^ 2 = z ^ 2 + (p * X).eval (z ^ 2) := by
      rw [eval_mul, eval_X, add_mul, one_mul]
    simp_rw [e]
    rw [integral_add (gaussian_integrable_pow 2) (gaussian_integrable_eval_sq (p * X)), hs, h₂,
      add_zero]

theorem memLp_log_scaledPolyPDF :
    MemLp (fun x => Real.log (scaledPolyPDF p σ x)) 2 (scaledPolyLaw p σ) := by
  have h := (measurable_scaledPolyPDF p σ).log
  rw [scaledPolyLaw, memLp_map_measure_iff h.aestronglyMeasurable
      (measurable_const_mul σ).aemeasurable,
    memLp_two_iff_integrable_sq (h.comp (measurable_const_mul σ)).aestronglyMeasurable,
    integrable_withDensity_iff_integrable_smul' (measurable_ratio p).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hm.trans_le (hf _)).le, smul_eq_mul, Function.comp_apply]
  exact weighted_log_scaledPolyPDF_sq_integrable p hσ hm hf

theorem integral_log_scaledPolyPDF
    (h₀ : (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1)
    (h₂ : (∫ z, (1 + p.eval (z ^ 2)) * z ^ 2 ∂gaussianReal 0 1) = 1) :
    (∫ x, Real.log (scaledPolyPDF p σ x) ∂scaledPolyLaw p σ) =
      (gaussianEntropy2 p - Real.log (σ ^ 2) - Real.log (2 * Real.pi) - 1) / 2 := by
  rw [integral_scaledPolyLaw p hm hf σ _ (measurable_scaledPolyPDF p σ).log]
  exact integral_weighted_log_scaledPolyPDF p hσ hm hf h₀ h₂

end
end Noiseberg

#print axioms Noiseberg.bounded_scaledPolyPDF
#print axioms Noiseberg.scaledPolyLaw_eq_withDensity
#print axioms Noiseberg.scaledPolyLaw_probability
#print axioms Noiseberg.weighted_gaussian_moments
#print axioms Noiseberg.memLp_log_scaledPolyPDF
#print axioms Noiseberg.integral_log_scaledPolyPDF
