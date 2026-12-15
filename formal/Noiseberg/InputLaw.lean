import Noiseberg.InputFloor
import Noiseberg.InputLawFactor
import Noiseberg.HermiteMGF

/-! The standardized law of a scheduled input layer. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory Real
noncomputable section

/-- The layer's actual power is applied later by multiplying the random
variable by the square root of the power. -/
def inputLaw (b : ℚ) : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (inputDensityRatio b x))

@[simp] theorem inputLaw_gaussian : inputLaw 0 = gaussianReal 0 1 := by
  simp [inputLaw, inputDensityRatio]

theorem input_layer_nonneg (s : States.Phase) (r : States.Rx) {t : ℚ × ℚ}
    (ht : t ∈ States.levels s r) : ∀ x, 0 ≤ inputDensityRatio t.2 x := by
  obtain ⟨hl, _, hf⟩ := input_layer_floor s r ht
  have hp : (0 : ℚ) ≤ inputDensityFloor t.2 := le_trans (by norm_num) hl.le
  exact fun x => le_trans (by exact_mod_cast hp) (hf x)

theorem inputDensityRatio_hermite (b : ℚ) (x : ℝ) :
    inputDensityRatio b x =
      1 + (b : ℝ) * he 4 x + (if b < 0 then (b : ℝ) ^ 2 else 0) * he 8 x := by
  have h₄ : he 4 x = inputHe4 x := by norm_num [he, inputHe4]; ring
  have h₈ : he 8 x = inputHe8 x := by norm_num [he, inputHe8]; ring
  rw [h₄, h₈, inputDensityRatio]
  split <;> simp

theorem inputDensityRatio_continuous (b : ℚ) : Continuous (inputDensityRatio b) := by
  rw [funext (inputDensityRatio_hermite b)]
  exact (continuous_const.add (continuous_const.mul (he_continuous 4))).add
    (continuous_const.mul (he_continuous 8))

variable (b : ℚ) (h : ∀ x, 0 ≤ inputDensityRatio b x)

include h

theorem inputLaw_mgf (t : ℝ) :
    mgf id (inputLaw b) t = exp (t ^ 2 / 2) * inputFactor b (t ^ 4) := by
  let c : ℝ := if b < 0 then (b : ℝ) ^ 2 else 0
  have hz := he_mgf_integrable 0 t
  have h₄ := (he_mgf_integrable 4 t).const_mul (b : ℝ)
  have h₈ := (he_mgf_integrable 8 t).const_mul c
  rw [mgf, inputLaw, integral_withDensity_eq_integral_toReal_smul
    (inputDensityRatio_continuous b).measurable.ennreal_ofReal (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, exp (t * x) * he 0 x + (b : ℝ) * (exp (t * x) * he 4 x) +
        c * (exp (t * x) * he 8 x) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (h _), smul_eq_mul, id_eq]
      rw [inputDensityRatio_hermite, he_zero]
      unfold c
      ring
    _ = _ := by
      rw [integral_add (hz.fun_add h₄) h₈, integral_add hz h₄, integral_const_mul,
        integral_const_mul, he_mgf, he_mgf, he_mgf]
      unfold c inputFactor
      ring

theorem inputLaw_probability : IsProbabilityMeasure (inputLaw b) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [mgf_zero', zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_div, exp_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), inputFactor_zero, one_mul]
    using inputLaw_mgf b h 0

/-- A nonzero MGF near zero gives finite moments of every natural order. -/
private theorem inputLaw_exp_near_zero :
    0 ∈ interior (integrableExpSet id (inputLaw b)) := by
  have := inputLaw_probability b h
  have hc : Continuous (mgf id (inputLaw b)) := by
    rw [funext (inputLaw_mgf b h)]
    exact (Real.continuous_exp.comp ((continuous_id.pow 2).div_const (2 : ℝ))).mul
      ((inputFactor_continuous b).comp (continuous_id.pow 4))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc.continuousAt.eventually_ne (show mgf id (inputLaw b) 0 ≠ 0 by simp)]
    with t ht
  exact of_not_not fun hn => ht (mgf_undef hn)

theorem inputLaw_integrable_pow (k : ℕ) :
    Integrable (fun x => x ^ k) (inputLaw b) :=
  integrable_pow_of_mem_interior_integrableExpSet (inputLaw_exp_near_zero b h) k

theorem inputLaw_memLp_four : MemLp id 4 (inputLaw b) := by
  simpa using memLp_of_mem_interior_integrableExpSet (inputLaw_exp_near_zero b h) 4

private def slope (b : ℚ) (t : ℝ) : ℝ :=
  exp (t ^ 2 / 2) * t * inputFactor b (t ^ 4) + exp (t ^ 2 / 2) *
    ((b : ℝ) * (4 * t ^ 3) + (if b < 0 then (b : ℝ) ^ 2 else 0) * (8 * t ^ 7))

omit h in
private theorem factor_deriv (t : ℝ) :
    HasDerivAt (fun s => inputFactor b (s ^ 4))
      ((b : ℝ) * (4 * t ^ 3) + (if b < 0 then (b : ℝ) ^ 2 else 0) * (8 * t ^ 7)) t := by
  unfold inputFactor
  simp_rw [← pow_mul]
  exact (((hasDerivAt_pow 4 t).const_mul (b : ℝ)).const_add 1).add
    ((hasDerivAt_pow 8 t).const_mul _)

private theorem inputLaw_mgf_deriv (t : ℝ) :
    HasDerivAt (mgf id (inputLaw b)) (slope b t) t := by
  rw [funext (inputLaw_mgf b h)]
  have he : HasDerivAt (fun s : ℝ => exp (s ^ 2 / 2)) (exp (t ^ 2 / 2) * t) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1
    simp
  exact he.mul (factor_deriv b t)

theorem inputLaw_mean : (∫ x, x ∂inputLaw b) = 0 := by
  have hd := (hasDerivAt_mgf (inputLaw_exp_near_zero b h)).unique (inputLaw_mgf_deriv b h 0)
  simpa [slope] using hd

theorem inputLaw_secondMoment : (∫ x, x ^ 2 ∂inputLaw b) = 1 := by
  have hd : HasDerivAt (slope b) 1 0 := by
    have he := (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 2).exp
    have hp := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).const_mul (b : ℝ)
    have hq := ((hasDerivAt_pow 7 (0 : ℝ)).const_mul 8).const_mul
      (if b < 0 then (b : ℝ) ^ 2 else 0)
    convert ((he.mul (hasDerivAt_id' 0)).mul (factor_deriv b 0)).add (he.mul (hp.add hq))
      using 1
    · funext x
      rfl
    · norm_num
  have hd' := hasDerivAt_iteratedDeriv_mgf (inputLaw_exp_near_zero b h) 1
  rw [iteratedDeriv_one, show deriv (mgf id (inputLaw b)) = slope b from
    funext fun t => (inputLaw_mgf_deriv b h t).deriv] at hd'
  simpa using hd'.unique hd

end
end Noiseberg

#print axioms Noiseberg.inputLaw_probability
#print axioms Noiseberg.inputLaw_mean
#print axioms Noiseberg.inputLaw_secondMoment
#print axioms Noiseberg.inputLaw_integrable_pow
#print axioms Noiseberg.inputLaw_memLp_four
#print axioms Noiseberg.inputLaw_mgf
