import Noiseberg.Packing
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-! Marginalizing the translated residual density over the input. -/
namespace Noiseberg.Coding.Likelihood

open MeasureTheory ProbabilityTheory

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : Ω → X} {y : Ω → ℝ} {signal : X → ℝ} {f g : ℝ → ℝ}

/-- The output measure is the average of translated residual laws. This
works even if the input distribution has atoms or the signal is zero. -/
theorem additive_output_law (A : Likelihood π ℝ) (hs : Measurable signal)
    (hc : ∀ t u, A.conditional (t, u) = f (t - signal u))
    (hx : Measurable x) (hy : Measurable y) (hxlaw : HasLaw x π μ)
    (hrlaw : HasLaw (fun w => y w - signal (x w))
      (volume.withDensity (fun z => ENNReal.ofReal (f z))) μ)
    (hi : IndepFun x (fun w => y w - signal (x w)) μ) :
    μ.map y = volume.withDensity (fun t => ENNReal.ofReal (A.output t)) := by
  let R (w : Ω) := y w - signal (x w)
  let T (u : X × ℝ) := u.2 + signal u.1
  have hr : Measurable R := hy.sub (hs.comp hx)
  have ht : Measurable T := measurable_snd.add (hs.comp measurable_fst)
  have hmap : μ.map y = (π.prod (μ.map R)).map T := by
    rw [← hxlaw.map_eq, ← hi.map_prod_eq_prod_map_map hx.aemeasurable hr.aemeasurable,
      Measure.map_map ht (hx.prodMk hr)]
    simp only [Function.comp_def, T, R, sub_add_cancel]
  ext s h
  have hshift (u : X) : μ.map R (Prod.mk u ⁻¹' (T ⁻¹' s)) =
      ∫⁻ t in s, ENNReal.ofReal (A.conditional (t, u)) := by
    have htr : Measurable (fun z : ℝ => z + signal u) := measurable_id.add_const _
    change μ.map (fun w => y w - signal (x w)) ((fun z => z + signal u) ⁻¹' s) = _
    rw [hrlaw.map_eq, withDensity_apply _ (htr h)]
    have he := setLIntegral_map (μ := volume) h
      (A.conditional_meas.comp (measurable_id.prodMk (measurable_const (a := u)))).ennreal_ofReal htr
    rw [map_add_right_eq_self] at he
    simpa only [Function.comp_apply, id_eq, hc, add_sub_cancel_right] using he.symm
  have hout (t : ℝ) : ENNReal.ofReal (A.output t) =
      ∫⁻ u, ENNReal.ofReal (A.conditional (t, u)) ∂π := by
    rw [← A.marginal, ofReal_integral_eq_lintegral_ofReal (A.integrable t)
      (ae_of_all _ fun u => (A.conditional_pos (t, u)).le)]
  rw [hmap, Measure.map_apply ht h, Measure.prod_apply (ht h), withDensity_apply _ h]
  simp_rw [hshift, hout]
  exact lintegral_lintegral_swap (A.conditional_meas.ennreal_ofReal.comp
    (measurable_snd.prodMk measurable_fst)).aemeasurable

/-- Density uniqueness is needed only almost everywhere under the true
output law. The metric still uses the input average at every observation. -/
theorem additive_output_log_ae (A : Likelihood π ℝ) (hs : Measurable signal)
    (hc : ∀ t u, A.conditional (t, u) = f (t - signal u))
    (hx : Measurable x) (hy : Measurable y) (hxlaw : HasLaw x π μ)
    (hrlaw : HasLaw (fun w => y w - signal (x w))
      (volume.withDensity (fun z => ENNReal.ofReal (f z))) μ)
    (hi : IndepFun x (fun w => y w - signal (x w)) μ)
    (hg : Measurable g) (hgpos : ∀ t, 0 < g t)
    (hylaw : HasLaw y (volume.withDensity (fun t => ENNReal.ofReal (g t))) μ) :
    (fun t => Real.log (A.output t)) =ᵐ[μ.map y] (fun t => Real.log (g t)) := by
  have he := (withDensity_eq_iff_of_sigmaFinite A.output_meas.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable).mp
    ((A.additive_output_law hs hc hx hy hxlaw hrlaw hi).symm.trans hylaw.map_eq)
  rw [hylaw.map_eq]
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le he] with t ht
  exact congrArg Real.log ((ENNReal.ofReal_eq_ofReal_iff (A.output_pos t).le (hgpos t).le).mp ht)

end Noiseberg.Coding.Likelihood

#print axioms Noiseberg.Coding.Likelihood.additive_output_log_ae
