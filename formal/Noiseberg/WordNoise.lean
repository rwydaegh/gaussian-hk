import Noiseberg.Selection
import InfoTheory.Core.Entropy
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Independent standard Gaussian noise and the density used by the pinned
operational definition. The measure equality is proved on rectangles. -/

namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory InfoTheory
open scoped ENNReal

noncomputable section

variable {n M L : ℕ}

abbrev wordNoise (n : ℕ) : Measure (Word n) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

abbrev pairNoise (n : ℕ) : Measure (Word n × Word n) :=
  (wordNoise n).prod (wordNoise n)

def wordPdf (z : Word n) : ℝ := ∏ i, gaussianPdf1D 1 (z i)

def pairDensity (z : Word n × Word n) : ℝ≥0∞ :=
  ENNReal.ofReal (wordPdf z.1 * wordPdf z.2)

theorem gaussianPdf1D_one : gaussianPdf1D 1 = gaussianPDFReal 0 1 := by
  funext x
  simp [gaussianPdf1D, gaussianPDFReal, one_div]

theorem wordPdf_nonneg (z : Word n) : 0 ≤ wordPdf z := by
  unfold wordPdf
  rw [gaussianPdf1D_one]
  exact Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

@[fun_prop]
theorem wordPdf_measurable : Measurable (wordPdf (n := n)) := by
  unfold wordPdf
  rw [gaussianPdf1D_one]
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

@[fun_prop]
theorem pairDensity_measurable : Measurable (pairDensity (n := n)) :=
  ((wordPdf_measurable.comp measurable_fst).mul
    (wordPdf_measurable.comp measurable_snd)).ennreal_ofReal

theorem wordNoise_eq (n : ℕ) :
    wordNoise n = volume.withDensity (fun z : Word n => ENNReal.ofReal (wordPdf z)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  unfold wordPdf
  rw [gaussianPdf1D_one]
  have hi : ∀ i, Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) :=
    fun _ => (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1) hi)
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]

theorem wordPdf_normalized (n : ℕ) :
    (∫⁻ z : Word n, ENNReal.ofReal (wordPdf z)) = 1 := by
  have h := measure_univ (μ := wordNoise n)
  rwa [wordNoise_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

theorem pairNoise_eq (n : ℕ) :
    pairNoise n = volume.withDensity pairDensity := by
  unfold pairNoise
  rw [wordNoise_eq, prod_withDensity wordPdf_measurable.ennreal_ofReal
    wordPdf_measurable.ennreal_ofReal, Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (wordPdf_nonneg z.1)).symm

theorem pairDensity_normalized (n : ℕ) :
    (∫⁻ z : Word n × Word n, pairDensity z) = 1 := by
  have h := measure_univ (μ := pairNoise n)
  rwa [pairNoise_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

theorem pairDensity_iterated_normalized (n : ℕ) :
    (∫⁻ z₁ : Word n, ∫⁻ z₂ : Word n, pairDensity (z₁, z₂)) = 1 := by
  have h := pairDensity_normalized n
  rwa [Measure.volume_eq_prod, lintegral_prod _ pairDensity_measurable.aemeasurable] at h

/-- Convert the independent two-receiver error probability directly to the
iterated integral of the operational definition. -/
theorem jointError_pairNoise (a b : ℝ) (x y : Word n)
    {d₁ : Word n → Fin M} {d₂ : Word n → Fin L}
    (h₁ : Measurable d₁) (h₂ : Measurable d₂) (i : Fin M) (j : Fin L) :
    (pairNoise n).real (jointError a b x y d₁ d₂ i j) =
    (∫⁻ z₁ : Word n, ∫⁻ z₂ : Word n,
      let g₁ := ∏ t, gaussianPdf1D 1 (z₁ t)
      let g₂ := ∏ t, gaussianPdf1D 1 (z₂ t)
      let y₁ := fun t => x t + a * y t + z₁ t
      let y₂ := fun t => b * x t + y t + z₂ t
      if d₁ y₁ ≠ i ∨ d₂ y₂ ≠ j then ENNReal.ofReal (g₁ * g₂) else 0).toReal := by
  rw [pairNoise_eq]
  exact jointError_integral pairDensity pairDensity_measurable a b x y h₁ h₂ i j

end
end Noiseberg.Coding
