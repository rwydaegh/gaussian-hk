import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal

namespace Noiseberg.Coding

/-- Energy is measured after superposing the two independent layers. -/
noncomputable def pairEnergy (x : ℝ × ℝ) : ℝ := (x.1 + x.2) ^ 2

theorem pairEnergy_measurable : Measurable pairEnergy :=
  (measurable_fst.add measurable_snd).pow_const 2

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pairEnergy_memLp (hx : MemLp id 4 μ) (hy : MemLp id 4 ν) :
    MemLp pairEnergy 2 (μ.prod ν) := by
  have : ENNReal.HolderTriple 4 4 2 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have h : MemLp (fun x : ℝ × ℝ => x.1 + x.2) 4 (μ.prod ν) :=
    (hx.comp_fst ν).add (hy.comp_snd μ)
  unfold pairEnergy
  simp only [sq]
  exact h.fun_mul h

theorem pairEnergy_integral (hx : MemLp id 4 μ) (hy : MemLp id 4 ν)
    (hz : (∫ x, x ∂μ) = 0) :
    (∫ t, pairEnergy t ∂μ.prod ν) = (∫ x, x ^ 2 ∂μ) + (∫ y, y ^ 2 ∂ν) := by
  have h1 : MemLp (fun t : ℝ × ℝ => t.1) 2 (μ.prod ν) :=
    (hx.comp_fst ν).mono_exponent (by norm_num)
  have h2 : MemLp (fun t : ℝ × ℝ => t.2) 2 (μ.prod ν) :=
    (hy.comp_snd μ).mono_exponent (by norm_num)
  have h12 : Integrable (fun t : ℝ × ℝ => t.1 * t.2) (μ.prod ν) := h1.integrable_mul h2
  have he : pairEnergy = fun t : ℝ × ℝ => (t.1 ^ 2 + t.2 ^ 2) + 2 * (t.1 * t.2) := by
    funext t
    unfold pairEnergy
    ring
  have hsq : Integrable (fun t : ℝ × ℝ => t.1 ^ 2 + t.2 ^ 2) (μ.prod ν) :=
    h1.integrable_sq.add h2.integrable_sq
  rw [he, integral_add hsq (h12.const_mul 2),
    integral_add h1.integrable_sq h2.integrable_sq, integral_const_mul,
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), hz,
    integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun y : ℝ => y ^ 2)]
  simp

end Noiseberg.Coding
