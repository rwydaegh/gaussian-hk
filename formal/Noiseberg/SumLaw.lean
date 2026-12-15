import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.Ring

/-! Identification of independent sums by their real moment-generating functions. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Continuity at zero rules out the value assigned to a divergent integral
in a neighborhood of zero. The resulting strip contains the imaginary axis. -/
theorem hasLaw_of_mgf [IsProbabilityMeasure μ] {X : Ω → ℝ} {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hX : AEMeasurable X μ) (hc : ContinuousAt (mgf X μ) 0)
    (heq : mgf X μ = mgf id ν) : HasLaw X ν μ := by
  have hzero : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hc.eventually_ne (show mgf X μ 0 ≠ 0 by simp)] with t ht
    exact of_not_not fun h => ht (mgf_undef h)
  refine ⟨hX, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [← complexMGF_mul_I hX, ← complexMGF_id_mul_I]
  apply eqOn_complexMGF_of_mgf heq
  simpa using hzero

/-- Multiply arbitrary real MGF factors after scaling the independent
variables. The quadratic scales add, including when a coefficient vanishes. -/
theorem mgf_scaled_sum {X : ι → Ω → ℝ} (s : Finset ι) (c v : ι → ℝ)
    (P : ι → ℝ → ℝ) (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = P i t * Real.exp (v i * t^2 / 2)) (t : ℝ) :
    mgf (fun ω => ∑ i ∈ s, c i * X i ω) μ t =
      (∏ i ∈ s, P i (c i * t)) * Real.exp ((∑ i ∈ s, c i^2 * v i) * t^2 / 2) := by
  have hi' : iIndepFun (fun i ω => c i * X i ω) μ :=
    hi.comp (fun i x => c i * x) (fun i => measurable_const_mul (c i))
  have hm' : ∀ i, AEMeasurable (fun ω => c i * X i ω) μ :=
    fun i => (hm i).const_mul _
  calc
    _ = ∏ i ∈ s, mgf (fun ω => c i * X i ω) μ t := by
      rw [← hi'.mgf_sum₀ (t := t) hm' s]
      congr 1
      funext ω
      simp only [Finset.sum_apply]
    _ = ∏ i ∈ s, P i (c i * t) * Real.exp (c i^2 * v i * t^2 / 2) := by
      refine Finset.prod_congr rfl fun i h => ?_
      rw [mgf_const_mul, hmgf i h]
      ring_nf
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul, Finset.sum_div]

/-- A candidate output measure with the product MGF is the actual sum law.
The factors only need continuity, so this applies to arbitrary polynomial
degrees, signed coefficients, and the constant factor of Gaussian noise. -/
theorem hasLaw_scaled_sum {X : ι → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (s : Finset ι) (c v : ι → ℝ) (P : ι → ℝ → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hc : ∀ i ∈ s, Continuous (P i))
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = P i t * Real.exp (v i * t^2 / 2))
    (hout : ∀ t, mgf id ν t =
      (∏ i ∈ s, P i (c i * t)) * Real.exp ((∑ i ∈ s, c i^2 * v i) * t^2 / 2)) :
    HasLaw (fun ω => ∑ i ∈ s, c i * X i ω) ν μ := by
  have := hi.isProbabilityMeasure
  have he := funext (mgf_scaled_sum s c v P hi hm hmgf)
  refine hasLaw_of_mgf (s.aemeasurable_fun_sum fun i _ => (hm i).const_mul _) ?_
    (he.trans (funext hout).symm)
  rw [he]
  apply Continuous.continuousAt
  refine Continuous.mul (continuous_finsetProd _ fun i h => (hc i h).comp ?_) ?_
  · exact continuous_const.mul continuous_id
  · fun_prop

/-- If the candidate law is given in standard coordinates, scale it back
to the original sum. No coefficient needs to be positive. If the total
scale is zero, every coefficient in the sum vanishes. -/
theorem hasLaw_scaled_sum_from_standard {X : ι → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (s : Finset ι) (c : ι → ℝ) (P : ι → ℝ → ℝ) {V : ℝ} (hV : V = ∑ i ∈ s, c i^2)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hc : ∀ i ∈ s, Continuous (P i))
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = Real.exp (t^2 / 2) * P i t)
    (hout : ∀ t, mgf id ν t =
      Real.exp (t^2 / 2) * ∏ i ∈ s, P i (c i / Real.sqrt V * t)) :
    HasLaw (fun ω => ∑ i ∈ s, c i * X i ω) (ν.map (fun x => Real.sqrt V * x)) μ := by
  refine hasLaw_scaled_sum s c (fun _ => 1) P hi hm hc ?_ ?_
  · intro i h t
    rw [hmgf i h, one_mul, mul_comm]
  intro t
  have hv : 0 ≤ V := hV.symm ▸ Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  have he (i : ι) (h : i ∈ s) : c i / Real.sqrt V * (Real.sqrt V * t) = c i * t := by
    rcases hv.eq_or_lt with hz | hp
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp
        (hV.symm.trans hz.symm) i h
      simp [sq_eq_zero_iff.mp hzero]
    · rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  have hm' : AEMeasurable (fun x : ℝ => Real.sqrt V * x) ν :=
    (measurable_const_mul _).aemeasurable
  have hscale : mgf (fun x => Real.sqrt V * x) ν t = mgf id ν (Real.sqrt V * t) :=
    mgf_const_mul (X := id) (Real.sqrt V)
  rw [mgf_id_map hm', hscale, hout, mul_pow, Real.sq_sqrt hv, mul_comm]
  simp only [mul_one, ← hV]
  exact congrArg (· * Real.exp (V * t^2 / 2))
    (Finset.prod_congr rfl fun i h => congrArg (P i) (he i h))

/-- For Hermite orders divisible by four, each factor depends only on
received power. The normalized variable in the factor is (pᵢ/V)² t⁴.
The index set may include noise (constant factor one) and silent layers. -/
theorem hasLaw_scaled_sum_quartic {X : ι → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (s : Finset ι) (c p : ι → ℝ) (F : ι → ℝ → ℝ) {V : ℝ}
    (hp : ∀ i ∈ s, c i^2 = p i) (hV : V = ∑ i ∈ s, p i)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hc : ∀ i ∈ s, Continuous (F i))
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = Real.exp (t^2 / 2) * F i (t^4))
    (hout : ∀ t, mgf id ν t =
      Real.exp (t^2 / 2) * ∏ i ∈ s, F i ((p i / V)^2 * t^4)) :
    HasLaw (fun ω => ∑ i ∈ s, c i * X i ω) (ν.map (fun x => Real.sqrt V * x)) μ := by
  have hsum : V = ∑ i ∈ s, c i^2 := hV.trans (Finset.sum_congr rfl hp).symm
  have hv : 0 ≤ V := hsum.symm ▸ Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  refine hasLaw_scaled_sum_from_standard s c (fun i t => F i (t^4)) hsum hi hm
    (fun i h => (hc i h).comp (continuous_id.pow 4)) hmgf ?_
  intro t
  rw [hout]
  refine congrArg (Real.exp (t^2 / 2) * ·) (Finset.prod_congr rfl fun i h => ?_)
  apply congrArg (F i)
  rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (c i / Real.sqrt V),
    div_pow (c i) (Real.sqrt V),
    Real.sq_sqrt hv, hp i h]

end Noiseberg
