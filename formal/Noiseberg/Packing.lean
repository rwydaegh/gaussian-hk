import Noiseberg.Selection
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
A single successive stage with true earlier decisions. The observation can
include arbitrary side information. The code need only supply the law of each
wrong word paired with the observation, plus a lower-tail estimate for the
transmitted score. The rival terms do not require mutual independence.
-/

open MeasureTheory ProbabilityTheory

namespace Noiseberg.Coding

variable {X Y Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- At fixed observation y, averaging the conditional likelihood over an
independent input gives the output density. Units cancel in their ratio.
Both X and Y can be whole blocks. -/
structure Likelihood (π : Measure X) (Y : Type*) [MeasurableSpace Y] where
  conditional : Y × X → ℝ
  output : Y → ℝ
  conditional_pos : ∀ p, 0 < conditional p
  output_pos : ∀ y, 0 < output y
  conditional_meas : Measurable conditional
  output_meas : Measurable output
  integrable : ∀ y, Integrable (fun x => conditional (y, x)) π
  marginal : ∀ y, (∫ x, conditional (y, x) ∂π) = output y

namespace Likelihood

variable {π : Measure X} (L : Likelihood π Y)

noncomputable def score (p : Y × X) : ℝ :=
  Real.log (L.conditional p) - Real.log (L.output p.1)

theorem score_measurable : Measurable L.score :=
  L.conditional_meas.log.sub (L.output_meas.comp measurable_fst).log

theorem exp_score (p : Y × X) :
    Real.exp (L.score p) = L.conditional p / L.output p.1 := by
  rw [score, Real.exp_sub, Real.exp_log (L.conditional_pos p), Real.exp_log (L.output_pos _)]

/-- Pointwise in the observation, even if its distribution differs from
the one used to design the likelihood. -/
theorem conditional_mean (y : Y) :
    (∫ x, Real.exp (L.score (y, x)) ∂π) = 1 := by
  simp_rw [L.exp_score]
  rw [integral_div, L.marginal, div_self (L.output_pos y).ne']

/-- Exponential normalization and integrability under the wrong-word law. -/
theorem product_mean [IsProbabilityMeasure π] (ν : Measure Y) [IsProbabilityMeasure ν] :
    Integrable (fun p => Real.exp (L.score p)) (ν.prod π) ∧
    (∫ p, Real.exp (L.score p) ∂ν.prod π) = 1 := by
  have hint : Integrable (fun p => Real.exp (L.score p)) (ν.prod π) := by
    refine (integrable_prod_iff L.score_measurable.exp.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      simp_rw [L.exp_score]
      exact (L.integrable y).div_const _
    · simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), L.conditional_mean]
      exact integrable_const _
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp_rw [L.conditional_mean]
  simp

/-- Transport the product calculation to an arbitrary coding experiment. -/
theorem rival_mean [IsProbabilityMeasure π] (μ : Measure Ω)
    (ν : Measure Y) [IsProbabilityMeasure ν] (pair : Ω → Y × X)
    (hm : Measurable pair) (hlaw : μ.map pair = ν.prod π) :
    Integrable (fun w => Real.exp (L.score (pair w))) μ ∧
    (∫ w, Real.exp (L.score (pair w)) ∂μ) = 1 := by
  obtain ⟨hi, he⟩ := L.product_mean ν
  rw [← hlaw] at hi he
  exact ⟨hi.comp_measurable hm, (integral_map hm.aemeasurable hi.aestronglyMeasurable).symm.trans he⟩

section Additive

variable (π₀ : Measure X) [IsProbabilityMeasure π₀] (signal : X → ℝ)
  (f : ℝ → ℝ) (hs : Measurable signal) (hf : Measurable f)
  (hpos : ∀ z, 0 < f z) {B : ℝ} (hb : ∀ z, f z ≤ B)

/-- An additive observation metric with any bounded positive residual
density f and any measurable signal map, including a scaled layer.
The output likelihood is constructed by averaging over the input. -/
noncomputable def additive : Likelihood π₀ ℝ := by
  let F (u : ℝ × X) := f (u.1 - signal u.2)
  have hm : Measurable F := hf.comp (measurable_fst.sub (hs.comp measurable_snd))
  have hi (y : ℝ) : Integrable (fun x => F (y, x)) π₀ := by
    refine (integrable_const B).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
      exact hb _
  refine ⟨F, fun y => ∫ x, F (y, x) ∂π₀, fun _ => hpos _, ?_, hm,
    hm.stronglyMeasurable.integral_prod_right'.measurable, hi, fun _ => rfl⟩
  intro y
  rw [integral_pos_iff_support_of_nonneg (fun _ => (hpos _).le) (hi y)]
  have he : Function.support (fun x => F (y, x)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (hpos _).ne'
  rw [show Function.support (fun x => f (y - signal x)) = Set.univ from he]
  simp

/-- The expected true score is the difference of the two expected log
densities. The same hypotheses give the square integrability needed for
the finite-block bound. Here y is the full stage observation, so its
residual is exactly y - signal x. -/
theorem additive_score_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → X) (y : Ω → ℝ) (hx : Measurable x) (hy : Measurable y) :
    let A := additive π₀ signal f hs hf hpos hb
    let residual := fun w => y w - signal (x w)
    MemLp (fun z => Real.log (f z)) 2 (μ.map residual) →
    MemLp (fun z => Real.log (A.output z)) 2 (μ.map y) →
    MemLp (fun w => A.score (y w, x w)) 2 μ ∧
      (∫ w, A.score (y w, x w) ∂μ) =
        (∫ z, Real.log (f z) ∂μ.map residual) - (∫ z, Real.log (A.output z) ∂μ.map y) := by
  intro A residual h₁ h₂
  have hr : Measurable residual := hy.sub (hs.comp hx)
  have hu := h₁.comp_of_map hr.aemeasurable
  have hv := h₂.comp_of_map hy.aemeasurable
  refine ⟨hu.sub hv, ?_⟩
  rw [integral_map hr.aemeasurable h₁.aestronglyMeasurable,
    integral_map hy.aemeasurable h₂.aestronglyMeasurable]
  exact integral_sub (hu.integrable (by norm_num)) (hv.integrable (by norm_num))

end Additive

section Block

variable {T : Type*} [Fintype T] {p : T → Measure X} [∀ i, IsProbabilityMeasure (p i)]
variable (metrics : ∀ i, Likelihood (p i) Y)

/-- Combine the coordinate metrics of any finite, possibly nonstationary
schedule. The marginal of the product is proved by finite Fubini. -/
noncomputable def block : Likelihood (Measure.pi p) (T → Y) where
  conditional u := ∏ i, (metrics i).conditional (u.1 i, u.2 i)
  output y := ∏ i, (metrics i).output (y i)
  conditional_pos _ := Finset.prod_pos fun i _ => (metrics i).conditional_pos _
  output_pos _ := Finset.prod_pos fun i _ => (metrics i).output_pos _
  conditional_meas := by
    apply Finset.measurable_prod
    intro i _
    exact (metrics i).conditional_meas.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  output_meas := by
    apply Finset.measurable_prod
    intro i _
    exact (metrics i).output_meas.comp (measurable_pi_apply i)
  integrable y := Integrable.fintype_prod
    (f := fun i x => (metrics i).conditional (y i, x)) (fun i => (metrics i).integrable _)
  marginal y := (integral_fintype_prod_eq_prod
    (fun i x => (metrics i).conditional (y i, x))).trans
      (Finset.prod_congr rfl fun i _ => (metrics i).marginal _)

theorem block_score (y : T → Y) (x : T → X) :
    (block metrics).score (y, x) = ∑ i, (metrics i).score (y i, x i) := by
  change Real.log (∏ i, (metrics i).conditional (y i, x i)) -
    Real.log (∏ i, (metrics i).output (y i)) = _
  rw [Real.log_prod (fun i _ => ((metrics i).conditional_pos _).ne'),
    Real.log_prod (fun i _ => ((metrics i).output_pos _).ne'), ← Finset.sum_sub_distrib]
  rfl

end Block
end Likelihood

/-- A deterministic rule for a finite acceptance table. Ties are harmless
because the analysis charges every competing candidate above threshold. -/
noncomputable def chooseAccepted (fallback : I) (flags : I → Bool) : I := by
  classical
  exact if h : ∃ i, flags i = true then Classical.choose h else fallback

theorem chooseAccepted_spec (fallback : I) (flags : I → Bool) (h : ∃ i, flags i = true) :
    flags (chooseAccepted fallback flags) = true := by
  classical
  rw [chooseAccepted, dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def thresholdDecode (fallback : I) (threshold : ℝ) (s : I → ℝ) : I :=
  chooseAccepted fallback (fun i => if threshold < s i then true else false)

theorem thresholdDecode_measurable [Fintype I] [MeasurableSpace I]
    (fallback : I) (threshold : ℝ) (s : Ω → I → ℝ)
    (hs : ∀ i, Measurable (fun w => s w i)) :
    Measurable (fun w => thresholdDecode fallback threshold (s w)) := by
  classical
  let flags (w : Ω) (i : I) := if threshold < s w i then true else false
  have hm : Measurable flags := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const (hs i)) measurable_const measurable_const
  exact (measurable_of_countable (chooseAccepted fallback)).comp hm

theorem thresholdDecode_failure (fallback truth : I) (threshold : ℝ) (s : I → ℝ)
    (h : thresholdDecode fallback threshold s ≠ truth) :
    s truth ≤ threshold ∨ ∃ k : {i : I // i ≠ truth}, threshold < s k.val := by
  by_cases ht : s truth ≤ threshold
  · exact Or.inl ht
  let flags (i : I) := if threshold < s i then true else false
  have good : ∃ i, flags i = true := ⟨truth, ite_eq_left (lt_of_not_ge ht)⟩
  have hp := chooseAccepted_spec fallback flags good
  refine Or.inr ⟨⟨chooseAccepted fallback flags, h⟩, ?_⟩
  simpa [flags] using hp


/-- A one-sided tail estimate for the true word, centered at any value
above the threshold. In particular the center can be the mean score. -/
theorem trueWordTail (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℝ)
    {threshold center : ℝ} (hg : threshold < center)
    (hi : Integrable (fun w => (center - S w) ^ 2) μ) :
    μ.real {w | S w ≤ threshold} ≤
      (∫ w, (center - S w) ^ 2 ∂μ) / (center - threshold) ^ 2 := by
  have hp := sub_pos.mpr hg
  have sub : {w | S w ≤ threshold} ⊆ {w | (center - threshold) ^ 2 ≤ (center - S w) ^ 2} :=
    fun _ hw => pow_le_pow_left₀ hp.le (sub_le_sub_left hw _) _
  refine (measureReal_mono sub).trans ?_
  rw [le_div_iff₀' (pow_pos hp _)]
  exact mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi _

/-- A true-word tail bound for a finite sum. Only pairwise independence of
the scores is needed. Their laws and means may differ between uses. -/
theorem sumLowerTail {T : Type*} [Fintype T] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : T → Ω → ℝ) (hS : ∀ i, MemLp (S i) 2 μ)
    (hind : Pairwise fun i j => IndepFun (S i) (S j) μ)
    {threshold : ℝ} (hg : threshold < ∑ i, ∫ w, S i w ∂μ) :
    μ.real {w | (∑ i, S i w) ≤ threshold} ≤
      (∑ i, variance (S i) μ) / ((∑ i, ∫ w, S i w ∂μ) - threshold) ^ 2 := by
  let Z : Ω → ℝ := ∑ i, S i
  have hZ : MemLp Z 2 μ := memLp_finsetSum' _ fun i _ => hS i
  have he : (∫ w, Z w ∂μ) = ∑ i, ∫ w, S i w ∂μ := by
    simp only [Z, Finset.sum_apply]
    exact integral_finsetSum _ fun i _ => (hS i).integrable (by norm_num)
  have hv : variance Z μ = ∑ i, variance (S i) μ :=
    IndepFun.variance_sum (fun i _ => hS i) (by intro i hi j hj hij; exact hind hij)
  have hi : Integrable (fun w => ((∫ v, Z v ∂μ) - Z w) ^ 2) μ :=
    ((memLp_const _).sub hZ).integrable_sq
  rw [← he] at hg
  have bound := trueWordTail μ Z hg hi
  have hv' : (∫ w, ((∫ v, Z v ∂μ) - Z w) ^ 2 ∂μ) = ∑ i, variance (S i) μ := by
    rw [← hv, variance_eq_integral hZ.aemeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => sub_sq_comm _ _)
  rw [hv', he] at bound
  simpa only [Z, Finset.sum_apply] using bound

/-- The corresponding overload estimate. Use the per-position word
energies for S and the total allowed energy for budget. -/
theorem sumOverload {T : Type*} [Fintype T] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : T → Ω → ℝ) (hS : ∀ i, MemLp (S i) 2 μ)
    (hind : Pairwise fun i j => IndepFun (S i) (S j) μ)
    {budget : ℝ} (hg : (∑ i, ∫ w, S i w ∂μ) < budget) :
    μ.real {w | budget < ∑ i, S i w} ≤
      (∑ i, variance (S i) μ) / (budget - (∑ i, ∫ w, S i w ∂μ)) ^ 2 := by
  let R (i : T) (w : Ω) := -S i w
  have hr : Pairwise fun i j => IndepFun (R i) (R j) μ :=
    fun _ _ hij => (hind hij).comp measurable_neg measurable_neg
  have he : (∑ i, ∫ w, R i w ∂μ) = -(∑ i, ∫ w, S i w ∂μ) := by
    simp only [R, integral_neg, Finset.sum_neg_distrib]
  have gap : -budget < ∑ i, ∫ w, R i w ∂μ := by rw [he]; exact neg_lt_neg hg
  have h := sumLowerTail μ R (fun i => (hS i).neg) hr gap
  have sub : {w | budget < ∑ i, S i w} ⊆ {w | (∑ i, R i w) ≤ -budget} := by
    intro w hw
    change (∑ i, -S i w) ≤ -budget
    rw [Finset.sum_neg_distrib]
    exact neg_le_neg (le_of_lt hw)
  rw [he, neg_sub_neg] at h
  exact (measureReal_mono sub).trans (by simpa only [R, variance_fun_neg] using h)

namespace Likelihood

variable {π : Measure X} (L : Likelihood π Y)

/-- The decoder uses only the book and its observation. -/
noncomputable def decode (fallback : I) (threshold : ℝ) (book : I → X) (y : Y) : I :=
  thresholdDecode fallback threshold (fun i => L.score (y, book i))

theorem decode_measurable [Fintype I] [MeasurableSpace I]
    (fallback : I) (threshold : ℝ) (book : I → X) :
    Measurable (L.decode fallback threshold book) :=
  thresholdDecode_measurable fallback threshold (fun y i => L.score (y, book i))
    (fun _ => L.score_measurable.comp (measurable_id.prodMk measurable_const))

variable [IsProbabilityMeasure π] [Fintype I]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
variable (fallback truth : I) (book : Ω → I → X) (obs : Ω → Y)
variable (hobs : Measurable obs) (hbook : ∀ i, Measurable (fun w => book w i))
variable (hind : ∀ i, i ≠ truth → μ.map (fun w => (obs w, book w i)) = ν.prod π)
variable {r t : ℝ} (hc : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Real.exp r)

include hobs hbook hind hc in
/-- One step of random coding. At most exp(r) rivals and threshold r+t
give the true-word miss probability plus exp(-t), for each fixed message.
The true word and observation may be dependent. -/
theorem stageError :
    μ.real {w | L.decode fallback (r + t) (book w) (obs w) ≠ truth} ≤
      μ.real {w | L.score (obs w, book w truth) ≤ r + t} + Real.exp (-t) := by
  classical
  let K := {i : I // i ≠ truth}
  let s (k : K) (w : Ω) := L.score (obs w, book w k.val)
  have size : (Fintype.card K : ℝ) ≤ Real.exp r := by
    have eq : Fintype.card K = Fintype.card I - 1 := by
      exact (Fintype.card_subtype_compl (fun i => i = truth)).trans
        (congrArg (Fintype.card I - ·) (Fintype.card_subtype_eq truth))
    rw [eq]
    exact hc
  have hm (k : K) : Integrable (fun w => Real.exp (s k w)) μ ∧
      (∫ w, Real.exp (s k w) ∂μ) = 1 :=
    L.rival_mean μ ν _ (hobs.prodMk (hbook k.val)) (hind k.val k.property)
  have hfalse := rivalBound μ s r t size (fun k => (hm k).1) (fun k => (hm k).2.le)
  have sub : {w | L.decode fallback (r + t) (book w) (obs w) ≠ truth} ⊆
      {w | L.score (obs w, book w truth) ≤ r + t} ∪ {w | ∃ k : K, r + t < s k w} :=
    fun w hw => thresholdDecode_failure fallback truth (r + t)
      (fun i => L.score (obs w, book w i)) hw
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl hfalse))

include hobs hbook hind hc in
/-- A numerical version for any bound V on the centered second moment. -/
theorem stageError_of_secondMoment {center V : ℝ} (hg : r + t < center)
    (hi : Integrable (fun w => (center - L.score (obs w, book w truth)) ^ 2) μ)
    (hV : (∫ w, (center - L.score (obs w, book w truth)) ^ 2 ∂μ) ≤ V) :
    μ.real {w | L.decode fallback (r + t) (book w) (obs w) ≠ truth} ≤
      V / (center - (r + t)) ^ 2 + Real.exp (-t) := by
  apply (L.stageError μ ν fallback truth book obs hobs hbook hind hc).trans
  exact add_le_add ((trueWordTail μ _ hg hi).trans (div_le_div_of_nonneg_right hV
    (sq_nonneg _))) le_rfl

end Likelihood

/-- Finite-block packing for nonidentical coordinates. The assumptions
concern the rival joint laws, second moments and pairwise independence of
the true scores. No probability of decoding failure occurs in the inputs. -/
theorem Likelihood.blockError {T : Type*} [Fintype T] [Fintype I] {p : T → Measure X}
    [∀ i, IsProbabilityMeasure (p i)] (metrics : ∀ i, Likelihood (p i) Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (T → Y)) [IsProbabilityMeasure ν]
    (fallback truth : I) (book : Ω → I → T → X) (obs : Ω → T → Y)
    (hobs : Measurable obs) (hbook : ∀ i, Measurable (fun w => book w i))
    (hind : ∀ i, i ≠ truth → μ.map (fun w => (obs w, book w i)) = ν.prod (Measure.pi p))
    {r t : ℝ} (hc : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Real.exp r) :
    let S := fun i w => (metrics i).score (obs w i, book w truth i)
    (∀ i, MemLp (S i) 2 μ) →
    (Pairwise fun i j => IndepFun (S i) (S j) μ) →
    r + t < (∑ i, ∫ w, S i w ∂μ) →
    μ.real {w | (Likelihood.block metrics).decode fallback (r + t) (book w) (obs w) ≠ truth} ≤
      (∑ i, variance (S i) μ) / ((∑ i, ∫ w, S i w ∂μ) - (r + t)) ^ 2 + Real.exp (-t) := by
  intro S hS hpair hg
  have h := (Likelihood.block metrics).stageError (t := t) μ ν fallback truth book obs
    hobs hbook hind hc
  simp_rw [Likelihood.block_score] at h
  exact h.trans (add_le_add (sumLowerTail μ S hS hpair hg) le_rfl)

end Noiseberg.Coding
