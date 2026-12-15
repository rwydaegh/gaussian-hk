import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Select one deterministic pair of codebooks for the joint error criterion.
The ensemble can have dependent entries. Only the book and the channel
noise are sampled independently. The final statement permits any finite
list of bad decoding events, for instance the six successive stages.
-/

open MeasureTheory
open scoped ENNReal

namespace Noiseberg

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
variable (μ : Measure Ω) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Selection for arbitrary finite message sets. Outer probabilities suffice.
Taking measurable supersets before slicing avoids any joint measurability
assumption on a rule for choosing the decoder from the book. -/
theorem selectBook {I J : Type*} [Fintype I] [Fintype J]
    (E : I → J → Set (Ω × Z)) :
    ∃ b, (∑ i, ∑ j, ν.real (Prod.mk b ⁻¹' E i j)) ≤
      ∑ i, ∑ j, (μ.prod ν).real (E i j) := by
  let A (i : I) (j : J) := toMeasurable (μ.prod ν) (E i j)
  have hA (i : I) (j : J) : MeasurableSet (A i j) := measurableSet_toMeasurable _ _
  let cost (i : I) (j : J) (b : Ω) := ν.real (Prod.mk b ⁻¹' A i j)
  have hint (i : I) (j : J) : Integrable (cost i j) μ := by
    apply integrable_toReal_of_lintegral_ne_top
      (measurable_measure_prodMk_left (ν := ν) (hA i j)).aemeasurable
    rw [← Measure.prod_apply (hA i j)]
    exact measure_ne_top _ _
  have hmean (i : I) (j : J) : (∫ b, cost i j b ∂μ) = (μ.prod ν).real (E i j) := by
    unfold cost Measure.real
    rw [integral_toReal (measurable_measure_prodMk_left (ν := ν) (hA i j)).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _), ← Measure.prod_apply (hA i j)]
    exact congrArg ENNReal.toReal (measure_toMeasurable _)
  have hrow (i : I) : Integrable (fun b => ∑ j, cost i j b) μ :=
    integrable_finsetSum _ fun j _ => hint i j
  obtain ⟨b, hb⟩ := exists_le_integral (integrable_finsetSum Finset.univ fun i _ => hrow i)
  refine ⟨b, le_trans ?_ (hb.trans_eq ?_)⟩
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      measureReal_mono (Set.preimage_mono (subset_toMeasurable (μ.prod ν) (E i j)))
  · rw [integral_finsetSum _ fun i _ => hrow i]
    exact Finset.sum_congr rfl fun i _ =>
      (integral_finsetSum _ fun j _ => hint i j).trans
        (Finset.sum_congr rfl fun j _ => hmean i j)

variable {M L n : ℕ}

/-- The normalization here is the one used by the pinned operational statement. -/
theorem selectBook_le [NeZero M] [NeZero L]
    (E : Fin M → Fin L → Set (Ω × Z)) {ε : ℝ}
    (hE : ∀ i j, (μ.prod ν).real (E i j) ≤ ε) :
    ∃ b, 1 / ((M * L : ℕ) : ℝ) * (∑ i, ∑ j, ν.real (Prod.mk b ⁻¹' E i j)) ≤ ε := by
  obtain ⟨b, hb⟩ := selectBook μ ν E
  refine ⟨b, ?_⟩
  have hcard : (0 : ℝ) < ((M * L : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) (NeZero.pos L))
  rw [one_div, inv_mul_le_iff₀ hcard]
  have hsum : (∑ i, ∑ j, (μ.prod ν).real (E i j)) ≤ ∑ _ : Fin M, ∑ _ : Fin L, ε :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hE i j
  exact hb.trans (hsum.trans_eq (by simp [mul_assoc]))

namespace Coding

open Filter Topology

/-- Fit whole periods of D symbols in every length n. The unused tail
provides power slack when the limiting active fraction α is below one. -/
theorem periodSchedule (D : ℕ) (hD : 0 < D) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ k : ℕ → ℕ, (∀ n, D * k n ≤ n) ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n => (D : ℝ) * k n / n) atTop (𝓝 α) := by
  let β := α / D
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hb : 0 < β := div_pos ha hd
  have he : (D : ℝ) * β = α := mul_div_cancel₀ _ hd.ne'
  refine ⟨fun n => ⌊β * n⌋₊, ?_, tendsto_nat_floor_mul_atTop β hb, ?_⟩
  · intro n
    have h : (D : ℝ) * ⌊β * n⌋₊ ≤ (n : ℝ) := by
      calc
        _ ≤ D * (β * n) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hd.le
        _ = α * n := by rw [← mul_assoc, he]
        _ ≤ n := mul_le_of_le_one_left (by positivity) ha'
    exact_mod_cast h
  · have h := ((tendsto_nat_floor_mul_div_atTop hb.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D : ℝ)
    simpa only [Function.comp_def, he, mul_div_assoc] using h

/-- Convert a total bit rate to a grid of common and private indices.
Both layer rates are given in nats. The embedding works at every length. -/
theorem gridEmbedding (n : ℕ) (c p : ℝ) :
    Nonempty (Fin (Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * ((c + p) / Real.log 2))⌋₊) ↪
      (Fin ⌈Real.exp (n * c)⌉₊ × Fin ⌈Real.exp (n * p)⌉₊)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fin, Fintype.card_prod]
  refine max_le (Nat.mul_pos (Nat.ceil_pos.mpr (Real.exp_pos _))
    (Nat.ceil_pos.mpr (Real.exp_pos _))) (Nat.floor_le_of_le ?_)
  have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Nat.cast_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_left_comm, mul_div_cancel₀ _ hlog, mul_add, Real.exp_add]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.exp_pos _).le (by positivity)

/-- Number of incorrect candidates when the layer book size is rounded up. -/
theorem rivalCount (r : ℝ) : ((⌈Real.exp r⌉₊ - 1 : ℕ) : ℝ) ≤ Real.exp r := by
  rw [Nat.cast_sub (Nat.ceil_pos.mpr (Real.exp_pos r)), Nat.cast_one]
  exact (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (Real.exp_pos r).le).le)

abbrev Word (n : ℕ) := Fin n → ℝ

noncomputable def energy (x : Word n) : ℝ := ∑ t, x t ^ 2

/-- Replace only forbidden inputs. No deletion or renumbering of messages. -/
noncomputable def clip (P : ℝ) (x : Word n) : Word n :=
  if energy x ≤ n * P then x else 0

theorem clip_legal {P : ℝ} (hP : 0 ≤ P) (x : Word n) : energy (clip P x) ≤ n * P := by
  unfold clip
  split
  · assumption
  · simpa [energy] using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hP

/-- Error under the two receiver equations for gain amplitudes a and b. -/
def jointError (a b : ℝ) (x y : Word n)
    (d₁ : Word n → Fin M) (d₂ : Word n → Fin L) (i : Fin M) (j : Fin L) :
    Set (Word n × Word n) :=
  {z | d₁ (fun t => x t + a * y t + z.1 t) ≠ i ∨
       d₂ (fun t => b * x t + y t + z.2 t) ≠ j}

/-- At a fixed book the joint error is a Borel event. -/
theorem jointError_measurable (a b : ℝ) (x y : Word n)
    {d₁ : Word n → Fin M} {d₂ : Word n → Fin L}
    (h₁ : Measurable d₁) (h₂ : Measurable d₂) (i : Fin M) (j : Fin L) :
    MeasurableSet (jointError a b x y d₁ d₂ i j) := by
  have u : Measurable (fun z : Word n × Word n => d₁ (fun t => x t + a * y t + z.1 t)) :=
    h₁.comp (by fun_prop)
  have v : Measurable (fun z : Word n × Word n => d₂ (fun t => b * x t + y t + z.2 t)) :=
    h₂.comp (by fun_prop)
  exact (measurableSet_eq_fun u (measurable_const (a := i))).compl.union
    (measurableSet_eq_fun v (measurable_const (a := j))).compl

/-- The selected error can be restated in the iterated Lebesgue integral
form used by the target, with any measurable joint density ρ. -/
theorem jointError_integral (ρ : Word n × Word n → ℝ≥0∞) (hρ : Measurable ρ)
    (a b : ℝ) (x y : Word n) {d₁ : Word n → Fin M} {d₂ : Word n → Fin L}
    (h₁ : Measurable d₁) (h₂ : Measurable d₂) (i : Fin M) (j : Fin L) :
    (volume.withDensity ρ).real (jointError a b x y d₁ d₂ i j) =
    (∫⁻ z₁ : Word n, ∫⁻ z₂ : Word n,
      if d₁ (fun t => x t + a * y t + z₁ t) ≠ i ∨ d₂ (fun t => b * x t + y t + z₂ t) ≠ j
      then ρ (z₁, z₂) else 0).toReal := by
  classical
  have h := jointError_measurable a b x y h₁ h₂ i j
  rw [withDensity_real_apply _ h, ← lintegral_indicator h, Measure.volume_eq_prod,
    lintegral_prod _ (hρ.indicator h).aemeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro z₁
  apply lintegral_congr
  intro z₂
  by_cases he : (z₁, z₂) ∈ jointError a b x y d₁ d₂ i j
  · rw [Set.indicator_of_mem he]
    exact (ite_eq_left he).symm
  · rw [Set.indicator_of_notMem he]
    exact (ite_eq_right he).symm

variable {K : Type*} [Fintype K]

/-- At one stage, K indexes the wrong candidates only. Their scores can be
dependent. Once marginalization gives the exponential moment, this bound
does not depend on the input distribution. -/
theorem rivalBound (score : K → Ω → ℝ) (r t : ℝ)
    (hcount : (Fintype.card K : ℝ) ≤ Real.exp r)
    (hint : ∀ k, Integrable (fun w => Real.exp (score k w)) μ)
    (hmean : ∀ k, (∫ w, Real.exp (score k w) ∂μ) ≤ 1) :
    μ.real {w | ∃ k, r + t < score k w} ≤ Real.exp (-t) := by
  let A (k : K) := {w | Real.exp (r + t) ≤ Real.exp (score k w)}
  have sub : {w | ∃ k, r + t < score k w} ⊆ ⋃ k, A k := by
    rintro w ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, Real.exp_le_exp.mpr hk.le⟩
  have one (k : K) : μ.real (A k) ≤ 1 / Real.exp (r + t) := by
    rw [le_div_iff₀' (Real.exp_pos _)]
    exact (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (hint k) _).trans (hmean k)
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  calc
    _ ≤ ∑ _ : K, 1 / Real.exp (r + t) := Finset.sum_le_sum fun k _ => one k
    _ = (Fintype.card K : ℝ) * (1 / Real.exp (r + t)) := by simp
    _ ≤ Real.exp r * (1 / Real.exp (r + t)) := by gcongr
    _ = Real.exp (-t) := by
      rw [← mul_div_assoc, mul_one, ← Real.exp_sub]
      ring_nf

/-- Use one book for both receivers. A joint error on the unmodified
channel must imply one of the listed failures. The two overload
probabilities and the stage probabilities can have different budgets. -/
theorem selectClipped [NeZero M] [NeZero L]
    (noise : Measure (Word n × Word n)) [IsProbabilityMeasure noise]
    (a b : ℝ) {P Q ε : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (X : Ω → Fin M → Word n) (Y : Ω → Fin L → Word n)
    (D : Ω → Word n → Fin M) (F : Ω → Word n → Fin L)
    (hD : ∀ w, Measurable (D w)) (hF : ∀ w, Measurable (F w))
    (bad : Fin M → Fin L → K → Set (Ω × (Word n × Word n)))
    (cover : ∀ w i j z, z ∈ jointError a b (X w i) (Y w j) (D w) (F w) i j →
      ∃ k, (w, z) ∈ bad i j k)
    (budget : ∀ i j, μ.real {w | n * P < energy (X w i)} +
      μ.real {w | n * Q < energy (Y w j)} +
      (∑ k, (μ.prod noise).real (bad i j k)) ≤ ε) :
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * P) ∧ (∀ j, energy (y j) ≤ n * Q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, noise.real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  let U (i : Fin M) := {w | n * P < energy (X w i)}
  let V (j : Fin L) := {w | n * Q < energy (Y w j)}
  let E (i : Fin M) (j : Fin L) := {s : Ω × (Word n × Word n) |
    s.2 ∈ jointError a b (clip P (X s.1 i)) (clip Q (Y s.1 j)) (D s.1) (F s.1) i j}
  have bound (i : Fin M) (j : Fin L) : (μ.prod noise).real (E i j) ≤ ε := by
    have sub : E i j ⊆ ((U i ∪ V j) ×ˢ Set.univ) ∪ ⋃ k, bad i j k := by
      rintro ⟨w, z⟩ hz
      by_cases hx : energy (X w i) ≤ n * P
      · by_cases hy : energy (Y w j) ≤ n * Q
        · right
          apply Set.mem_iUnion.mpr
          apply cover w i j z
          simpa only [E, Set.mem_ofPred_eq, clip, ite_eq_left hx, ite_eq_left hy] using hz
        · exact Or.inl ⟨Or.inr (lt_of_not_ge hy), Set.mem_univ _⟩
      · exact Or.inl ⟨Or.inl (lt_of_not_ge hx), Set.mem_univ _⟩
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le _)).trans
      (budget i j)
  obtain ⟨w, hw⟩ := selectBook_le μ noise E bound
  exact ⟨fun i => clip P (X w i), fun j => clip Q (Y w j), D w, F w, hD w, hF w,
    fun _ => clip_legal hP _, fun _ => clip_legal hQ _, hw⟩

end Coding
end Noiseberg
