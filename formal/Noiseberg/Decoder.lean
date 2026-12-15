import Noiseberg.Packing
import Mathlib.Tactic.FinCases

/-!
A fixed book determines one successive decoder per receiver. Each decoder
uses only the received word. The six tests with the correct earlier indices
are auxiliary events for the ensemble analysis, never additional inputs.
-/

open MeasureTheory

namespace Noiseberg.Coding

variable {n C D P Q M L : ℕ} {Ω : Type*}

/-- The two books at one sender. A message selects a grid point. -/
structure Layers (n C P : ℕ) where
  common : Fin C → Word n
  privateWord : Fin P → Word n

abbrev Grid (C P : ℕ) := Fin C × Fin P

noncomputable def Layers.raw (A : Layers n C P) (i : Grid C P) : Word n :=
  A.common i.1 + A.privateWord i.2

/-- At one receiver, decode its own common index, the other common index,
then its own private index. Each stage acts on its current residual. -/
structure Stages (n C D P : ℕ) where
  own : Word n → Fin C
  other : Word n → Fin D
  last : Word n → Fin P
  own_meas : Measurable own
  other_meas : Measurable other
  last_meas : Measurable last

namespace Stages

/-- Instantiate all three stages by the likelihood tests of Packing.lean.
The cross amplitude belongs inside the design of the second metric.
The book itself is passed to the test without scaling. -/
noncomputable def ofLikelihood (A : Layers n C P) (B : Layers n D Q)
    {p₁ p₂ p₃ : Measure (Word n)}
    (m₁ : Likelihood p₁ (Word n)) (m₂ : Likelihood p₂ (Word n)) (m₃ : Likelihood p₃ (Word n))
    (t₁ t₂ t₃ : ℝ) (i₀ : Fin C) (j₀ : Fin D) (k₀ : Fin P) : Stages n C D P where
  own := m₁.decode i₀ t₁ A.common
  other := m₂.decode j₀ t₂ B.common
  last := m₃.decode k₀ t₃ A.privateWord
  own_meas := m₁.decode_measurable _ _ _
  other_meas := m₂.decode_measurable _ _ _
  last_meas := m₃.decode_measurable _ _ _

variable (d : Stages n C D P) (a : ℝ) (A : Layers n C P) (B : Layers n D Q)

/-- The actual second-stage input, using the estimated first index. -/
noncomputable def afterOwn (y : Word n) : Word n := y - A.common (d.own y)

/-- The actual third-stage input, using both preceding estimates. -/
noncomputable def afterBoth (y : Word n) : Word n :=
  d.afterOwn A y - a • B.common (d.other (d.afterOwn A y))

theorem afterOwn_measurable : Measurable (d.afterOwn A) :=
  measurable_id.sub ((measurable_of_countable A.common).comp d.own_meas)

theorem afterBoth_measurable : Measurable (d.afterBoth a A B) :=
  (d.afterOwn_measurable A).sub (
    ((measurable_of_countable B.common).comp (d.other_meas.comp (d.afterOwn_measurable A))).const_smul a)

/-- Keep only this receiver's common and private estimates. -/
noncomputable def decodeGrid (y : Word n) : Grid C P :=
  (d.own y, d.last (d.afterBoth a A B y))

theorem decodeGrid_measurable : Measurable (d.decodeGrid a A B) :=
  d.own_meas.prodMk (d.last_meas.comp (d.afterBoth_measurable a A B))

variable [NeZero M] (φ : Fin M ↪ Grid C P)

/-- Recover the actual message. Any output outside the image of the
injection is assigned a fixed valid index by invFun. -/
noncomputable def decode (y : Word n) : Fin M :=
  Function.invFun φ (d.decodeGrid a A B y)

theorem decode_measurable : Measurable (d.decode a A B φ) :=
  (measurable_of_countable (Function.invFun φ)).comp (d.decodeGrid_measurable a A B)

/-- Genie tests indexed by 0,1,2. Their inputs are explicit sums of the
surviving true words and the physical noise. -/
def genie (i : Grid C P) (j : Grid D Q) (z : Word n) : Fin 3 → Prop
  | 0 => d.own (A.raw i + a • B.raw j + z) ≠ i.1
  | 1 => d.other (A.privateWord i.2 + a • B.raw j + z) ≠ j.1
  | 2 => d.last (A.privateWord i.2 + a • B.privateWord j.2 + z) ≠ i.2

/-- If all three tests with the true preceding indices pass, the actual
successive decoder is correct. The proof never conditions on past success. -/
theorem decodeGrid_correct (i : Grid C P) (j : Grid D Q) (z : Word n)
    (h : ∀ k, ¬ d.genie a A B i j z k) :
    d.decodeGrid a A B (A.raw i + a • B.raw j + z) = i := by
  have h₁ : d.own (A.raw i + a • B.raw j + z) = i.1 := not_ne_iff.mp (h 0)
  have h₂ : d.other (A.privateWord i.2 + a • B.raw j + z) = j.1 := not_ne_iff.mp (h 1)
  have h₃ : d.last (A.privateWord i.2 + a • B.privateWord j.2 + z) = i.2 :=
    not_ne_iff.mp (h 2)
  have r₁ : d.afterOwn A (A.raw i + a • B.raw j + z) =
      A.privateWord i.2 + a • B.raw j + z := by
    rw [afterOwn, h₁, Layers.raw]
    abel
  have r₂ : d.afterBoth a A B (A.raw i + a • B.raw j + z) =
      A.privateWord i.2 + a • B.privateWord j.2 + z := by
    rw [afterBoth, r₁, h₂, Layers.raw, smul_add]
    abel
  rw [decodeGrid, h₁, r₂, h₃]

theorem error_implies_genie (i : Fin M) (j : Grid D Q) (z : Word n)
    (h : d.decode a A B φ (A.raw (φ i) + a • B.raw j + z) ≠ i) :
    ∃ k, d.genie a A B (φ i) j z k := by
  by_contra! hpass
  apply h
  rw [decode, d.decodeGrid_correct a A B (φ i) j z hpass]
  exact Function.leftInverse_invFun φ.injective i

end Stages

/-- A single auxiliary event in the common book and noise experiment.
Use Prod.fst for receiver one and Prod.snd for receiver two. -/
def stageEvent (a : ℝ) (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (i : Grid C P) (j : Grid D Q)
    (noiseAt : Word n × Word n → Word n) (k : Fin 3) : Set (Ω × (Word n × Word n)) :=
  {s | (d s.1).genie a (A s.1) (B s.1) i j (noiseAt s.2) k}

variable [NeZero M] [NeZero L]

/-- Every joint raw-code error belongs to one of the six tests. Receiver
two has the opposite ordering of the two transmitters in its equation. -/
theorem joint_genie_cover (a b : ℝ) (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (e : Ω → Stages n D C Q)
    (φ : Fin M ↪ Grid C P) (ψ : Fin L ↪ Grid D Q)
    (w : Ω) (i : Fin M) (j : Fin L) (z : Word n × Word n)
    (h : z ∈ jointError a b ((A w).raw (φ i)) ((B w).raw (ψ j))
      ((d w).decode a (A w) (B w) φ) ((e w).decode b (B w) (A w) ψ) i j) :
    ∃ k : Fin 3 ⊕ Fin 3, (w, z) ∈ Sum.elim
      (stageEvent a A B d (φ i) (ψ j) Prod.fst)
      (stageEvent b B A e (ψ j) (φ i) Prod.snd) k := by
  rcases h with h | h
  · obtain ⟨k, hk⟩ := (d w).error_implies_genie a (A w) (B w) φ i (ψ j) z.1 h
    exact ⟨Sum.inl k, hk⟩
  · have h' : (e w).decode b (B w) (A w) ψ
        ((B w).raw (ψ j) + b • (A w).raw (φ i) + z.2) ≠ j := by
      rw [add_comm ((B w).raw (ψ j)) (b • (A w).raw (φ i))]
      exact h
    obtain ⟨k, hk⟩ := (e w).error_implies_genie b (B w) (A w) ψ j (φ i) z.2 h'
    exact ⟨Sum.inr k, hk⟩

/-- Turn six stage bounds and two energy bounds into a single physical
code. The result uses the exact message sets and normalization of the
operational definition. No extra shared randomness survives selection. -/
theorem selectSuccessive [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Measure (Word n × Word n)) [IsProbabilityMeasure noise]
    (a b : ℝ) {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (e : Ω → Stages n D C Q)
    (φ : Fin M ↪ Grid C P) (ψ : Fin L ↪ Grid D Q)
    (budget : ∀ i j,
      μ.real {w | n * p < energy ((A w).raw (φ i))} +
      μ.real {w | n * q < energy ((B w).raw (ψ j))} +
      ((∑ k, (μ.prod noise).real (stageEvent a A B d (φ i) (ψ j) Prod.fst k)) +
       (∑ k, (μ.prod noise).real (stageEvent b B A e (ψ j) (φ i) Prod.snd k))) ≤ ε) :
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * p) ∧ (∀ j, energy (y j) ≤ n * q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, noise.real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  refine selectClipped μ noise a b hp hq
    (fun w i => (A w).raw (φ i)) (fun w j => (B w).raw (ψ j))
    (fun w => (d w).decode a (A w) (B w) φ) (fun w => (e w).decode b (B w) (A w) ψ)
    (fun w => (d w).decode_measurable _ _ _ _) (fun w => (e w).decode_measurable _ _ _ _)
    (fun i j => Sum.elim (stageEvent a A B d (φ i) (ψ j) Prod.fst)
      (stageEvent b B A e (ψ j) (φ i) Prod.snd))
    (joint_genie_cover a b A B d e φ ψ) ?_
  intro i j
  rw [Fintype.sum_sum_type]
  exact budget i j

section Ensemble

variable [MeasurableSpace Ω]

/-- Joint measurability on books and observations, also when the book is a
function of a larger experiment with other layers and noise. -/
theorem Likelihood.decode_joint_measurable {X Y I : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I] [Fintype I]
    {π : Measure X} (metric : Likelihood π Y) (fallback : I) (threshold : ℝ)
    (book : Ω → I → X) (hm : ∀ i, Measurable (fun w => book w i)) :
    Measurable (fun u : Ω × Y => metric.decode fallback threshold (book u.1) u.2) := by
  unfold Likelihood.decode
  refine thresholdDecode_measurable fallback threshold
    (fun (u : Ω × Y) i => metric.score (u.2, book u.1 i)) ?_
  intro i
  have hp : Measurable (fun u : Ω × Y => (u.2, book u.1 i)) :=
    measurable_snd.prodMk ((hm i).comp measurable_fst)
  exact metric.score_measurable.comp hp

/-- Coordinate measurability suffices. No measurable space on structured
layers or on arbitrary decoder functions is needed. -/
structure MeasurableLayers (A : Ω → Layers n C P) : Prop where
  common : ∀ i, Measurable (fun w => (A w).common i)
  privateWord : ∀ i, Measurable (fun w => (A w).privateWord i)

theorem MeasurableLayers.raw {A : Ω → Layers n C P} (hA : MeasurableLayers A)
    (i : Grid C P) : Measurable (fun w => (A w).raw i) :=
  (hA.common i.1).add (hA.privateWord i.2)

structure MeasurableStages (d : Ω → Stages n C D P) : Prop where
  own : Measurable (fun u : Ω × Word n => (d u.1).own u.2)
  other : Measurable (fun u : Ω × Word n => (d u.1).other u.2)
  last : Measurable (fun u : Ω × Word n => (d u.1).last u.2)

theorem Stages.ofLikelihood_measurable {A : Ω → Layers n C P} {B : Ω → Layers n D Q}
    (hA : MeasurableLayers A) (hB : MeasurableLayers B)
    {p₁ p₂ p₃ : Measure (Word n)}
    (m₁ : Likelihood p₁ (Word n)) (m₂ : Likelihood p₂ (Word n)) (m₃ : Likelihood p₃ (Word n))
    (t₁ t₂ t₃ : ℝ) (i₀ : Fin C) (j₀ : Fin D) (k₀ : Fin P) :
    MeasurableStages (fun w => Stages.ofLikelihood (A w) (B w) m₁ m₂ m₃ t₁ t₂ t₃ i₀ j₀ k₀) :=
  ⟨m₁.decode_joint_measurable i₀ t₁ (fun w => (A w).common) hA.common,
   m₂.decode_joint_measurable j₀ t₂ (fun w => (B w).common) hB.common,
   m₃.decode_joint_measurable k₀ t₃ (fun w => (A w).privateWord) hA.privateWord⟩

theorem stageEvent_measurable (a : ℝ) {A : Ω → Layers n C P} {B : Ω → Layers n D Q}
    {d : Ω → Stages n C D P} (hA : MeasurableLayers A) (hB : MeasurableLayers B)
    (hd : MeasurableStages d) (i : Grid C P) (j : Grid D Q)
    {noiseAt : Word n × Word n → Word n} (hz : Measurable noiseAt) (k : Fin 3) :
    MeasurableSet (stageEvent a A B d i j noiseAt k) := by
  have hm (x y : Ω → Word n) (hx : Measurable x) (hy : Measurable y) :
      Measurable (fun u : Ω × (Word n × Word n) =>
        (u.1, x u.1 + a • y u.1 + noiseAt u.2)) :=
    measurable_fst.prodMk (((hx.add (hy.const_smul a)).comp measurable_fst).add
      (hz.comp measurable_snd))
  fin_cases k
  · exact (measurableSet_eq_fun
      (hd.own.comp (hm _ _ (hA.raw i) (hB.raw j))) (measurable_const (a := i.1))).compl
  · exact (measurableSet_eq_fun
      (hd.other.comp (hm _ _ (hA.privateWord i.2) (hB.raw j)))
      (measurable_const (a := j.1))).compl
  · exact (measurableSet_eq_fun
      (hd.last.comp (hm _ _ (hA.privateWord i.2) (hB.privateWord j.2)))
      (measurable_const (a := i.2))).compl

/-- A common probability allowance for two power and six decoding events
is sufficient. The bounds apply to every grid point, so arbitrary fixed
injections into the two grids are allowed. -/
theorem selectSuccessive_uniform (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Measure (Word n × Word n)) [IsProbabilityMeasure noise]
    (a b : ℝ) {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (e : Ω → Stages n D C Q)
    (φ : Fin M ↪ Grid C P) (ψ : Fin L ↪ Grid D Q)
    (hA : ∀ i, μ.real {w | n * p < energy ((A w).raw i)} ≤ ε / 8)
    (hB : ∀ j, μ.real {w | n * q < energy ((B w).raw j)} ≤ ε / 8)
    (hd : ∀ i j k, (μ.prod noise).real (stageEvent a A B d i j Prod.fst k) ≤ ε / 8)
    (he : ∀ i j k, (μ.prod noise).real (stageEvent b B A e j i Prod.snd k) ≤ ε / 8) :
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * p) ∧ (∀ j, energy (y j) ≤ n * q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, noise.real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  refine selectSuccessive μ noise a b hp hq A B d e φ ψ ?_
  intro i j
  refine (add_le_add (add_le_add (hA (φ i)) (hB (ψ j))) (add_le_add
    (Finset.sum_le_sum fun k _ => hd (φ i) (ψ j) k)
    (Finset.sum_le_sum fun k _ => he (φ i) (ψ j) k))).trans_eq ?_
  simp
  ring

end Ensemble
end Noiseberg.Coding
