import Noiseberg.ChannelTrial

/-!
Sample both senders' common and private books independently. A metric
witnessing each transmitted-word tail bound is chosen once for the entire
grid. The rival laws supplied by Books hold for each fixed grid point.
-/

open MeasureTheory

namespace Noiseberg.Coding
noncomputable section

variable {n : ℕ}

private theorem pullBound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} [IsProbabilityMeasure ν] {F : Ω → X}
    (hF : MeasurePreserving F μ ν) (E : Set X) :
    μ.real (F ⁻¹' E) ≤ ν.real E :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    ((Measure.le_map_apply hF.measurable.aemeasurable E).trans_eq
      (congrArg (fun m : Measure X => m E) hF.map_eq))

/-- Transport a true-word likelihood bound to a concrete random book.
The rival product law is an equality on the two word spaces. -/
private theorem testBook {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure (Sent n)} [IsProbabilityMeasure ν]
    {π : Measure (Word n)} [IsProbabilityMeasure π]
    {obs input : Sent n → Word n} (m : Likelihood π (Word n)) {r δ : ℝ}
    (h : ν.real {s | m.score (obs s, input s) ≤ n * r + n * testMargin} +
      Real.exp (-(n * testMargin)) ≤ δ)
    {F : Ω → Sent n} (hF : MeasurePreserving F μ ν)
    (ho : Measurable obs) (book : Ω → Fin (layerSize n r) → Word n)
    (fallback truth : Fin (layerSize n r))
    (hm : ∀ i, Measurable (fun w => book w i))
    (hs : ∀ w, book w truth = input (F w))
    (hr : ∀ i, i ≠ truth →
      μ.map (fun w => (obs (F w), book w i)) = (ν.map obs).prod π) :
    μ.real {w | m.decode fallback (n * r + n * testMargin) (book w) (obs (F w)) ≠ truth} ≤ δ := by
  have hc : ((Fintype.card (Fin (layerSize n r)) - 1 : ℕ) : ℝ) ≤ Real.exp (n * r) := by
    rw [Fintype.card_fin]
    exact rivalCount _
  have bound := m.stageError (t := n * testMargin) μ (ν.map obs) fallback truth book
    (fun w => obs (F w)) (ho.comp hF.measurable) hm hr hc
  simp_rw [hs] at bound
  exact bound.trans ((add_le_add
    (pullBound hF {s | m.score (obs s, input s) ≤ n * r + n * testMargin}) le_rfl).trans h)

private abbrev TrialBooks (n : ℕ) :=
  BookPair n (layerSize n rateC1) (layerSize n rateP1) (layerSize n rateC2) (layerSize n rateP2)

private def leftLayers (w : TrialBooks n) : Layers n (layerSize n rateC1) (layerSize n rateP1) :=
  ⟨w.1.1, w.1.2⟩

private def rightLayers (w : TrialBooks n) : Layers n (layerSize n rateC2) (layerSize n rateP2) :=
  ⟨w.2.1, w.2.2⟩

private def threshold (n : ℕ) (r : ℝ) : ℝ := n * r + n * testMargin

private def defaultIndex (n : ℕ) (r : ℝ) : Fin (layerSize n r) :=
  ⟨0, layerSize_pos n r⟩

/-- Both senders use one independent collection of four books. All six
metrics and thresholds are fixed before the transmitted indices are known.
The same common book occurs twice, at its own rate for both receivers. -/
theorem channelTrial {c p d q : Measure (Word n)} [IsProbabilityMeasure c]
    [IsProbabilityMeasure p] [IsProbabilityMeasure d] [IsProbabilityMeasure q]
    {a b P₁ P₂ δ : ℝ} (h : TrialTails c p d q a b P₁ P₂ δ) :
    uniformTrial n a b P₁ P₂ δ := by
  obtain ⟨m11, h11⟩ := h.own1
  obtain ⟨m21, h21⟩ := h.other1
  obtain ⟨m1, h1⟩ := h.last1
  obtain ⟨m22, h22⟩ := h.own2
  obtain ⟨m12, h12⟩ := h.other2
  obtain ⟨m2, h2⟩ := h.last2
  let μ : Measure (TrialBooks n) := bookLaw _ _ _ _ c p d q
  let rx1 (w : TrialBooks n) := Stages.ofLikelihood (leftLayers w) (rightLayers w)
    m11 m21 m1 (threshold n rateC1) (threshold n rateC2) (threshold n rateP1)
    (defaultIndex n rateC1) (defaultIndex n rateC2) (defaultIndex n rateP1)
  let rx2 (w : TrialBooks n) := Stages.ofLikelihood (rightLayers w) (leftLayers w)
    m22 m12 m2 (threshold n rateC2) (threshold n rateC1) (threshold n rateP2)
    (defaultIndex n rateC2) (defaultIndex n rateC1) (defaultIndex n rateP2)
  refine ⟨TrialBooks n, inferInstance, μ, inferInstance, leftLayers, rightLayers, rx1, rx2,
    ?_, ?_, ?_, ?_⟩
  · intro i
    exact (pullBound (bookSender1 c p d q (D := layerSize n rateC2) (Q := layerSize n rateP2) i)
      {w | n * P₁ < energy (w.1 + w.2)}).trans h.power1
  · intro j
    exact (pullBound (bookSender2 c p d q (C := layerSize n rateC1) (P := layerSize n rateP1) j)
      {w | n * P₂ < energy (w.1 + w.2)}).trans h.power2
  · intro i j k
    have hF := transmitted_law c p d q (pairNoise n) i j
    fin_cases k
    · exact testBook (obs := obsOwn1 a) (input := fun s => s.1.1.1)
        (r := rateC1) m11 h11 hF (obsOwn1_measurable a)
        (fun w => w.1.1.1) (defaultIndex n rateC1) i.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOwn1 c p d q (pairNoise n) i j a hr)
    · exact testBook (obs := obsOther1 a) (input := fun s => s.1.2.1)
        (r := rateC2) m21 h21 hF (obsOther1_measurable a)
        (fun w => w.1.2.1) (defaultIndex n rateC2) j.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOther1 c p d q (pairNoise n) i j a hr)
    · exact testBook (obs := obsLast1 a) (input := fun s => s.1.1.2)
        (r := rateP1) m1 h1 hF (obsLast1_measurable a)
        (fun w => w.1.1.2) (defaultIndex n rateP1) i.2
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalLast1 c p d q (pairNoise n) i j a hr)
  · intro i j k
    have hF := transmitted_law c p d q (pairNoise n) i j
    fin_cases k
    · exact testBook (obs := obsOwn2 b) (input := fun s => s.1.2.1)
        (r := rateC2) m22 h22 hF (obsOwn2_measurable b)
        (fun w => w.1.2.1) (defaultIndex n rateC2) j.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOwn2 c p d q (pairNoise n) i j b hr)
    · exact testBook (obs := obsOther2 b) (input := fun s => s.1.1.1)
        (r := rateC1) m12 h12 hF (obsOther2_measurable b)
        (fun w => w.1.1.1) (defaultIndex n rateC1) i.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOther2 c p d q (pairNoise n) i j b hr)
    · exact testBook (obs := obsLast2 b) (input := fun s => s.1.2.2)
        (r := rateP2) m2 h2 hF (obsLast2_measurable b)
        (fun w => w.1.2.2) (defaultIndex n rateP2) j.2
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalLast2 c p d q (pairNoise n) i j b hr)

end
end Noiseberg.Coding
