import Noiseberg.Asymptotic
import Noiseberg.Books

/-!
The physical trial reduces to six likelihood estimates for the *transmitted*
layers and two energy estimates for pairs of individual words. No bounds
uniform over an exponentially large set of rival books are needed.
-/

open MeasureTheory ProbabilityTheory

namespace Noiseberg.Coding
noncomputable section

variable {n C P D Q : ℕ}

/-- An overload probability for two independent layers of one sender. -/
def EnergyTail (u v : Measure (Word n)) (power δ : ℝ) : Prop :=
  (u.prod v).real {w | n * power < energy (w.1 + w.2)} ≤ δ

/-- A fixed metric for the entire grid. Its true-word miss estimate and
the analytic rival term fit in the stage allowance. The layer rate r
is expressed in nats per channel use. -/
def StageTail (ν : Measure (Sent n)) (π : Measure (Word n))
    (obs input : Sent n → Word n) (r δ : ℝ) : Prop :=
  ∃ m : Likelihood π (Word n),
    ν.real {s | m.score (obs s, input s) ≤ n * r + n * testMargin} +
      Real.exp (-(n * testMargin)) ≤ δ

/-- Only the law of four transmitted words and two noises occurs in the
six tests. The two common rates must each work at both receivers. -/
structure TrialTails (c p d q : Measure (Word n)) (a b P₁ P₂ δ : ℝ) : Prop where
  power1 : EnergyTail c p P₁ δ
  power2 : EnergyTail d q P₂ δ
  own1 : StageTail (sentLaw c p d q (pairNoise n)) c (obsOwn1 a) (fun s => s.1.1.1) rateC1 δ
  other1 : StageTail (sentLaw c p d q (pairNoise n)) d (obsOther1 a) (fun s => s.1.2.1) rateC2 δ
  last1 : StageTail (sentLaw c p d q (pairNoise n)) p (obsLast1 a) (fun s => s.1.1.2) rateP1 δ
  own2 : StageTail (sentLaw c p d q (pairNoise n)) d (obsOwn2 b) (fun s => s.1.2.1) rateC2 δ
  other2 : StageTail (sentLaw c p d q (pairNoise n)) c (obsOther2 b) (fun s => s.1.1.1) rateC1 δ
  last2 : StageTail (sentLaw c p d q (pairNoise n)) q (obsLast2 b) (fun s => s.1.2.2) rateP2 δ

/-- Sufficient local hypotheses for each of the six tests. -/
theorem StageTail.of_coordinates {ν : Measure (Sent n)} [IsProbabilityMeasure ν]
    {π : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (π i)]
    (hn : 0 < n) (obs input : Sent n → Word n)
    (m : ∀ i, Likelihood (π i) ℝ) {r V : ℝ} :
    let S := fun i s => (m i).score (obs s i, input s i)
    (∀ i, MemLp (S i) 2 ν) →
    (Pairwise fun i j => IndepFun (S i) (S j) ν) →
    n * (r + testMargin) + n * testMargin < (∑ i, ∫ s, S i s ∂ν) →
    (∑ i, variance (S i) ν) ≤ n * V →
    StageTail ν (Measure.pi π) obs input r (trialBound n V) := by
  intro S hS hind hgap hv
  refine ⟨Likelihood.block m, ?_⟩
  have ht := mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) testMargin_pos
  rw [mul_add] at hgap
  have hg := lt_trans (lt_add_of_pos_right _ ht) hgap
  simp_rw [Likelihood.block_score]
  exact (add_le_add (sumLowerTail ν S hS hind hg) le_rfl).trans
    (trialBound_of_gap hn (Finset.sum_nonneg fun _ _ => variance_nonneg _ _) hv
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hgap.le)))

/-- The same allowance controls an overload with the same linear gap. -/
theorem EnergyTail.of_coordinates {u v : Measure (Word n)}
    [IsProbabilityMeasure u] [IsProbabilityMeasure v]
    (hn : 0 < n) {power V : ℝ} :
    let S := fun i (w : Word n × Word n) => (w.1 i + w.2 i) ^ 2
    (∀ i, MemLp (S i) 2 (u.prod v)) →
    (Pairwise fun i j => IndepFun (S i) (S j) (u.prod v)) →
    (∑ i, ∫ w, S i w ∂u.prod v) + n * testMargin < n * power →
    (∑ i, variance (S i) (u.prod v)) ≤ n * V →
    EnergyTail u v power (trialBound n V) := by
  intro S hS hind hgap hv
  have ht := mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) testMargin_pos
  have hg := lt_trans (lt_add_of_pos_right _ ht) hgap
  exact (sumOverload (u.prod v) S hS hind hg).trans
    (varianceBound_of_gap hn (Finset.sum_nonneg fun _ _ => variance_nonneg _ _) hv
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hgap.le)))

theorem EnergyTail.mono {u v : Measure (Word n)} {power δ ε : ℝ}
    (h : EnergyTail u v power δ) (hδε : δ ≤ ε) : EnergyTail u v power ε :=
  le_trans h hδε

theorem StageTail.mono {ν : Measure (Sent n)} {π : Measure (Word n)}
    {obs input : Sent n → Word n} {r δ ε : ℝ}
    (h : StageTail ν π obs input r δ) (hδε : δ ≤ ε) : StageTail ν π obs input r ε := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.trans hδε⟩

end
end Noiseberg.Coding
