import Noiseberg.Schedule
import Noiseberg.Decoder
import Noiseberg.WordNoise

/-! Common upper bound for the eight finite-block error events. -/
namespace Noiseberg.Coding

open MeasureTheory
noncomputable section

def layerSize (n : ℕ) (r : ℝ) : ℕ := ⌈Real.exp (n * r)⌉₊

theorem layerSize_pos (n : ℕ) (r : ℝ) : 0 < layerSize n r :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

def trialBound (n : ℕ) (V : ℝ) : ℝ :=
  (n : ℝ) * V / (n * testMargin)^2 + Real.exp (-(n * testMargin))

/-- A single law on both users' books. The probability bound is uniform
over the full grids and each of the six stages. -/
def uniformTrial (n : ℕ) (a b p q δ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (A : Ω → Layers n (layerSize n rateC1) (layerSize n rateP1))
    (B : Ω → Layers n (layerSize n rateC2) (layerSize n rateP2))
    (d : Ω → Stages n (layerSize n rateC1) (layerSize n rateC2) (layerSize n rateP1))
    (e : Ω → Stages n (layerSize n rateC2) (layerSize n rateC1) (layerSize n rateP2)),
    (∀ i, μ.real {w | n * p < energy ((A w).raw i)} ≤ δ) ∧
    (∀ j, μ.real {w | n * q < energy ((B w).raw j)} ≤ δ) ∧
    (∀ i j k, (μ.prod (pairNoise n)).real (stageEvent a A B d i j Prod.fst k) ≤ δ) ∧
    (∀ i j k, (μ.prod (pairNoise n)).real (stageEvent b B A e j i Prod.snd k) ≤ δ)

theorem trialBound_of_gap {n : ℕ} (hn : 0 < n) {v V gap : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ n * V) (hg : n * testMargin ≤ gap) :
    v / gap^2 + Real.exp (-(n * testMargin)) ≤ trialBound n V := by
  have ht := mul_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr hn) testMargin_pos
  exact add_le_add (div_le_div₀ (hv.trans hv') hv' (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le hg 2)) le_rfl

theorem varianceBound_of_gap {n : ℕ} (hn : 0 < n) {v V gap : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ n * V) (hg : n * testMargin ≤ gap) :
    v / gap^2 ≤ trialBound n V :=
  (le_add_of_nonneg_right (Real.exp_pos _).le).trans (trialBound_of_gap hn hv hv' hg)

end
end Noiseberg.Coding
