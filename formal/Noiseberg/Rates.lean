import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
Exact finite-rate arithmetic for Sprint 71. All quantities are ordinary nats per use.
The entropy estimates, the Gaussian optimization and the coding theorem enter as
explicit hypotheses. This file checks the choice of rates and the comparison.
-/

namespace Noiseberg

noncomputable section

def rateC1 : ℝ := 36404127435019128 / 10^18
def rateC2 : ℝ := 12260636876075930 / 10^18
def rateP1 : ℝ := 6478180794313362498 / 10^18
def rateP2 : ℝ := 53924815539387716 / 10^18
def rateSum : ℝ := rateC1 + rateC2 + rateP1 + rateP2

/-- Upper endpoint from bit71, including the allowance on the priced objective. -/
def gaussianCeiling : ℝ := 6580770374163840351 / 10^18

/-- Sharper endpoint from the separate roots71 calculation. -/
def rootsCeiling : ℝ := 6580770374163840350500925574746998226 / 10^36

def rateGap : ℝ := 492 / 10^17

theorem rates_pos : 0 < rateC1 ∧ 0 < rateC2 ∧ 0 < rateP1 ∧ 0 < rateP2 := by
  norm_num [rateC1, rateC2, rateP1, rateP2]

theorem rateSum_eq : rateSum = 6580770374163845272 / 10^18 := by
  norm_num [rateSum, rateC1, rateC2, rateP1, rateP2]

theorem rootsCeiling_lt : rootsCeiling < gaussianCeiling := by
  norm_num [rootsCeiling, gaussianCeiling]

theorem rateGap_pos : 0 < rateGap := by
  norm_num [rateGap]

theorem rateSum_slack : rateSum - (gaussianCeiling + rateGap) = 1 / 10^18 := by
  rw [rateSum_eq]
  norm_num [gaussianCeiling, rateGap]

theorem rateSum_gt : gaussianCeiling + rateGap < rateSum := by
  rw [← sub_pos, rateSum_slack]
  norm_num

theorem rate_separation {G C : ℝ} (hG : G ≤ gaussianCeiling) (hC : rateSum ≤ C) :
    G + rateGap < C :=
  lt_of_le_of_lt (add_le_add hG (le_refl rateGap)) (rateSum_gt.trans_le hC)

/-- Receiver order in bit71/audit.py is own common, other common, own private.
The first index denotes the sender and the second denotes the receiver.
Each lower endpoint is rounded down to 21 decimal places before comparison. -/
structure ReceiverBounds (c11 c21 p1 c22 c12 p2 : ℝ) : Prop where
  own1 : 36404127435019340165 / 10^21 ≤ c11
  other1 : 12260636876075930292 / 10^21 ≤ c21
  private1 : 6478180794313362498811 / 10^21 ≤ p1
  own2 : 12260636876076141785 / 10^21 ≤ c22
  other2 : 36404127435019128822 / 10^21 ≤ c12
  private2 : 53924815539387716814 / 10^21 ≤ p2

variable {c11 c21 p1 c22 c12 p2 : ℝ}

theorem ReceiverBounds.strict (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    rateC1 < min c11 c12 ∧ rateC2 < min c21 c22 ∧ rateP1 < p1 ∧ rateP2 < p2 := by
  refine ⟨lt_min (lt_of_lt_of_le ?_ h.own1) (lt_of_lt_of_le ?_ h.other2),
    lt_min (lt_of_lt_of_le ?_ h.other1) (lt_of_lt_of_le ?_ h.own2),
    lt_of_lt_of_le ?_ h.private1, lt_of_lt_of_le ?_ h.private2⟩
  all_goals norm_num [rateC1, rateC2, rateP1, rateP2]

/-- Before rounding the four rates, the two minima retain the larger margin. -/
theorem ReceiverBounds.minima (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    rootsCeiling + 49242 / 10^19 < min c11 c12 + min c21 c22 + p1 + p2 := by
  have hc1 : 36404127435019128822 / 10^21 ≤ min c11 c12 :=
    le_min (le_trans (by norm_num) h.own1) h.other2
  have hc2 : 12260636876075930292 / 10^21 ≤ min c21 c22 :=
    le_min h.other1 (le_trans (by norm_num) h.own2)
  apply lt_of_lt_of_le _ (add_le_add (add_le_add (add_le_add hc1 hc2) h.private1) h.private2)
  norm_num [rootsCeiling]

/-- Supply the coding implication for the two common and two private layers. -/
theorem ReceiverBounds.separation (h : ReceiverBounds c11 c21 p1 c22 c12 p2)
    {G C : ℝ} (hG : G ≤ gaussianCeiling)
    (coding : ∀ a b x y : ℝ, 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y →
      a < min c11 c12 ∧ b < min c21 c22 ∧ x < p1 ∧ y < p2 → a + b + x + y ≤ C) :
    G + rateGap < C :=
  rate_separation hG (coding _ _ _ _ rates_pos h.strict)

theorem rate_separation_bits {G C : ℝ} (hG : G ≤ gaussianCeiling) (hC : rateSum ≤ C) :
    G / Real.log 2 + rateGap / Real.log 2 < C / Real.log 2 := by
  rw [← add_div]
  exact (div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (rate_separation hG hC)

/-- Group layers by sender and convert to the bit units of the region statement. -/
theorem sender_rates_bits :
    gaussianCeiling / Real.log 2 <
      (rateC1 + rateP1) / Real.log 2 + (rateC2 + rateP2) / Real.log 2 := by
  rw [← add_div, add_add_add_comm rateC1 rateP1 rateC2 rateP2]
  exact (div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (by simpa only [rateSum, add_assoc] using
      (lt_trans (lt_add_of_pos_right gaussianCeiling rateGap_pos) rateSum_gt))

end
end Noiseberg
