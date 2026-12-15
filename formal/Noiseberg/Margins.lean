import Noiseberg.Increments
import Noiseberg.AsymptoticAchievable

namespace Noiseberg.Coding
open Noiseberg.States Filter
noncomputable section

def targetRate (r : Rx) (k : Fin 3) : ℝ :=
  match r, k with
  | .one, 0 => rateC1
  | .one, 1 => rateC2
  | .one, _ => rateP1
  | .two, 0 => rateC2
  | .two, 1 => rateC1
  | .two, _ => rateP2

def scoreMean (r : Rx) (k : Fin 3) (s : Option Phase) : ℝ :=
  phaseValue (fun t => increment t r k.val) s

def HasMargins (n : ℕ) : Prop :=
  0 < n ∧ ∀ (r : Rx) (k : Fin 3),
    (n : ℝ) * (targetRate r k + testMargin) + n * testMargin <
      ∑ i : Fin n, scoreMean r k (phaseAt i)

theorem eventually_margins : ∀ᶠ n in atTop, HasMargins n := by
  filter_upwards [schedule_eventually certified_increments] with n H
  refine ⟨H.1, fun r k => scheduled_score_gap (g := fun s => increment s r k.val) H.1 ?_⟩
  have hs := H.2.1
  cases r <;> fin_cases k
  · exact hs.own1
  · exact hs.other1
  · exact hs.private1
  · exact hs.own2
  · exact hs.other2
  · exact hs.private2

end
end Noiseberg.Coding
#print axioms Noiseberg.Coding.eventually_margins
