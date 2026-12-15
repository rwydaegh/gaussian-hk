import Noiseberg.Metric
import Noiseberg.ScoreLift

namespace Noiseberg.Coding
open MeasureTheory States
noncomputable section

theorem trial_mono {u v : ℝ} (n : ℕ) (h : u ≤ v) : trialBound n u ≤ trialBound n v :=
  add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (sq_nonneg _)) le_rfl

theorem combine_tests (a : ℝ)
    (hs : ∀ r k s, MetricExists a r k (some s))
    (U : Rx → ℝ)
    (he : ∀ r n, 0 < n → EnergyTail (commonWordLaw r n) (privateWordLaw r n)
      (budget r) (trialBound n (U r))) :
    ∃ V : ℝ, ∀ n, HasMargins n →
      TrialTails (commonWordLaw .one n) (privateWordLaw .one n)
        (commonWordLaw .two n) (privateWordLaw .two n) a a 512000 6400 (trialBound n V) := by
  have hm (r : Rx) (k : Fin 3) (s : Option Phase) : MetricExists a r k s := by
    cases s with
    | none => exact idle_exists a r k
    | some s => exact hs r k s
  have h (r : Rx) (k : Fin 3) := stageTail_lift r k
    (fun s => physicalInputLaw s r (idx k)) (physicalObs a r k.val)
    (physicalInput r (idx k)) (hm r k)
  choose W hw using h
  obtain ⟨V, hV⟩ := (Set.finite_range (fun j : Rx × Fin 3 => W j.1 j.2)).bddAbove
  refine ⟨max V (max (U .one) (U .two)), fun n hn => ?_⟩
  have H (r : Rx) (k : Fin 3) := ((hw r k).2 n hn).mono
    (trial_mono n ((show W r k ≤ V from hV ⟨(r,k), rfl⟩).trans
      (le_max_left V (max (U .one) (U .two)))))
  constructor
  · have hh := (he .one n hn.1).mono (trial_mono n ((le_max_left _ (U .two)).trans (le_max_right V _)))
    simpa only [budget, Rat.cast_ofNat] using hh
  · have hh := (he .two n hn.1).mono (trial_mono n ((le_max_right (U .one) _).trans (le_max_right V _)))
    simpa only [budget, Rat.cast_ofNat] using hh
  · exact H .one 0
  · exact H .one 1
  · exact H .one 2
  · exact H .two 0
  · exact H .two 1
  · exact H .two 2

end
end Noiseberg.Coding
