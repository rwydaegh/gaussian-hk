import Noiseberg.Trials
import Noiseberg.Gaussian
import Noiseberg.RationalEntropy
import Noiseberg.Packing
import Noiseberg.Idle
import Noiseberg.ChannelTrial
import Noiseberg.OutputMGF
import Noiseberg.LogDensity
import Noiseberg.SumLaw
import Noiseberg.InputLaw

/-! Conditional bridge to the frozen, operational problem. -/
namespace Noiseberg

open InfoTheory.Problems.GaussianInterferenceChannel

noncomputable section

def cross : ℝ := Real.sqrt (1 / 2)
def firstBits : ℝ := (rateC1 + rateP1) / Real.log 2
def secondBits : ℝ := (rateC2 + rateP2) / Real.log 2

theorem cross_sq : cross ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

/-- The remaining hypothesis requires actual block codes at these exact rates. -/
theorem finite_reduction
    (lower : InGaussianICAchievable cross cross 512000 6400 firstBits secondBits) :
    ¬ Statement := by
  have hc : 0 ≤ cross := Real.sqrt_nonneg _
  refine refute_of_plane hc hc (by norm_num) (by norm_num) (gaussian_plane cross_sq cross_sq) lower ?_
  exact sender_rates_bits

end
end Noiseberg

#print axioms Noiseberg.finite_reduction

/-- The eight estimates need only hold at lengths with the certified margins. -/
theorem Noiseberg.refute_of_trials {V : ℝ}
    (h : ∀ n, Noiseberg.Coding.HasMargins n →
      Noiseberg.Coding.uniformTrial n Noiseberg.cross Noiseberg.cross
        512000 6400 (Noiseberg.Coding.trialBound n V)) :
    ¬ InfoTheory.Problems.GaussianInterferenceChannel.Statement := by
  apply Noiseberg.finite_reduction
  exact Noiseberg.Coding.achievable_of_trials (V := V) (by norm_num) (by norm_num)
    (Noiseberg.Coding.eventually_margins.mono h)

#print axioms Noiseberg.refute_of_trials

/-- The actual code construction at the exact finite rates. -/
theorem Noiseberg.operational :
    InfoTheory.Problems.GaussianInterferenceChannel.InGaussianICAchievable
      Noiseberg.cross Noiseberg.cross 512000 6400 Noiseberg.firstBits Noiseberg.secondBits := by
  obtain ⟨V, h⟩ := Noiseberg.Coding.trials Noiseberg.cross Noiseberg.cross_sq
  exact Noiseberg.Coding.achievable_of_trials (V := V) (by norm_num) (by norm_num)
    (Noiseberg.Coding.eventually_margins.mono h)

/-- The pinned two-sided Gaussian Han–Kobayashi equality is false. -/
theorem Noiseberg.disproof :
    ¬ InfoTheory.Problems.GaussianInterferenceChannel.Statement :=
  Noiseberg.finite_reduction Noiseberg.operational

#print axioms Noiseberg.operational
#print axioms Noiseberg.disproof
