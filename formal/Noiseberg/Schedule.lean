import Noiseberg.Selection
import Noiseberg.Rates
import Noiseberg.States

/-!
A fixed period for the rational three-state witness. All lengths are allowed.
The two margins in the score estimates have separate uses. The first is added
to the decoding threshold and the second separates that threshold from the mean.
-/

namespace Noiseberg.Coding

open Filter Topology
noncomputable section

def periodLength : ℕ := 10^40

def activeFraction : ℝ := 1 - 1 / 10^20

def testMargin : ℝ := 1 / 10^19

theorem periodLength_pos : 0 < periodLength := by norm_num [periodLength]
theorem activeFraction_pos : 0 < activeFraction := by norm_num [activeFraction]
theorem activeFraction_lt : activeFraction < 1 := by norm_num [activeFraction]
theorem testMargin_pos : 0 < testMargin := by norm_num [testMargin]

/-- Whole periods only. The remaining symbols are zero. -/
def periodCount (n : ℕ) : ℕ := ⌊(activeFraction / periodLength) * n⌋₊

def activeCount (n : ℕ) : ℕ := periodLength * periodCount n

def activeShare (n : ℕ) : ℝ := (activeCount n : ℝ) / n

def idleCount (n : ℕ) : ℕ := n - activeCount n

theorem activeCount_bound (n : ℕ) : (activeCount n : ℝ) ≤ activeFraction * n := by
  have hD : (0 : ℝ) < periodLength := Nat.cast_pos.mpr periodLength_pos
  have ha := activeFraction_pos
  rw [activeCount, Nat.cast_mul]
  calc
    _ ≤ (periodLength : ℝ) * (activeFraction / periodLength * n) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hD.le
    _ = activeFraction * n := by rw [← mul_assoc, mul_div_cancel₀ _ hD.ne']

theorem activeCount_le (n : ℕ) : activeCount n ≤ n := by
  have h : (activeCount n : ℝ) ≤ (n : ℝ) :=
    (activeCount_bound n).trans (mul_le_of_le_one_left (by positivity) activeFraction_lt.le)
  exact_mod_cast h

theorem periodCount_tendsto : Tendsto periodCount atTop atTop :=
  tendsto_nat_floor_mul_atTop _
    (div_pos activeFraction_pos (Nat.cast_pos.mpr periodLength_pos))

theorem activeShare_tendsto : Tendsto activeShare atTop (𝓝 activeFraction) := by
  have hD : (0 : ℝ) < periodLength := Nat.cast_pos.mpr periodLength_pos
  have h := ((tendsto_nat_floor_mul_div_atTop (div_pos activeFraction_pos hD).le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (periodLength : ℝ)
  have he : (periodLength : ℝ) * (activeFraction / periodLength) = activeFraction :=
    mul_div_cancel₀ _ hD.ne'
  unfold activeShare
  simpa only [activeCount, periodCount, Nat.cast_mul, Function.comp_def,
    he, mul_div_assoc] using h

/-- A common positive gap at each of the six successive decoding tests. -/
structure ScoreSlack (a c11 c21 p1 c22 c12 p2 : ℝ) : Prop where
  own1 : rateC1 + testMargin + testMargin < a * c11
  other1 : rateC2 + testMargin + testMargin < a * c21
  private1 : rateP1 + testMargin + testMargin < a * p1
  own2 : rateC2 + testMargin + testMargin < a * c22
  other2 : rateC1 + testMargin + testMargin < a * c12
  private2 : rateP2 + testMargin + testMargin < a * p2

variable {c11 c21 p1 c22 c12 p2 : ℝ}

/-- The exact endpoint checks use a factor strictly below one. -/
theorem scoreSlack_limit (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    ScoreSlack activeFraction c11 c21 p1 c22 c12 p2 := by
  have ha := activeFraction_pos.le
  refine ⟨lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.own1 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.other1 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.private1 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.own2 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.other2 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.private2 ha)⟩
  all_goals norm_num [activeFraction, testMargin, rateC1, rateC2, rateP1, rateP2]

/-- One eventual bound works for all six tests and every blocklength
beyond it, including lengths strictly between multiples of the period. -/
theorem scoreSlack_eventually (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    ∀ᶠ n in atTop, ScoreSlack (activeShare n) c11 c21 p1 c22 c12 p2 := by
  have hs := scoreSlack_limit h
  filter_upwards [(activeShare_tendsto.mul_const c11).eventually (lt_mem_nhds hs.own1),
    (activeShare_tendsto.mul_const c21).eventually (lt_mem_nhds hs.other1),
    (activeShare_tendsto.mul_const p1).eventually (lt_mem_nhds hs.private1),
    (activeShare_tendsto.mul_const c22).eventually (lt_mem_nhds hs.own2),
    (activeShare_tendsto.mul_const c12).eventually (lt_mem_nhds hs.other2),
    (activeShare_tendsto.mul_const p2).eventually (lt_mem_nhds hs.private2)]
    with n h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

open Noiseberg.States

/-- Counts in one period. The last two numerators are the two exact
decimal fractions in the input table, with common denominator 10^40. -/
def phaseMultiplicity : Phase → ℕ
  | .base => 9823200043233718081382506785032745515986
  | .E => 43597464610257318065807872107857223782
  | .R => 133202492156024600551685342859397260232

theorem phaseMultiplicity_real (s : Phase) :
    (phaseMultiplicity s : ℝ) = periodLength * (mass s : ℝ) := by
  cases s <;> norm_num [phaseMultiplicity, periodLength, mass, w, y, z]

theorem phaseMultiplicity_sum : ∑ s, phaseMultiplicity s = periodLength := by
  have he : (Finset.univ : Finset Phase) = {.base, .E, .R} := by
    ext s
    cases s <;> simp
  rw [he]
  norm_num [phaseMultiplicity, periodLength]

abbrev PeriodSlot := Σ s : Phase, Fin (phaseMultiplicity s)

abbrev ScheduleSlot (n : ℕ) := (Fin (periodCount n) × PeriodSlot) ⊕ Fin (idleCount n)

theorem card_scheduleSlot (n : ℕ) : Fintype.card (ScheduleSlot n) = n := by
  simp only [ScheduleSlot, PeriodSlot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, phaseMultiplicity_sum]
  rw [Nat.mul_comm]
  exact Nat.add_sub_of_le (activeCount_le n)

/-- An ordering of the block positions. No expansion of the period is needed. -/
def slotEquiv (n : ℕ) : Fin n ≃ ScheduleSlot n :=
  Fintype.equivOfCardEq ((Fintype.card_fin n).trans (card_scheduleSlot n).symm)

def slotPhase {n : ℕ} : ScheduleSlot n → Option Phase
  | .inl (_, ⟨s, _⟩) => some s
  | .inr _ => none

def phaseAt {n : ℕ} (i : Fin n) : Option Phase := slotPhase (slotEquiv n i)

/-- The statistic is zero on idle positions. -/
def phaseValue (g : Phase → ℝ) : Option Phase → ℝ
  | some s => g s
  | none => 0

def phaseMean (g : Phase → ℝ) : ℝ := ∑ s, (mass s : ℝ) * g s

def blockMean (g : Phase → ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin n, phaseValue g (phaseAt i)) / n

/-- Exact sum over the actual Fin n positions, for every phase statistic.
An indicator gives the count of any one state. -/
theorem scheduled_sum (g : Phase → ℝ) (n : ℕ) :
    (∑ i : Fin n, phaseValue g (phaseAt i)) = activeCount n * phaseMean g := by
  let val : ScheduleSlot n → ℝ := fun t => phaseValue g (slotPhase t)
  change (∑ i : Fin n, val (slotEquiv n i)) = _
  rw [(slotEquiv n).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [val, slotPhase, phaseValue, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero,
    phaseMultiplicity_real, activeCount, Nat.cast_mul, phaseMean]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem blockMean_eq (g : Phase → ℝ) (n : ℕ) :
    blockMean g n = activeShare n * phaseMean g := by
  rw [blockMean, scheduled_sum, activeShare, div_mul_eq_mul_div]

/-- Mean score, energy or any other additive phase statistic per block use. -/
theorem blockMean_tendsto (g : Phase → ℝ) :
    Tendsto (blockMean g) atTop (𝓝 (activeFraction * phaseMean g)) := by
  rw [show blockMean g = fun n => activeShare n * phaseMean g from funext (blockMean_eq g)]
  exact activeShare_tendsto.mul_const _

/-- Integer counts of each phase on the length-n grid. -/
theorem scheduled_count (n : ℕ) (s : Phase) :
    (Finset.univ.filter (fun i : Fin n => phaseAt i = some s)).card =
      periodCount n * phaseMultiplicity s := by
  let g : Phase → ℝ := fun t => if t = s then 1 else 0
  have he (i : Fin n) : phaseValue g (phaseAt i) = if phaseAt i = some s then 1 else 0 := by
    cases phaseAt i <;> simp [g, phaseValue]
  have hm : phaseMean g = (mass s : ℝ) := by simp [phaseMean, g]
  have h := scheduled_sum g n
  simp_rw [he] at h
  rw [hm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h, Nat.cast_mul, phaseMultiplicity_real, activeCount, Nat.cast_mul]
  ring

/-- Turn any one of the six per-use margins into a bound on the actual
score sum. The two terms on the left are threshold and extra gap. -/
theorem scheduled_score_gap {g : Phase → ℝ} {r : ℝ} {n : ℕ} (hn : 0 < n)
    (h : r + testMargin + testMargin < activeShare n * phaseMean g) :
    (n : ℝ) * (r + testMargin) + n * testMargin < ∑ i : Fin n, phaseValue g (phaseAt i) := by
  rw [← blockMean_eq, blockMean, lt_div_iff₀ (Nat.cast_pos.mpr hn)] at h
  linarith only [h]

def phasePower (r : Rx) (s : Phase) : ℝ := power s r

theorem phasePower_mean (r : Rx) : phaseMean (phasePower r) = (budget r : ℝ) :=
  power_sum_real r

theorem blockPower_tendsto (r : Rx) :
    Tendsto (blockMean (phasePower r)) atTop (𝓝 (activeFraction * (budget r : ℝ))) := by
  simpa only [phasePower_mean] using blockMean_tendsto (phasePower r)

/-- Energy slack is already available in the mean at every positive length. -/
theorem scheduled_power_gap (r : Rx) {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, phaseValue (phasePower r) (phaseAt i)) + n * testMargin <
      (n : ℝ) * (budget r : ℝ) := by
  have hs : activeFraction * (budget r : ℝ) + testMargin < (budget r : ℝ) := by
    cases r <;> norm_num [activeFraction, testMargin, budget]
  rw [scheduled_sum, phasePower_mean]
  linarith only [mul_le_mul_of_nonneg_right (activeCount_bound n) (budget_pos_real r).le,
    mul_lt_mul_of_pos_left hs (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)]

/-- Same schedule for all six decoding tests and both power constraints. -/
theorem schedule_eventually (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    ∀ᶠ n in atTop, 0 < n ∧ ScoreSlack (activeShare n) c11 c21 p1 c22 c12 p2 ∧
      ∀ r : Rx, blockMean (phasePower r) n + testMargin < (budget r : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, scoreSlack_eventually h] with n hn hs
  refine ⟨hn, hs, fun r => ?_⟩
  rw [blockMean, ← lt_sub_iff_add_lt, div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [scheduled_power_gap r hn]

end
end Noiseberg.Coding
