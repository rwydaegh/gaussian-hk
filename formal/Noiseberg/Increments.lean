import Noiseberg.OutputPoly
import Noiseberg.OutputLogRows
import Noiseberg.Rates

namespace Noiseberg.States

def endpoint (f : Rx → ℕ → ℚ) (s : Phase) (r : Rx) (i : ℕ) : ℚ :=
  match rowIndex s r i with
  | none => 0
  | some j => f r j

theorem entropy_rows (s : Phase) (r : Rx) (i : ℕ) :
    gaussianEntropy2 (outputPoly s r i) ∈ Set.Icc
      (endpoint Dense.outputLo s r i : ℝ) (endpoint Dense.outputHi s r i : ℝ) := by
  unfold outputPoly endpoint
  cases h : rowIndex s r i with
  | none => simp [gaussianEntropy2]
  | some j => exact Dense.outputEntropyBound r j (rowIndex_le h)

noncomputable def increment (s : Phase) (r : Rx) (i : ℕ) : ℝ :=
  (Real.log (outputVar s r i) - Real.log (outputVar s r (i+1)) -
    gaussianEntropy2 (outputPoly s r i) + gaussianEntropy2 (outputPoly s r (i+1))) / 2

noncomputable def averageIncrement (r : Rx) (i : ℕ) : ℝ :=
  ∑ s : Phase, (mass s : ℝ) * increment s r i

def incFloor (s : Phase) (r : Rx) (i : ℕ) : ℚ :=
  (outputLogFloor s r i - endpoint Dense.outputHi s r i +
    endpoint Dense.outputLo s r (i+1)) / 2

def avgFloor (r : Rx) (i : ℕ) : ℚ :=
  mass .base * incFloor .base r i + mass .E * incFloor .E r i + mass .R * incFloor .R r i

theorem avg_lower (r : Rx) (i : ℕ) (hi : i < 3) :
    (avgFloor r i : ℝ) ≤ averageIncrement r i := by
  have aux (s : Phase) : (mass s : ℝ) * (incFloor s r i : ℝ) ≤
      (mass s : ℝ) * increment s r i := by
    apply mul_le_mul_of_nonneg_left _ (mass_pos_real s).le
    unfold incFloor increment
    push_cast
    exact div_le_div_of_nonneg_right (add_le_add (sub_le_sub (outputLog_lower s r i hi)
      (entropy_rows s r i).2) (entropy_rows s r (i+1)).1) (by norm_num)
  rw [averageIncrement, sum_phase, avgFloor]
  push_cast
  exact add_le_add (add_le_add (aux .base) (aux .E)) (aux .R)

theorem certified_increments : ReceiverBounds
    (averageIncrement .one 0) (averageIncrement .one 1) (averageIncrement .one 2)
    (averageIncrement .two 0) (averageIncrement .two 1) (averageIncrement .two 2) := by
  constructor
  · have h : (36404127435019340165 / 10^21 : ℚ) ≤ avgFloor .one 0 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .one 0 (by decide))
  · have h : (12260636876075930292 / 10^21 : ℚ) ≤ avgFloor .one 1 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .one 1 (by decide))
  · have h : (6478180794313362498811 / 10^21 : ℚ) ≤ avgFloor .one 2 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .one 2 (by decide))
  · have h : (12260636876076141785 / 10^21 : ℚ) ≤ avgFloor .two 0 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .two 0 (by decide))
  · have h : (36404127435019128822 / 10^21 : ℚ) ≤ avgFloor .two 1 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .two 1 (by decide))
  · have h : (53924815539387716814 / 10^21 : ℚ) ≤ avgFloor .two 2 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .two 2 (by decide))

end Noiseberg.States
#print axioms Noiseberg.States.certified_increments
