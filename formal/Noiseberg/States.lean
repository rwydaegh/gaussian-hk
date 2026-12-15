import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

/-! Exact three-phase schedule from Sprint 71. Each layer stores its variance and
fourth Hermite coefficient. A zero variance denotes a silent layer. -/

namespace Noiseberg.States

inductive Phase | base | E | R deriving DecidableEq
inductive Rx | one | two deriving DecidableEq

instance : Fintype Phase := ⟨{.base, .E, .R}, by intro s; cases s <;> simp⟩
instance : Fintype Rx := ⟨{.one, .two}, by intro r; cases r <;> simp⟩

def e : ℚ := 510028462120150740543597880022773672652 / 10^33
def f : ℚ := 799708985384229776785787965434941543943 / 10^35
def u : ℚ := 171137314892799905358194364272154229508 / 10^34
def l : ℚ := 50476756167764332259437286123829426455 / 10^32
def m : ℚ := 122811389575199716006791810054432273421 / 10^34
def v : ℚ := 328250806673639413931647131446062556323 / 10^35
def z : ℚ := 43597464610257318065807872107857223782 / 10^40
def y : ℚ := 133202492156024600551685342859397260232 / 10^40
def a : ℚ := 15 / 10^5
def m1 : ℚ := 373 / 10^5
def m2 : ℚ := -92 / 10^1
def w : ℚ := 1 - y - z
def p : ℚ := (512000 - z * e - y * l) / w
def q : ℚ := (6400 - z * f - y * m) / w

def mass : Phase → ℚ
  | .base => w
  | .E => z
  | .R => y

def budget : Rx → ℚ
  | .one => 512000
  | .two => 6400

def common : Phase → Rx → ℚ × ℚ
  | .base, .one => (0, 0)
  | .base, .two => (q, 0)
  | .E, .one => (e - u, a * m1)
  | .E, .two => (f, a * m2)
  | .R, .one => (l, 0)
  | .R, .two => (m - v, 0)

def privateLayer : Phase → Rx → ℚ × ℚ
  | .base, .one => (p, 0)
  | .E, .one => (u, a)
  | .R, .two => (v, 0)
  | _, _ => (0, 0)

def power (s : Phase) (r : Rx) : ℚ := (common s r).1 + (privateLayer s r).1

def other : Rx → Rx
  | .one => .two
  | .two => .one

def cross (t : ℚ × ℚ) : ℚ × ℚ := (t.1 / 2, t.2)

/-- The last layer stays undecoded. Drop decoded slots before removing silent layers. -/
def levels (s : Phase) (r : Rx) : List (ℚ × ℚ) :=
  [common s r, cross (common s (other r)), privateLayer s r, cross (privateLayer s (other r))]

def terms (s : Phase) (r : Rx) (k : ℕ) : List (ℚ × ℚ) :=
  ((levels s r).drop k).filter (fun t => t.1 != 0)

def outputVar (s : Phase) (r : Rx) (k : ℕ) : ℚ := 1 + ((terms s r k).map Prod.fst).sum

theorem terms_ge_four (s : Phase) (r : Rx) (k : ℕ) (hk : 4 ≤ k) : terms s r k = [] := by
  unfold terms
  rw [List.drop_eq_nil_of_le (show (levels s r).length ≤ k from hk)]
  rfl

theorem sum_phase {M : Type*} [AddCommMonoid M] (g : Phase → M) :
    ∑ s, g s = g .base + g .E + g .R := by
  rw [show (Finset.univ : Finset Phase) = {.base, .E, .R} from rfl]
  simp [add_assoc]

theorem mass_pos (s : Phase) : 0 < mass s := by cases s <;> decide +kernel

theorem budget_pos (r : Rx) : 0 < budget r := by cases r <;> decide +kernel

theorem layer_nonneg (s : Phase) (r : Rx) :
    0 ≤ (common s r).1 ∧ 0 ≤ (privateLayer s r).1 := by
  cases s <;> cases r <;> decide +kernel

theorem power_pos (s : Phase) (r : Rx) : 0 < power s r := by
  cases s <;> cases r <;> decide +kernel

theorem mass_sum : ∑ s, mass s = 1 := by
  rw [sum_phase]
  decide +kernel

theorem power_sum (r : Rx) : ∑ s, mass s * power s r = budget r := by
  rw [sum_phase]
  cases r <;> decide +kernel

theorem mass_pos_real (s : Phase) : 0 < (mass s : ℝ) := by exact_mod_cast mass_pos s

theorem budget_pos_real (r : Rx) : 0 < (budget r : ℝ) := by exact_mod_cast budget_pos r

theorem power_pos_real (s : Phase) (r : Rx) : 0 < (power s r : ℝ) := by
  exact_mod_cast power_pos s r

theorem mass_sum_real : ∑ s, (mass s : ℝ) = 1 := by
  rw [← Rat.cast_sum, mass_sum, Rat.cast_one]

theorem power_sum_real (r : Rx) : ∑ s, (mass s : ℝ) * (power s r : ℝ) = (budget r : ℝ) := by
  simp only [← Rat.cast_mul, ← Rat.cast_sum, power_sum]

private theorem filter_silent (ts : List (ℚ × ℚ)) :
    ((ts.filter (fun t => t.1 != 0)).map Prod.fst).sum = (ts.map Prod.fst).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1 = 0 <;> simp [h, ih]

theorem outputVar_eq (s : Phase) (r : Rx) (k : ℕ) :
    outputVar s r k = 1 + (((levels s r).drop k).map Prod.fst).sum := by
  rw [outputVar, terms, filter_silent]

theorem outputVar_zero (s : Phase) (r : Rx) :
    outputVar s r 0 = 1 + power s r + power s (other r) / 2 := by
  simp [outputVar_eq, levels, power, cross]
  ring

theorem outputVar_one (s : Phase) (r : Rx) :
    outputVar s r 1 = 1 + (privateLayer s r).1 + power s (other r) / 2 := by
  simp [outputVar_eq, levels, power, cross]
  ring

theorem outputVar_two (s : Phase) (r : Rx) :
    outputVar s r 2 = 1 + (privateLayer s r).1 + (privateLayer s (other r)).1 / 2 := by
  simp [outputVar_eq, levels, cross, add_assoc]

theorem outputVar_three (s : Phase) (r : Rx) :
    outputVar s r 3 = 1 + (privateLayer s (other r)).1 / 2 := by
  simp [outputVar_eq, levels, cross]

theorem outputVar_ge_one (s : Phase) (r : Rx) (k : ℕ) : 1 ≤ outputVar s r k := by
  have hp := (power_pos s r).le
  have hq := (power_pos s (other r)).le
  have hx := (layer_nonneg s r).2
  have hy := (layer_nonneg s (other r)).2
  match k with
  | 0 => rw [outputVar_zero, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hp (div_nonneg hq zero_le_two))
  | 1 => rw [outputVar_one, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hx (div_nonneg hq zero_le_two))
  | 2 => rw [outputVar_two, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hx (div_nonneg hy zero_le_two))
  | 3 => rw [outputVar_three]; exact le_add_of_nonneg_right (div_nonneg hy zero_le_two)
  | j + 4 => simp [outputVar, terms_ge_four s r (j + 4) (Nat.le_add_left _ _)]

theorem outputVar_pos (s : Phase) (r : Rx) (k : ℕ) : 0 < outputVar s r k :=
  lt_of_lt_of_le zero_lt_one (outputVar_ge_one s r k)

theorem outputVar_pos_real (s : Phase) (r : Rx) (k : ℕ) : 0 < (outputVar s r k : ℝ) := by
  exact_mod_cast outputVar_pos s r k

theorem terms_pos (s : Phase) (r : Rx) (k : ℕ) {t : ℚ × ℚ} (ht : t ∈ terms s r k) :
    0 < t.1 := by
  obtain ⟨h, hn⟩ := List.mem_filter.mp ht
  have hm := List.mem_of_mem_drop h
  have hne : t.1 ≠ 0 := by simpa using hn
  apply lt_of_le_of_ne _ hne.symm
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (layer_nonneg s r).1
  · exact div_nonneg (layer_nonneg s (other r)).1 zero_le_two
  · exact (layer_nonneg s r).2
  · exact div_nonneg (layer_nonneg s (other r)).2 zero_le_two

end Noiseberg.States
