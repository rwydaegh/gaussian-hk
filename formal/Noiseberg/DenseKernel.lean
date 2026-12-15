import Mathlib.Data.Rat.Defs

/-! Integer convolution with a shared denominator. All coefficient lists
start with the constant term. No rational reductions occur inside a power. -/

namespace Noiseberg.Dense

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

def power (c : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => mul c (power c k)

/-- Horner evaluation with consecutive odd multipliers. -/
def weighted : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: p, i => a + ((2 * i + 1 : ℕ) : ℤ) * weighted p (i + 1)

def moment (c : List ℤ) (d k : ℕ) : ℚ :=
  (weighted (power c k) 0 : ℚ) / (d ^ k : ℕ)

end Noiseberg.Dense
