import InfoTheory.Problems.GaussianInterferenceChannel

/-! A pointwise affine certificate suffices for the actual coded-sharing region.
All rates here use bits, as in the pinned problem. -/
namespace Noiseberg

open InfoTheory InfoTheory.Problems.GaussianInterferenceChannel

noncomputable section

def cBits (s : ℝ) : ℝ := 1 / 2 * log2 (1 + s)

def rowS (a b c u d v : ℝ) : ℝ :=
  cBits ((c + u + a ^ 2 * d) / (1 + a ^ 2 * v)) + cBits (v / (1 + b ^ 2 * u))

def rowT (a b c u d v : ℝ) : ℝ :=
  cBits (u / (1 + a ^ 2 * v)) + cBits ((d + v + b ^ 2 * c) / (1 + b ^ 2 * u))

def rowD (a b c u d v : ℝ) : ℝ :=
  cBits ((u + a ^ 2 * d) / (1 + a ^ 2 * v)) + cBits ((v + b ^ 2 * c) / (1 + b ^ 2 * u))

/-- All four layer powers are arbitrary nonnegative reals. In particular no
statewise restriction on total powers has been imposed. -/
def HasPlane (a b P Q G : ℝ) : Prop :=
  ∃ β η l k : ℝ, 0 ≤ β ∧ 0 ≤ η ∧ 0 ≤ l ∧ 0 ≤ k ∧
  ∀ c u d v : ℝ, 0 ≤ c → 0 ≤ u → 0 ≤ d → 0 ≤ v →
    rowS a b c u d v + β * rowT a b c u d v + η * rowD a b c u d v ≤
    (1 + β + η) * G + l * (c + u - P) + k * (d + v - Q)

theorem plane_bound {a b P Q G r s : ℝ} (h : HasPlane a b P Q G)
    (hr : InGaussianHKRegion a b P Q r s) : r + s ≤ G := by
  obtain ⟨β, η, l, k, hb, he, hl, hk, plane⟩ := h
  obtain ⟨_, _, m, w, c, u, d, v, hw, hsum, hpos, hp, hq, rows⟩ := hr
  let S := fun i => rowS a b (c i) (u i) (d i) (v i)
  let T := fun i => rowT a b (c i) (u i) (d i) (v i)
  let D := fun i => rowD a b (c i) (u i) (d i) (v i)
  have hs : r + s ≤ ∑ i, w i * S i := rows.2.2.1
  have ht : r + s ≤ ∑ i, w i * T i := rows.2.2.2.1
  have hd : r + s ≤ ∑ i, w i * D i := rows.2.2.2.2.1
  have charge :
      (∑ i, w i * S i) + β * (∑ i, w i * T i) + η * (∑ i, w i * D i) ≤
      (1 + β + η) * G + l * ((∑ i, w i * (c i + u i)) - P) +
        k * ((∑ i, w i * (d i + v i)) - Q) := by
    have H : (∑ i, (w i * S i + β * (w i * T i) + η * (w i * D i))) ≤
        ∑ i, (w i * ((1 + β + η) * G) +
          l * (w i * (c i + u i) - w i * P) +
          k * (w i * (d i + v i) - w i * Q)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := mul_le_mul_of_nonneg_left
        (plane (c i) (u i) (d i) (v i) (hpos i).1 (hpos i).2.1
          (hpos i).2.2.1 (hpos i).2.2.2) (hw i)
      dsimp only [S, T, D]
      linarith only [hi]
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum, one_mul] using H
  have bound := add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left ht hb))
      (mul_le_mul_of_nonneg_left hd he)
  apply le_of_mul_le_mul_left _ (show 0 < 1 + β + η by positivity)
  linarith only [bound.trans charge, mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hp),
    mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hq)]

theorem closed_bound {a b P Q G : ℝ} (h : HasPlane a b P Q G) :
    closure {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2} ⊆
      {p : ℝ × ℝ | p.1 + p.2 ≤ G} :=
  closure_minimal (fun _ hp => plane_bound h hp)
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

/-- Conditional reduction, with no assumption that the proposed HK region is achievable. -/
theorem refute_of_plane {a b P Q G r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < P) (hq : 0 < Q) (h : HasPlane a b P Q G)
    (code : InGaussianICAchievable a b P Q r s) (gain : G < r + s) :
    ¬ Statement := by
  intro claim
  have mem : (r,s) ∈ closure {p : ℝ × ℝ | InGaussianICAchievable a b P Q p.1 p.2} :=
    subset_closure (show (r,s) ∈ {p : ℝ × ℝ | InGaussianICAchievable a b P Q p.1 p.2} from code)
  rw [claim a b P Q ha hb hp hq] at mem
  exact gain.not_ge (closed_bound h mem)

end
end Noiseberg
