import Noiseberg.Asymptotic
import InfoTheory.Problems.GaussianInterferenceChannel

/-!
Pass from one common random-book experiment at each sufficiently large
blocklength to the pinned operational statement. The two complete decoding
grids may contain unused points. The pinned message sets embed in those grids.
-/

namespace Noiseberg.Coding

open Filter Topology MeasureTheory
open InfoTheory.Problems.GaussianInterferenceChannel

noncomputable section

/-- Linear variance and a linear gap give a term of order 1/n. The rival
term decays exponentially. The constant V is fixed across blocklengths. -/
theorem trialBound_tendsto (V : ℝ) :
    Tendsto (fun n => trialBound n V) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hv : Tendsto (fun n : ℕ => V / testMargin^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have he : Tendsto (fun n : ℕ => Real.exp (-(n * testMargin))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.atTop_mul_const testMargin_pos)
  have h := hv.add he
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have ht := testMargin_pos
  unfold trialBound
  congr 1
  field_simp

theorem trialBound_eventually (V : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, trialBound n V ≤ ε / 8 :=
  (trialBound_tendsto V).eventually (Iic_mem_nhds (by positivity : 0 < ε / 8))

/-- The pinned definition takes the floor in bits after combining the two
rates of a sender. Each individual layer uses a ceiling in nats. -/
def messageCount (n : ℕ) (c p : ℝ) : ℕ :=
  Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * ((c + p) / Real.log 2))⌋₊

instance messageCount_neZero (n : ℕ) (c p : ℝ) : NeZero (messageCount n c p) :=
  ⟨(show 0 < messageCount n c p from Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)).ne'⟩

theorem messageGrid (n : ℕ) (c p : ℝ) :
    Nonempty (Fin (messageCount n c p) ↪ Grid (layerSize n c) (layerSize n p)) :=
  gridEmbedding n c p

/-- One deterministic code obtained from the two power bounds and the six
stage bounds. The choice of injections precedes the choice of a good book. -/
theorem selected_of_trial {n : ℕ} {a b p q δ ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : uniformTrial n a b p q δ) (hδ : δ ≤ ε / 8) :
    let M := messageCount n rateC1 rateP1
    let L := messageCount n rateC2 rateP2
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * p) ∧ (∀ j, energy (y j) ≤ n * q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, (pairNoise n).real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  obtain ⟨φ⟩ := messageGrid n rateC1 rateP1
  obtain ⟨ψ⟩ := messageGrid n rateC2 rateP2
  obtain ⟨Ω, mΩ, μ, hμ, A, B, d, e, hA, hB, hd, he⟩ := ht
  exact selectSuccessive_uniform μ (pairNoise n) a b hp hq A B d e φ ψ
    (fun i => (hA i).trans hδ) (fun j => (hB j).trans hδ)
    (fun i j k => (hd i j k).trans hδ) (fun i j k => (he i j k).trans hδ)

/-- The premises concern finite-block ensemble probabilities. This theorem
supplies all operational quantifiers, per-word power after clipping, and the
iterated Gaussian integral for average joint error. -/
theorem achievable_of_trials {a b p q V : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ᶠ n in atTop, uniformTrial n a b p q (trialBound n V)) :
    InGaussianICAchievable a b p q ((rateC1 + rateP1) / Real.log 2)
      ((rateC2 + rateP2) / Real.log 2) := by
  obtain ⟨hc₁, hc₂, hp₁, hp₂⟩ := rates_pos
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨div_nonneg (add_pos hc₁ hp₁).le hlog.le,
    div_nonneg (add_pos hc₂ hp₂).le hlog.le, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (trialBound_eventually V hε))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ht, hδ⟩ := hN n hn
  obtain ⟨x, y, d₁, d₂, hd₁, hd₂, hx, hy, herr⟩ := selected_of_trial hp hq ht hδ
  refine ⟨x, y, d₁, d₂, hd₁, hd₂, hx, hy, ?_⟩
  have heq (i : Fin (messageCount n rateC1 rateP1)) (j : Fin (messageCount n rateC2 rateP2)) :=
    jointError_pairNoise a b (x i) (y j) hd₁ hd₂ i j
  simp_rw [heq] at herr
  exact herr

end
end Noiseberg.Coding
