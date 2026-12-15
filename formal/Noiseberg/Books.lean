import Mathlib.Probability.Independence.Basic
import Noiseberg.Selection

/-! Each unused word is independent of every measurable function of the
transmitted words and the channel noise. -/
open MeasureTheory ProbabilityTheory

namespace Noiseberg.Coding

section Products
variable {A B X Y R : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R]
  {μ : Measure A} {ν : Measure B} {ξ : Measure X} {υ : Measure Y} {ρ : Measure R}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  [IsProbabilityMeasure υ] [IsProbabilityMeasure ρ]
  {f : A → X} {g : B → Y}

/-- A rival in the left book remains independent when a second book is sampled. -/
theorem rivalLeft {w : A → R}
    (h : MeasurePreserving (fun a => (f a, w a)) μ (ξ.prod ρ))
    (hg : MeasurePreserving g ν υ) :
    MeasurePreserving (fun p : A × B => ((f p.1, g p.2), w p.1))
      (μ.prod ν) ((ξ.prod υ).prod ρ) := by
  have ha := (measurePreserving_prodAssoc ξ ρ υ).comp (h.prod hg)
  have hb := ((MeasurePreserving.id ξ).prod (Measure.measurePreserving_swap (μ := ρ) (ν := υ))).comp ha
  exact (measurePreserving_prodAssoc ξ υ ρ).symm.comp hb

omit [IsProbabilityMeasure ξ] in
theorem rivalRight {w : B → R}
    (hf : MeasurePreserving f μ ξ)
    (h : MeasurePreserving (fun b => (g b, w b)) ν (υ.prod ρ)) :
    MeasurePreserving (fun p : A × B => ((f p.1, g p.2), w p.2))
      (μ.prod ν) ((ξ.prod υ).prod ρ) :=
  (measurePreserving_prodAssoc ξ υ ρ).symm.comp (hf.prod h)

theorem rivalEval {I : Type*} [Fintype I] (π : Measure X) [IsProbabilityMeasure π]
    {i j : I} (hne : j ≠ i) :
    MeasurePreserving (fun b : I → X => (b i, b j))
      (Measure.pi (fun _ : I => π)) (π.prod π) := by
  have hi := measurePreserving_eval (fun _ : I => π) i
  have hj := measurePreserving_eval (fun _ : I => π) j
  have h := (iIndepFun_pi (μ := fun _ : I => π) (X := fun _ => @id X)
    (fun _ => measurable_id.aemeasurable)).indepFun hne.symm
  refine ⟨hi.measurable.prodMk hj.measurable, ?_⟩
  exact (h.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable).trans
    (congrArg₂ Measure.prod hi.map_eq hj.map_eq)


omit [IsProbabilityMeasure μ] in
/-- Apply the observation to the true inputs only. -/
theorem rivalObserve {w : A → R} (h : MeasurePreserving (fun a => (f a, w a)) μ (ξ.prod ρ))
    {F : X → Y} (hF : Measurable F) :
    μ.map (fun a => (F (f a), w a)) = (ξ.map F).prod ρ :=
  (((hF.measurePreserving ξ).prod (MeasurePreserving.id ρ)).comp h).map_eq

end Products

noncomputable section

abbrev BookPair (n C P D Q : ℕ) :=
  ((Fin C → Word n) × (Fin P → Word n)) × ((Fin D → Word n) × (Fin Q → Word n))

abbrev Sent (n : ℕ) := ((Word n × Word n) × (Word n × Word n)) × (Word n × Word n)

variable {n C P D Q : ℕ}

abbrev bookLaw (C P D Q : ℕ) (c p d q : Measure (Word n)) : Measure (BookPair n C P D Q) :=
  ((Measure.pi (fun _ : Fin C => c)).prod (Measure.pi (fun _ : Fin P => p))).prod
    ((Measure.pi (fun _ : Fin D => d)).prod (Measure.pi (fun _ : Fin Q => q)))

abbrev sentLaw (c p d q : Measure (Word n)) (z : Measure (Word n × Word n)) : Measure (Sent n) :=
  ((c.prod p).prod (d.prod q)).prod z

def transmitted (i : Fin C × Fin P) (j : Fin D × Fin Q)
    (w : BookPair n C P D Q × (Word n × Word n)) : Sent n :=
  (((w.1.1.1 i.1, w.1.1.2 i.2), (w.1.2.1 j.1, w.1.2.2 j.2)), w.2)

variable (c p d q : Measure (Word n)) (z : Measure (Word n × Word n))
  [IsProbabilityMeasure c] [IsProbabilityMeasure p] [IsProbabilityMeasure d]
  [IsProbabilityMeasure q] [IsProbabilityMeasure z]
  (i : Fin C × Fin P) (j : Fin D × Fin Q)

private theorem pairedEval (u v : Measure (Word n)) [IsProbabilityMeasure u]
    [IsProbabilityMeasure v] (k : Fin C × Fin P) :
    MeasurePreserving (fun a : (Fin C → Word n) × (Fin P → Word n) => (a.1 k.1, a.2 k.2))
      ((Measure.pi (fun _ : Fin C => u)).prod (Measure.pi (fun _ : Fin P => v))) (u.prod v) :=
  (measurePreserving_eval (fun _ => u) k.1).prod (measurePreserving_eval (fun _ => v) k.2)

/-- The two words tested for a sender's power overflow have their original product law. -/
theorem bookSender1 :
    MeasurePreserving (fun w : BookPair n C P D Q => (w.1.1 i.1, w.1.2 i.2))
      (bookLaw C P D Q c p d q) (c.prod p) :=
  (pairedEval c p i).comp (measurePreserving_fst (μ := _) (ν := _))

theorem bookSender2 :
    MeasurePreserving (fun w : BookPair n C P D Q => (w.2.1 j.1, w.2.2 j.2))
      (bookLaw C P D Q c p d q) (d.prod q) :=
  (pairedEval d q j).comp (measurePreserving_snd (μ := _) (ν := _))

theorem transmitted_law :
    MeasurePreserving (transmitted i j) ((bookLaw C P D Q c p d q).prod z) (sentLaw c p d q z) :=
  ((pairedEval c p i).prod (pairedEval d q j)).prod (MeasurePreserving.id z)

theorem rivalC {r : Fin C} (hr : r ≠ i.1) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.1.1 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod c) :=
  rivalLeft (rivalLeft (rivalLeft (rivalEval c hr) (measurePreserving_eval (fun _ => p) i.2))
    (pairedEval d q j)) (MeasurePreserving.id z)

theorem rivalP {r : Fin P} (hr : r ≠ i.2) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.1.2 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod p) :=
  rivalLeft (rivalLeft (rivalRight (measurePreserving_eval (fun _ => c) i.1) (rivalEval p hr))
    (pairedEval d q j)) (MeasurePreserving.id z)

theorem rivalD {r : Fin D} (hr : r ≠ j.1) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.2.1 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod d) :=
  rivalLeft (rivalRight (pairedEval c p i)
    (rivalLeft (rivalEval d hr) (measurePreserving_eval (fun _ => q) j.2))) (MeasurePreserving.id z)

theorem rivalQ {r : Fin Q} (hr : r ≠ j.2) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.2.2 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod q) :=
  rivalLeft (rivalRight (pairedEval c p i)
    (rivalRight (measurePreserving_eval (fun _ => d) j.1) (rivalEval q hr))) (MeasurePreserving.id z)

def obsOwn1 (a : ℝ) (s : Sent n) : Word n :=
  (s.1.1.1 + s.1.1.2) + a • (s.1.2.1 + s.1.2.2) + s.2.1

@[fun_prop]
theorem obsOwn1_measurable (a : ℝ) : Measurable (obsOwn1 (n := n) a) := by
  unfold obsOwn1
  fun_prop

theorem rivalOwn1 (a : ℝ) {r : Fin C} (hr : r ≠ i.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOwn1 a (transmitted i j w), w.1.1.1 r)) =
      ((sentLaw c p d q z).map (obsOwn1 a)).prod c :=
  rivalObserve (rivalC c p d q z i j hr) (obsOwn1_measurable a)

def obsOther1 (a : ℝ) (s : Sent n) : Word n :=
  s.1.1.2 + a • (s.1.2.1 + s.1.2.2) + s.2.1

@[fun_prop]
theorem obsOther1_measurable (a : ℝ) : Measurable (obsOther1 (n := n) a) := by
  unfold obsOther1
  fun_prop

theorem rivalOther1 (a : ℝ) {r : Fin D} (hr : r ≠ j.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOther1 a (transmitted i j w), w.1.2.1 r)) =
      ((sentLaw c p d q z).map (obsOther1 a)).prod d :=
  rivalObserve (rivalD c p d q z i j hr) (obsOther1_measurable a)

def obsLast1 (a : ℝ) (s : Sent n) : Word n :=
  s.1.1.2 + a • s.1.2.2 + s.2.1

@[fun_prop]
theorem obsLast1_measurable (a : ℝ) : Measurable (obsLast1 (n := n) a) := by
  unfold obsLast1
  fun_prop

theorem rivalLast1 (a : ℝ) {r : Fin P} (hr : r ≠ i.2) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsLast1 a (transmitted i j w), w.1.1.2 r)) =
      ((sentLaw c p d q z).map (obsLast1 a)).prod p :=
  rivalObserve (rivalP c p d q z i j hr) (obsLast1_measurable a)

def obsOwn2 (a : ℝ) (s : Sent n) : Word n :=
  (s.1.2.1 + s.1.2.2) + a • (s.1.1.1 + s.1.1.2) + s.2.2

@[fun_prop]
theorem obsOwn2_measurable (a : ℝ) : Measurable (obsOwn2 (n := n) a) := by
  unfold obsOwn2
  fun_prop

theorem rivalOwn2 (a : ℝ) {r : Fin D} (hr : r ≠ j.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOwn2 a (transmitted i j w), w.1.2.1 r)) =
      ((sentLaw c p d q z).map (obsOwn2 a)).prod d :=
  rivalObserve (rivalD c p d q z i j hr) (obsOwn2_measurable a)

def obsOther2 (a : ℝ) (s : Sent n) : Word n :=
  s.1.2.2 + a • (s.1.1.1 + s.1.1.2) + s.2.2

@[fun_prop]
theorem obsOther2_measurable (a : ℝ) : Measurable (obsOther2 (n := n) a) := by
  unfold obsOther2
  fun_prop

theorem rivalOther2 (a : ℝ) {r : Fin C} (hr : r ≠ i.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOther2 a (transmitted i j w), w.1.1.1 r)) =
      ((sentLaw c p d q z).map (obsOther2 a)).prod c :=
  rivalObserve (rivalC c p d q z i j hr) (obsOther2_measurable a)

def obsLast2 (a : ℝ) (s : Sent n) : Word n :=
  s.1.2.2 + a • s.1.1.2 + s.2.2

@[fun_prop]
theorem obsLast2_measurable (a : ℝ) : Measurable (obsLast2 (n := n) a) := by
  unfold obsLast2
  fun_prop

theorem rivalLast2 (a : ℝ) {r : Fin Q} (hr : r ≠ j.2) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsLast2 a (transmitted i j w), w.1.2.2 r)) =
      ((sentLaw c p d q z).map (obsLast2 a)).prod q :=
  rivalObserve (rivalQ c p d q z i j hr) (obsLast2_measurable a)


section Coordinates

abbrev SentScalar := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)

def pairCoord (t : Fin n) (s : Word n × Word n) : ℝ × ℝ := (s.1 t, s.2 t)

def sentCoord (t : Fin n) (s : Sent n) : SentScalar :=
  ((pairCoord t s.1.1, pairCoord t s.1.2), pairCoord t s.2)

variable (c₀ p₀ d₀ q₀ u v : Fin n → Measure ℝ)
  [∀ t, IsProbabilityMeasure (c₀ t)] [∀ t, IsProbabilityMeasure (p₀ t)]
  [∀ t, IsProbabilityMeasure (d₀ t)] [∀ t, IsProbabilityMeasure (q₀ t)]
  [∀ t, IsProbabilityMeasure (u t)] [∀ t, IsProbabilityMeasure (v t)]

abbrev sentCoordLaw (t : Fin n) : Measure SentScalar :=
  (((c₀ t).prod (p₀ t)).prod ((d₀ t).prod (q₀ t))).prod ((u t).prod (v t))

abbrev sentPiLaw : Measure (Sent n) :=
  sentLaw (Measure.pi c₀) (Measure.pi p₀) (Measure.pi d₀) (Measure.pi q₀)
    ((Measure.pi u).prod (Measure.pi v))

theorem pairCoord_measPreserving (t : Fin n) :
    MeasurePreserving (pairCoord t) ((Measure.pi c₀).prod (Measure.pi p₀)) ((c₀ t).prod (p₀ t)) :=
  (measurePreserving_eval c₀ t).prod (measurePreserving_eval p₀ t)

theorem sentCoord_measPreserving (t : Fin n) :
    MeasurePreserving (sentCoord t) (sentPiLaw c₀ p₀ d₀ q₀ u v)
      (sentCoordLaw c₀ p₀ d₀ q₀ u v t) :=
  ((pairCoord_measPreserving c₀ p₀ t).prod (pairCoord_measPreserving d₀ q₀ t)).prod
    (pairCoord_measPreserving u v t)

/-- Regroup layer words by time. No stationarity is needed. -/
theorem sentCoord_block :
    MeasurePreserving (fun s t => sentCoord t s) (sentPiLaw c₀ p₀ d₀ q₀ u v)
      (Measure.pi (sentCoordLaw c₀ p₀ d₀ q₀ u v)) := by
  have ha := (measurePreserving_arrowProdEquivProdArrow _ _ _ c₀ p₀).symm
  have hb := (measurePreserving_arrowProdEquivProdArrow _ _ _ d₀ q₀).symm
  have hz := (measurePreserving_arrowProdEquivProdArrow _ _ _ u v).symm
  have hab := (measurePreserving_arrowProdEquivProdArrow _ _ _
    (fun t => (c₀ t).prod (p₀ t)) (fun t => (d₀ t).prod (q₀ t))).symm.comp (ha.prod hb)
  exact (measurePreserving_arrowProdEquivProdArrow _ _ _
    (fun t => ((c₀ t).prod (p₀ t)).prod ((d₀ t).prod (q₀ t)))
    (fun t => (u t).prod (v t))).symm.comp (hab.prod hz)

theorem pairCoord_iIndep :
    iIndepFun pairCoord ((Measure.pi c₀).prod (Measure.pi p₀)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun t => (pairCoord_measPreserving c₀ p₀ t).measurable.aemeasurable)).mpr
  simp_rw [(pairCoord_measPreserving c₀ p₀ _).map_eq]
  exact (measurePreserving_arrowProdEquivProdArrow _ _ _ c₀ p₀).symm.map_eq

theorem sentCoord_iIndep : iIndepFun sentCoord (sentPiLaw c₀ p₀ d₀ q₀ u v) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun t => (sentCoord_measPreserving c₀ p₀ d₀ q₀ u v t).measurable.aemeasurable)).mpr
  simp_rw [(sentCoord_measPreserving c₀ p₀ d₀ q₀ u v _).map_eq]
  exact (sentCoord_block c₀ p₀ d₀ q₀ u v).map_eq

variable {Y : Type*} [MeasurableSpace Y]

/-- Local statistics include both energy tests and transmitted likelihood scores. -/
theorem pairStat_law (F : Fin n → ℝ × ℝ → Y) (hF : ∀ t, Measurable (F t)) (t : Fin n) :
    MeasurePreserving (fun s => F t (pairCoord t s)) ((Measure.pi c₀).prod (Measure.pi p₀))
      (((c₀ t).prod (p₀ t)).map (F t)) :=
  ((hF t).measurePreserving _).comp (pairCoord_measPreserving c₀ p₀ t)

theorem pairStat_indep (F : Fin n → ℝ × ℝ → Y) (hF : ∀ t, Measurable (F t)) :
    Pairwise fun i j => IndepFun (fun s => F i (pairCoord i s)) (fun s => F j (pairCoord j s))
      ((Measure.pi c₀).prod (Measure.pi p₀)) :=
  fun _ _ hij => ((pairCoord_iIndep c₀ p₀).comp F hF).indepFun hij

theorem sentStat_law (F : Fin n → SentScalar → Y) (hF : ∀ t, Measurable (F t)) (t : Fin n) :
    MeasurePreserving (fun s => F t (sentCoord t s)) (sentPiLaw c₀ p₀ d₀ q₀ u v)
      ((sentCoordLaw c₀ p₀ d₀ q₀ u v t).map (F t)) :=
  ((hF t).measurePreserving _).comp (sentCoord_measPreserving c₀ p₀ d₀ q₀ u v t)

theorem sentStat_indep (F : Fin n → SentScalar → Y) (hF : ∀ t, Measurable (F t)) :
    Pairwise fun i j => IndepFun (fun s => F i (sentCoord i s)) (fun s => F j (sentCoord j s))
      (sentPiLaw c₀ p₀ d₀ q₀ u v) :=
  fun _ _ hij => ((sentCoord_iIndep c₀ p₀ d₀ q₀ u v).comp F hF).indepFun hij

end Coordinates

end
end Noiseberg.Coding
