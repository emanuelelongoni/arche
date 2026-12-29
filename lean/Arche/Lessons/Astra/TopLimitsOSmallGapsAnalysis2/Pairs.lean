import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Pairs
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
open scoped Classical
variable {a b c d m M x y z u v t : ℝ} {D E H : Finset ℝ} {f g : ℝ → ℝ}
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts

/-- The pullback restricted to the two finite sets of cuts. -/
abbrev Vertex (D E : Finset ℝ) (f g : ℝ → ℝ) :=
  {v : D × E // f v.1 = g v.2}

def fst (v : Vertex D E f g) : ℝ := v.1.1
def snd (v : Vertex D E f g) : ℝ := v.1.2

lemma agree (v : Vertex D E f g) : f (fst v) = g (snd v) := v.property

lemma ext {v w : Vertex D E f g} (h : fst v = fst w) (k : snd v = snd w) : v = w :=
  Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext k))

/-- The two pairs of positions delimit one piece each. Both pieces
meet the same two heights, in the direction specified by r. -/
def Link (r : ℝ → ℝ → Prop) (v w : Vertex D E f g) :=
  Adj D (fst v) (fst w) ∧ Adj E (snd v) (snd w) ∧ r (f (fst v)) (f (fst w))

def Direction (r : ℝ → ℝ → Prop) :=
  ∀ {H : Finset ℝ} {a b c}, Adj H a b → Adj H a c → r a b → r a c → b = c

lemma higher : Direction (· < ·) := by
  intro H a b c e h lt lt'
  exact (e.inc lt).unique (h.inc lt')

lemma lower : Direction (· > ·) := by
  intro H a b c e h lt lt'
  exact (e.symm.inc lt).unique' (h.symm.inc lt')

lemma product_num {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {p : α → Prop} {q : β → Prop} {r : γ → Prop}
    (e : {v // p v} ≃ {x // q x} × {y // r y}) : num p = num q * num r := by
  unfold num
  rw [← Fintype.card_prod]
  exact Fintype.card_congr e

/-- There is a bijection from incident links in a given height direction
to pairs of incident pieces on the respective slopes in that direction.
The common refinement is needed to construct the inverse. -/
theorem matchCount (s : Refined a b f D H) (t : Refined c d g E H)
    {r : ℝ → ℝ → Prop} (dr : Direction r) (v : Vertex D E f g) :
    num (Link r v) = side D f r (fst v) * side E g r (snd v) := by
  let A (x : D) := Adj D (fst v) x ∧ r (f (fst v)) (f x)
  let B (y : E) := Adj E (snd v) y ∧ r (g (snd v)) (g y)
  have pair (x : D) (y : E) (hx : A x) (hy : B y) : f x = g y := by
    exact dr (s.adj hx.1) (by rw [agree v]; exact t.adj hy.1) hx.2
      (by rw [agree v]; exact hy.2)
  change num (Link r v) = num A * num B
  apply product_num
  exact {
    toFun := fun w =>
      (⟨w.val.val.1,w.2.1,w.2.2.2⟩,
       ⟨w.val.val.2,w.2.2.1,by
          change r (g (snd v)) (g (snd w.val))
          rw [← agree v, ← agree w.val]
          exact w.2.2.2⟩)
    invFun := fun p =>
      ⟨⟨(p.1.val,p.2.val),pair _ _ p.1.2 p.2.2⟩,p.1.2.1,p.2.2.1,p.1.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def edge (v w : Vertex D E f g) := Link (· < ·) v w

lemma counts (s : Refined a b f D H) (t : Refined c d g E H) (v : Vertex D E f g) :
    num (fun w => edge v w) + num (fun w => edge w v) =
    up D f (fst v)*up E g (snd v) + down D f (fst v)*down E g (snd v) := by
  have inv : num (fun w => edge w v) = num (Link (· > ·) v) := by
    apply num_ext
    exact fun w => ⟨fun h => ⟨h.1.symm,h.2.1.symm,h.2.2⟩, fun h =>
      ⟨h.1.symm,h.2.1.symm,h.2.2⟩⟩
  rw [inv,matchCount s t lower v]
  exact congrArg (· + _) (matchCount s t higher v)
end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Pairs
