import Arche.Lessons.Astra.FldFormulas2.Shared

/-! Straight-line programs on a disc. Earlier instructions are stored with
the newest first. An equality on the disc just selects a representative. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Language

open Set Metric Filter Topology
open scoped unitInterval
open Shared

/-- The number carried by an instruction is the number of new choices. -/
inductive Step (D : Set ℂ) (fs : List Fn) : Fn → ℕ → Prop
  | const (z : ℂ) : Step D fs (fun _ => z) 0
  | var : Step D fs id 0
  | add {f g} : f ∈ fs → g ∈ fs → Step D fs (fun z => f z + g z) 0
  | sub {f g} : f ∈ fs → g ∈ fs → Step D fs (fun z => f z - g z) 0
  | mul {f g} : f ∈ fs → g ∈ fs → Step D fs (fun z => f z * g z) 0
  | div {f g} : f ∈ fs → g ∈ fs → (∀ z ∈ D, g z ≠ 0) → Step D fs (fun z => f z / g z) 0
  | entire {f p} : f ∈ fs → Differentiable ℂ p → Step D fs (p ∘ f) 0
  | root {f g} (m : ℕ) : m ≠ 0 → f ∈ fs → DifferentiableOn ℂ g D →
      (∀ z ∈ D, g z ^ m = f z) → Step D fs g 1
  | logarithm {f g} : f ∈ fs → DifferentiableOn ℂ g D →
      (∀ z ∈ D, Complex.exp (g z) = f z) → Step D fs g 1
  | integral {f g} : f ∈ fs → (∀ z ∈ D, HasDerivAt g (f z) z) → Step D fs g 1
  | repr {f g c} : Step D fs f c → EqOn f g D → Step D fs g c

inductive Program (D : Set ℂ) : List Fn → ℕ → Prop
  | start : Program D [] 0
  | more {fs f n c} : Program D fs n → Step D fs f c → Program D (f :: fs) (n+c)

/-- There is a nonempty finite list, with final entry f and ℓ choice steps. -/
def Formula (D : Set ℂ) (f : Fn) (ℓ : ℕ) := ∃ fs, Program D (f :: fs) ℓ

variable {D D' : Set ℂ} {fs gs : List Fn} {f g : Fn} {n k : ℕ}

lemma Step.hol (s : Step D fs f n) (prev : ∀ g ∈ fs, DifferentiableOn ℂ g D) :
    DifferentiableOn ℂ f D := by
  induction s with
  | const _ => exact differentiableOn_const _
  | var => exact differentiableOn_id
  | add l r => exact (prev _ l).add (prev _ r)
  | sub l r => exact (prev _ l).sub (prev _ r)
  | mul l r => exact (prev _ l).mul (prev _ r)
  | div l r h => exact (prev _ l).div (prev _ r) h
  | entire m h => exact h.comp_differentiableOn (prev _ m)
  | root _ _ _ d _ | logarithm _ d _ => exact d
  | integral _ h => exact fun z hz => (h _ hz).differentiableAt.differentiableWithinAt
  | repr _ eq ih => exact ih.congr eq.symm

lemma Program.hol (p : Program D fs n) : ∀ g ∈ fs, DifferentiableOn ℂ g D := by
  induction p with
  | start => simp
  | more _ s ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | m
    · exact s.hol ih
    · exact ih _ m

lemma Step.adjust (s : Step D fs f n) (sub : D' ⊆ D) (incl : fs ⊆ gs) : Step D' gs f n := by
  induction s with
  | const z => exact .const z
  | var => exact .var
  | add l r => exact .add (incl l) (incl r)
  | sub l r => exact .sub (incl l) (incl r)
  | mul l r => exact .mul (incl l) (incl r)
  | div l r h => exact .div (incl l) (incl r) fun z hz => h z (sub hz)
  | entire m h => exact .entire (incl m) h
  | root m hn v d h => exact .root m hn (incl v) (d.mono sub) fun z hz => h z (sub hz)
  | logarithm m d h => exact .logarithm (incl m) (d.mono sub) fun z hz => h z (sub hz)
  | integral m h => exact .integral (incl m) fun z hz => h z (sub hz)
  | repr _ eq ih => exact .repr ih (eq.mono sub)

lemma Program.restrict (p : Program D fs n) (sub : D' ⊆ D) : Program D' fs n := by
  induction p with
  | start => exact .start
  | more _ s ih => exact .more ih (s.adjust sub (fun _ m => m))

lemma Program.append (p : Program D fs n) (q : Program D gs k) : Program D (gs ++ fs) (n+k) := by
  induction q with
  | start => simpa
  | more _ s ih =>
    rw [← Nat.add_assoc]
    exact .more ih (s.adjust Subset.rfl (fun _ h => List.mem_append.mpr (.inl h)))

end Arche.Lessons.Astra.FldFormulas2.Language
