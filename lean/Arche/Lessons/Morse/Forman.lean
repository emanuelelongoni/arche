import Arche.Lessons.Morse.Matching

/-! Discrete Morse functions and acyclic matchings (top.morse.forman). -/
noncomputable section
namespace Arche.Lessons.Morse.Forman
open Relation Matching
open Arche.Lessons.Simplicial.Chains (Complex)

variable {V : Type} [Finite V] {K : Complex V} {f : Finset V → ℝ}

/-- The pairs `σ ≺ τ` of simplices with `f(σ) ≥ f(τ)`. -/
def exceptions (K : Complex V) (f : Finset V → ℝ) : Set (Finset V × Finset V) :=
  {p | Simplex K p.1 ∧ Simplex K p.2 ∧ Under p.1 p.2 ∧ f p.2 ≤ f p.1}

/-- Step 1. A simplex cannot be the larger member of one pair and the smaller one of another. -/
lemma notBoth (hf : IsMorse K f) {v s t : Finset V} (h : (v,s) ∈ exceptions K f)
    (g : (s,t) ∈ exceptions K f) : False := by
  obtain ⟨hv,hs,vs,e₁⟩ := h
  obtain ⟨_,ht,st,e₂⟩ := g
  obtain ⟨r,ne,hr,vr,rt⟩ := diamond vs st ht
  have a : f v < f r := by
    by_contra! c
    exact ne ((hf v hv).1 ⟨hr,vr,c⟩ ⟨hs,vs,e₁⟩)
  have b : f r < f t := by
    by_contra! c
    exact ne ((hf t ht).2 ⟨hr,rt,c⟩ ⟨hs,st,e₂⟩)
  dsimp only at e₁ e₂
  linarith

/-- Step 1. The exceptions are disjoint pairs. -/
def matching (hf : IsMorse K f) : SimplexMatching K where
  pairs := exceptions K f
  lower _ h := h.1
  upper _ h := h.2.1
  under _ h := h.2.2.1
  disjoint := by
    rintro ⟨s,t⟩ h ⟨u,v⟩ g ne
    refine ⟨?_,?_,?_,?_⟩
    · rintro rfl
      exact ne (Prod.ext rfl ((hf _ h.1).1 h.2 g.2))
    · rintro rfl
      exact notBoth hf g h
    · rintro rfl
      exact notBoth hf h g
    · rintro rfl
      exact ne (Prod.ext ((hf _ h.2.1).2 ⟨h.1,h.2.2⟩ ⟨g.1,g.2.2⟩) rfl)

/-- Step 2. Along a path `f` decreases, unless the path is the single arrow of a pair. -/
lemma decreases (hf : IsMorse K f) {x y : Finset V} (p : TransGen (matching hf).Arrow x y) :
    f y < f x ∨ (x,y) ∈ (matching hf).pairs := by
  have down {x y : Finset V} (h : (matching hf).Arrow x y) (n : (x,y) ∉ (matching hf).pairs) :
      f y < f x := by
    obtain ⟨hx,hy,u,ne⟩ := h.resolve_right n
    by_contra! c
    exact ne ⟨hy,hx,u,c⟩
  induction p with
  | single h => exact or_iff_not_imp_right.mpr (down h)
  | @tail y z _ h ih =>
    left
    rcases ih with ih | ih
    · by_cases n : (y,z) ∈ (matching hf).pairs
      · exact lt_of_le_of_lt n.2.2.2 ih
      · exact (down h n).trans ih
    · exact (down h ((matching hf).notBoth ih)).trans_le ih.2.2.2

lemma acyclic (hf : IsMorse K f) : (matching hf).Acyclic := by
  intro x p
  rcases decreases hf p with h | h
  · exact lt_irrefl _ h
  · exact h.2.2.1.ne rfl

/-- Step 3. The numbers of the simplices form a discrete Morse function with the given pairs. -/
lemma converse (M : SimplexMatching K) (hM : M.Acyclic) :
    ∃ f : Finset V → ℝ, IsMorse K f ∧ M.pairs = exceptions K f := by
  obtain ⟨g,hg⟩ := numbering M.Arrow hM
  let f : Finset V → ℝ := fun s => g s
  have key {s t} (hs : Simplex K s) (ht : Simplex K t) (u : Under s t) :
      f t ≤ f s ↔ (s,t) ∈ M.pairs := by
    constructor
    · intro h
      by_contra n
      have := hg t s (.inl ⟨ht,hs,u,n⟩)
      exact h.not_gt (Nat.cast_lt.mpr this)
    · exact fun h => (Nat.cast_lt.mpr (hg s t (.inr h))).le
  refine ⟨f,fun s hs => ⟨?_,?_⟩,?_⟩
  · rintro t ⟨ht,u,a⟩ t' ⟨ht',u',a'⟩
    exact M.sameUpper ((key hs ht u).mp a) ((key hs ht' u').mp a')
  · rintro t ⟨ht,u,a⟩ t' ⟨ht',u',a'⟩
    exact M.sameLower ((key ht hs u).mp a) ((key ht' hs u').mp a')
  · ext ⟨s,t⟩
    constructor
    · intro h
      exact ⟨M.lower _ h,M.upper _ h,M.under _ h,
        (key (M.lower _ h) (M.upper _ h) (M.under _ h)).mpr h⟩
    · rintro ⟨hs,ht,u,a⟩
      exact (key hs ht u).mp a

/-- top.morse.forman.proof. (a) The exceptions of a discrete Morse function form an acyclic
matching. (b) Each acyclic matching consists of the exceptions of a discrete Morse function. -/
theorem forman (K : Complex V) :
    (∀ f, IsMorse K f → ∃ M : SimplexMatching K, M.pairs = exceptions K f ∧ M.Acyclic) ∧
    ∀ M : SimplexMatching K, M.Acyclic → ∃ f, IsMorse K f ∧ M.pairs = exceptions K f :=
  ⟨fun _ hf => ⟨matching hf,rfl,acyclic hf⟩,converse⟩

end Arche.Lessons.Morse.Forman
