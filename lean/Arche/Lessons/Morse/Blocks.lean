import Arche.Lessons.Morse.Matching

/-! The blocks of a matching: its pairs and its single critical simplices. If the matching is acyclic,
there is no closed path of blocks (step 1 of top.morse.building.proof). -/
noncomputable section
namespace Arche.Lessons.Morse.Blocks
open Relation Matching
open Arche.Lessons.Simplicial.Chains (Complex)

variable {V : Type} [Finite V] {K : Complex V} (M : SimplexMatching K)

/-- `A` is a block with the largest member `t`: either `{t}` with a critical simplex `t`, or a pair
`{s,t}` with `s ≺ t`. -/
def IsTop (A : Set (Finset V)) (t : Finset V) : Prop :=
  (M.Critical t ∧ A = {t}) ∨ ∃ s, (s,t) ∈ M.pairs ∧ A = {s,t}

def IsBlock (A : Set (Finset V)) : Prop := ∃ t, IsTop M A t

/-- An arrow leads from `A` to a different block `B` if some `s ∈ B` and `t ∈ A` satisfy `s ≺ t`. -/
def BlockArrow (A B : Set (Finset V)) : Prop :=
  IsBlock M A ∧ IsBlock M B ∧ A ≠ B ∧ ∃ s ∈ B, ∃ t ∈ A, Under s t

variable {M} {A B : Set (Finset V)} {s t u x y : Finset V}

lemma simplexOf (h : IsBlock M A) (hx : x ∈ A) : Simplex K x := by
  obtain ⟨t,⟨c,rfl⟩ | ⟨s,p,rfl⟩⟩ := h
  · obtain rfl : x = t := hx
    exact c.1
  · rcases hx with rfl | rfl
    · exact M.lower _ p
    · exact M.upper _ p

lemma topMem (h : IsTop M A t) : t ∈ A := by
  rcases h with ⟨_,rfl⟩ | ⟨s,_,rfl⟩ <;> simp

/-- Each simplex lies in a block. -/
lemma hasBlock (M : SimplexMatching K) (hx : Simplex K x) : ∃ A, IsBlock M A ∧ x ∈ A := by
  by_cases h : ∃ p ∈ M.pairs, x = p.1 ∨ x = p.2
  · obtain ⟨⟨s,t⟩,p,e⟩ := h
    exact ⟨{s,t},⟨t,.inr ⟨s,p,rfl⟩⟩,by simpa using e⟩
  · push Not at h
    exact ⟨{x},⟨x,.inl ⟨⟨hx,h⟩,rfl⟩⟩,rfl⟩

/-- The block of the smaller member of a pair is this pair. -/
lemma blockLower (hA : IsBlock M A) (p : (s,t) ∈ M.pairs) (hs : s ∈ A) : A = {s,t} := by
  obtain ⟨u,⟨c,rfl⟩ | ⟨v,q,rfl⟩⟩ := hA
  · obtain rfl : s = u := hs
    exact ((c.2 _ p).1 rfl).elim
  · rcases hs with rfl | rfl
    · rw [M.sameUpper p q]
    · exact (M.notBoth q p).elim

lemma blockUpper (hA : IsBlock M A) (p : (s,t) ∈ M.pairs) (ht : t ∈ A) : A = {s,t} := by
  obtain ⟨u,⟨c,rfl⟩ | ⟨v,q,rfl⟩⟩ := hA
  · obtain rfl : t = u := ht
    exact ((c.2 _ p).2 rfl).elim
  · rcases ht with rfl | rfl
    · exact (M.notBoth p q).elim
    · rw [M.sameLower p q]

/-- Two different blocks have no common member. -/
lemma unique (hA : IsBlock M A) (hB : IsBlock M B) (ha : x ∈ A) (hb : x ∈ B) : A = B := by
  have h := hA
  obtain ⟨t,⟨c,rfl⟩ | ⟨s,p,rfl⟩⟩ := h
  · obtain rfl : x = t := ha
    obtain ⟨u,⟨_,rfl⟩ | ⟨v,q,rfl⟩⟩ := hB
    · rw [show x = u from hb]
    · rcases hb with rfl | rfl
      · exact ((c.2 _ q).1 rfl).elim
      · exact ((c.2 _ q).2 rfl).elim
  · rcases ha with rfl | rfl
    · exact (blockLower hB p hb).symm
    · exact (blockUpper hB p hb).symm

/-- Inside a block there is a path from each member to the largest one. -/
lemma climb (h : IsTop M A t) (hx : x ∈ A) : ReflTransGen M.Arrow x t := by
  rcases h with ⟨_,rfl⟩ | ⟨s,p,rfl⟩
  · rw [show x = t from hx]
  · rcases hx with rfl | rfl
    · exact .single (.inr p)
    · exact .refl

/-- Step 1, one arrow. A path of simplices follows each arrow between blocks. If the arrow leaves a
pair `{s,t}` from the smaller member `s` towards `v ≺ s`, the path goes through the other simplex
between `v` and `t`. -/
lemma follow (h : BlockArrow M A B) (ha : IsTop M A t) (hb : IsTop M B u) :
    TransGen M.Arrow t u := by
  obtain ⟨hA,hB,ne,v,hv,y,hy,vy⟩ := h
  have sv := simplexOf hB hv
  have st := simplexOf hA (topMem ha)
  have last (hvy : TransGen M.Arrow t v) : TransGen M.Arrow t u := hvy.trans_left (climb hb hv)
  by_cases e : y = t
  · subst e
    refine last (.single (.inl ⟨st,sv,vy,fun p => ne ?_⟩))
    rw [blockUpper hA p (topMem ha),blockLower hB p hv]
  · rcases ha with ⟨_,rfl⟩ | ⟨s,p,rfl⟩
    · exact (e hy).elim
    obtain rfl : y = s := hy.resolve_right e
    obtain ⟨r,ry,sr,vr,rt⟩ := diamond vy (M.under _ p) st
    have down : M.Arrow t r := .inl ⟨st,sr,rt,fun q => ry (M.sameLower q p)⟩
    by_cases q : (v,r) ∈ M.pairs
    · have hr : r ∈ B := by rw [blockLower hB q hv]; simp
      exact (TransGen.single down).trans_left (climb hb hr)
    · exact last (.tail (.single down) (.inl ⟨sr,sv,vr,q⟩))

/-- Step 1. There is no closed path of blocks. -/
lemma noCycle (hM : M.Acyclic) (A : Set (Finset V)) : ¬ TransGen (BlockArrow M) A A := by
  suffices h : ∀ B, TransGen (BlockArrow M) A B → ∀ t u, IsTop M A t → IsTop M B u →
      TransGen M.Arrow t u by
    intro p
    obtain ⟨t,ht⟩ : IsBlock M A := by
      obtain ⟨_,q,_⟩ := TransGen.head'_iff.mp p
      exact q.1
    exact hM t (h A p t t ht ht)
  intro B p
  induction p with
  | single h => exact fun t u ht hu => follow h ht hu
  | tail _ h ih =>
    intro t u ht hu
    obtain ⟨v,hv⟩ := h.1
    exact (ih t v ht hv).trans (follow h hv hu)

end Arche.Lessons.Morse.Blocks
