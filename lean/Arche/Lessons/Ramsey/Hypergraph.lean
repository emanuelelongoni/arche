import Mathlib
import Arche.Lessons.Ramsey.Infinite
import Arche.Lessons.Ramsey.Konig

namespace Arche.Lessons.Ramsey.Hypergraph

open Finset Relation
open scoped Classical
variable {X C : Type*}

def Uniform (f : Finset X → C) (r : ℕ) (Y : Set X) (c : C) :=
  ∀ s : Finset X, (s : Set X) ⊆ Y → s.card = r → f s = c

/-- comb.ramsey.hypergraph.proof (a), with the infinite ground set explicit. -/
theorem infinitePart [Finite C] (r : ℕ) (hr : 1 ≤ r)
    (S : Set X) (hs : S.Infinite) (f : Finset X → C) :
    ∃ Y ⊆ S, Set.Infinite Y ∧ ∃ c, Uniform f r Y c := by
  induction r,hr using Nat.le_induction generalizing S f with
  | base =>
    obtain ⟨c,hc⟩ := Infinite.pigeon hs (fun x => f {x})
    refine ⟨_,Set.inter_subset_left,hc,c,?_⟩
    intro s sub card
    obtain ⟨x,rfl⟩ := card_eq_one.mp card
    exact (sub (mem_singleton_self x)).2
  | succ r hr ih =>
    have step (T : Set X) (ht : T.Infinite) :
        ∃ x ∈ T, ∃ c U, Set.Infinite U ∧ U ⊆ T ∧ x ∉ U ∧
          Uniform (fun s => f (insert x s)) r U c := by
      obtain ⟨x,hx⟩ := ht.nonempty
      obtain ⟨U,hu,inf,c,hc⟩ := ih _ (ht.sdiff (Set.finite_singleton x))
        (fun s => f (insert x s))
      exact ⟨x,hx,c,U,inf,fun _ h => (hu h).1,fun h => (hu h).2 rfl,hc⟩
    obtain ⟨x,c,U,inj,mem,hc,later⟩ := Infinite.thin hs
      (fun x c U => Uniform (fun s => f (insert x s)) r U c) step
    obtain ⟨d,hd⟩ := Infinite.pigeon Set.infinite_univ c
    refine ⟨_,Set.image_subset_iff.mpr (fun i _ => mem i),hd.image inj.injOn,d,?_⟩
    intro s sub card
    have occurs : ∃ i, x i ∈ s := by
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < s.card by omega)
      obtain ⟨i,_,rfl⟩ := sub hy
      exact ⟨i,hy⟩
    let i := Nat.find occurs
    have hi : x i ∈ s := Nat.find_spec occurs
    have col : c i = d := by
      obtain ⟨j,hj,e⟩ := sub hi
      exact inj e ▸ (show c j = d from hj.2)
    have rest : (↑(s.erase (x i)) : Set X) ⊆ U i := by
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      obtain ⟨j,_,rfl⟩ := sub hy
      exact later i j (lt_of_le_of_ne (Nat.find_min' occurs hy) (fun e => ne (congrArg x e.symm)))
    have eq := hc i _ rest (by rw [card_erase_of_mem hi,card]; rfl)
    dsimp only at eq
    rw [insert_erase hi,col] at eq
    exact eq

def Good (r m n : ℕ) (f : Finset ℕ → C) :=
  ∃ Y : Finset ℕ, Y ⊆ range n ∧ Y.card = m ∧ ∃ c, Uniform f r Y c

variable [Inhabited C] {r m : ℕ}

/-- Only r-sets inside the initial segment carry data. -/
def cut (r n : ℕ) (f : Finset ℕ → C) (s : Finset ℕ) : C :=
  if s ⊆ range n ∧ s.card = r then f s else default

def Node (C : Type*) [Inhabited C] (r m : ℕ) :=
  {p : ℕ × (Finset ℕ → C) // ¬ Good r m p.1 p.2 ∧ cut r p.1 p.2 = p.2}

abbrev level (v : Node C r m) := v.val.1
abbrev paint (v : Node C r m) := v.val.2

def edge (v w : Node C r m) :=
  level w = level v + 1 ∧ cut r (level v) (paint w) = paint v

lemma restrictBad {n k : ℕ} {f : Finset ℕ → C} (bad : ¬ Good r m n f) (le : k ≤ n) :
    ¬ Good r m k (cut r k f) ∧ cut r k (cut r k f) = cut r k f := by
  constructor
  · rintro ⟨Y,hY,card,c,h⟩
    refine bad ⟨Y,hY.trans (range_mono le),card,c,fun s sub hs => ?_⟩
    have small : s ⊆ range k := Finset.Subset.trans sub hY
    simpa [cut,small,hs] using h s sub hs
  funext s
  unfold cut
  split <;> simp_all only

lemma connected (hr : 1 ≤ r) (root : Node C r m) (zero : level root = 0)
    (v : Node C r m) : ReflTransGen edge root v := by
  suffices ∀ n, level v = n → ReflTransGen edge root v from this _ rfl
  intro n
  induction n generalizing v with
  | zero =>
    intro hv
    have eq : root = v := by
      apply Subtype.ext
      apply Prod.ext (zero.trans hv.symm)
      change paint root = paint v
      calc
        _ = cut r (level root) (paint root) := root.property.2.symm
        _ = cut r (level v) (paint v) := by
          funext s
          simp [cut,zero,hv]
          split
          · next h => have := h.2; rw [h.1,card_empty] at this; omega
          · rfl
        _ = _ := v.property.2
    rw [eq]
  | succ n ih =>
    intro hv
    let u : Node C r m := ⟨(n,cut r n (paint v)),restrictBad v.property.1
      (show n ≤ level v by omega)⟩
    exact (ih u rfl).tail ⟨hv,rfl⟩

lemma branching [Finite C] (v : Node C r m) : {w | edge v w}.Finite := by
  let n := level v + 1
  let code (w : Node C r m) (s : ↥(range n).powerset) := paint w s.val
  refine Set.Finite.of_injOn (f := code) (Set.mapsTo_univ ..) ?_ (Set.finite_univ)
  intro a ha b hb eq
  have ea : level a = n := ha.1
  have eb : level b = n := hb.1
  apply Subtype.ext
  apply Prod.ext (ea.trans eb.symm)
  change paint a = paint b
  calc
    _ = cut r n (paint a) := by rw [← ea]; exact a.property.2.symm
    _ = cut r n (paint b) := by
      funext s
      unfold cut
      split
      · next h => exact congrFun eq ⟨s,mem_powerset.mpr h.1⟩
      · rfl
    _ = _ := by rw [← eb]; exact b.property.2

/-- comb.ramsey.hypergraph.proof (b). Initial segments start at zero. -/
theorem finitePart [Finite C] (hr : 1 ≤ r) (_hm : r ≤ m) :
    ∃ n, ∀ f : Finset ℕ → C, Good r m n f := by
  by_contra! h
  have levels (n : ℕ) : ∃ v : Node C r m, level v = n := by
    obtain ⟨f,hf⟩ := h n
    exact ⟨⟨(n,cut r n f),restrictBad hf le_rfl⟩,rfl⟩
  let inst : Infinite (Node C r m) := Infinite.of_surjective level levels
  obtain ⟨root,z⟩ := levels 0
  obtain ⟨p,hp,e⟩ := Konig.path edge root (connected hr root z) branching
  have lv (i : ℕ) : level (p i) = i := by
    induction i with
    | zero => rw [hp,z]
    | succ i ih => rw [(e i).1,ih]
  let b (s : Finset ℕ) := s.exists_nat_subset_range.choose
  let f (s : Finset ℕ) := paint (p (b s)) s
  have agree (s : Finset ℕ) (hs : s.card = r) (n : ℕ) (hn : s ⊆ range n) :
      f s = paint (p n) s := by
    have stable (i j : ℕ) (lt : i ≤ j) (sub : s ⊆ range i) :
        paint (p i) s = paint (p j) s := by
      induction j,lt using Nat.le_induction with
      | base => rfl
      | succ j le ih =>
        have small := sub.trans (range_mono le)
        exact ih.trans (by simpa [cut,lv,small,hs] using (congrFun (e j).2 s).symm)
    rcases le_total (b s) n with l|l
    · exact stable _ _ l s.exists_nat_subset_range.choose_spec
    exact (stable _ _ l hn).symm
  obtain ⟨Y,_,inf,c,mono⟩ := infinitePart r hr _ Set.infinite_univ f
  obtain ⟨T,sub,card⟩ := inf.exists_subset_card_eq m
  obtain ⟨n,small⟩ := T.exists_nat_subset_range
  apply (p n).property.1
  refine ⟨T,by change T ⊆ range (level (p n)); rw [lv]; exact small,card,c,?_⟩
  intro s st hs
  exact (agree s hs n (Finset.Subset.trans st small)).symm.trans (mono s (st.trans sub) hs)

/-- comb.ramsey.hypergraph.proof, both conclusions for one palette and arity. -/
theorem ramsey [Finite C] (hr : 1 ≤ r) :
    (∀ (S : Set X), S.Infinite → ∀ f : Finset X → C,
      ∃ Y ⊆ S, Set.Infinite Y ∧ ∃ c, Uniform f r Y c) ∧
    (∀ m ≥ r, ∃ n, ∀ f : Finset ℕ → C, Good r m n f) :=
  ⟨infinitePart r hr,fun _ hm => finitePart hr hm⟩

end Arche.Lessons.Ramsey.Hypergraph
