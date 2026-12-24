import Mathlib

namespace Arche.Lessons.Colourings.GallaiRoy

open Relation Finset
open scoped Classical
variable {V : Type} {D : V → V → Prop}

def DAG (F : V → V → Prop) := ∀ x, ¬TransGen F x x

lemma addArc (hd : DAG D) {u v : V} (ne : u ≠ v) (back : ¬TransGen D v u) :
    DAG (fun x y => D x y ∨ x = u ∧ y = v) := by
  intro x loop
  have split : ∀ {y}, TransGen (fun a b => D a b ∨ a = u ∧ b = v) x y →
      TransGen D x y ∨ ReflTransGen D x u ∧ ReflTransGen D v y := by
    intro y p
    induction p with
    | single e =>
      rcases e with e | ⟨rfl,rfl⟩
      · exact .inl (.single e)
      · exact .inr ⟨.refl,.refl⟩
    | tail _ e ih =>
      rcases e with e | ⟨rfl,rfl⟩
      · exact ih.elim (fun h => .inl (.tail h e)) fun h => .inr ⟨h.1,.tail h.2 e⟩
      · exact .inr ⟨ih.elim (fun h => h.to_reflTransGen) And.left,.refl⟩
  rcases split loop with h | ⟨a,b⟩
  · exact hd x h
  exact (reflTransGen_iff_eq_or_transGen.mp (b.trans a)).elim ne back

variable [Fintype V]

lemma maximalDAG (D : V → V → Prop) (irr : ∀ x, ¬D x x) :
    ∃ F : V → V → Prop, DAG F ∧ (∀ x y, F x y → D x y) ∧
      ∀ x y, D x y → F x y ∨ TransGen F y x := by
  let ok (s : Finset (V × V)) := DAG (fun x y => (x,y) ∈ s) ∧
    ∀ x y, (x,y) ∈ s → D x y
  have zero : ok ∅ := by
    refine ⟨?_,by simp⟩
    intro x h
    cases h <;> simp_all
  obtain ⟨s,hs,hm⟩ := exists_max_image (univ.filter ok) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,zero⟩⟩
  obtain ⟨hd,sub⟩ := (mem_filter.mp hs).2
  refine ⟨_,hd,sub,?_⟩
  intro x y e
  by_contra! h
  have ac := addArc hd (show x ≠ y from fun eq => irr y (eq ▸ e)) h.2
  have hi : ok (insert (x,y) s) := by
    unfold ok
    simp only [mem_insert, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · convert ac using 1
      funext a b
      exact propext or_comm
    · rintro a b (⟨rfl,rfl⟩ | hab)
      · exact e
      · exact sub a b hab
  exact (Nat.not_le_of_lt (card_lt_card (ssubset_insert h.1))) (hm _ (mem_filter.mpr ⟨mem_univ _,hi⟩))

-- Lists are recorded from the terminal vertex back to the initial one.
def chain (F : V → V → Prop) := List.IsChain (fun x y => F y x)

omit [Fintype V] in
lemma simple (hd : DAG D) {l : List V} (p : chain D l) : l.Nodup := by
  let R := fun x y => TransGen D y x
  let : Trans R R R := ⟨fun a b => b.trans a⟩
  have c : l.IsChain R := List.IsChain.imp (fun _ _ h => TransGen.single h) p
  change l.Pairwise (· ≠ ·)
  apply c.pairwise.imp
  intro x y h eq
  subst y
  exact hd x h

lemma longest (hd : DAG D) (v : V) :
    ∃ l : List V, chain D (v::l) ∧ ∀ t, chain D (v::t) → t.length ≤ l.length := by
  let s := (range (Fintype.card V)).filter fun n => ∃ t, chain D (v::t) ∧ t.length = n
  have mem (t : List V) (ht : chain D (v::t)) : t.length ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (by simpa using (simple hd ht).length_le_card),t,ht,rfl⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image s id ⟨_,mem [] (by simp [chain])⟩
  obtain ⟨l,hl,rfl⟩ := (mem_filter.mp hk).2
  exact ⟨l,hl,fun t ht => hmax _ (mem t ht)⟩

def Orients (G : SimpleGraph V) (F : V → V → Prop) :=
  (∀ x y, G.Adj x y ↔ F x y ∨ F y x) ∧ ∀ x y, F x y → ¬ F y x

/-- comb.chromatic.gallai-roy.proof -/
theorem gallaiRoy [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    (col : G.Colorable k) (least : ∀ n : ℕ, G.Colorable n → k ≤ n) :
    (∀ F, Orients G F → ∃ l : List V, chain F l ∧ l.Nodup ∧ k ≤ l.length) ∧
    ∃ F, Orients G F ∧ ∀ l : List V, chain F l → l.Nodup → l.length ≤ k := by
  constructor
  · intro F ho
    obtain ⟨A,hd,sub,maxi⟩ := maximalDAG F fun x h => ho.2 x x h h
    choose l path best using longest hd
    let c (x : V) := (l x).length
    have inc {x y} (e : A x y) : c x < c y :=
      best y (x::l x) (List.isChain_cons_cons.mpr ⟨e,path x⟩)
    have diff {x y} (e : F x y) : c x ≠ c y := by
      rcases maxi x y e with a | p
      · exact (inc a).ne
      suffices c y < c x from this.ne'
      clear e
      induction p with
      | single a => exact inc a
      | tail _ a ih => exact ih.trans (inc a)
    obtain ⟨v,_,hv⟩ := exists_max_image univ c univ_nonempty
    have good : G.Colorable (c v + 1) := by
      refine ⟨SimpleGraph.Coloring.mk (fun w => (⟨c w,Nat.lt_succ_of_le (hv w (mem_univ _))⟩ : Fin (c v + 1))) ?_⟩
      intro x y e eq
      exact ((ho.1 x y).mp e).elim (fun a => diff a (congrArg Fin.val eq))
        fun a => diff a (congrArg Fin.val eq.symm)
    exact ⟨v::l v,List.IsChain.imp (fun _ _ => sub _ _) (path v),simple hd (path v),least _ good⟩
  · obtain ⟨f⟩ := col
    let F (x y : V) := G.Adj x y ∧ f x < f y
    refine ⟨F,⟨?_,fun _ _ a b => a.2.not_ge b.2.le⟩,?_⟩
    · intro x y
      exact ⟨fun e => (lt_or_gt_of_ne (f.valid e)).imp (fun h => ⟨e,h⟩) (fun h => ⟨e.symm,h⟩),
        fun h => h.elim And.left fun a => a.1.symm⟩
    intro l p _
    have h : (l.map f).IsChain (· > ·) := by
      rw [List.isChain_map]
      exact List.IsChain.imp (fun _ _ a => a.2) p
    simpa using h.pairwise.nodup.length_le_card

end Arche.Lessons.Colourings.GallaiRoy
