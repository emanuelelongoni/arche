import Mathlib
import Arche.Lessons.Graphs.Basic

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Arche.Lessons.Graphs.Prufer

abbrev Trees (V : Type) := {G : SimpleGraph V // G.IsTree}
variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
abbrev Rest (l : V) := {x : V // x ≠ l}

lemma size (l : V) : Fintype.card (Rest l) = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (· = l), Fintype.card_subtype_eq]

def cut (G : SimpleGraph V) (l : V) : SimpleGraph (Rest l) :=
  G.induce {l}ᶜ

def attach (l : V) (a : Rest l) (H : SimpleGraph (Rest l)) : SimpleGraph V where
  Adj x y := if hx : x = l then y = a.val else if hy : y = l then x = a.val
    else H.Adj ⟨x,hx⟩ ⟨y,hy⟩
  symm := by
    constructor
    intro x y
    split_ifs <;> first | exact fun h => h.symm | grind
  loopless := by
    constructor
    intro x
    split_ifs <;> simp_all [Ne.symm a.property]

lemma changeDegree (G : SimpleGraph V) (l : V) (a : Rest l)
    (ha : ∀ y, G.Adj l y ↔ y = a.val) (x : Rest l) :
    G.degree x.val = (cut G l).degree x + if a.val = x.val then 1 else 0 := by
  have he : G.neighborFinset x.val =
      ((cut G l).neighborFinset x).image Subtype.val ∪
        (if a.val = x.val then {l} else ∅) := by
    ext y
    rw [mem_neighborFinset, mem_union, mem_image]
    by_cases h : y = l
    · subst y
      rw [adj_comm, ha]
      split <;> simp_all [eq_comm]
    · have h' : G.Adj x.val y ↔ ∃ z : Rest l, z ∈ (cut G l).neighborFinset x ∧ z.val = y := by
        simp only [mem_neighborFinset]
        exact ⟨fun e => ⟨⟨y,h⟩,e,rfl⟩, by rintro ⟨z,e,rfl⟩; exact e⟩
      split <;> simp [h, h']
  rw [← card_neighborFinset_eq_degree, he, card_union_of_disjoint,
    card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree]
  · split <;> simp
  · rw [Finset.disjoint_left]
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    split <;> simp [z.property]

def Matches (G : SimpleGraph V) (w : Fin n → V) : Prop :=
  ∀ x, G.degree x = 1 + ∑ i, if w i = x then 1 else 0

lemma leaf {G : SimpleGraph V} {w : Fin n → V} (h : Matches G w) (x : V) :
    G.degree x = 1 ↔ ∀ i, w i ≠ x := by
  simp [h x]

lemma treeOfMatches (hc : Fintype.card V = n + 2) {G : SimpleGraph V}
    {w : Fin n → V} (h : Matches G w) (c : G.Connected) : G.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨c, ?_⟩
  have hd := G.sum_degrees_eq_twice_card_edges
  unfold Matches at h
  simp_rw [h, sum_add_distrib] at hd
  rw [sum_comm (s := univ) (t := univ)] at hd
  simp [hc] at hd
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
  omega

lemma extend (G : SimpleGraph V) (l : V) (a : Rest l)
    (ha : ∀ y, G.Adj l y ↔ y = a.val) (w : Fin (n+1) → V)
    (u : Fin n → Rest l) (h0 : w 0 = a.val) (hs : ∀ i, w i.succ = (u i).val)
    (hm : Matches (cut G l) u) : Matches G w := by
  intro x
  rw [Fin.sum_univ_succ, h0]
  by_cases hx : x = l
  · subst x
    have d : G.degree l = 1 := degree_eq_one_iff_existsUnique_adj.mpr
      ⟨a.val, (ha _).mpr rfl, fun y hy => (ha y).mp hy⟩
    simp [hs, d, a.property, (u _).property]
  · let z : Rest l := ⟨x,hx⟩
    rw [changeDegree G l a ha z, hm z]
    simp only [hs, Subtype.ext_iff, z]
    omega

def first [Nontrivial V] (T : Trees V) : V :=
  (univ.filter fun x => T.val.degree x = 1).min' (by
    obtain ⟨v,hv⟩ := T.property.exists_vert_degree_one_of_nontrivial
    exact ⟨v, by simp [hv]⟩)

lemma spec [Nontrivial V] (T : Trees V) :
    T.val.degree (first T) = 1 ∧ ∀ x, T.val.degree x = 1 → first T ≤ x := by
  unfold first
  exact ⟨(mem_filter.mp (min'_mem (univ.filter fun x => T.val.degree x = 1) _)).2, fun x hx => min'_le _ _ (by simp [hx])⟩

omit [LinearOrder V] in
lemma nbr (T : Trees V) (l : V) (h : T.val.degree l = 1) :
    ∃ a : Rest l, ∀ y, T.val.Adj l y ↔ y = a.val := by
  obtain ⟨a,ha,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp h
  exact ⟨⟨a,ha.ne.symm⟩, fun y => ⟨hu y, fun e => e.symm ▸ ha⟩⟩

def smaller (T : Trees V) (l : V) (h : T.val.degree l = 1) : Trees (Rest l) :=
  ⟨cut T.val l, T.property.connected.induce_compl_singleton_of_degree_eq_one h,
    T.property.2.induce _⟩

omit [Fintype V] in
lemma restore (G : SimpleGraph V) (l : V) (a : Rest l)
    (ha : ∀ y, G.Adj l y ↔ y = a.val) : G = attach l a (cut G l) := by
  ext x y
  simp only [attach]
  split_ifs with hx hy
  · subst x; exact ha y
  · subst y; rw [adj_comm]; exact ha x
  · rfl

lemma two (hc : Fintype.card V = 2) [Nontrivial V] (T : Trees V) :
    T.val = ⊤ := by
  ext x y
  rw [top_adj]
  refine ⟨Adj.ne, fun h => ?_⟩
  obtain ⟨z,hz⟩ := T.property.connected.preconnected.exists_adj_of_nontrivial x
  have : Subsingleton (Rest x) := Fintype.card_le_one_iff_subsingleton.mp (by rw [size,hc])
  have e : y = z := congrArg Subtype.val
    (Subsingleton.elim (⟨y,h.symm⟩ : Rest x) ⟨z,hz.ne.symm⟩)
  exact e.symm ▸ hz

omit [Fintype V] in
lemma joined (l : V) (a : Rest l) (H : Trees (Rest l)) :
    (attach l a H.val).Connected := by
  let G := attach l a H.val
  have eq : cut G l = H.val := by
    ext x y
    change G.Adj x.val y.val ↔ _
    simp [G, attach, x.property, y.property]
  have c : (cut G l).Connected := eq.symm ▸ H.property.connected
  have reach (x : V) : G.Reachable l x := by
    by_cases h : x = l
    · subst x; exact Reachable.rfl
    have e : G.Adj l a.val := by simp [G, attach]
    exact e.reachable.trans ((c.preconnected a ⟨x,h⟩).map
      (Embedding.induce (G := G) {l}ᶜ).toHom)
  have : Nonempty V := ⟨l⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

/-- comb.graphs.cayley.proof-by-words. Delete the least leaf, recording its neighbour.
The degree invariant identifies the leaf again from the missing letters. -/
theorem code (hc : Fintype.card V = n + 2) :
    ∃ e : Trees V ≃ (Fin n → V), ∀ T, Matches T.val (e T) := by
  induction n generalizing V with
  | zero =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hm (w : Fin 0 → V) : Matches ⊤ w := by
      intro x
      simp only [Finset.univ_eq_empty, sum_empty, add_zero]
      convert (complete_graph_degree x).trans (show Fintype.card V - 1 = 1 by rw [hc]) using 1
      congr 1; exact Subsingleton.elim _ _
    have ht : (⊤ : SimpleGraph V).IsTree := treeOfMatches hc (hm Fin.elim0)
      ⟨fun x y => by
        by_cases h : x = y
        · subst y; exact Reachable.rfl
        exact (show (⊤ : SimpleGraph V).Adj x y by simpa using h).reachable⟩
    refine ⟨⟨fun _ => Fin.elim0, fun _ => ⟨⊤,ht⟩,
      fun T => Subtype.ext (two hc T).symm, fun _ => Subsingleton.elim _ _⟩, ?_⟩
    intro T
    change Matches T.val Fin.elim0
    rw [two hc T]
    exact hm _
  | succ n ih =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    choose e he using fun l : V => ih (V := Rest l) (by rw [size]; omega)
    have enc (T : Trees V) : ∃ w : Fin (n+1) → V, Matches T.val w ∧
        ∀ l, first T = l → ∃ (a : Rest l) (H : Trees (Rest l)),
          T.val = attach l a H.val ∧ w 0 = a.val ∧ ∀ i, w i.succ = (e l H i).val := by
      let l := first T
      obtain ⟨a,ha⟩ := nbr T l (spec T).1
      let H := smaller T l (spec T).1
      let w : Fin (n+1) → V := Fin.cons a.val (fun i => (e l H i).val)
      have hs (i : Fin n) : w i.succ = (e l H i).val := by simp [w]
      refine ⟨w, extend _ l a ha w (e l H) (by simp [w]) hs (he l H), ?_⟩
      rintro _ rfl
      exact ⟨a,H,restore _ _ _ ha, by simp [w],hs⟩
    choose f hm hf using enc
    have least (T : Trees V) : IsLeast {x | ∀ i, f T i ≠ x} (first T) :=
      ⟨(leaf (hm T) _).mp (spec T).1, fun x hx => (spec T).2 _ ((leaf (hm T) x).mpr hx)⟩
    have inj : Function.Injective f := by
      intro S T h
      have ls := least S
      rw [h] at ls
      obtain ⟨a,H,g,p,q⟩ := hf S (first T) (ls.unique (least T))
      obtain ⟨b,K,g',p',q'⟩ := hf T _ rfl
      rw [h] at p q
      have ab : a = b := Subtype.ext (p.symm.trans p')
      have hk : H = K := (e _).injective (funext fun i => Subtype.ext ((q i).symm.trans (q' i)))
      exact Subtype.ext (by rw [g,g',ab,hk])

    have surj : Function.Surjective f := by
      intro w
      have ex : ∃ x, ∀ i, w i ≠ x := by
        by_contra! h
        have b := Fintype.card_le_of_surjective w h
        rw [Fintype.card_fin] at b
        omega
      let s := univ.filter fun x => ∀ i, w i ≠ x
      have ne : s.Nonempty := by obtain ⟨x,hx⟩ := ex; exact ⟨x,by simp [s,hx]⟩
      let l := s.min' ne
      have hl : IsLeast {x | ∀ i, w i ≠ x} l :=
        ⟨(mem_filter.mp (min'_mem s ne)).2, fun x hx => min'_le s x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
      let a : Rest l := ⟨w 0,hl.1 0⟩
      let u : Fin n → Rest l := fun i => ⟨w i.succ,hl.1 _⟩
      let H := (e l).symm u
      let G := attach l a H.val
      have g : cut G l = H.val := by
        ext x y
        change G.Adj x.val y.val ↔ _
        simp [G, attach, x.property, y.property]
      have hG : Matches G w := by
        apply extend G l a (by simp [G, attach]) w u rfl (fun _ => rfl)
        rw [g]
        simpa [H] using he l H
      let T : Trees V := ⟨G,treeOfMatches hc hG (joined l a H)⟩
      have hl' : first T = l := IsLeast.unique
        (show IsLeast {x | ∀ i, w i ≠ x} (first T) from
          ⟨(leaf hG _).mp (spec T).1, fun x hx => (spec T).2 _ ((leaf hG x).mpr hx)⟩) hl
      obtain ⟨b,K,k,p,q⟩ := hf T l hl'
      change G = _ at k
      have ba : b = a := by
        have adj : G.Adj l b.val := by rw [k]; simp [attach]
        exact Subtype.ext (by simpa [G, attach] using adj)
      have kh : K = H := by
        apply Subtype.ext
        rw [← g,k]
        ext x y
        change _ ↔ (attach l b K.val).Adj x.val y.val
        simp [attach, x.property, y.property]
      refine ⟨T, funext (Fin.cases (p.trans (congrArg Subtype.val ba)) ?_)⟩
      intro i
      rw [q,kh]
      simp [H,u]
    exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,hm⟩

/-- comb.graphs.cayley.proof-by-words. Count all words. -/
theorem cayley (hc : Fintype.card V = n + 2) :
    Nat.card (Trees V) = (n+2)^n := by
  obtain ⟨e,_⟩ := code hc
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,hc]

end Arche.Lessons.Graphs.Prufer
