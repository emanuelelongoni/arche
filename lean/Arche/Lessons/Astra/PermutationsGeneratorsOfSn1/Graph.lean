import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Graph
open Equiv Equiv.Perm SimpleGraph
variable {n : ℕ} (T : Set (Perm (Fin n)))

def graph : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ swap a b ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [swap_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev cc := (graph T).connectedComponentMk
abbrev Comp := (graph T).ConnectedComponent

lemma path {a b : Fin n} (h : cc T a = cc T b) : swap a b ∈ Subgroup.closure T := by
  have hr := ((graph T).reachable_iff_reflTransGen a b).mp (ConnectedComponent.eq.mp h)
  clear h
  induction hr with
  | refl => rw [swap_self]; exact Subgroup.one_mem _
  | tail _ hl ih => exact SubmonoidClass.swap_mem_trans _ ih (Subgroup.subset_closure hl.2)

def preserve : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ x, cc T (g x) = cc T x}
  one_mem' := fun _ => rfl
  mul_mem' {g h} hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

lemma cycles (l : List (Fin n)) (c : Comp T) (h : ∀ x ∈ l, cc T x = c) :
    l.formPerm ∈ Subgroup.closure T := by
  induction l with
  | nil => exact (Subgroup.closure T).one_mem
  | cons x l ih =>
    cases l with
    | nil => exact (Subgroup.closure T).one_mem
    | cons y l =>
      rw [List.formPerm_cons_cons]
      exact Subgroup.mul_mem _ (path T ((h x (by simp)).trans (h y (by simp)).symm))
        (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

lemma generated (hT : ∀ g ∈ T, g.IsSwap) : Subgroup.closure T = preserve T := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨a,b,hab,rfl⟩ := hT g hg
    have e : cc T a = cc T b := ConnectedComponent.eq.mpr
      (Adj.reachable (show (graph T).Adj a b from ⟨hab,hg⟩))
    intro x
    by_cases h : x = a
    · subst x; rw [swap_apply_left]; exact e.symm
    by_cases h' : x = b
    · subst x; rw [swap_apply_right]; exact e
    rw [swap_apply_of_ne_of_ne h h']
  · intro g
    induction g using Equiv.Perm.cycle_induction_on with
    | base_one => exact fun _ => Subgroup.one_mem _
    | base_cycles g hg =>
      intro h
      obtain ⟨x,hx,_⟩ := (show IsCycle g from hg)
      have hh : ∀ y ∈ g.toList x, cc T y = cc T x := by
        intro y hy
        obtain ⟨i,_,_,rfl⟩ := SameCycle.exists_pow_eq g (mem_toList_iff.mp hy).1
        exact (show g ^ i ∈ preserve T from Subgroup.pow_mem _ h i) x
      have := cycles T _ _ hh
      rw [formPerm_toList, hg.cycleOf_eq hx] at this
      exact this
    | induction_disjoint g k hd _ ig ik =>
      intro h
      apply Subgroup.mul_mem _ (ig ?_) (ik ?_)
      · intro x
        rcases hd x with e|e
        · rw [e]
        · simpa [e] using (show cc T ((g*k) x) = cc T x from h x)
      · intro x
        rcases hd x with e|e
        · rw [hd.commute.eq] at h
          simpa [e] using (show cc T ((k*g) x) = cc T x from h x)
        · rw [e]

lemma criterion (hT : ∀ g ∈ T, g.IsSwap) (g : Perm (Fin n)) :
    g ∈ Subgroup.closure T ↔ ∀ c : Comp T, g '' c.supp = c.supp := by
  rw [generated T hT]
  constructor
  · intro h c
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (h y).trans hy
    · intro hx
      exact ⟨g⁻¹ x,(show g⁻¹ ∈ preserve T from (preserve T).inv_mem h) x |>.trans hx,
        g.apply_symm_apply x⟩
  · intro h x
    change g x ∈ (cc T x).supp
    rw [← h]
    exact ⟨x,rfl,rfl⟩

abbrev Part (c : Comp T) := {x // cc T x = c}

def assemble (p : ∀ c : Comp T, Perm (Part T c)) (x : Fin n) : Fin n :=
  (p (cc T x) ⟨x,rfl⟩).val

lemma onPart (p : ∀ c : Comp T, Perm (Part T c)) (c : Comp T) (x : Part T c) :
    assemble T p x.val = (p c x).val := by
  obtain ⟨x,rfl⟩ := x
  rfl

def independent : preserve T ≃ (∀ c : Comp T, Perm (Part T c)) where
  toFun g c := g.val.subtypePerm (p := fun x => cc T x = c) fun x => by rw [g.property x]
  invFun p := ⟨⟨assemble T p, assemble T (fun c => (p c)⁻¹), fun x => by
    change assemble T _ (p (cc T x) ⟨x,rfl⟩).val = _
    rw [onPart]; simp, fun x => by
    change assemble T _ ((p (cc T x))⁻¹ ⟨x,rfl⟩).val = _
    rw [onPart]; simp⟩, fun x => (p (cc T x) ⟨x,rfl⟩).property⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv p := funext fun c => Equiv.ext fun x => Subtype.ext (onPart T p c x)

lemma order (hT : ∀ g ∈ T, g.IsSwap) :
    Nat.card (Subgroup.closure T) =
      letI := Fintype.ofFinite (Comp T)
      ∏ c : Comp T, c.supp.ncard.factorial := by
  let := Fintype.ofFinite (Comp T)
  rw [generated T hT,Nat.card_congr (independent T),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro c _
  rw [Nat.card_perm, ← Nat.card_coe_set_eq]
  rfl

lemma connected (hn : 2 ≤ n) (hT : ∀ g ∈ T, g.IsSwap) :
    Subgroup.closure T = ⊤ ↔ (graph T).Connected := by
  rw [generated T hT]
  constructor
  · intro ht
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun x y => ConnectedComponent.eq.mp ?_⟩
    have hs : swap x y ∈ preserve T := by rw [ht]; exact Subgroup.mem_top _
    have := hs y
    rw [swap_apply_right] at this
    exact this
  · intro h
    exact (Subgroup.eq_top_iff' _).mpr (fun g x => ConnectedComponent.eq.mpr (h _ _))

lemma lowerStep (a b : Fin n) :
    Nat.card (Comp T) ≤ Nat.card (Comp (insert (swap a b) T)) + 1 := by
  classical
  let U := insert (swap a b) T
  let f := fun c : Comp T => if c = cc T a then cc T b else c
  have equ (x y : Fin n) (e : cc U x = cc U y) : f (cc T x) = f (cc T y) := by
    have hr := ((graph U).reachable_iff_reflTransGen x y).mp (ConnectedComponent.eq.mp e)
    clear e
    induction hr with
    | refl => rfl
    | @tail v w _ h ih =>
      apply ih.trans
      rcases (show swap v w ∈ insert (swap a b) T from h.2) with he|he
      · have key : f (cc T a) = f (cc T b) := by simp [f]
        have hv : swap a b v ≠ v := by rw [← he,swap_apply_left]; exact h.1.symm
        have hw : w = swap a b v := by rw [← he,swap_apply_left]
        have := (swap_apply_ne_self_iff.mp hv)
        rcases this.2 with rfl|rfl
        · rw [hw,swap_apply_left]; exact key
        · rw [hw,swap_apply_right]; exact key.symm
      · exact congrArg f (ConnectedComponent.eq.mpr
          (Adj.reachable (show (graph T).Adj v w from ⟨h.1,he⟩)))
  choose rep rep_ok using fun c : Comp T => c.nonempty_supp
  let A : Set (Comp T) := {cc T a}ᶜ
  have inj : Function.Injective (fun c : A => cc U (rep c.val)) := by
    intro c d h
    have e := equ _ _ h
    have hc : cc T (rep c.val) = c.val := rep_ok c.val
    have hd : cc T (rep d.val) = d.val := rep_ok d.val
    rw [hc,hd] at e
    have cne : c.val ≠ cc T a := c.property
    have dne : d.val ≠ cc T a := d.property
    exact Subtype.ext (by simpa [f,cne,dne] using e)
  have hc := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_coe_set_eq] at hc
  have hu : A ∪ {cc T a} = Set.univ := Set.compl_union_self _
  have := Set.ncard_union_le A {cc T a}
  rw [hu, Set.ncard_univ, Set.ncard_singleton] at this
  exact this.trans (Nat.add_le_add_right hc _)

lemma lower (hT : ∀ g ∈ T, g.IsSwap) : n ≤ Nat.card (Comp T) + T.ncard := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty =>
    have inj : Function.Injective (cc (∅ : Set (Perm (Fin n)))) := by
      intro x y he
      have hr := ((graph ∅).reachable_iff_reflTransGen x y).mp (ConnectedComponent.eq.mp he)
      clear he
      induction hr with
      | refl => rfl
      | tail _ h _ => exact False.elim h.2
    simpa using Nat.card_le_card_of_injective _ inj
  | @insert g T hn hf ih =>
    have h := ih (fun x hx => hT x (Set.mem_insert_of_mem _ hx))
    obtain ⟨a,b,_,rfl⟩ := hT g (Set.mem_insert _ _)
    rw [Set.ncard_insert_of_notMem hn hf]
    have := lowerStep T a b
    omega

theorem certificate (hn : 2 ≤ n) (hT : ∀ g ∈ T, g.IsSwap) :
    (∀ g : Perm (Fin n), g ∈ Subgroup.closure T ↔ ∀ c : Comp T, g '' c.supp = c.supp) ∧
    (Nat.card (Subgroup.closure T) =
      letI := Fintype.ofFinite (Comp T)
      ∏ c : Comp T, c.supp.ncard.factorial) ∧
    (Subgroup.closure T = ⊤ ↔ (graph T).Connected) ∧
    (Subgroup.closure T = ⊤ → n - 1 ≤ T.ncard) := by
  refine ⟨criterion T hT,order T hT,connected T hn hT,fun h => ?_⟩
  have hc : Nat.card (Comp T) = 1 :=
    card_connectedComponent_eq_one_iff.mpr ((connected T hn hT).mp h)
  have := lower T hT
  omega

end Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Graph
