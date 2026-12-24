import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Step 1 of grp.root-systems.coxeter-number.proof: the products of the same generators in two
orders are conjugate if the graph of the pairs that do not commute is a forest. -/

namespace Arche.Lessons.RootSystems.Orders

variable {G ι : Type*} [Group G] (f : ι → G)

/-- The two kinds of moves: exchange of neighbours that commute, first factor to the end. -/
inductive Step : List ι → List ι → Prop
  | swap (p q : List ι) (i j : ι) (hc : Commute (f i) (f j)) :
      Step (p ++ i :: j :: q) (p ++ j :: i :: q)
  | rot (i : ι) (y : List ι) : Step (i :: y) (y ++ [i])

/-- Connected by moves. -/
abbrev Moves : List ι → List ι → Prop := Relation.EqvGen (Step f)

variable {f}

lemma Moves.perm {l l' : List ι} (h : Moves f l l') : l.Perm l' := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap p q i j _ => exact (List.Perm.swap j i q).append_left p
    | rot i y => exact (List.perm_append_singleton i y).symm
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Both moves change the product only to a conjugate one. -/
lemma Moves.conj {H : Subgroup G} {l l' : List ι} (h : Moves f l l') (hl : ∀ i ∈ l, f i ∈ H) :
    ∃ w ∈ H, (l'.map f).prod = w * (l.map f).prod * w⁻¹ := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap p q i j hc =>
      refine ⟨1, one_mem _, ?_⟩
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, one_mul,
        inv_one, mul_one]
      rw [← mul_assoc (f j), ← mul_assoc (f i), hc.eq]
    | rot i y =>
      refine ⟨(f i)⁻¹, inv_mem (hl i List.mem_cons_self), ?_⟩
      simp
  | refl => exact ⟨1, one_mem _, by simp⟩
  | symm _ _ h ih =>
    obtain ⟨w, hw, h1⟩ := ih fun i hi => hl i ((Moves.perm h).mem_iff.1 hi)
    exact ⟨w⁻¹, inv_mem hw, by rw [h1]; group⟩
  | trans _ _ _ h _ ih ih' =>
    obtain ⟨w, hw, h1⟩ := ih hl
    obtain ⟨w', hw', h2⟩ := ih' fun i hi => hl i ((Moves.perm h).mem_iff.2 hi)
    exact ⟨w' * w, mul_mem hw' hw, by rw [h2, h1]; group⟩

/-- Moves of the second kind rotate a product. -/
lemma moves_rotate (p q : List ι) : Moves f (p ++ q) (q ++ p) := by
  induction p generalizing q with
  | nil => simpa using Relation.EqvGen.refl q
  | cons i p ih =>
    have h1 : Moves f (i :: (p ++ q)) (p ++ q ++ [i]) := .rel _ _ (.rot i _)
    have h2 := ih (q ++ [i])
    refine .trans _ _ _ h1 ?_
    simpa using h2

/-- A factor that commutes with all factors of `y` can pass through `y`. -/
lemma moves_pass (p y : List ι) (k : ι) (hc : ∀ i ∈ y, Commute (f i) (f k)) :
    Moves f (p ++ (y ++ [k])) (p ++ k :: y) := by
  induction y generalizing p with
  | nil => exact .refl _
  | cons i y ih =>
    have h1 := ih (p ++ [i]) fun j hj => hc j (List.mem_cons_of_mem _ hj)
    have h2 : Moves f (p ++ i :: k :: y) (p ++ k :: i :: y) :=
      .rel _ _ (.swap p y i k (hc i List.mem_cons_self))
    simp only [List.append_assoc, List.singleton_append] at h1
    exact .trans _ _ _ h1 h2

/-- Moves can be done in the presence of a last factor `s_k` that commutes with all other
factors except possibly `s_j`. -/
lemma moves_extend {y y' : List ι} (h : Moves f y y') {k j : ι} (hn : y.Nodup)
    (hc : ∀ i ∈ y, i ≠ j → Commute (f i) (f k)) : Moves f (y ++ [k]) (y' ++ [k]) := by
  induction h with
  | rel _ _ h =>
    cases h with
    | swap p q i i' hc' => simpa using Relation.EqvGen.rel _ _ (Step.swap p (q ++ [k]) i i' hc')
    | rot i y =>
      have h1 : Moves f (i :: (y ++ [k])) (y ++ [k] ++ [i]) := .rel _ _ (.rot i _)
      by_cases hi : i = j
      · -- `s_i y s_k ↦ s_i s_k y ↦ s_k y s_i ↦ y s_i s_k`
        have h2 := moves_pass [i] y k fun l hl => hc l (List.mem_cons_of_mem _ hl) (by
          rintro rfl; exact (List.nodup_cons.1 hn).1 (hi ▸ hl))
        have h3 : Moves f (i :: k :: y) (k :: y ++ [i]) := .rel _ _ (.rot i _)
        have h4 : Moves f (k :: (y ++ [i])) (y ++ [i] ++ [k]) := .rel _ _ (.rot k _)
        exact .trans _ _ _ h2 (.trans _ _ _ h3 h4)
      · -- `s_i y s_k ↦ y s_k s_i ↦ y s_i s_k`
        have h2 : Moves f (y ++ k :: i :: []) (y ++ i :: k :: []) :=
          .rel _ _ (.swap y [] k i (hc i List.mem_cons_self hi).symm)
        simp only [List.append_assoc, List.singleton_append] at h1 ⊢
        exact .trans _ _ _ h1 h2
  | refl => exact .refl _
  | symm _ _ h ih =>
    have hp := Moves.perm h
    exact .symm _ _ (ih (hp.nodup_iff.2 hn) fun i hi => hc i (hp.mem_iff.1 hi))
  | trans _ _ _ h _ ih ih' =>
    have hp := Moves.perm h
    exact .trans _ _ _ (ih hn hc) (ih' (hp.nodup_iff.1 hn) fun i hi => hc i (hp.mem_iff.2 hi))

/-- Any order can be changed into any other one, if every nonempty set of the generators
contains one that commutes with all others except at most one. -/
theorem moves_of_perm {D : Set ι} (hleaf : ∀ S : Finset ι, S.Nonempty → (S : Set ι) ⊆ D →
      ∃ k ∈ S, ∃ j, ∀ i ∈ S, i ≠ k → i ≠ j → Commute (f i) (f k))
    {l l' : List ι} (hD : ∀ i ∈ l, i ∈ D) (hn : l.Nodup) (hp : l.Perm l') : Moves f l l' := by
  classical
  induction hm : l.length generalizing l l' with
  | zero =>
    rw [List.length_eq_zero_iff] at hm; subst hm
    rw [List.nil_perm.1 hp]; exact .refl _
  | succ m ih =>
    have hne : l.toFinset.Nonempty := by
      rw [List.toFinset_nonempty_iff]; rintro rfl; simp at hm
    obtain ⟨k, hk, j, hj⟩ := hleaf l.toFinset hne fun i hi => hD i (by simpa using hi)
    rw [List.mem_toFinset] at hk
    have key : ∀ l : List ι, k ∈ l → ∃ y, Moves f l (y ++ [k]) := by
      intro l hl
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hl
      exact ⟨q ++ p, by simpa using moves_rotate (f := f) (p ++ [k]) q⟩
    obtain ⟨y, hy⟩ := key l hk
    obtain ⟨y', hy'⟩ := key l' (hp.mem_iff.1 hk)
    have h1 : (y ++ [k]).Nodup := hy.perm.nodup_iff.1 hn
    have h2 : (y ++ [k]).Perm (y' ++ [k]) := hy.perm.symm.trans (hp.trans hy'.perm)
    have h3 : y.Nodup := (List.nodup_append.1 h1).1
    have h4 : ∀ i ∈ y, i ∈ l := fun i hi => hy.perm.mem_iff.2 (by simp [hi])
    have h5 : k ∉ y := fun h6 => by
      exact (List.nodup_append.1 h1).2.2 k h6 k (by simp) rfl
    have h6 : Moves f y y' := by
      refine ih (fun i hi => hD i (h4 i hi)) h3 ((List.perm_append_right_iff [k]).1 h2) ?_
      have := hy.perm.length_eq
      simp at this; omega
    refine .trans _ _ _ hy (.trans _ _ _ (moves_extend h6 (j := j) h3 ?_) (.symm _ _ hy'))
    exact fun i hi hij => hj i (by simpa using h4 i hi) (fun h7 => h5 (h7 ▸ hi)) hij

end Arche.Lessons.RootSystems.Orders
