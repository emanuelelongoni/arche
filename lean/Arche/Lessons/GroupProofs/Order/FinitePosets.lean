import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# Finite posets: maximal elements, monotone bijections, completeness

Certificates for five proofs of the order cluster: two that every element of a finite poset lies below a
maximal one, two on monotone bijections of finite posets, and one that finite lattices are complete.
-/

namespace Arche.Lessons.GroupProofs.Order.FinitePosets

/-- The theorem on finite posets for one poset `P`: a maximal element above each element, a maximal and
a minimal element if `P` is not empty, and the only maximal element, if there is just one, is
greatest. -/
def HasMaximalAbove (P : Type*) [PartialOrder P] : Prop :=
  (∀ x : P, ∃ m, (∀ y, ¬ m < y) ∧ x ≤ m) ∧
  (Nonempty P → (∃ m : P, ∀ y, ¬ m < y) ∧ ∃ m : P, ∀ y, ¬ y < m) ∧
  (∀ m : P, (∀ y, ¬ m < y) → (∀ m', (∀ y, ¬ m' < y) → m' = m) → ∀ x, x ≤ m)

/-- The climb: step to a strictly larger element as long as there is one. -/
noncomputable def step {P : Type*} [PartialOrder P] (x : P) : P := by
  classical exact if h : ∃ y, x < y then h.choose else x

theorem lt_step {P : Type*} [PartialOrder P] {x : P} (h : ∃ y, x < y) : x < step x := by
  unfold step
  rw [dite_eq_left h]
  exact h.choose_spec

theorem le_step {P : Type*} [PartialOrder P] (x : P) : x ≤ step x := by
  by_cases h : ∃ y, x < y
  · exact (lt_step h).le
  · unfold step
    rw [dite_eq_right h]

/-- The climb from `x` reaches a maximal element after fewer than `|P|` steps. -/
theorem climb {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    ∃ i < Nat.card P, (∀ y, ¬ step^[i] x < y) ∧ x ≤ step^[i] x := by
  have up : ∀ i, x ≤ step^[i] x := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (le_step _)
  by_contra hno
  have climbs : ∀ i < Nat.card P, step^[i] x < step^[i + 1] x := by
    intro i hi
    rw [Function.iterate_succ_apply']
    apply lt_step
    by_contra hmax
    exact hno ⟨i, hi, fun y hy => hmax ⟨y, hy⟩, up i⟩
  have far : ∀ k j, j < k → k ≤ Nat.card P → step^[j] x < step^[k] x := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact (ih j h (by omega)).trans (climbs k (by omega))
      · exact climbs j (by omega)
  have inj : Function.Injective fun i : Fin (Nat.card P + 1) => step^[i.1] x := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact absurd hij (far _ _ h (by omega)).ne
    · exact Fin.ext h
    · exact absurd hij (far _ _ h (by omega)).ne'
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin] at this
  omega

/-- `grp.order.finite-poset-has-maximal.proof-climb-until-stuck`.
Starting at `x`, step to a strictly larger element while there is one. The elements visited are distinct,
so the climb stops after at most `|P| - 1` steps, and it stops at a maximal element. The first
consequence for minimal elements is the same climb in the dual poset. -/
theorem maximal_by_climbing (P : Type*) [PartialOrder P] [Finite P] : HasMaximalAbove P := by
  have above : ∀ x : P, ∃ m, (∀ y, ¬ m < y) ∧ x ≤ m := fun x =>
    let ⟨_, _, h⟩ := climb x
    ⟨_, h⟩
  refine ⟨above, fun ⟨x⟩ => ⟨?_, ?_⟩, fun m _ huniq x => ?_⟩
  · obtain ⟨m, hm, _⟩ := above x
    exact ⟨m, hm⟩
  · obtain ⟨_, _, hm, _⟩ := climb (P := Pᵒᵈ) (OrderDual.toDual x)
    exact ⟨_, fun y hy => hm (OrderDual.toDual y) hy⟩
  · obtain ⟨m', hm', hx⟩ := above x
    exact huniq m' hm' ▸ hx

/-- Induction on the size: remove one element `z ≠ x`, and compare it with a maximal element above `x` in
what is left. -/
theorem remove_one {P : Type*} [PartialOrder P] :
    ∀ (n : ℕ) (S : Finset P), S.card = n + 1 → ∀ x ∈ S, ∃ m ∈ S, (∀ y ∈ S, ¬ m < y) ∧ x ≤ m := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS x hx
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    obtain rfl := Finset.mem_singleton.mp hx
    refine ⟨x, hx, fun y hy => ?_, le_rfl⟩
    rw [Finset.mem_singleton.mp hy]
    exact lt_irrefl x
  | succ n ih =>
    intro S hS x hx
    obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
    obtain ⟨m', hm', hmax, hxm⟩ := ih (S.erase z) (by rw [Finset.card_erase_of_mem hz]; omega) x
      (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩)
    by_cases h : m' < z
    · refine ⟨z, hz, fun w hw hzw => ?_, hxm.trans h.le⟩
      exact hmax w (Finset.mem_erase.mpr ⟨hzw.ne', hw⟩) (h.trans hzw)
    · refine ⟨m', Finset.mem_of_mem_erase hm', fun w hw hmw => ?_, hxm⟩
      by_cases hwz : w = z
      · exact h (hwz ▸ hmw)
      · exact hmax w (Finset.mem_erase.mpr ⟨hwz, hw⟩) hmw

/-- `grp.order.finite-poset-has-maximal.proof-induct-on-size`.
Induction on the number of elements: remove `z ≠ x`, take `m'` maximal above `x` in the rest, and answer
`z` if `m' < z` and `m'` otherwise. -/
theorem maximal_by_induction (P : Type*) [PartialOrder P] [Finite P] : HasMaximalAbove P := by
  have main : ∀ (Q : Type _) [PartialOrder Q] [Finite Q] (x : Q),
      ∃ m, (∀ y, ¬ m < y) ∧ x ≤ m := by
    intro Q _ _ x
    have := Fintype.ofFinite Q
    have hpos : 0 < (Finset.univ : Finset Q).card := Finset.card_pos.mpr ⟨x, Finset.mem_univ x⟩
    obtain ⟨m, _, hm, hx⟩ := remove_one ((Finset.univ : Finset Q).card - 1) Finset.univ
      (by omega) x (Finset.mem_univ x)
    exact ⟨m, fun y => hm y (Finset.mem_univ y), hx⟩
  refine ⟨main P, fun ⟨x⟩ => ⟨?_, ?_⟩, fun m _ huniq x => ?_⟩
  · obtain ⟨m, hm, _⟩ := main P x
    exact ⟨m, hm⟩
  · obtain ⟨m, hm, _⟩ := main Pᵒᵈ (OrderDual.toDual x)
    exact ⟨OrderDual.ofDual m, fun y hy => hm (OrderDual.toDual y) hy⟩
  · obtain ⟨m', hm', hx⟩ := main P x
    exact huniq m' hm' ▸ hx

/-- `grp.order.finite-monotone-bijection.proof-count-comparable-pairs`.
`(x, y) ↦ (f x, f y)` is an injection between the finite sets of comparable pairs, which have the same
size, so it is onto; hence `f` reflects the order. -/
theorem monotone_bijection_equal_relations {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q]
    (hcard : Nat.card {p : P × P // p.1 ≤ p.2} = Nat.card {q : Q × Q // q.1 ≤ q.2})
    (f : P → Q) (hf : Monotone f) (hb : Function.Bijective f) : ∃ e : P ≃o Q, ⇑e = f := by
  let F : {p : P × P // p.1 ≤ p.2} → {q : Q × Q // q.1 ≤ q.2} :=
    fun p => ⟨(f p.1.1, f p.1.2), hf p.2⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ he
    have he' := Prod.ext_iff.mp (Subtype.ext_iff.mp he)
    obtain rfl := hb.1 he'.1
    obtain rfl := hb.1 he'.2
    rfl
  have hsurj : Function.Surjective F := (hF.bijective_of_nat_card_le hcard.ge).2
  refine ⟨⟨Equiv.ofBijective f hb, ?_⟩, rfl⟩
  intro x y
  refine ⟨fun h => ?_, fun h => hf h⟩
  obtain ⟨⟨⟨x', y'⟩, h'⟩, he⟩ := hsurj ⟨(f x, f y), h⟩
  have he' := Prod.ext_iff.mp (Subtype.ext_iff.mp he)
  obtain rfl := hb.1 he'.1
  obtain rfl := hb.1 he'.2
  exact h'

/-- `grp.order.finite-monotone-bijection.proof-inverse-is-a-power`.
In the finite group of permutations of `P` the element `f` has a finite order `k ≥ 1`, so
`f⁻¹ = f ^ (k - 1)`, a composite of monotone maps. -/
theorem monotone_self_bijection {P : Type*} [PartialOrder P] [Finite P]
    (f : P → P) (hf : Monotone f) (hb : Function.Bijective f) : ∃ e : P ≃o P, ⇑e = f := by
  let σ : Equiv.Perm P := Equiv.ofBijective f hb
  have hk : 0 < orderOf σ := orderOf_pos σ
  have hinv : σ⁻¹ = σ ^ (orderOf σ - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hk, pow_orderOf_eq_one]
  have hpow : ∀ n : ℕ, Monotone ⇑(σ ^ n) := by
    intro n
    induction n with
    | zero => exact monotone_id
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.coe_mul]
      exact ih.comp hf
  have hmono : Monotone ⇑σ⁻¹ := hinv ▸ hpow _
  refine ⟨⟨σ, ?_⟩, rfl⟩
  intro x y
  refine ⟨fun h => ?_, fun h => hf h⟩
  have := hmono h
  simpa using this

/-- Statement 1 for infima: the infimum of `n + 1` elements is the meet of the infimum of the first `n`
with the last. -/
theorem isGLB_foldl {P : Type*} [PartialOrder P] (meet : P → P → P)
    (hmeet : ∀ x y, IsGLB {x, y} (meet x y)) (x : P) (l : List P) :
    IsGLB {a | a ∈ x :: l} (l.foldl meet x) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun a ha => ?_, fun t ht => ht (List.mem_singleton.mpr rfl)⟩
    exact (List.mem_singleton.mp ha).ge
  | append_singleton l z ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h := hmeet (l.foldl meet x) z
    have h1 : meet (l.foldl meet x) z ≤ l.foldl meet x := h.1 (Or.inl rfl)
    have h2 : meet (l.foldl meet x) z ≤ z := h.1 (Or.inr rfl)
    constructor
    · intro a ha
      rcases List.mem_append.mp (show a ∈ (x :: l) ++ [z] from ha) with ha | ha
      · exact h1.trans (ih.1 ha)
      · rw [List.mem_singleton.mp ha]
        exact h2
    · intro t ht
      apply h.2
      rintro a (rfl | rfl)
      · exact ih.2 fun b hb => ht (show b ∈ (x :: l) ++ [z] from List.mem_append_left _ hb)
      · exact ht (show a ∈ (x :: l) ++ [a] from List.mem_append_right _ (List.mem_singleton.mpr rfl))

theorem exists_isGLB_of_finite {P : Type*} [PartialOrder P]
    (h : ∀ x y : P, ∃ m, IsGLB {x, y} m) (S : Set P) (hS : S.Finite) (hne : S.Nonempty) :
    ∃ m, IsGLB S m := by
  choose meet hmeet using h
  obtain ⟨x, hx⟩ := hne
  refine ⟨hS.toFinset.toList.foldl meet x, ?_⟩
  have := isGLB_foldl meet hmeet x hS.toFinset.toList
  convert this using 1
  ext a
  constructor
  · intro ha
    exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr (hS.mem_toFinset.mpr ha))
  · intro ha
    rcases List.mem_cons.mp (show a ∈ x :: hS.toFinset.toList from ha) with rfl | ha
    · exact hx
    · exact hS.mem_toFinset.mp (Finset.mem_toList.mp ha)

/-- A poset in which every subset, the empty one included, has a supremum and an infimum. -/
def IsCompleteLattice (P : Type*) [PartialOrder P] : Prop :=
  ∀ S : Set P, (∃ s, IsLUB S s) ∧ ∃ i, IsGLB S i

/-- Statement 2 for infima. The empty set has the greatest element as infimum, and the supremum of `S` is
the infimum of its upper bounds. -/
theorem complete_of_meets {P : Type*} [PartialOrder P] [Finite P] (top : P) (htop : ∀ x, x ≤ top)
    (h : ∀ x y : P, ∃ m, IsGLB {x, y} m) : IsCompleteLattice P := by
  have inf : ∀ S : Set P, ∃ i, IsGLB S i := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨top, fun a ha => absurd ha (Set.notMem_empty a), fun t _ => htop t⟩
    · exact exists_isGLB_of_finite h S (Set.toFinite S) hne
  refine fun S => ⟨?_, inf S⟩
  obtain ⟨s, hs⟩ := inf (upperBounds S)
  exact ⟨s, fun a ha => hs.2 fun u hu => hu ha, fun u hu => hs.1 hu⟩

theorem complete_of_joins {P : Type*} [PartialOrder P] [Finite P] (bot : P) (hbot : ∀ x, bot ≤ x)
    (h : ∀ x y : P, ∃ m, IsLUB {x, y} m) : IsCompleteLattice P := fun S =>
  (complete_of_meets (P := Pᵒᵈ) (OrderDual.toDual bot) hbot h (OrderDual.ofDual ⁻¹' S)).symm

/-- `grp.order.finite-lattice-is-complete.proof-induct-on-the-number-of-elements-joined`.
Induction on the number of elements gives the infimum of a finite non-empty set as an iterated meet; the
empty set is handled by the greatest element; and a non-empty finite lattice has a greatest element, the
supremum of all its elements. The versions for suprema are the same statements in the dual poset. -/
theorem finite_lattice_complete (P : Type*) [PartialOrder P] :
    (∀ meet : P → P → P, (∀ x y, IsGLB {x, y} (meet x y)) →
      (∀ (x : P) (l : List P), IsGLB {a | a ∈ x :: l} (l.foldl meet x)) ∧
      ∀ S : Set P, S.Finite → S.Nonempty → ∃ m, IsGLB S m) ∧
    (∀ join : P → P → P, (∀ x y, IsLUB {x, y} (join x y)) →
      (∀ (x : P) (l : List P), IsLUB {a | a ∈ x :: l} (l.foldl join x)) ∧
      ∀ S : Set P, S.Finite → S.Nonempty → ∃ m, IsLUB S m) ∧
    (Finite P → (∃ top : P, ∀ x, x ≤ top) → (∀ x y : P, ∃ m, IsGLB {x, y} m) →
      IsCompleteLattice P) ∧
    (Finite P → (∃ bot : P, ∀ x, bot ≤ x) → (∀ x y : P, ∃ m, IsLUB {x, y} m) →
      IsCompleteLattice P) ∧
    (Finite P → Nonempty P → (∀ x y : P, ∃ m, IsGLB {x, y} m) → (∀ x y : P, ∃ m, IsLUB {x, y} m) →
      IsCompleteLattice P ∧ (∃ bot : P, ∀ x, bot ≤ x) ∧ ∃ top : P, ∀ x, x ≤ top) := by
  refine ⟨fun meet h => ⟨isGLB_foldl meet h,
      fun S hS hne => exists_isGLB_of_finite (fun x y => ⟨_, h x y⟩) S hS hne⟩,
    fun join h => ⟨isGLB_foldl (P := Pᵒᵈ) join h,
      fun S hS hne => exists_isGLB_of_finite (P := Pᵒᵈ) (fun x y => ⟨_, h x y⟩)
        (OrderDual.ofDual ⁻¹' S) hS hne⟩,
    fun _ ⟨t, ht⟩ h => complete_of_meets t ht h, fun _ ⟨b, hb⟩ h => complete_of_joins b hb h, ?_⟩
  intro _ hne hinf hsup
  obtain ⟨t, ht⟩ := exists_isGLB_of_finite (P := Pᵒᵈ) hsup Set.univ Set.finite_univ
    (let ⟨x⟩ := hne; ⟨OrderDual.toDual x, Set.mem_univ _⟩)
  have htop : ∀ x : P, x ≤ OrderDual.ofDual t := fun x => ht.1 (Set.mem_univ (OrderDual.toDual x))
  have hc : IsCompleteLattice P := complete_of_meets _ htop hinf
  obtain ⟨_, b, hb⟩ := hc Set.univ
  exact ⟨hc, ⟨b, fun x => hb.1 (Set.mem_univ x)⟩, _, htop⟩

end Arche.Lessons.GroupProofs.Order.FinitePosets
