import Mathlib
import Arche.Lessons.Permutations.FinitaryAlternating
import Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups
import Arche.Lessons.PGroups.Order16Models

/-! # Witnesses of false claims about subgroup posets, orders and cosets -/

namespace Arche.Lessons.Sol.L2.B5

open Equiv Equiv.Perm Subgroup
open scoped Pointwise

/-! ## Finitely many normal subgroups -/

section Finitary

open Arche.Lessons.Permutations.FinitaryAlternating

/-- The `n`-th stage `A_n`: even permutations of `{0, …, n-1}`, fixing the larger numbers. -/
abbrev A (n : ℕ) : Subgroup (Perm ℕ) := stage (Finset.range n)

/-- grp.order.false-finitely-many-normal-subgroups.witness -/
theorem finitely_many_normal_witness :
    (∀ n m, n ≤ m → A n ≤ A m) ∧
    (∀ g : Perm ℕ, g ∈ finitaryAlt ℕ ↔ ∃ n, g ∈ A n) ∧
    (∀ k, 2 ≤ k → ∃ g ∈ finitaryAlt ℕ, orderOf g = 3 ∧ g 0 = 1 ∧ g 1 = k ∧ g k = 0 ∧
      ∀ m, m ≠ 0 → m ≠ 1 → m ≠ k → g m = m) ∧
    Infinite (finitaryAlt ℕ) ∧ IsSimpleGroup (finitaryAlt ℕ) ∧
    {N : Subgroup (finitaryAlt ℕ) | N.Normal} = {⊥, ⊤} ∧
    (⊥ : Subgroup (finitaryAlt ℕ)) ≠ ⊤ ∧
    ¬ ∀ (G : Type) [Group G], Finite {N : Subgroup G // N.Normal} → Finite G := by
  have mono : ∀ n m, n ≤ m → A n ≤ A m := fun n m h =>
    stage_mono (Finset.range_subset_range.mpr h)
  have union : ∀ g : Perm ℕ, g ∈ finitaryAlt ℕ ↔ ∃ n, g ∈ A n := by
    intro g
    rw [mem_finitaryAlt]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨n, hn⟩ := s.exists_nat_subset_range
      exact ⟨n, stage_mono hn hs⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, hn⟩
  have three : ∀ k, 2 ≤ k → ∃ g ∈ finitaryAlt ℕ, orderOf g = 3 ∧ g 0 = 1 ∧ g 1 = k ∧ g k = 0 ∧
      ∀ m, m ≠ 0 → m ≠ 1 → m ≠ k → g m = m := by
    intro k hk
    let s := Finset.range (k+1)
    have h0 : (0:ℕ) ∈ s := by simp [s]
    have h1 : (1:ℕ) ∈ s := by simp [s]; omega
    have h2 : k ∈ s := by simp [s]
    let a : s := ⟨0, h0⟩
    let b : s := ⟨1, h1⟩
    let c : s := ⟨k, h2⟩
    have hab : a ≠ b := by simp [a, b, Subtype.ext_iff]
    have hbc : b ≠ c := by simp [b, c, Subtype.ext_iff]; omega
    have hac : a ≠ c := by simp [a, c, Subtype.ext_iff]; omega
    let u : Perm s := swap a b * swap b c
    have hu : u ∈ alternatingGroup s := by
      rw [mem_alternatingGroup]; simp [u, sign_swap hab, sign_swap hbc]
    let g : Perm ℕ := swap 0 1 * swap 1 k
    have hg : Perm.ofSubtype u = g := by
      simp only [u, map_mul, ofSubtype_swap_eq]; rfl
    have hg0 : g 0 = 1 := by
      simp only [g, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne (by omega : (0:ℕ) ≠ 1) (by omega : (0:ℕ) ≠ k), swap_apply_left]
    have hg1 : g 1 = k := by
      simp only [g, Perm.mul_apply]
      rw [swap_apply_left, swap_apply_of_ne_of_ne (by omega : k ≠ 0) (by omega : k ≠ 1)]
    have hgk : g k = 0 := by
      simp only [g, Perm.mul_apply]
      rw [swap_apply_right, swap_apply_right]
    have fix : ∀ m, m ≠ 0 → m ≠ 1 → m ≠ k → g m = m := by
      intro m m0 m1 mk
      simp only [g, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne m1 mk, swap_apply_of_ne_of_ne m0 m1]
    have ord : orderOf g = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine orderOf_eq_prime ?_ (fun h => ?_)
      · ext m
        rw [pow_succ, pow_two]
        simp only [Perm.mul_apply, Perm.one_apply]
        by_cases m0 : m = 0
        · subst m0; rw [hg0, hg1, hgk]
        by_cases m1 : m = 1
        · subst m1; rw [hg1, hgk, hg0]
        by_cases mk : m = k
        · rw [mk, hgk, hg0, hg1]
        rw [fix m m0 m1 mk, fix m m0 m1 mk, fix m m0 m1 mk]
      · rw [h] at hg0
        exact absurd hg0 (by simp)
    exact ⟨g, mem_finitaryAlt.mpr ⟨s, u, hu, hg⟩, ord, hg0, hg1, hgk, fix⟩
  have inf : Infinite (finitaryAlt ℕ) := infinite_finitaryAlt
  have simple : IsSimpleGroup (finitaryAlt ℕ) :=
    simple_of_five (Finset.range 5) (by simp)
  have two : {N : Subgroup (finitaryAlt ℕ) | N.Normal} = {⊥, ⊤} := by
    ext N
    constructor
    · intro h
      have : N.Normal := h
      exact simple.eq_bot_or_eq_top_of_normal N
    · rintro (rfl | rfl)
      · exact inferInstanceAs (⊥ : Subgroup (finitaryAlt ℕ)).Normal
      · exact inferInstanceAs (⊤ : Subgroup (finitaryAlt ℕ)).Normal
  have ne : (⊥ : Subgroup (finitaryAlt ℕ)) ≠ ⊤ := bot_ne_top
  refine ⟨mono, union, three, inf, simple, two, ne, fun H => ?_⟩
  have : Finite {N : Subgroup (finitaryAlt ℕ) // N.Normal} := by
    have hf : ({N : Subgroup (finitaryAlt ℕ) | N.Normal}).Finite := by
      rw [two]; exact Set.toFinite _
    exact hf.to_subtype
  have := H (finitaryAlt ℕ) this
  exact not_finite (finitaryAlt ℕ)

end Finitary

/-! ## Order-preserving maps without a fixed point -/

inductive Pt | p | q
  deriving DecidableEq

instance : PartialOrder Pt where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h k := h.trans k
  le_antisymm _ _ h _ := h

def swapP : Pt → Pt
  | .p => .q
  | .q => .p

/-- grp.order.false-fixed-point-monotone-suffices.witness -/
theorem monotone_suffices_witness :
    (¬ Pt.p ≤ Pt.q) ∧ (¬ Pt.q ≤ Pt.p) ∧
    (∀ C : Set Pt, C.Nonempty → IsChain (· ≤ ·) C → C = {Pt.p} ∨ C = {Pt.q}) ∧
    (∀ C : Set Pt, C.Nonempty → IsChain (· ≤ ·) C → ∃ s, IsLUB C s) ∧
    Monotone swapP ∧ (∀ x, swapP x ≠ x) ∧ ¬ Pt.p ≤ swapP Pt.p ∧ swapP Pt.p = Pt.q ∧
    ¬ ∀ (Q : Type) [PartialOrder Q] [Nonempty Q],
      (∀ C : Set Q, C.Nonempty → IsChain (· ≤ ·) C → ∃ s, IsLUB C s) →
      ∀ f : Q → Q, Monotone f → ∃ x, f x = x := by
  have le_iff : ∀ x y : Pt, x ≤ y ↔ x = y := fun _ _ => Iff.rfl
  have chains : ∀ C : Set Pt, C.Nonempty → IsChain (· ≤ ·) C → ∃ x, C = {x} := by
    rintro C ⟨x, hx⟩ hC
    refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => ?_⟩⟩
    by_contra hne
    rcases hC hy hx hne with h | h
    · exact hne h
    · exact hne (Eq.symm h)
  have two : ∀ C : Set Pt, C.Nonempty → IsChain (· ≤ ·) C → C = {Pt.p} ∨ C = {Pt.q} := by
    intro C h1 h2
    obtain ⟨x, rfl⟩ := chains C h1 h2
    cases x <;> simp
  have sup : ∀ C : Set Pt, C.Nonempty → IsChain (· ≤ ·) C → ∃ s, IsLUB C s := by
    intro C h1 h2
    obtain ⟨x, rfl⟩ := chains C h1 h2
    exact ⟨x, isLUB_singleton⟩
  have mono : Monotone swapP := by
    intro x y h
    rw [(le_iff x y).mp h]
  have nofix : ∀ x, swapP x ≠ x := by
    intro x; cases x <;> decide
  have ni : ¬ Pt.p ≤ swapP Pt.p := fun h => by
    rw [le_iff] at h; cases h
  have pq : ¬ Pt.p ≤ Pt.q := fun h => by rw [le_iff] at h; cases h
  have qp : ¬ Pt.q ≤ Pt.p := fun h => by rw [le_iff] at h; cases h
  refine ⟨pq, qp,
    two, sup, mono, nofix, ni, rfl, fun H => ?_⟩
  have : Nonempty Pt := ⟨.p⟩
  obtain ⟨x, hx⟩ := H Pt sup swapP mono
  exact nofix x hx

/-! ## Fixed points need not form a sublattice -/

inductive L | o | a | b | c | i
  deriving DecidableEq

instance : Fintype L := ⟨{.o, .a, .b, .c, .i}, fun x => by cases x <;> decide⟩

def L.leq : L → L → Bool
  | .o, _ => true
  | _, .i => true
  | .a, .a => true
  | .a, .c => true
  | .b, .b => true
  | .b, .c => true
  | .c, .c => true
  | _, _ => false

instance : LE L := ⟨fun x y => L.leq x y = true⟩
instance : DecidableRel (α := L) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (L.leq x y = true))

def L.sup (x y : L) : L :=
  if x ≤ y then y else if y ≤ x then x else
    match x, y with
    | .a, .b => .c
    | .b, .a => .c
    | _, _ => .i

def L.inf (x y : L) : L :=
  if x ≤ y then x else if y ≤ x then y else .o

instance : Lattice L where
  le := (· ≤ ·)
  le_refl := by unfold LE.le instLEL; decide
  le_trans := by unfold LE.le instLEL; decide
  le_antisymm := by unfold LE.le instLEL; decide
  sup := L.sup
  le_sup_left := by unfold LE.le instLEL; decide
  le_sup_right := by unfold LE.le instLEL; decide
  sup_le := by unfold LE.le instLEL; decide
  inf := L.inf
  inf_le_left := by unfold LE.le instLEL; decide
  inf_le_right := by unfold LE.le instLEL; decide
  le_inf := by unfold LE.le instLEL; decide

instance : BoundedOrder L where
  top := .i
  le_top x := by cases x <;> rfl
  bot := .o
  bot_le x := by cases x <;> rfl

noncomputable instance : CompleteLattice L := Fintype.toCompleteLattice L

def fL : L → L
  | .c => .i
  | x => x

/-- grp.order.false-fixed-points-form-sublattice.witness -/
theorem fixed_points_sublattice_witness :
    (L.o < L.a ∧ L.a < L.c ∧ L.c < L.i ∧ L.o < L.b ∧ L.b < L.c ∧ ¬ L.a ≤ L.b ∧ ¬ L.b ≤ L.a) ∧
    Monotone fL ∧ (∀ x, fL x = x ↔ x = .o ∨ x = .a ∨ x = .b ∨ x = .i) ∧
    L.a ⊔ L.b = L.c ∧ fL L.c = .i ∧ L.c < fL L.c ∧
    IsLeast {x | fL x = x ∧ L.a ≤ x ∧ L.b ≤ x} .i ∧
    ¬ ∀ (M : Type) [CompleteLattice M] (f : M →o M),
      ∀ x y, f x = x → f y = y → f (x ⊔ y) = x ⊔ y ∧ f (x ⊓ y) = x ⊓ y := by
  have mono : Monotone fL := by
    intro x y
    revert x y
    decide
  have sup : L.a ⊔ L.b = L.c := by decide
  refine ⟨by simp only [lt_iff_le_not_ge]; decide, mono, by intro x; cases x <;> decide,
    sup, rfl, by rw [lt_iff_le_not_ge]; decide, ⟨by decide, ?_⟩, fun H => ?_⟩
  · rintro x ⟨h1, h2, h3⟩
    revert h1 h2 h3
    cases x <;> decide
  · have := (H L ⟨fL, mono⟩ L.a L.b rfl rfl).1
    rw [sup] at this
    exact absurd this (show fL L.c ≠ L.c by decide)

/-! ## An infinite group with no proper subgroup of finite index -/

section Infinite

open Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups

/-- grp.order.false-infinite-group-has-finite-index-subgroup.witness -/
theorem finite_index_witness :
    Infinite (Multiplicative ℚ) ∧
    (∀ H : Subgroup (Multiplicative ℚ), H.index ≠ 0 → H = ⊤) ∧
    (∀ p : Nat.Primes, Infinite (prufer p) ∧
      ∀ H : AddSubgroup (prufer p), H ≠ ⊤ → Finite H ∧ H.index = 0) ∧
    ¬ ∀ (G : Type) [Group G] [Infinite G], ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≠ 0 := by
  have inf : Infinite (Multiplicative ℚ) := inferInstanceAs (Infinite ℚ)
  have q : ∀ H : Subgroup (Multiplicative ℚ), H.index ≠ 0 → H = ⊤ := by
    intro H h
    refine eq_top_iff.mpr fun y _ => ?_
    have := H.pow_index_mem (Multiplicative.ofAdd (Multiplicative.toAdd y / H.index))
    have e : Multiplicative.ofAdd (Multiplicative.toAdd y / H.index) ^ H.index = y := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h), ofAdd_toAdd]
    rwa [e] at this
  refine ⟨inf, q, fun p => ?_, fun h => ?_⟩
  · have infP : Infinite (prufer p) := by
      refine Infinite.of_injective (fun m => frac p 1 m) fun m n hmn => ?_
      have := congrArg addOrderOf hmn
      simp only [order_frac] at this
      exact Nat.pow_right_injective p.2.two_le this
    refine ⟨infP, fun H hH => ?_⟩
    obtain ⟨m, rfl⟩ := proper_eq_P H hH
    have fin : Finite (P p m) :=
      Nat.finite_of_card_ne_zero (by rw [card_P]; exact pow_ne_zero _ p.2.ne_zero)
    refine ⟨fin, ?_⟩
    by_contra hi
    have : (P p m).FiniteIndex := ⟨hi⟩
    have : Finite (prufer p) := Finite.of_addSubgroup_quotient (P p m)
    exact not_finite (prufer p)
  · obtain ⟨H, h1, h2⟩ := h (Multiplicative ℚ)
    exact h1 (q H h2)

end Infinite

/-! ## A lattice complement need not be a group complement -/

/-- The join of two subgroups is the set of all products `h₁ k₁ h₂ k₂ ⋯` of any length. -/
theorem sup_eq_alternating {G : Type*} [Group G] (H K : Subgroup G) :
    ((H ⊔ K : Subgroup G) : Set G) =
      {g | ∃ l : List (G × G), (∀ p ∈ l, p.1 ∈ H ∧ p.2 ∈ K) ∧
        g = (l.map fun p => p.1 * p.2).prod} := by
  set S : Set G := {g | ∃ l : List (G × G), (∀ p ∈ l, p.1 ∈ H ∧ p.2 ∈ K) ∧
    g = (l.map fun p => p.1 * p.2).prod} with hS
  have one : (1 : G) ∈ S := ⟨[], by simp, by simp⟩
  have mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
    refine ⟨l ++ m, fun p hp => ?_, by simp⟩
    rcases List.mem_append.mp hp with h | h
    exacts [hl p h, hm p h]
  have inH : ∀ h ∈ H, h ∈ S := fun h hh => ⟨[(h, 1)], by simp [hh], by simp⟩
  have inK : ∀ k ∈ K, k ∈ S := fun k hk => ⟨[(1, k)], by simp [hk], by simp⟩
  have inv : ∀ l : List (G × G), (∀ p ∈ l, p.1 ∈ H ∧ p.2 ∈ K) →
      ((l.map fun p => p.1 * p.2).prod)⁻¹ ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using one
    | cons p l ih =>
      intro hl
      have hp := hl p List.mem_cons_self
      rw [List.map_cons, List.prod_cons, mul_inv_rev, mul_inv_rev]
      exact mul _ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
        (mul _ (inK _ (K.inv_mem hp.2)) _ (inH _ (H.inv_mem hp.1)))
  let J : Subgroup G :=
    { carrier := S
      one_mem' := one
      mul_mem' := fun ha hb => mul _ ha _ hb
      inv_mem' := by
        rintro _ ⟨l, hl, rfl⟩
        exact inv l hl }
  refine Set.Subset.antisymm ?_ ?_
  · exact (sup_le (show H ≤ J from inH) (show K ≤ J from inK) : H ⊔ K ≤ J)
  · rintro _ ⟨l, hl, rfl⟩
    refine list_prod_mem fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact mul_mem (Subgroup.mem_sup_left (hl p hp).1) (Subgroup.mem_sup_right (hl p hp).2)

/-- grp.order.false-lattice-complement-is-group-complement.witness -/
theorem lattice_complement_witness :
    let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1)
    let K : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2)
    H ⊓ K = ⊥ ∧ H ⊔ K = ⊤ ∧
    Nat.card ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = 4 ∧
    Nat.card H = 2 ∧ Nat.card K = 2 ∧ Nat.card (Perm (Fin 3)) = 6 ∧
    (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) ≠
      (K : Set (Perm (Fin 3))) * (H : Set (Perm (Fin 3))) ∧
    (swap 0 1 * swap 0 2 : Perm (Fin 3)) ∈ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) ∧
    (K : Set (Perm (Fin 3))) * (H : Set (Perm (Fin 3))) =
      {1, swap 0 1, swap 0 2, swap 0 2 * swap 0 1} ∧
    (swap 0 1 * swap 0 2 : Perm (Fin 3)) ∉ (K : Set (Perm (Fin 3))) * (H : Set (Perm (Fin 3))) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H ⊓ K = ⊥ → H ⊔ K = ⊤ →
      ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) →
        ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K.Normal ∨ H.Normal →
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      ((H ⊔ K : Subgroup G) : Set G) =
        {g | ∃ l : List (G × G), (∀ p ∈ l, p.1 ∈ H ∧ p.2 ∈ K) ∧
          g = (l.map fun p => p.1 * p.2).prod}) := by
  intro H K
  have two : ∀ a : Perm (Fin 3), a * a = 1 → ∀ x, x ∈ zpowers a ↔ x = 1 ∨ x = a := by
    intro a ha x
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : a ^ (2:ℤ) = 1 := by rw [zpow_two, ha]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; change a ^ (2*k) = 1; rw [zpow_mul, h2, one_zpow]
      · right; change a ^ (2*k+1) = a; rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
  have mH : ∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := two _ (swap_mul_self _ _)
  have mK : ∀ x, x ∈ K ↔ x = 1 ∨ x = swap 0 2 := two _ (swap_mul_self _ _)
  have sH : (H : Set (Perm (Fin 3))) = {1, swap 0 1} := by
    ext x; simp [mH]
  have sK : (K : Set (Perm (Fin 3))) = {1, swap 0 2} := by
    ext x; simp [mK]
  have HK : (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) =
      (({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Finset (Perm (Fin 3))) : Set _) := by
    rw [sH, sK]
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
      Finset.coe_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, mul_one _⟩
      · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, mul_one _⟩
      · exact ⟨1, Or.inl rfl, _, Or.inr rfl, one_mul _⟩
      · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩
  have KH : (K : Set (Perm (Fin 3))) * (H : Set (Perm (Fin 3))) =
      {1, swap 0 1, swap 0 2, swap 0 2 * swap 0 1} := by
    rw [sH, sK]
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, mul_one _⟩
      · exact ⟨1, Or.inl rfl, _, Or.inr rfl, one_mul _⟩
      · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, mul_one _⟩
      · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩
  have inter : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 := (mH x).mp (mem_inf.mp hx).1
    have h2 := (mK x).mp (mem_inf.mp hx).2
    rw [mem_bot]
    rcases h1 with h1 | h1
    · exact h1
    rcases h2 with h2 | h2
    · exact h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have join : H ⊔ K = ⊤ := by
    have hH : swap 0 1 ∈ H ⊔ K := Subgroup.mem_sup_left (mem_zpowers _)
    have hK : swap 0 2 ∈ H ⊔ K := Subgroup.mem_sup_right (mem_zpowers _)
    refine eq_top_iff.mpr fun x _ => ?_
    have all : ∀ x : Perm (Fin 3), x = 1 ∨ x = swap 0 1 ∨ x = swap 0 2 ∨
        x = swap 0 1 * swap 0 2 ∨ x = swap 0 2 * swap 0 1 ∨
        x = swap 0 1 * swap 0 2 * swap 0 1 := by decide
    rcases all x with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, hH, hK, mul_mem hH hK, mul_mem hK hH, mul_mem (mul_mem hH hK) hH]
  have cHK : Nat.card ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = 4 := by
    rw [HK, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have c2 : ∀ a : Perm (Fin 3), orderOf a = 2 → Nat.card (zpowers a) = 2 := fun a h => by
    rw [Nat.card_zpowers, h]
  have card6 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have notin : (swap 0 1 * swap 0 2 : Perm (Fin 3)) ∉
      (K : Set (Perm (Fin 3))) * (H : Set (Perm (Fin 3))) := by
    rw [KH]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have mem : (swap 0 1 * swap 0 2 : Perm (Fin 3)) ∈
      (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) :=
    Set.mul_mem_mul (mem_zpowers _) (mem_zpowers _)
  refine ⟨inter, join, cHK, c2 _ (orderOf_eq_prime (by decide) (by decide)),
    c2 _ (orderOf_eq_prime (by decide) (by decide)), card6, fun h => notin (h ▸ mem), mem, KH,
    notin, ?_, ?_, ?_, fun G _ H K => sup_eq_alternating H K⟩
  · intro h
    obtain ⟨a, ha, b, hb, e⟩ := h (Perm (Fin 3)) H K inter join (swap 0 2 * swap 0 1)
    have : (swap 0 2 * swap 0 1 : Perm (Fin 3)) ∈
        (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) := by
      rw [e]; exact Set.mul_mem_mul ha hb
    rw [HK] at this
    revert this
    rw [Finset.mem_coe]
    decide
  · intro G _ H K hc
    let J : Subgroup G :=
      { carrier := (H : Set G) * (K : Set G)
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one _⟩
        mul_mem' := by
          rintro _ _ ⟨h, hh, k, hk, rfl⟩ ⟨h', hh', k', hk', rfl⟩
          have : k * h' ∈ (H : Set G) * (K : Set G) := by
            rw [hc]; exact Set.mul_mem_mul hk hh'
          obtain ⟨h'', hh'', k'', hk'', e⟩ := this
          refine ⟨h * h'', H.mul_mem hh hh'', k'' * k', K.mul_mem hk'' hk', ?_⟩
          change h * h'' * (k'' * k') = h * k * (h' * k')
          calc h * h'' * (k'' * k') = h * (h'' * k'') * k' := by group
            _ = h * (k * h') * k' := by rw [show h'' * k'' = k * h' from e]
            _ = h * k * (h' * k') := by group
        inv_mem' := by
          rintro _ ⟨h, hh, k, hk, rfl⟩
          rw [hc]
          change (h * k)⁻¹ ∈ (K : Set G) * (H : Set G)
          rw [mul_inv_rev]
          exact Set.mul_mem_mul (K.inv_mem hk) (H.inv_mem hh) }
    have : H ⊔ K = J := by
      refine le_antisymm (sup_le (fun x hx => ?_) (fun x hx => ?_)) ?_
      · exact ⟨x, hx, 1, K.one_mem, mul_one _⟩
      · exact ⟨1, H.one_mem, x, hx, one_mul _⟩
      · rintro _ ⟨h, hh, k, hk, rfl⟩
        exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)
    rw [this]; rfl
  · intro G _ H K hn
    ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      rcases hn with n | n
      · refine ⟨h * k * h⁻¹, n.conj_mem _ hk _, h, hh, ?_⟩
        change h * k * h⁻¹ * h = h * k
        group
      · refine ⟨k, hk, k⁻¹ * h * k, ?_, ?_⟩
        · simpa using n.conj_mem _ hh k⁻¹
        · change k * (k⁻¹ * h * k) = h * k
          group
    · rintro ⟨k, hk, h, hh, rfl⟩
      rcases hn with n | n
      · refine ⟨h, hh, h⁻¹ * k * h, ?_, ?_⟩
        · simpa using n.conj_mem _ hk h⁻¹
        · change h * (h⁻¹ * k * h) = k * h
          group
      · refine ⟨k * h * k⁻¹, n.conj_mem _ hh _, k, hk, ?_⟩
        change k * h * k⁻¹ * k = k * h
        group

/-! ## Kernel and quotient do not determine the subgroup poset -/

/-- Subgroups of a finite group as finite sets closed under the product. -/
abbrev SubF (G : Type*) [Group G] : Type _ :=
  {s : Finset G // (1:G) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s}

noncomputable def subEquiv (G : Type*) [Group G] [Finite G] : Subgroup G ≃ SubF G where
  toFun H := ⟨(Set.toFinite (H : Set G)).toFinset, by simp [H.one_mem], by
    intro a ha b hb
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at *
    exact H.mul_mem ha hb⟩
  invFun s :=
    { carrier := (s.1 : Set G)
      one_mem' := s.2.1
      mul_mem' := fun ha hb => s.2.2 _ ha _ hb
      inv_mem' := fun {x} hx => by
        have pw : ∀ n, x ^ n ∈ s.1 := by
          intro n
          induction n with
          | zero => simpa using s.2.1
          | succ n ih => rw [pow_succ]; exact s.2.2 _ ih _ hx
        have : x ^ (orderOf x - 1) = x⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        rw [← this]; exact pw _ }
  left_inv H := by ext x; simp
  right_inv s := by
    apply Subtype.ext
    ext x
    simp

theorem card_subgroups (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup G) = Fintype.card (SubF G) := by
  rw [Nat.card_congr (subEquiv G), Nat.card_eq_fintype_card]

abbrev C4 := Multiplicative (ZMod 4)
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def c : C4 := Multiplicative.ofAdd 1
def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)

/-- Two groups of prime order have isomorphic subgroup posets. -/
theorem sub_prime (G H : Type) [Group G] [Group H] (p : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p) (hH : Nat.card H = p) :
    Nonempty (Subgroup G ≃o Subgroup H) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic G := isCyclic_of_prime_card hG
  have : IsCyclic H := isCyclic_of_prime_card hH
  exact ⟨(mulEquivOfCyclicCardEq (hG.trans hH.symm)).mapSubgroup⟩

/-- grp.order.false-lattice-from-kernel-and-quotient.witness -/
theorem kernel_quotient_witness :
    let N : Subgroup C4 := zpowers (c ^ 2)
    let M : Subgroup V4 := zpowers (va * vb)
    Nat.card N = 2 ∧ Nat.card M = 2 ∧ Nat.card (C4 ⧸ N) = 2 ∧ Nat.card (V4 ⧸ M) = 2 ∧
    Nat.card (Subgroup N) = 2 ∧ Nat.card (Subgroup M) = 2 ∧
    Nat.card (Subgroup (C4 ⧸ N)) = 2 ∧ Nat.card (Subgroup (V4 ⧸ M)) = 2 ∧
    Nat.card (Subgroup C4) = 3 ∧ (∀ H K : Subgroup C4, H ≤ K ∨ K ≤ H) ∧
    Nat.card (Subgroup V4) = 5 ∧
    (∀ a ∈ [va, vb], ¬ M ≤ zpowers a ∧ ¬ zpowers a ≤ M ∧ zpowers a ⊓ M = ⊥ ∧ zpowers a ⊔ M = ⊤) ∧
    Nonempty (Subgroup N ≃o Subgroup M) ∧ Nonempty (Subgroup (C4 ⧸ N) ≃o Subgroup (V4 ⧸ M)) ∧
    ¬ Nonempty (Subgroup C4 ≃o Subgroup V4) ∧
    ¬ ∀ (G G' : Type) [Group G] [Group G'] (N : Subgroup G) (N' : Subgroup G') [N.Normal] [N'.Normal],
      Nonempty (Subgroup N ≃o Subgroup N') → Nonempty (Subgroup (G ⧸ N) ≃o Subgroup (G' ⧸ N')) →
      Nonempty (Subgroup G ≃o Subgroup G') := by
  intro N M
  have cN : Nat.card N = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have cM : Nat.card M = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have c4 : Nat.card C4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have v4 : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have qN : Nat.card (C4 ⧸ N) = 2 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [c4, cN] at this; omega
  have qM : Nat.card (V4 ⧸ M) = 2 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [v4, cM] at this; omega
  have prime2 : ∀ (G : Type) [Group G], Nat.card G = 2 → Nat.card (Subgroup G) = 2 := by
    intro G _ h
    have : Fact (Nat.card G).Prime := ⟨h ▸ Nat.prime_two⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have : {H : Subgroup G | True} = {⊥, ⊤} := by
      ext H; simpa using H.eq_bot_or_eq_top_of_prime_card
    rw [← Set.ncard_univ, show (Set.univ : Set (Subgroup G)) = {⊥, ⊤} from this]
    exact Set.ncard_pair bot_ne_top
  have s4 : Nat.card (Subgroup C4) = 3 := by
    rw [card_subgroups]; decide +kernel
  have s5 : Nat.card (Subgroup V4) = 5 := by
    rw [card_subgroups]; decide +kernel
  have chain : ∀ H K : Subgroup C4, H ≤ K ∨ K ≤ H := by
    have : ∀ s t : Finset C4, (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) →
        (1 ∈ t ∧ ∀ a ∈ t, ∀ b ∈ t, a * b ∈ t) → s ⊆ t ∨ t ⊆ s := by set_option synthInstance.maxSize 2000 in decide +kernel
    intro H K
    rcases this _ _ (subEquiv C4 H).2 (subEquiv C4 K).2 with h | h
    · refine Or.inl fun x hx => ?_
      have hx' : x ∈ (subEquiv C4 H).1 := by simpa [subEquiv] using hx
      simpa [subEquiv] using h hx'
    · refine Or.inr fun x hx => ?_
      have hx' : x ∈ (subEquiv C4 K).1 := by simpa [subEquiv] using hx
      simpa [subEquiv] using h hx'
  have isoN : Nonempty (Subgroup N ≃o Subgroup M) := sub_prime N M 2 Nat.prime_two cN cM
  have isoQ : Nonempty (Subgroup (C4 ⧸ N) ≃o Subgroup (V4 ⧸ M)) := sub_prime _ _ 2 Nat.prime_two qN qM
  have noiso : ¬ Nonempty (Subgroup C4 ≃o Subgroup V4) := by
    rintro ⟨e⟩
    have := Nat.card_congr e.toEquiv
    omega
  refine ⟨cN, cM, qN, qM, prime2 _ cN, prime2 _ cM, prime2 _ qN, prime2 _ qM, s4, chain, s5,
    ?_, isoN, isoQ, noiso, fun h => noiso (h C4 V4 N M isoN isoQ)⟩
  intro a ha
  have ha2 : orderOf a = 2 ∧ a ≠ va * vb ∧ va * vb ≠ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact ⟨orderOf_eq_prime (by decide) (by decide), by decide, by decide⟩
  have ca : Nat.card (zpowers a) = 2 := by rw [Nat.card_zpowers, ha2.1]
  have a1 : a ≠ 1 := fun h => by
    have := ha2.1; rw [h, orderOf_one] at this; omega
  have nle : ¬ zpowers a ≤ M := fun h => by
    have e := Subgroup.eq_of_le_of_card_ge h (by omega)
    have : a ∈ M := h (mem_zpowers a)
    have key : ∀ x : V4, x ∈ M → x = 1 ∨ x = va * vb := by
      rintro x ⟨n, rfl⟩
      have h2 : (va * vb) ^ (2:ℤ) = 1 := by decide
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; change (va * vb) ^ (2*k) = 1; rw [zpow_mul, h2, one_zpow]
      · right; change (va * vb) ^ (2*k+1) = va * vb
        rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
    rcases key a this with h | h
    exacts [a1 h, ha2.2.1 h]
  have nge : ¬ M ≤ zpowers a := fun h => by
    have e := Subgroup.eq_of_le_of_card_ge h (by omega)
    exact nle e.ge
  have inf : zpowers a ⊓ M = ⊥ := by
    have : Fact (Nat.card (zpowers a)).Prime := ⟨by rw [ca]; exact Nat.prime_two⟩
    rcases ((zpowers a ⊓ M).subgroupOf (zpowers a)).eq_bot_or_eq_top_of_prime_card with h | h
    · rw [subgroupOf_eq_bot, disjoint_iff, inf_assoc, inf_comm M, ← inf_assoc] at h
      simpa using h
    · rw [subgroupOf_eq_top] at h
      exact absurd (h.trans inf_le_right) nle
  have sup : zpowers a ⊔ M = ⊤ := by
    have d1 : Nat.card (zpowers a) ∣ Nat.card (zpowers a ⊔ M : Subgroup V4) :=
      Subgroup.card_dvd_of_le le_sup_left
    have d2 : Nat.card (zpowers a ⊔ M : Subgroup V4) ∣ 4 := v4 ▸ Subgroup.card_subgroup_dvd_card _
    have ne2 : Nat.card (zpowers a ⊔ M : Subgroup V4) ≠ 2 := fun h => by
      have e := Subgroup.eq_of_le_of_card_ge (le_sup_left : zpowers a ≤ zpowers a ⊔ M) (by omega)
      have : M ≤ zpowers a := e ▸ le_sup_right
      exact nge this
    have four : Nat.card (zpowers a ⊔ M : Subgroup V4) = 4 := by
      rw [ca] at d1
      have := Nat.le_of_dvd (by norm_num) d2
      have : 0 < Nat.card (zpowers a ⊔ M : Subgroup V4) := Nat.card_pos
      omega
    exact Subgroup.eq_top_of_card_eq _ (four.trans v4.symm)
  exact ⟨nge, nle, inf, sup⟩

/-! ## An isomorphism of subgroup posets need not keep normality or orders -/

/-- A bounded order with pairwise incomparable middle elements is determined by their number. -/
theorem middle_iso {α β : Type*} [PartialOrder α] [BoundedOrder α] [PartialOrder β] [BoundedOrder β]
    (ha : (⊥:α) ≠ ⊤) (hb : (⊥:β) ≠ ⊤)
    (aa : ∀ x y : α, x ≠ ⊥ → x ≠ ⊤ → y ≠ ⊥ → y ≠ ⊤ → x ≤ y → x = y)
    (ab : ∀ x y : β, x ≠ ⊥ → x ≠ ⊤ → y ≠ ⊥ → y ≠ ⊤ → x ≤ y → x = y)
    (e : {x : α // x ≠ ⊥ ∧ x ≠ ⊤} ≃ {x : β // x ≠ ⊥ ∧ x ≠ ⊤}) :
    Nonempty (α ≃o β) := by
  classical
  let f : α → β := fun x => if h : x ≠ ⊥ ∧ x ≠ ⊤ then e ⟨x, h⟩ else if x = ⊥ then ⊥ else ⊤
  have fb : f ⊥ = ⊥ := by simp [f]
  have ft : f ⊤ = ⊤ := by simp [f, ha.symm]
  have fm : ∀ x (h : x ≠ ⊥ ∧ x ≠ ⊤), f x = e ⟨x, h⟩ := fun x h => by simp only [f, dite_eq_left h]
  have cases : ∀ x : α, x = ⊥ ∨ x = ⊤ ∨ (x ≠ ⊥ ∧ x ≠ ⊤) := fun x => by
    by_cases h1 : x = ⊥
    · exact Or.inl h1
    by_cases h2 : x = ⊤
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have le : ∀ x y, f x ≤ f y ↔ x ≤ y := by
    intro x y
    rcases cases x with rfl | rfl | hx <;> rcases cases y with rfl | rfl | hy
    · simp
    · simp [fb, ft]
    · simp [fb]
    · simp [fb, ft, ha.symm, hb.symm, le_bot_iff]
    · simp
    · have := (e ⟨y, hy⟩).2.2
      simp [ft, fm y hy, top_le_iff, this, hy.2]
    · have := (e ⟨x, hx⟩).2.1
      simp [fb, fm x hx, le_bot_iff, this, hx.1]
    · simp [ft]
    · rw [fm x hx, fm y hy]
      constructor
      · intro h
        have h1 := ab _ _ (e ⟨x, hx⟩).2.1 (e ⟨x, hx⟩).2.2 (e ⟨y, hy⟩).2.1 (e ⟨y, hy⟩).2.2 h
        have := e.injective (Subtype.ext h1)
        exact (Subtype.ext_iff.mp this).le
      · intro h
        have := aa x y hx.1 hx.2 hy.1 hy.2 h
        subst this
        exact le_rfl
  have inj : Function.Injective f := fun x y h =>
    le_antisymm ((le x y).mp h.le) ((le y x).mp h.ge)
  have surj : Function.Surjective f := by
    intro z
    by_cases h1 : z = ⊥
    · exact ⟨⊥, h1 ▸ fb⟩
    by_cases h2 : z = ⊤
    · exact ⟨⊤, h2 ▸ ft⟩
    refine ⟨(e.symm ⟨z, h1, h2⟩).1, ?_⟩
    rw [fm _ (e.symm ⟨z, h1, h2⟩).2]
    simp
  exact ⟨⟨Equiv.ofBijective f ⟨inj, surj⟩, fun {x y} => le x y⟩⟩

abbrev S3 := Perm (Fin 3)
abbrev C33 := Multiplicative (ZMod 3 × ZMod 3)

theorem card_middle (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} =
      Fintype.card {s : SubF G // s.1 ≠ {1} ∧ s.1 ≠ Finset.univ} := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((subEquiv G).subtypeEquiv fun H => ?_)
  have h1 : (subEquiv G H).1 = {1} ↔ H = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    constructor
    · intro h x hx
      have : x ∈ (subEquiv G H).1 := by simpa [subEquiv] using hx
      simpa [h] using this
    · intro h
      ext x
      simp only [subEquiv, Equiv.coe_fn_mk, Set.Finite.mem_toFinset, SetLike.mem_coe,
        Finset.mem_singleton]
      exact ⟨h x, fun e => e ▸ H.one_mem⟩
  have h2 : (subEquiv G H).1 = Finset.univ ↔ H = ⊤ := by
    rw [Subgroup.eq_top_iff', Finset.eq_univ_iff_forall]
    simp [subEquiv]
  simp only [ne_eq, h1, h2]

theorem card_S3 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
theorem card_C33 : Nat.card C33 = 9 := by rw [Nat.card_eq_fintype_card]; rfl

theorem proper_card {G : Type*} [Group G] [Finite G] (H : Subgroup G) (h1 : H ≠ ⊥) (h2 : H ≠ ⊤) :
    Nat.card H ∣ Nat.card G ∧ 1 < Nat.card H ∧ Nat.card H < Nat.card G := by
  refine ⟨H.card_subgroup_dvd_card, H.one_lt_card_iff_ne_bot.mpr h1, ?_⟩
  exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos H.card_subgroup_dvd_card)
    fun h => h2 (Subgroup.eq_top_of_card_eq _ h)

theorem card_S3_mid (H : Subgroup S3) (h1 : H ≠ ⊥) (h2 : H ≠ ⊤) :
    Nat.card H = 2 ∨ Nat.card H = 3 := by
  obtain ⟨d, l, u⟩ := proper_card H h1 h2
  rw [card_S3] at d u
  generalize Nat.card H = n at *
  interval_cases n <;> omega

theorem card_C33_mid (H : Subgroup C33) (h1 : H ≠ ⊥) (h2 : H ≠ ⊤) : Nat.card H = 3 := by
  obtain ⟨d, l, u⟩ := proper_card H h1 h2
  rw [card_C33] at d u
  generalize Nat.card H = n at *
  interval_cases n <;> omega

theorem iso_S3_C33 : Nonempty (Subgroup S3 ≃o Subgroup C33) := by
  have m1 : Nat.card {H : Subgroup S3 // H ≠ ⊥ ∧ H ≠ ⊤} = 4 := by
    rw [card_middle]; decide +kernel
  have m2 : Nat.card {H : Subgroup C33 // H ≠ ⊥ ∧ H ≠ ⊤} = 4 := by
    rw [card_middle]; decide +kernel
  have : Finite {H : Subgroup S3 // H ≠ ⊥ ∧ H ≠ ⊤} := inferInstance
  have : Finite {H : Subgroup C33 // H ≠ ⊥ ∧ H ≠ ⊤} := inferInstance
  have ne : ∀ (G : Type) [Group G] [Finite G], 1 < Nat.card G → (⊥ : Subgroup G) ≠ ⊤ := by
    intro G _ _ h
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp h
    exact bot_ne_top
  refine middle_iso (ne S3 (by rw [card_S3]; omega)) (ne C33 (by rw [card_C33]; omega)) ?_ ?_
    (Finite.equivFinOfCardEq m1 |>.trans (Finite.equivFinOfCardEq m2).symm)
  · intro x y x1 x2 y1 y2 h
    refine Subgroup.eq_of_le_of_card_ge h ?_
    have d := Subgroup.card_dvd_of_le h
    rcases card_S3_mid x x1 x2 with a | a <;> rcases card_S3_mid y y1 y2 with b | b <;>
      rw [a, b] at d ⊢ <;> omega
  · intro x y x1 x2 y1 y2 h
    refine Subgroup.eq_of_le_of_card_ge h ?_
    rw [card_C33_mid x x1 x2, card_C33_mid y y1 y2]

/-- An isomorphism of subgroup posets given by a bijection of underlying sets. -/
theorem iso16 :
    let φ : Multiplicative (ZMod 8 × ZMod 2) → Arche.Lessons.PGroups.Order16Models.M16 :=
      fun x => ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2⟩
    ∃ e : Subgroup (Multiplicative (ZMod 8 × ZMod 2)) ≃o
        Subgroup Arche.Lessons.PGroups.Order16Models.M16,
      ∀ H x, φ x ∈ e H ↔ x ∈ H := by
  intro φ
  let ψ : Arche.Lessons.PGroups.Order16Models.M16 → Multiplicative (ZMod 8 × ZMod 2) :=
    fun y => Multiplicative.ofAdd ((y.i : ZMod 8), (y.j : ZMod 2))
  have pψ : ∀ x, ψ (φ x) = x := fun _ => rfl
  have φψ : ∀ y, φ (ψ y) = y := fun _ => rfl
  have φ1 : φ 1 = 1 := rfl
  have f1 : ∀ y z, ψ (y * z) = ψ y * ψ z * (ψ z ^ 4) ^ y.j.val := by
    unfold ψ; decide +kernel
  have f2 : ∀ x z, φ (x * z) = φ x * φ z * ((φ z) ^ 4) ^ (φ x).j.val := by
    unfold φ; decide +kernel
  have ψ1 : ψ 1 = 1 := rfl
  let push (H : Subgroup (Multiplicative (ZMod 8 × ZMod 2))) :
      Subgroup Arche.Lessons.PGroups.Order16Models.M16 :=
    { toSubmonoid :=
        { carrier := {y | ψ y ∈ H}
          one_mem' := by simp [ψ1, H.one_mem]
          mul_mem' := fun {y z} hy hz => by
            change ψ (y * z) ∈ H
            rw [f1]
            exact H.mul_mem (H.mul_mem hy hz) (H.pow_mem (H.pow_mem hz _) _) }
      inv_mem' := fun {y} hy => by
        have pw : ∀ n, ψ (y ^ n) ∈ H := by
          intro n
          induction n with
          | zero => simp [ψ1, H.one_mem]
          | succ n ih =>
            rw [pow_succ, f1]
            exact H.mul_mem (H.mul_mem ih hy) (H.pow_mem (H.pow_mem hy _) _)
        have : y ^ (orderOf y - 1) = y⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          have fin : Finite Arche.Lessons.PGroups.Order16Models.M16 := Finite.of_fintype _
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos y), pow_orderOf_eq_one]
        change ψ y⁻¹ ∈ H
        rw [← this]; exact pw _ }
  let pull (K : Subgroup Arche.Lessons.PGroups.Order16Models.M16) :
      Subgroup (Multiplicative (ZMod 8 × ZMod 2)) :=
    { toSubmonoid :=
        { carrier := {x | φ x ∈ K}
          one_mem' := by simp [φ1, K.one_mem]
          mul_mem' := fun {x z} hx hz => by
            change φ (x * z) ∈ K
            rw [f2]
            exact K.mul_mem (K.mul_mem hx hz) (K.pow_mem (K.pow_mem hz _) _) }
      inv_mem' := fun {x} hx => by
        have pw : ∀ n, φ (x ^ n) ∈ K := by
          intro n
          induction n with
          | zero => simp [φ1, K.one_mem]
          | succ n ih =>
            rw [pow_succ, f2]
            exact K.mul_mem (K.mul_mem ih hx) (K.pow_mem (K.pow_mem hx _) _)
        have : x ^ (orderOf x - 1) = x⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        change φ x⁻¹ ∈ K
        rw [← this]; exact pw _ }
  refine ⟨{ toFun := push, invFun := pull, left_inv := fun H => ?_, right_inv := fun K => ?_,
            map_rel_iff' := ?_ }, fun H x => Iff.rfl⟩
  · ext x; rfl
  · ext y; rfl
  · intro H H'
    constructor
    · intro h x hx
      exact h (show φ x ∈ push H from hx)
    · intro h y hy
      exact h hy

/-- grp.order.false-lattice-isomorphism-keeps-normality.witness -/
theorem normality_witness :
    (Nonempty (Subgroup S3 ≃o Subgroup C33)) ∧
    Nat.card {H : Subgroup S3 // ⊥ ⋖ H} = 4 ∧ Nat.card {H : Subgroup C33 // ⊥ ⋖ H} = 4 ∧
    Nat.card {H : Subgroup S3 // Nat.card H = 2} = 3 ∧
    (∀ e : Subgroup S3 ≃o Subgroup C33,
      (∀ H : Subgroup S3, ⊥ ⋖ H → ⊥ ⋖ e H) ∧
      ∀ H : Subgroup S3, Nat.card H = 2 → ¬ H.Normal ∧ Nat.card (e H) = 3 ∧ (e H).Normal) ∧
    (∃ e : Subgroup (Multiplicative (ZMod 8 × ZMod 2)) ≃o
        Subgroup Arche.Lessons.PGroups.Order16Models.M16,
      (∀ H, Nat.card (e H) = Nat.card H) ∧
      e (zpowers (Multiplicative.ofAdd (0, 1))) = zpowers Arche.Lessons.PGroups.Order16Models.M16.b ∧
      (zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 8 × ZMod 2))).Normal ∧
      ¬ (zpowers Arche.Lessons.PGroups.Order16Models.M16.b).Normal) ∧
    (let a := Arche.Lessons.PGroups.Order16Models.M16.a
     let b := Arche.Lessons.PGroups.Order16Models.M16.b
     a * b * a⁻¹ = a ^ 4 * b ∧ a ^ 8 = 1 ∧ b ^ 2 = 1 ∧ b * a * b⁻¹ = a ^ 5) ∧
    ¬ ∀ (G H : Type) [Group G] [Group H] (e : Subgroup G ≃o Subgroup H),
      (∀ K : Subgroup G, K.Normal → (e K).Normal) ∧ ∀ K : Subgroup G, Nat.card (e K) = Nat.card K := by
  have iso := iso_S3_C33
  have cover : ∀ (G : Type) [Group G] [Finite G], (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → ∀ K : Subgroup G,
        K ≠ ⊥ → K ≠ ⊤ → K ≤ H → K = H) → (⊥ : Subgroup G) ≠ ⊤ → (∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤) →
      ∀ H : Subgroup G, ⊥ ⋖ H ↔ H ≠ ⊥ ∧ H ≠ ⊤ := by
    intro G _ _ anti ne ex H
    constructor
    · intro h
      refine ⟨h.lt.ne', fun e => ?_⟩
      obtain ⟨K, k1, k2⟩ := ex
      exact h.2 (bot_lt_iff_ne_bot.mpr k1) (e ▸ lt_top_iff_ne_top.mpr k2)
    · rintro ⟨h1, h2⟩
      refine ⟨bot_lt_iff_ne_bot.mpr h1, fun K k1 k2 => ?_⟩
      have := anti H h1 h2 K k1.ne' (ne_top_of_lt k2) k2.le
      exact k2.ne this
  have anti1 : ∀ H : Subgroup S3, H ≠ ⊥ → H ≠ ⊤ → ∀ K : Subgroup S3,
      K ≠ ⊥ → K ≠ ⊤ → K ≤ H → K = H := by
    intro y y1 y2 x x1 x2 h
    refine Subgroup.eq_of_le_of_card_ge h ?_
    have d := Subgroup.card_dvd_of_le h
    rcases card_S3_mid x x1 x2 with a | a <;> rcases card_S3_mid y y1 y2 with b | b <;>
      rw [a, b] at d ⊢ <;> omega
  have anti2 : ∀ H : Subgroup C33, H ≠ ⊥ → H ≠ ⊤ → ∀ K : Subgroup C33,
      K ≠ ⊥ → K ≠ ⊤ → K ≤ H → K = H := by
    intro y y1 y2 x x1 x2 h
    refine Subgroup.eq_of_le_of_card_ge h ?_
    rw [card_C33_mid x x1 x2, card_C33_mid y y1 y2]
  have m1 : Nat.card {H : Subgroup S3 // H ≠ ⊥ ∧ H ≠ ⊤} = 4 := by
    rw [card_middle]; decide +kernel
  have m2 : Nat.card {H : Subgroup C33 // H ≠ ⊥ ∧ H ≠ ⊤} = 4 := by
    rw [card_middle]; decide +kernel
  have ne1 : (⊥ : Subgroup S3) ≠ ⊤ := bot_ne_top
  have ne2 : (⊥ : Subgroup C33) ≠ ⊤ := by
    have : Nontrivial C33 := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_C33]; omega)
    exact bot_ne_top
  have k1 : Nat.card {H : Subgroup S3 // ⊥ ⋖ H} = 4 := by
    rw [← m1]
    refine Nat.card_congr (Equiv.subtypeEquivRight (cover S3 anti1 ne1 ?_))
    obtain ⟨⟨H, h⟩⟩ := (Nat.card_pos_iff.mp (by rw [m1]; omega : 0 < _)).1
    exact ⟨H, h⟩
  have k2 : Nat.card {H : Subgroup C33 // ⊥ ⋖ H} = 4 := by
    rw [← m2]
    refine Nat.card_congr (Equiv.subtypeEquivRight (cover C33 anti2 ne2 ?_))
    obtain ⟨⟨H, h⟩⟩ := (Nat.card_pos_iff.mp (by rw [m2]; omega : 0 < _)).1
    exact ⟨H, h⟩
  have three : Nat.card {H : Subgroup S3 // Nat.card H = 2} = 3 := by
    have e2 : {H : Subgroup S3 // Nat.card H = 2} ≃ {s : SubF S3 // s.1.card = 2} :=
      (subEquiv S3).subtypeEquiv fun H => by
        have : (subEquiv S3 H).1.card = Nat.card H := by
          simp only [subEquiv, Equiv.coe_fn_mk]
          rw [← Set.ncard_eq_toFinset_card (H : Set S3)]
          rfl
        rw [this]
    rw [Nat.card_congr e2, Nat.card_eq_fintype_card]
    decide +kernel
  have nn : ∀ H : Subgroup S3, Nat.card H = 2 → ¬ H.Normal := by
    intro H h hn
    have : ∀ s : Finset S3, (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → s.card = 2 →
        ¬ ∀ n ∈ s, ∀ g : S3, g * n * g⁻¹ ∈ s := by
      set_option synthInstance.maxSize 2000 in decide +kernel
    apply this _ (subEquiv S3 H).2
    · simp only [subEquiv, Equiv.coe_fn_mk]
      rw [← Set.ncard_eq_toFinset_card (H : Set S3)]
      exact h
    · intro n hn' g
      simp only [subEquiv, Equiv.coe_fn_mk, Set.Finite.mem_toFinset, SetLike.mem_coe] at hn' ⊢
      exact hn.conj_mem _ hn' _
  have ev : ∀ e : Subgroup S3 ≃o Subgroup C33,
      (∀ H : Subgroup S3, ⊥ ⋖ H → ⊥ ⋖ e H) ∧
      ∀ H : Subgroup S3, Nat.card H = 2 → ¬ H.Normal ∧ Nat.card (e H) = 3 ∧ (e H).Normal := by
    intro e
    refine ⟨fun H h => by
      have := (apply_covBy_apply_iff e).mpr h
      rwa [e.map_bot] at this, fun H h => ⟨nn H h, ?_, inferInstance⟩⟩
    have h1 : H ≠ ⊥ := fun x => by
      rw [x, Subgroup.card_bot] at h; omega
    have h2 : H ≠ ⊤ := fun x => by
      rw [x, Subgroup.card_top, card_S3] at h; omega
    refine card_C33_mid _ (fun x => h1 ?_) (fun x => h2 ?_)
    · exact e.injective (x.trans e.map_bot.symm)
    · exact e.injective (x.trans e.map_top.symm)
  have sixteen : ∃ e : Subgroup (Multiplicative (ZMod 8 × ZMod 2)) ≃o
        Subgroup Arche.Lessons.PGroups.Order16Models.M16,
      (∀ H, Nat.card (e H) = Nat.card H) ∧
      e (zpowers (Multiplicative.ofAdd (0, 1))) = zpowers Arche.Lessons.PGroups.Order16Models.M16.b ∧
      (zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 8 × ZMod 2))).Normal ∧
      ¬ (zpowers Arche.Lessons.PGroups.Order16Models.M16.b).Normal := by
    obtain ⟨e, he⟩ := iso16
    let φ : Multiplicative (ZMod 8 × ZMod 2) ≃ Arche.Lessons.PGroups.Order16Models.M16 :=
      { toFun := fun x => ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2⟩
        invFun := fun y => Multiplicative.ofAdd ((y.i : ZMod 8), (y.j : ZMod 2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have mem : ∀ H x, φ x ∈ e H ↔ x ∈ H := he
    refine ⟨e, fun H => (Nat.card_congr (φ.subtypeEquiv fun x => (mem H x).symm)).symm, ?_,
      inferInstance, fun hn => ?_⟩
    · let b := Arche.Lessons.PGroups.Order16Models.M16.b
      let b' : Multiplicative (ZMod 8 × ZMod 2) := Multiplicative.ofAdd (0, 1)
      have hb : φ b' = b := rfl
      refine le_antisymm ?_ ?_
      · have : zpowers b' ≤ e.symm (zpowers b) := by
          rw [zpowers_le, ← mem, e.apply_symm_apply, hb]
          exact mem_zpowers _
        simpa using e.monotone this
      · rw [zpowers_le]
        show φ b' ∈ _
        rw [mem]
        exact mem_zpowers _
    · have := hn.conj_mem _ (mem_zpowers Arche.Lessons.PGroups.Order16Models.M16.b)
        Arche.Lessons.PGroups.Order16Models.M16.a
      have key : ∀ x ∈ zpowers Arche.Lessons.PGroups.Order16Models.M16.b, x.i = 0 := by
        have le : zpowers Arche.Lessons.PGroups.Order16Models.M16.b ≤
            { toSubmonoid :=
                { carrier := {x : Arche.Lessons.PGroups.Order16Models.M16 | x.i = 0}
                  one_mem' := rfl
                  mul_mem' := fun {x y} hx hy => by
                    have : ∀ x y : Arche.Lessons.PGroups.Order16Models.M16,
                        x.i = 0 → y.i = 0 → (x * y).i = 0 := by decide +kernel
                    exact this x y hx hy }
              inv_mem' := fun {x} hx => by
                have : ∀ x : Arche.Lessons.PGroups.Order16Models.M16,
                    x.i = 0 → (x⁻¹).i = 0 := by decide +kernel
                exact this x hx } := by
          rw [zpowers_le]; exact rfl
        exact fun x hx => le hx
      exact absurd (key _ this) (by decide +kernel)
  refine ⟨iso, k1, k2, three, ev, sixteen, by decide +kernel, fun h => ?_⟩
  obtain ⟨e⟩ := iso
  have : ∃ H : Subgroup S3, Nat.card H = 2 := by
    obtain ⟨⟨H, hH⟩⟩ := (Nat.card_pos_iff.mp (by rw [three]; omega : 0 < _)).1
    exact ⟨H, hH⟩
  obtain ⟨H, hH⟩ := this
  have := (h S3 C33 e).2 H
  rw [((ev e).2 H hH).2.1, hH] at this
  omega

/-! ## Left cosets to right cosets -/

/-- grp.order.false-left-coset-to-right-coset.witness -/
theorem left_right_witness :
    let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1)
    let x : Perm (Fin 3) := swap 0 2
    let y : Perm (Fin 3) := swap 0 2 * swap 0 1
    (y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0) ∧
    x • (H : Set (Perm (Fin 3))) = y • (H : Set (Perm (Fin 3))) ∧
    MulOpposite.op x • (H : Set (Perm (Fin 3))) = {x, swap 0 1 * x} ∧
    MulOpposite.op y • (H : Set (Perm (Fin 3))) = {y, swap 1 2} ∧
    MulOpposite.op x • (H : Set (Perm (Fin 3))) ≠ MulOpposite.op y • (H : Set (Perm (Fin 3))) ∧
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G), ∃ f : Set G → Set G,
        ∀ g : G, f (g • (H : Set G)) = MulOpposite.op g • (H : Set G)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g h : G), h ∈ H →
      (MulOpposite.op (g * h) • (H : Set G) = MulOpposite.op g • (H : Set G) ↔ g * h * g⁻¹ ∈ H)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ g : G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) ↔ H.Normal) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), ∀ g : G,
      (g • (H : Set G))⁻¹ = MulOpposite.op g⁻¹ • (H : Set G)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      ∃ e : Set.range (fun g : G => g • (H : Set G)) ≃
          Set.range (fun g : G => MulOpposite.op g • (H : Set G)),
        ∀ g : G, (e ⟨g • (H : Set G), g, rfl⟩ : Set G) = MulOpposite.op g⁻¹ • (H : Set G)) := by
  intro H x y
  have mH : ∀ z, z ∈ H ↔ z = 1 ∨ z = swap 0 1 := by
    intro z
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : (swap 0 1 : Perm (Fin 3)) ^ (2:ℤ) = 1 := by rw [zpow_two, swap_mul_self]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; change (swap 0 1 : Perm (Fin 3)) ^ (2*k) = 1; rw [zpow_mul, h2, one_zpow]
      · right; change (swap 0 1 : Perm (Fin 3)) ^ (2*k+1) = _
        rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
  have sH : (H : Set (Perm (Fin 3))) = {1, swap 0 1} := by
    ext z; simp [mH]
  have rc : ∀ g : Perm (Fin 3), MulOpposite.op g • (H : Set (Perm (Fin 3))) = {g, swap 0 1 * g} := by
    intro g
    rw [sH, Set.smul_set_insert, Set.smul_set_singleton]
    simp [MulOpposite.smul_eq_mul_unop]
  have lc : x • (H : Set (Perm (Fin 3))) = y • (H : Set (Perm (Fin 3))) := by
    rw [leftCoset_eq_iff, mH]
    have : x⁻¹ * y = swap 0 1 := by
      show (swap 0 2 : Perm (Fin 3))⁻¹ * (swap 0 2 * swap 0 1) = swap 0 1
      exact inv_mul_cancel_left _ _
    exact Or.inr this
  have r2 : MulOpposite.op y • (H : Set (Perm (Fin 3))) = {y, swap 1 2} := by
    rw [rc]
    have : swap 0 1 * y = (swap 1 2 : Perm (Fin 3)) := by decide
    rw [this]
  have ne : MulOpposite.op x • (H : Set (Perm (Fin 3))) ≠ MulOpposite.op y • (H : Set (Perm (Fin 3))) := by
    intro h
    have : x ∈ MulOpposite.op y • (H : Set (Perm (Fin 3))) := by
      rw [← h, rc]; exact Set.mem_insert _ _
    rw [r2] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this
    decide
  refine ⟨by decide, lc, rc x, r2, ne, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := h (Perm (Fin 3)) H
    exact ne (by rw [← hf x, ← hf y, lc])
  · intro G _ H g h hh
    rw [rightCoset_eq_iff]
    constructor
    · intro m
      have := H.inv_mem m
      simpa [mul_inv_rev] using this
    · intro m
      have := H.inv_mem m
      simpa [mul_inv_rev, mul_assoc] using this
  · intro G _ H
    exact ⟨fun h => ⟨fun n hn g => h g n hn⟩, fun h g n hn => h.conj_mem n hn g⟩
  · intro G _ H g
    ext z
    rw [Set.mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, SetLike.mem_coe,
      SetLike.mem_coe, ← H.inv_mem_iff]
    simp [mul_inv_rev]
  · intro G _ H
    have inv1 : ∀ g : G, (g • (H : Set G))⁻¹ = MulOpposite.op g⁻¹ • (H : Set G) := by
      intro g
      ext z
      rw [Set.mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, SetLike.mem_coe,
        SetLike.mem_coe, ← H.inv_mem_iff]
      simp [mul_inv_rev]
    have inv2 : ∀ g : G, (MulOpposite.op g • (H : Set G))⁻¹ = g⁻¹ • (H : Set G) := by
      intro g
      have := congrArg (·⁻¹) (inv1 g⁻¹)
      simpa only [inv_inv] using this.symm
    refine ⟨{ toFun := fun s => ⟨(s.1)⁻¹, ?_⟩, invFun := fun t => ⟨(t.1)⁻¹, ?_⟩,
              left_inv := fun s => by simp, right_inv := fun t => by simp },
            fun g => inv1 g⟩
    · obtain ⟨_, g, rfl⟩ := s
      exact ⟨g⁻¹, (inv1 g).symm⟩
    · obtain ⟨_, g, rfl⟩ := t
      exact ⟨g⁻¹, (inv2 g).symm⟩

end Arche.Lessons.Sol.L2.B5
