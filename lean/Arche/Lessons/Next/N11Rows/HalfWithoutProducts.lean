import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Product-free sets with half of the elements of a finite group. A product-free set `A` is compared with
the set `cA⁻¹`, which has the same number of elements and no common element with `A`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Rows.HalfWithoutProducts
open Equiv
open scoped Pointwise

/-- There are no `a, b, c` in `A` with `ab = c`; here `a = b` is allowed. -/
def ProductFree {G : Type*} [Group G] (A : Set G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a * b ≠ c

section
variable {G : Type*} [Group G]

/-- The set `cA⁻¹ = {cb⁻¹ : b ∈ A}`. -/
def shifted (c : G) (A : Set G) : Set G := (fun b => c * b⁻¹) '' A

lemma shifted_card (c : G) (A : Set G) : (shifted c A).ncard = A.ncard :=
  Set.ncard_image_of_injective A fun x y h => by simpa using h

/-- Step 1: `A` and `cA⁻¹` have no common element. -/
lemma shifted_disjoint {A : Set G} (h : ProductFree A) {c : G} (hc : c ∈ A) :
    Disjoint A (shifted c A) := by
  rw [Set.disjoint_left]
  rintro a ha ⟨b, hb, e⟩
  exact h a ha b hb c hc (by rw [← e]; group)

/-- Step 1: a product-free set has at most half of the elements. -/
lemma at_most_half [Finite G] {A : Set G} (h : ProductFree A) : 2 * A.ncard ≤ Nat.card G := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  · have u := Set.ncard_union_eq (shifted_disjoint h hc) A.toFinite (shifted c A).toFinite
    have le := Set.ncard_le_ncard (Set.subset_univ (A ∪ shifted c A)) Set.finite_univ
    rw [u, shifted_card, Set.ncard_univ] at le
    omega

omit [Group G] in
/-- A set with half of the elements has as many elements as its complement. -/
lemma compl_card [Finite G] {A : Set G} (half : 2 * A.ncard = Nat.card G) :
    Aᶜ.ncard = A.ncard := by
  have := Set.ncard_add_ncard_compl A
  omega

/-- Step 2: if `H = G ∖ A` is a subgroup, it has index `2`, `A = Hg` for every `g ∈ A`, and the product
of two elements of `A` lies in `H`. -/
lemma of_subgroup [Finite G] {A : Set G} (half : 2 * A.ncard = Nat.card G) (H : Subgroup G)
    (hH : (H : Set G) = Aᶜ) : H.index = 2 ∧ ProductFree A := by
  have card : Nat.card H = A.ncard := by
    rw [← compl_card half, ← hH]; exact Nat.card_coe_set_eq _
  have two : H.index = 2 := by
    have := H.card_mul_index
    rw [card, ← half, mul_comm 2] at this
    refine Nat.eq_of_mul_eq_mul_left ?_ this
    rw [← card]; exact Nat.card_pos
  have mem (x : G) : x ∈ A ↔ x ∉ H := by
    rw [← SetLike.mem_coe, hH]; simp
  -- `A = Hg`: two elements outside a subgroup of index two differ by an element of it
  have coset {g : G} (hg : g ∈ A) : ∀ x ∈ A, ∃ h ∈ H, x = h * g := fun x hx =>
    ⟨x * g⁻¹, (Subgroup.mul_mem_iff_of_index_two two).mpr
      (iff_of_false ((mem x).mp hx) (by simpa using (mem g).mp hg)), by group⟩
  refine ⟨two, fun a ha b hb c hc e => (mem c).mp hc ?_⟩
  -- the prose writes `b = ha⁻¹` and `ba = h`; here the two names are exchanged
  have inv : b⁻¹ ∈ A := (mem _).mpr (by simpa using (mem b).mp hb)
  obtain ⟨k, hk, eq⟩ := coset inv a ha
  rw [← e, eq]; simpa using hk

/-- Step 2: if `A` is product-free with half of the elements, then `cA⁻¹ = G ∖ A` for `c ∈ A`. -/
lemma shifted_eq [Finite G] {A : Set G} (half : 2 * A.ncard = Nat.card G) (h : ProductFree A) {c : G}
    (hc : c ∈ A) : shifted c A = Aᶜ :=
  Set.eq_of_subset_of_ncard_le (shifted_disjoint h hc).symm.subset_compl_right
    (by rw [shifted_card, compl_card half]) (Set.toFinite _)

/-- Step 2, conversely: with `K = {k : kH = H}` for the set `H = G ∖ A` we get `A = Kc`, and `H = K`. -/
lemma to_subgroup [Finite G] {A : Set G} (half : 2 * A.ncard = Nat.card G) (h : ProductFree A) :
    ((MulAction.stabilizer G Aᶜ : Subgroup G) : Set G) = Aᶜ := by
  set K : Subgroup G := MulAction.stabilizer G Aᶜ with hK
  have pos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨c, hc⟩ : A.Nonempty := by
    rw [← Set.ncard_pos A.toFinite]; omega
  obtain ⟨x, hx⟩ : Aᶜ.Nonempty := by
    rw [← Set.ncard_pos Aᶜ.toFinite, compl_card half]; omega
  -- `c'c⁻¹ H = c'A⁻¹ = H`
  have quot {c' : G} (hc' : c' ∈ A) : c' * c⁻¹ ∈ K := by
    rw [hK, MulAction.mem_stabilizer_iff]
    calc (c' * c⁻¹) • Aᶜ = (c' * c⁻¹) • shifted c A := by rw [shifted_eq half h hc]
      _ = shifted c' A := by
        unfold shifted
        rw [← Set.image_smul, Set.image_image]
        exact Set.image_congr fun b _ => by simp [mul_assoc]
      _ = Aᶜ := shifted_eq half h hc'
  let Kc : Set G := (fun k => k * c) '' (K : Set G)
  have sub : A ⊆ Kc := fun a ha => ⟨a * c⁻¹, quot ha, by simp⟩
  have cardKc : Kc.ncard = Nat.card K :=
    (Set.ncard_image_of_injective _ (mul_left_injective c)).trans (Nat.card_coe_set_eq _).symm
  -- `K ≠ G`, because `H` is neither empty nor `G`
  have proper : K ≠ ⊤ := by
    intro top
    have m : c * x⁻¹ ∈ K := by rw [top]; trivial
    rw [hK, MulAction.mem_stabilizer_iff] at m
    have : (c * x⁻¹) • x ∈ Aᶜ := m ▸ Set.smul_mem_smul_set hx
    simp only [smul_eq_mul, inv_mul_cancel_right] at this
    exact this hc
  have le : 2 * Nat.card K ≤ Nat.card G := by
    rw [← K.card_mul_index, mul_comm 2]
    refine Nat.mul_le_mul_left _ ?_
    have h0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : K.index ≠ 1 := fun e => proper (Subgroup.index_eq_one.mp e)
    omega
  have eq : A = Kc := Set.eq_of_subset_of_ncard_le sub (by rw [cardKc]; omega) (Set.toFinite _)
  -- `e ∉ A`, so `Kc ≠ K`
  have one : (1 : G) ∉ A := fun o => h 1 o 1 o 1 o (mul_one 1)
  have hcK : c ∉ K := fun m => one (by rw [eq]; exact ⟨c⁻¹, K.inv_mem m, by simp⟩)
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · intro k hk m
    rw [eq] at m
    obtain ⟨l, hl, e⟩ := m
    refine hcK ?_
    have : c = l⁻¹ * k := by rw [← e]; simp
    rw [this]; exact K.mul_mem (K.inv_mem hl) hk
  · have e := congrArg Set.ncard eq
    rw [cardKc] at e
    have : (K : Set G).ncard = Nat.card K := (Nat.card_coe_set_eq _).symm
    rw [compl_card half, this, e]

end

/-- The cited fact `grp.permutations.an-has-no-subgroup-of-index-two`: a subgroup of index `2` contains
all squares, so all 3-cycles, and these generate `A_n`. -/
lemma alternating_no_index_two {α : Type*} [Fintype α] [DecidableEq α]
    (K : Subgroup (alternatingGroup α)) : K.index ≠ 2 := by
  intro two
  have all : alternatingGroup α ≤ K.map (alternatingGroup α).subtype := by
    refine Perm.closure_three_cycles_eq_alternating.symm.le.trans ?_
    rw [Subgroup.closure_le]
    intro σ hσ
    have hσ : σ.IsThreeCycle := hσ
    have h3 : σ ^ 3 = 1 := by rw [← hσ.orderOf]; exact pow_orderOf_eq_one σ
    let s : alternatingGroup α := ⟨σ⁻¹, (alternatingGroup α).inv_mem hσ.mem_alternatingGroup⟩
    refine ⟨s ^ 2, Subgroup.sq_mem_of_index_two two s, ?_⟩
    change (σ⁻¹) ^ 2 = σ
    rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_succ, h3]
  have top : K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, e⟩ := all x.2
    rwa [← Subtype.ext (show (y : Perm α) = x from e)]
  rw [top, Subgroup.index_top] at two
  omega

/-- Certifies `x.grp.rows.half-without-products.solution`, parts (a), (b) and (c). In (c) the odd
permutations are named as a set in `S_n`, and `A_n` has no such set. -/
theorem half_without_products :
    (∀ (G : Type*) [Group G] [Finite G] (A : Set G), ProductFree A → 2 * A.ncard ≤ Nat.card G) ∧
    (∀ (G : Type*) [Group G] [Finite G] (A : Set G), 2 * A.ncard = Nat.card G →
      (ProductFree A ↔ ∃ H : Subgroup G, (H : Set G) = Aᶜ)) ∧
    ∀ n : ℕ, 3 ≤ n →
      (ProductFree {σ : Perm (Fin n) | Perm.sign σ = -1} ∧
        2 * {σ : Perm (Fin n) | Perm.sign σ = -1}.ncard = Nat.card (Perm (Fin n))) ∧
      ¬ ∃ A : Set (alternatingGroup (Fin n)),
        ProductFree A ∧ 2 * A.ncard = Nat.card (alternatingGroup (Fin n)) := by
  refine ⟨fun G _ _ A h => at_most_half h,
    fun G _ _ A half => ⟨fun h => ⟨_, to_subgroup half h⟩, fun ⟨H, hH⟩ => (of_subgroup half H hH).2⟩,
    fun n hn => ⟨?_, ?_⟩⟩
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have compl : (alternatingGroup (Fin n) : Set (Perm (Fin n))) = {σ | Perm.sign σ = -1}ᶜ := by
      ext σ
      rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [Perm.mem_alternatingGroup, e]
    have half : 2 * {σ : Perm (Fin n) | Perm.sign σ = -1}.ncard = Nat.card (Perm (Fin n)) := by
      have a := (alternatingGroup (Fin n)).card_mul_index
      rw [alternatingGroup.index_eq_two] at a
      have b := Set.ncard_add_ncard_compl {σ : Perm (Fin n) | Perm.sign σ = -1}
      rw [← compl] at b
      have c : (alternatingGroup (Fin n) : Set (Perm (Fin n))).ncard
        = Nat.card (alternatingGroup (Fin n)) := (Nat.card_coe_set_eq _).symm
      omega
    exact ⟨(of_subgroup half _ compl).2, half⟩
  · rintro ⟨A, h, half⟩
    exact alternating_no_index_two _ (of_subgroup half _ (to_subgroup half h)).1

end Arche.Lessons.Next.N11Rows.HalfWithoutProducts
