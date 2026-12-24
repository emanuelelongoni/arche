import Arche.Lessons.PermutationGroups.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Index

/-! The order of a permutation group and the points moved by its elements, from a base. -/

namespace Arche.Lessons.PermutationGroups.Bases

open MulAction Equiv Pointwise Arche.Lessons.PermutationGroups.Defs

section Action
variable {G X : Type*} [Group G] [MulAction G X]

/-- Step 1. The values on a base form a list of different points and determine the element. -/
lemma card_le_descFactorial [Finite X] {B : Finset X} (hB : IsBase G (B : Set X)) :
    Nat.card G ≤ (Nat.card X).descFactorial B.card := by
  classical
  have := Fintype.ofFinite X
  let values : G → (B ↪ X) := fun g => ⟨fun x => g • (x : X), fun x y h =>
    Subtype.ext (MulAction.injective g h)⟩
  have inj : Function.Injective values := fun g h hgh => hB.eq fun x hx =>
    DFunLike.congr_fun hgh ⟨x, hx⟩
  have := Nat.card_le_card_of_injective values inj
  rwa [Nat.card_eq_fintype_card (α := B ↪ X), Fintype.card_embedding_eq, Fintype.card_coe,
    ← Nat.card_eq_fintype_card] at this

/-- The subgroup `G_i` of the elements that fix the first `i` points of a list. -/
def fix (G : Type*) [Group G] [MulAction G X] {b : ℕ} (x : Fin b → X) (i : ℕ) : Subgroup G where
  carrier := {g | ∀ j : Fin b, (j : ℕ) < i → g • x j = x j}
  one_mem' := fun j _ => one_smul _ _
  mul_mem' := fun {g h} hg hh j hj => by rw [mul_smul, hh j hj, hg j hj]
  inv_mem' := fun {g} hg j hj => by rw [inv_smul_eq_iff, hg j hj]

/-- Step 2. For a smallest base each inclusion in the chain `G_0 ≥ G_1 ≥ … ≥ G_b = 1` is
proper. -/
lemma fix_ne {B : Finset X} (hB : IsBase G (B : Set X)) (hmin : B.card = baseSize G X)
    (x : Fin B.card ≃ B) (i : Fin B.card) :
    fix G (fun j => (x j : X)) (i + 1) ≠ fix G (fun j => (x j : X)) i := by
  classical
  intro heq
  -- otherwise the base would remain a base without `x i`
  have small : IsBase G ((B.erase (x i) : Finset X) : Set X) := by
    intro g hg
    have fixes : ∀ j, j ≠ i → g • (x j : X) = x j := fun j hj => hg _ (by
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨(x j).2, fun e => hj (x.injective (Subtype.ext e))⟩)
    have mem : g ∈ fix G (fun j => (x j : X)) i := fun j hj =>
      fixes j (fun e => by subst e; exact lt_irrefl _ hj)
    rw [← heq] at mem
    have hi : g • (x i : X) = x i := mem i (Nat.lt_succ_self _)
    refine hB g fun y hy => ?_
    obtain ⟨j, hj⟩ := x.surjective ⟨y, hy⟩
    have hy' : y = x j := by rw [hj]
    rw [hy']
    by_cases hji : j = i
    · rw [hji, hi]
    · exact fixes j hji
  have h1 := baseSize_le small
  rw [Finset.card_erase_of_mem (x i).2] at h1
  have := i.2
  omega

lemma two_pow_le [Finite G] {B : Finset X} (hB : IsBase G (B : Set X))
    (hmin : B.card = baseSize G X) : 2 ^ B.card ≤ Nat.card G := by
  let x : Fin B.card ≃ B := B.equivFin.symm
  have chain : ∀ k ≤ B.card, 2 ^ k ≤ Nat.card (fix G (fun j => (x j : X)) (B.card - k)) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.card_pos
    | succ k ih =>
      intro hk
      have hi : B.card - (k + 1) < B.card := by omega
      have hs : B.card - k = B.card - (k + 1) + 1 := by omega
      have ih := ih (by omega)
      rw [hs] at ih
      have ne := fix_ne hB hmin x ⟨_, hi⟩
      simp only at ne
      set H := fix G (fun j => (x j : X)) (B.card - (k + 1) + 1)
      set K := fix G (fun j => (x j : X)) (B.card - (k + 1))
      have le : H ≤ K := fun g hg j hj => hg j (Nat.lt_succ_of_lt hj)
      -- the index is at least `2`
      obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le le
      have hpos : 0 < Nat.card K := Nat.card_pos
      have d2 : 2 ≤ d := by
        by_contra hlt
        have : d = 0 ∨ d = 1 := by omega
        rcases this with rfl | rfl
        · omega
        · exact ne (Subgroup.eq_of_le_of_card_ge le (by omega))
      calc 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        _ ≤ Nat.card H * d := Nat.mul_le_mul ih d2
        _ = Nat.card K := hd.symm
  exact (chain _ le_rfl).trans (Subgroup.card_le_card_group _)

/-- In a transitive action on `n` points exactly `|G| / n` elements carry `x` to `s`. -/
lemma card_carry [IsPretransitive G X] [Finite G] (x s : X) :
    Nat.card {h : G // h • x = s} * Nat.card X = Nat.card G := by
  obtain ⟨k, rfl⟩ := exists_smul_eq G x s
  have e : stabilizer G x ≃ {h : G // h • x = k • x} :=
    { toFun := fun g => ⟨k * g, by rw [mul_smul, g.2]⟩
      invFun := fun h => ⟨k⁻¹ * h, by rw [mem_stabilizer_iff, mul_smul, h.2, inv_smul_smul]⟩
      left_inv := fun g => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }
  rw [← Nat.card_congr e, ← index_stabilizer_of_transitive G x]
  exact Subgroup.card_mul_index _

/-- Step 3. The pairs `(h, x)` with `x ∈ B` and `h x` in the support are counted twice. -/
lemma card_le_mul [IsPretransitive G X] [Finite G] [Finite X] {B : Finset X}
    (hB : IsBase G (B : Set X)) {g : G} (hg : g ≠ 1) :
    Nat.card X ≤ B.card * Nat.card {x : X // g • x ≠ x} := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  let S : Finset X := {x | g • x ≠ x}
  have hS : Nat.card {x : X // g • x ≠ x} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let M : Finset (G × X) := {q ∈ Finset.univ ×ˢ B | q.1 • q.2 ∈ S}
  -- each translate `hB` is a base and meets the support
  have lower : Nat.card G ≤ M.card := by
    have : ∀ h : G, ∃ x ∈ B, h • x ∈ S := by
      intro h
      by_contra hc
      push Not at hc
      refine hg (hB.smul h g ?_)
      rintro _ ⟨x, hx, rfl⟩
      simpa [S] using hc x hx
    choose f hf hfS using this
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (fun h => (h, f h))
      (fun h _ => by simp [M, hf h, hfS h]) (fun a _ b _ hab => congrArg Prod.fst hab)
  have upper : M.card * Nat.card X = B.card * S.card * Nat.card G := by
    have : M.card = ∑ q ∈ B ×ˢ S, Nat.card {h : G // h • q.1 = q.2} := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun q : G × X => (q.2, q.1 • q.2))
        (t := B ×ˢ S)]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_product] at hq
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_bij' (fun a _ => a.1) (fun h _ => (h, q.1)) ?_ ?_ ?_ ?_
        · rintro ⟨h, x⟩ hm
          simp only [Finset.mem_filter, Prod.ext_iff] at hm ⊢
          exact ⟨Finset.mem_univ _, by rw [← hm.2.1]; exact hm.2.2⟩
        · intro h hm
          simp only [Finset.mem_filter] at hm ⊢
          simp only [M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨hq.1, hm.2 ▸ hq.2⟩, Prod.ext rfl hm.2⟩
        · rintro ⟨h, x⟩ hm
          simp only [Finset.mem_filter, Prod.ext_iff] at hm
          exact Prod.ext rfl hm.2.1.symm
        · intro h _; rfl
      · rintro ⟨h, x⟩ hm
        have hm := Finset.mem_coe.1 hm
        simp only [M, Finset.mem_filter, Finset.mem_product] at hm
        exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hm.1.2, hm.2⟩)
    rw [this, Finset.sum_mul, Finset.sum_congr rfl fun q _ => card_carry (G := G) q.1 q.2,
      Finset.sum_const, smul_eq_mul, Finset.card_product]
  rw [hS]
  have hpos : 0 < Nat.card G := Nat.card_pos
  refine le_of_mul_le_mul_left ?_ hpos
  calc Nat.card G * Nat.card X ≤ M.card * Nat.card X := Nat.mul_le_mul_right _ lower
    _ = Nat.card G * (B.card * S.card) := by rw [upper, mul_comm]
end Action

/-- grp.permutation-groups.bases.proof. Let `G` be a group of permutations of a finite set `X`
with `n` elements and base size `b`. (a) `2 ^ b ≤ |G| ≤ n (n - 1) ⋯ (n - b + 1)`. (b) If `G` is
transitive and `B` is a base, every element of `G` other than `1` moves at least `n / |B|`
points; the base is then not empty. -/
theorem bases {X : Type*} [Finite X] (G : Subgroup (Perm X)) :
    (2 ^ baseSize G X ≤ Nat.card G ∧
      Nat.card G ≤ (Nat.card X).descFactorial (baseSize G X)) ∧
    (IsPretransitive G X → ∀ B : Finset X, IsBase G (B : Set X) → ∀ g ∈ G, g ≠ 1 →
      B.Nonempty ∧ (Nat.card X : ℚ) / B.card ≤ Nat.card {x : X // g x ≠ x}) := by
  constructor
  · obtain ⟨B, hc, hB⟩ := exists_base G X
    rw [← hc]
    exact ⟨two_pow_le hB hc, card_le_descFactorial hB⟩
  · intro _ B hB g hg hne
    have hne' : (⟨g, hg⟩ : G) ≠ 1 := fun h => hne (congrArg Subtype.val h)
    have ne : B.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hne' (hB _ (by simp))
    refine ⟨ne, ?_⟩
    have h := card_le_mul hB hne'
    rw [div_le_iff₀ (by exact_mod_cast ne.card_pos), mul_comm]
    exact_mod_cast h

end Arche.Lessons.PermutationGroups.Bases
