import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-!
# Products of subsets, permuting and permutable subgroups

The basic identities for products of subsets, and the theorem on permuting and permutable subgroups
with the examples named in its statement. `op h • K` is the right coset `Kh`.
-/

namespace Arche.Lessons.GroupProofs.Cosets.PermutingSubgroups

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- `grp.cosets.product-set.proof-unwind-the-definitions`: each rule is the rule for elements,
applied to every choice of elements. -/
theorem product_set_identities (S T U : Set G) (H : Subgroup G) :
    S * T * U = S * (T * U) ∧ (S * T)⁻¹ = T⁻¹ * S⁻¹ ∧
    (H : Set G) * (H : Set G) = H ∧ (H : Set G)⁻¹ = H := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, u, hu, rfl⟩
      exact ⟨s, hs, t * u, ⟨t, ht, u, hu, rfl⟩, (mul_assoc s t u).symm⟩
    · rintro ⟨s, hs, _, ⟨t, ht, u, hu, rfl⟩, rfl⟩
      exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, u, hu, mul_assoc s t u⟩
  · ext x
    constructor
    · rintro ⟨s, hs, t, ht, e⟩
      refine ⟨t⁻¹, Set.inv_mem_inv.mpr ht, s⁻¹, Set.inv_mem_inv.mpr hs, ?_⟩
      change t⁻¹ * s⁻¹ = x
      rw [← mul_inv_rev, show s * t = x⁻¹ from e, inv_inv]
    · rintro ⟨t, ht, s, hs, rfl⟩
      exact ⟨s⁻¹, hs, t⁻¹, ht, (mul_inv_rev t s).symm⟩
  · refine Set.Subset.antisymm ?_ fun h hh => ⟨h, hh, 1, H.one_mem, mul_one h⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H.mul_mem ha hb
  · refine Set.Subset.antisymm (fun h hh => ?_) fun h hh => H.inv_mem hh
    simpa using H.inv_mem (show h⁻¹ ∈ H from hh)

/-- `H` and `K` permute: `HK = KH`. -/
def Permute (H K : Subgroup G) : Prop := (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)

/-- `H` is permutable (quasinormal) in `G`: it permutes with every subgroup. -/
def IsPermutable (H : Subgroup G) : Prop := ∀ K : Subgroup G, Permute H K

theorem product_eq_union_left (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = ⋃ h ∈ H, h • (K : Set G) := by
  ext x; simp [Set.mem_mul, Set.mem_smul_set]

theorem product_eq_union_right (H K : Subgroup G) :
    (K : Set G) * (H : Set G) = ⋃ h ∈ H, op h • (K : Set G) := by
  ext x
  simp only [Set.mem_mul, Set.mem_iUnion, Set.mem_smul_set, SetLike.mem_coe, exists_prop,
    op_smul_eq_mul]
  exact ⟨fun ⟨k, hk, h, hh, e⟩ => ⟨h, hh, k, hk, e⟩, fun ⟨h, hh, k, hk, e⟩ => ⟨k, hk, h, hh, e⟩⟩

theorem permute_of_cosets {H K : Subgroup G}
    (h : ∀ x ∈ H, x • (K : Set G) = op x • (K : Set G)) : Permute H K := by
  rw [Permute, product_eq_union_left, product_eq_union_right]
  exact Set.iUnion₂_congr h

theorem cosets_of_commute {H K : Subgroup G} (c : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) :
    ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G) := by
  intro h hh
  ext x
  simp only [Set.mem_smul_set, smul_eq_mul, op_smul_eq_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (c h hh k hk).symm⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, c h hh k hk⟩

/-- Condition 3 of the definition of a normal subgroup. -/
theorem cosets_of_normal {K : Subgroup G} (hK : K.Normal) (g : G) :
    g • (K : Set G) = op g • (K : Set G) := by
  ext x
  simp only [Set.mem_smul_set, smul_eq_mul, op_smul_eq_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨g * k * g⁻¹, hK.conj_mem k hk g, by group⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨g⁻¹ * k * g, by simpa using hK.conj_mem k hk g⁻¹, by group⟩

/-- Part 3: one inclusion from the cyclic subgroups, the other by taking inverses. -/
theorem permutable_of_cyclic {H : Subgroup G} (c : ∀ k : G, Permute H (zpowers k)) :
    IsPermutable H := by
  intro K
  have incl : (H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G) := by
    rintro _ ⟨h, hh, k, hk, rfl⟩
    have mem : h * k ∈ (H : Set G) * (zpowers k : Set G) := ⟨h, hh, k, mem_zpowers k, rfl⟩
    rw [c k] at mem
    exact Set.mul_subset_mul_right (SetLike.coe_subset_coe.mpr (zpowers_le.mpr hk)) mem
  have inverse (A B : Subgroup G) :
      ((A : Set G) * (B : Set G))⁻¹ = (B : Set G) * (A : Set G) := by
    rw [(product_set_identities (A : Set G) B B A).2.1,
      (product_set_identities (A : Set G) A A A).2.2.2,
      (product_set_identities (B : Set G) B B B).2.2.2]
  refine Set.Subset.antisymm incl ?_
  have := Set.inv_subset_inv.mpr incl
  rwa [inverse, inverse] at this

/-! ### The example in `S₄`

The points `1, 2, 3, 4` of the prose are `0, 1, 2, 3` here. -/

/-- The symmetries of the square with corners `0, 1, 2, 3` in order: the permutations that keep
neighbours neighbours. -/
def square : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | ∀ i j, (j = i + 1 ∨ i = j + 1) ↔ (σ j = σ i + 1 ∨ σ i = σ j + 1)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {a b} ha hb := fun i j => (hb i j).trans (ha (b i) (b j))
  inv_mem' {a} ha := fun i j => by simpa using (ha (a⁻¹ i) (a⁻¹ j)).symm

instance : DecidablePred (· ∈ square) := fun σ =>
  inferInstanceAs (Decidable (∀ i j, (j = i + 1 ∨ i = j + 1) ↔ (σ j = σ i + 1 ∨ σ i = σ j + 1)))

/-- The permutations fixing the last point. -/
def fixing : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ 3 = 3}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b 3) = 3
    rw [show b 3 = 3 from hb]; exact ha
  inv_mem' {a} ha := by
    change a⁻¹ 3 = 3
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (show a 3 = 3 from ha).symm

theorem mem_fixing {σ : Equiv.Perm (Fin 4)} : σ ∈ fixing ↔ σ 3 = 3 := Iff.rfl

theorem card_square : Nat.card square = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem rotation_mem : finRotate 4 ∈ square := by decide +kernel

theorem square_mul_fixing :
    (square : Set (Equiv.Perm (Fin 4))) * (fixing : Set (Equiv.Perm (Fin 4))) = Set.univ := by
  refine Set.eq_univ_of_forall fun σ => ?_
  have step : ∀ x : Fin 4, ((finRotate 4) ^ (x.val + 1)) 3 = x := by decide +kernel
  refine ⟨finRotate 4 ^ ((σ 3).val + 1), pow_mem rotation_mem _,
    (finRotate 4 ^ ((σ 3).val + 1))⁻¹ * σ, ?_, mul_inv_cancel_left _ _⟩
  change (finRotate 4 ^ ((σ 3).val + 1))⁻¹ (σ 3) = 3
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (step (σ 3)).symm

theorem fixing_mul_square :
    (fixing : Set (Equiv.Perm (Fin 4))) * (square : Set (Equiv.Perm (Fin 4))) = Set.univ := by
  refine Set.eq_univ_of_forall fun σ => ?_
  have h : σ⁻¹ ∈ (square : Set (Equiv.Perm (Fin 4))) * (fixing : Set (Equiv.Perm (Fin 4))) := by
    rw [square_mul_fixing]; trivial
  obtain ⟨d, hd, s, hs, e⟩ := h
  refine ⟨s⁻¹, fixing.inv_mem hs, d⁻¹, square.inv_mem hd, ?_⟩
  change s⁻¹ * d⁻¹ = σ
  rw [← mul_inv_rev, show d * s = σ⁻¹ from e, inv_inv]

theorem rotation_left :
    finRotate 4 • (fixing : Set (Equiv.Perm (Fin 4))) = {σ | σ 3 = 0} := by
  ext σ
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (finRotate 4)⁻¹ (σ 3) = 3 ↔ σ 3 = 0
  rw [Equiv.Perm.inv_eq_iff_eq, show finRotate 4 3 = 0 by decide]

theorem rotation_right :
    op (finRotate 4) • (fixing : Set (Equiv.Perm (Fin 4))) = {σ | σ 2 = 3} := by
  ext σ
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change σ ((finRotate 4)⁻¹ 3) = 3 ↔ σ 2 = 3
  rw [show (finRotate 4)⁻¹ 3 = 2 by rw [Equiv.Perm.inv_eq_iff_eq]; decide]

theorem rotation_cosets_ne : finRotate 4 • (fixing : Set (Equiv.Perm (Fin 4))) ≠
    op (finRotate 4) • (fixing : Set (Equiv.Perm (Fin 4))) := by
  rw [rotation_left, rotation_right]
  intro e
  have : (Equiv.swap 0 3 : Equiv.Perm (Fin 4)) ∈ {σ : Equiv.Perm (Fin 4) | σ 2 = 3} :=
    e ▸ (by decide : (Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 3 = 0)
  exact absurd (show (Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 2 = 3 from this) (by decide)

/-- `(1 2)(1 3)(1 2)⁻¹ = (2 3)` is not a symmetry of the square, although `(1 3)` is one. -/
theorem swap_cosets_ne : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) • (square : Set (Equiv.Perm (Fin 4))) ≠
    op (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) • (square : Set (Equiv.Perm (Fin 4))) := by
  intro e
  have mem : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) * Equiv.swap 0 2 ∈
      (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) • (square : Set (Equiv.Perm (Fin 4))) :=
    ⟨Equiv.swap 0 2, (by decide +kernel : Equiv.swap 0 2 ∈ square), rfl⟩
  rw [e] at mem
  obtain ⟨d, hd, hd'⟩ := mem
  have value : d = Equiv.swap 1 2 := by
    have : d = Equiv.swap 0 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹ :=
      eq_mul_inv_of_mul_eq hd'
    rw [this]; decide +kernel
  exact (by decide +kernel : Equiv.swap 1 2 ∉ square) (value ▸ hd)

/-! ### A permutable subgroup that is not normal -/

/-- The group of order `16` generated by `a` of order `8` and `b` of order `2` with `bab⁻¹ = a⁵`; its
elements are `a ^ x * b ^ i`. -/
@[ext] structure Modular where
  x : ZMod 8
  i : ZMod 2
deriving DecidableEq

namespace Modular

/-- The multiplier `5 ^ i`. -/
def unit (i : ZMod 2) : ZMod 8 := 1 + 4 * (i.val : ZMod 8)

theorem unit_add : ∀ i j, unit (i + j) = unit i * unit j := by decide

instance : Mul Modular := ⟨fun p q => ⟨p.x + unit p.i * q.x, p.i + q.i⟩⟩
instance : One Modular := ⟨⟨0, 0⟩⟩
instance : Inv Modular := ⟨fun p => ⟨-(unit (-p.i) * p.x), -p.i⟩⟩

@[simp] theorem mul_x (p q : Modular) : (p * q).x = p.x + unit p.i * q.x := rfl
@[simp] theorem mul_i (p q : Modular) : (p * q).i = p.i + q.i := rfl
@[simp] theorem one_x : (1 : Modular).x = 0 := rfl
@[simp] theorem one_i : (1 : Modular).i = 0 := rfl
@[simp] theorem inv_x (p : Modular) : p⁻¹.x = -(unit (-p.i) * p.x) := rfl
@[simp] theorem inv_i (p : Modular) : p⁻¹.i = -p.i := rfl

instance : Group Modular := Group.ofLeftAxioms
  (fun p q r => by
    ext
    · simp only [mul_x, mul_i, unit_add]; ring
    · simp only [mul_i]; ring)
  (fun p => by ext <;> simp [unit])
  (fun p => by
    ext
    · simp
    · exact neg_add_cancel p.i)

/-- The element `b`. -/
def b : Modular := ⟨0, 1⟩

theorem b_mul_b : b * b = 1 := by decide

theorem conj_b : ∀ p : Modular, b * p * b⁻¹ = p * p * p * p * p := by
  rintro ⟨x, i⟩
  revert x i
  decide +kernel

theorem conj_b_mem (K : Subgroup Modular) {p : Modular} (hp : p ∈ K) : b * p * b⁻¹ ∈ K := by
  rw [conj_b]
  exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hp hp) hp) hp) hp

/-- The subgroup `{1, b}`. -/
def B : Subgroup Modular where
  carrier := {p | p = 1 ∨ p = b}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul b)
    · exact Or.inr (mul_one b)
    · exact Or.inl b_mul_b
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left b_mul_b)

/-- `B` normalises every subgroup, so it permutes with each by part 1; it is not normal. -/
theorem permutable_not_normal : IsPermutable B ∧ ¬ B.Normal := by
  constructor
  · intro K
    refine permute_of_cosets ?_
    rintro _ (rfl | rfl)
    · simp
    · ext x
      simp only [Set.mem_smul_set, smul_eq_mul, op_smul_eq_mul]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨b * k * b⁻¹, conj_b_mem K hk, by group⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨b * k * b⁻¹, conj_b_mem K hk, ?_⟩
        have inv : b⁻¹ = b := inv_eq_of_mul_eq_one_left b_mul_b
        rw [inv, ← mul_assoc, ← mul_assoc, b_mul_b, one_mul]
  · intro hn
    have := hn.conj_mem b (Or.inr rfl) ⟨1, 0⟩
    exact absurd (show (⟨1, 0⟩ * b * ⟨1, 0⟩⁻¹ : Modular) = 1 ∨ (⟨1, 0⟩ * b * ⟨1, 0⟩⁻¹ : Modular) = b
      from this) (by decide +kernel)

end Modular

/-- `grp.cosets.permutable-subgroups.proof-union-of-cosets-both-ways`: `HK` and `KH` are the unions of
the cosets `hK` and `Kh`; part 2 is part 1 for a normal factor; in part 3 one inclusion comes from the
cyclic subgroups and the other from taking inverses. The examples of the statement follow. -/
theorem permutable_subgroups :
    (∀ H K : Subgroup G,
      ((∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) → Permute H K) ∧
      ((∀ h ∈ H, ∀ k ∈ K, h * k = k * h) → ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) ∧
      (K.Normal → ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) ∧
      (H.Normal → (∀ k ∈ K, k • (H : Set G) = op k • (H : Set G)) ∧ Permute H K)) ∧
    (∀ H : Subgroup G, H.Normal → IsPermutable H) ∧
    (∀ H : Subgroup G, (∀ k : G, Permute H (zpowers k)) → IsPermutable H) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 4)), H.Normal ∧ ∃ h ∈ H,
      h • (K : Set (Equiv.Perm (Fin 4))) ≠ op h • (K : Set (Equiv.Perm (Fin 4)))) ∧
    (∃ H : Subgroup Modular, IsPermutable H ∧ ¬ H.Normal) ∧
    (Nat.card square = 8 ∧
      (square : Set (Equiv.Perm (Fin 4))) * (fixing : Set (Equiv.Perm (Fin 4))) = Set.univ ∧
      (fixing : Set (Equiv.Perm (Fin 4))) * (square : Set (Equiv.Perm (Fin 4))) = Set.univ ∧
      Permute square fixing ∧
      finRotate 4 ∈ square ∧
      finRotate 4 • (fixing : Set (Equiv.Perm (Fin 4))) = {σ | σ 3 = 0} ∧
      op (finRotate 4) • (fixing : Set (Equiv.Perm (Fin 4))) = {σ | σ 2 = 3} ∧
      finRotate 4 • (fixing : Set (Equiv.Perm (Fin 4))) ≠
        op (finRotate 4) • (fixing : Set (Equiv.Perm (Fin 4))) ∧
      Equiv.swap 0 1 ∈ fixing ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) • (square : Set (Equiv.Perm (Fin 4))) ≠
        op (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) • (square : Set (Equiv.Perm (Fin 4)))) := by
  have normalFactor : ∀ H K : Subgroup G, H.Normal → Permute H K := fun H K hH =>
    (permute_of_cosets fun k _ => cosets_of_normal hH k : Permute K H).symm
  exact ⟨fun H K => ⟨permute_of_cosets, cosets_of_commute, fun hK h _ => cosets_of_normal hK h,
      fun hH => ⟨fun k _ => cosets_of_normal hH k, normalFactor H K hH⟩⟩,
    fun H hH K => normalFactor H K hH, fun H => permutable_of_cyclic,
    ⟨⊤, fixing, inferInstance, finRotate 4, mem_top _, rotation_cosets_ne⟩,
    ⟨Modular.B, Modular.permutable_not_normal⟩,
    card_square, square_mul_fixing, fixing_mul_square,
    square_mul_fixing.trans fixing_mul_square.symm, rotation_mem, rotation_left, rotation_right,
    rotation_cosets_ne, (by decide : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 3 = 3), swap_cosets_ne⟩

end Arche.Lessons.GroupProofs.Cosets.PermutingSubgroups
