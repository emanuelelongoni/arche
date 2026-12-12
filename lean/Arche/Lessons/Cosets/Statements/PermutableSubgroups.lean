import Mathlib

namespace Arche.Lessons.Cosets.Statements.PermutableSubgroups

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem leftAndRightNormalCosets (N : Subgroup G) [nNormal : N.Normal] (g : G) :
    g • (N : Set G) = op g • (N : Set G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hx
    exact Set.mem_smul_set.mpr ⟨g * n * g⁻¹, nNormal.conj_mem n hn g,
      by change g * n * g⁻¹ * g = g * n; group⟩
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hx
    have stays : g⁻¹ * n * g ∈ N := by
      simpa only [inv_inv] using nNormal.conj_mem n hn g⁻¹
    exact Set.mem_smul_set.mpr ⟨g⁻¹ * n * g, stays, by change g * (g⁻¹ * n * g) = n * g; group⟩

private theorem productUnionLeftCosets (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = ⋃ h ∈ (H : Set G), h • (K : Set G) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_mul]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, Set.mem_smul_set.mpr ⟨k, hk, rfl⟩⟩
  · rintro ⟨h, hh, mem⟩
    obtain ⟨k, hk, eq⟩ := Set.mem_smul_set.mp mem
    exact ⟨h, hh, k, hk, eq⟩

private theorem productUnionRightCosets (H K : Subgroup G) :
    (K : Set G) * (H : Set G) = ⋃ h ∈ (H : Set G), op h • (K : Set G) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_mul]
  constructor
  · rintro ⟨k, hk, h, hh, rfl⟩
    exact ⟨h, hh, Set.mem_smul_set.mpr ⟨k, hk, rfl⟩⟩
  · rintro ⟨h, hh, mem⟩
    obtain ⟨k, hk, eq⟩ := Set.mem_smul_set.mp mem
    exact ⟨k, hk, h, hh, eq⟩

private theorem permutingFromEqualIndividualCosets (H K : Subgroup G)
    (eq : ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  rw [productUnionLeftCosets, productUnionRightCosets]
  exact Set.iUnion_congr fun h => Set.iUnion_congr (eq h)
private theorem sameCosetsOfCommute (H K : Subgroup G)
    (commute : ∀ h ∈ H, ∀ k ∈ K, Commute h k) :
    ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G) := by
  intro h hh
  ext x
  simp only [Set.mem_smul_set]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (commute h hh k hk).eq.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (commute h hh k hk).eq⟩

private theorem fromCyclic (H : Subgroup G)
    (cyclic : ∀ k : G, (H : Set G) * (zpowers k : Set G) = (zpowers k : Set G) * (H : Set G)) :
    ∀ K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  intro K
  have incl : (H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G) := by
    rintro _ ⟨h, hh, k, hk, rfl⟩
    have mem : h * k ∈ (H : Set G) * (zpowers k : Set G) :=
      Set.mem_mul.mpr ⟨h, hh, k, mem_zpowers k, rfl⟩
    rw [cyclic k] at mem
    obtain ⟨y, hy, z, hz, eq⟩ := Set.mem_mul.mp mem
    exact Set.mem_mul.mpr ⟨y, zpowers_le.mpr hk hy, z, hz, eq⟩
  refine Set.Subset.antisymm incl ?_
  rintro _ ⟨k, hk, h, hh, rfl⟩
  obtain ⟨a, ha, b, hb, e⟩ :=
    incl (Set.mul_mem_mul (H.inv_mem hh) (K.inv_mem hk))
  exact Set.mem_mul.mpr ⟨b⁻¹, H.inv_mem hb, a⁻¹, K.inv_mem ha,
    by simpa using congrArg Inv.inv e⟩


/-- The affine group with translations in ℤ/8 and multipliers 1 and 5. -/
structure NCAff8 where
  shift : ZMod 8
  scaled : Bool
  deriving DecidableEq

private def ncAff8Pair : NCAff8 ≃ (ZMod 8 × Bool) where
  toFun x := (x.shift, x.scaled)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype NCAff8 := Fintype.ofEquiv _ ncAff8Pair.symm

private def ncScale : Bool → ZMod 8
  | false => 1
  | true => 5

instance : Group NCAff8 where
  one := ⟨0, false⟩
  mul x y := ⟨x.shift + ncScale x.scaled * y.shift, x.scaled.xor y.scaled⟩
  inv x := ⟨-(ncScale x.scaled * x.shift), x.scaled⟩
  one_mul := by
    rintro ⟨x, i⟩
    change NCAff8.mk (0 + 1 * x) (false.xor i) = _
    simp
  mul_one := by
    rintro ⟨x, i⟩
    change NCAff8.mk (x + ncScale i * 0) (i.xor false) = _
    simp
  mul_assoc := by
    rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩
    change NCAff8.mk ((a + ncScale i * b) + ncScale (i.xor j) * c) ((i.xor j).xor k) =
      NCAff8.mk (a + ncScale i * (b + ncScale j * c)) (i.xor (j.xor k))
    have step : ncScale (i.xor j) = ncScale i * ncScale j := by
      cases i <;> cases j <;> decide
    rw [step, Bool.xor_assoc]
    congr 1
    ring
  inv_mul_cancel := by
    rintro ⟨a, i⟩
    change NCAff8.mk (-(ncScale i * a) + ncScale i * a) (i.xor i) = ⟨0, false⟩
    simp

private def ncAff8A : NCAff8 := ⟨1, false⟩

private def ncAff8B : NCAff8 := ⟨0, true⟩

private def ncAff8Rot (i : Fin 8) : NCAff8 := ncAff8A ^ i.val

private def ncAff8Ref (i : Fin 8) : NCAff8 := ncAff8Rot i * ncAff8B

private def ncAffConj {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹

private def ncAff8BF : Finset NCAff8 := {1, ncAff8B}

private def ncAff8BSub : Subgroup NCAff8 where
  carrier := ncAff8BF
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    exact (by decide : ∀ x ∈ ncAff8BF, ∀ y ∈ ncAff8BF, x * y ∈ ncAff8BF) x hx y hy
  inv_mem' := by
    intro x hx
    exact (by decide : ∀ x ∈ ncAff8BF, x⁻¹ ∈ ncAff8BF) x hx

private theorem ncAff8RotationConjugation (i : Fin 8) :
    ncAffConj ncAff8B (ncAff8Rot i) = (ncAff8Rot i) ^ 5 :=
  (by decide : ∀ i : Fin 8, ncAffConj ncAff8B (ncAff8Rot i) = (ncAff8Rot i) ^ 5) i

private theorem ncAff8ReflectionsTable :
    ∀ i : Fin 8,
      let u := ncAff8Ref i
      ncAffConj ncAff8B u = ncAff8A ^ (5 * i.val) * ncAff8B ∧
      u⁻¹ * ncAffConj ncAff8B u = ncAff8A ^ (4 * i.val) ∧
      u ^ 2 = ncAff8A ^ (6 * i.val) ∧
      (if i.val % 2 = 0 then ncAff8A ^ (4 * i.val) = 1 else
        ncAff8A ^ (4 * i.val) = ncAff8A ^ 4 ∧
        ncAff8A ^ (6 * i.val) ≠ 1 ∧ (ncAff8A ^ (6 * i.val)) ^ 2 = ncAff8A ^ 4) := by decide

private theorem ncAff8NormalizesAnySubgroup (X : Subgroup NCAff8) :
    ∀ x ∈ X, ncAffConj ncAff8B x ∈ X := by
  intro x hx
  obtain ⟨i, rfl | rfl⟩ := (by decide : ∀ x : NCAff8, ∃ i : Fin 8, x = ncAff8Rot i ∨ x = ncAff8Ref i) x
  · rw [ncAff8RotationConjugation]
    exact X.pow_mem hx 5
  · have step := (ncAff8ReflectionsTable i).2
    have inside : ncAff8A ^ (4 * i.val) ∈ X := by
      by_cases even : i.val % 2 = 0
      · rw [ite_eq_left even] at step
        exact step.2.2.symm ▸ X.one_mem
      · rw [ite_eq_right even] at step
        have sq : ncAff8A ^ (6 * i.val) ∈ X := step.2.1 ▸ X.pow_mem hx 2
        rw [step.2.2.1, ← step.2.2.2.2]
        exact X.pow_mem sq 2
    have overlap : (ncAff8Ref i)⁻¹ * ncAffConj ncAff8B (ncAff8Ref i) ∈ X :=
      step.1.symm ▸ inside
    simpa only [mul_inv_cancel_left] using X.mul_mem hx overlap
private theorem nonnormalPermutable :
    (∀ K : Subgroup NCAff8, (ncAff8BSub : Set NCAff8) * (K : Set NCAff8) =
      (K : Set NCAff8) * (ncAff8BSub : Set NCAff8)) ∧ ¬ ncAff8BSub.Normal := by
  refine ⟨?_, ?_⟩
  · intro K
    apply set_mul_normalizer_comm
    intro g hg
    change g ∈ ncAff8BF at hg
    simp only [ncAff8BF, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact one_mem _
    · apply (Subgroup.mem_normalizer_iff).mpr
      intro x
      refine ⟨ncAff8NormalizesAnySubgroup K x, fun h => ?_⟩
      have square : ncAff8B * ncAff8B = 1 := by decide
      have e : ncAffConj ncAff8B (ncAffConj ncAff8B x) = x := by
        change ncAff8B * (ncAff8B * x * ncAff8B⁻¹) * ncAff8B⁻¹ = x
        have invSquare : ncAff8B⁻¹ * ncAff8B⁻¹ = 1 := by decide
        calc
          _ = (ncAff8B * ncAff8B) * x * (ncAff8B⁻¹ * ncAff8B⁻¹) := by group
          _ = x := by rw [square, invSquare, one_mul, mul_one]
      exact e ▸ ncAff8NormalizesAnySubgroup K _ h
  · intro hn
    exact (by decide : ncAffConj ncAff8A ncAff8B ∉ ncAff8BF)
      (hn.conj_mem ncAff8B (by decide : ncAff8B ∈ ncAff8BF) ncAff8A)


private abbrev SubgroupProductsS4 := Equiv.Perm (Fin 4)

private def productSquareRotation : SubgroupProductsS4 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private def productSquareReflection : SubgroupProductsS4 := Equiv.swap 0 2
private def squareSymmetries : Finset SubgroupProductsS4 :=
  (Finset.univ : Finset (Fin 4 × Bool)).image
    (fun p => productSquareRotation ^ p.1.val * (if p.2 then productSquareReflection else 1))

private def fourthStabilizer : Finset SubgroupProductsS4 :=
  Finset.univ.filter (fun p => p 3 = 3)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 15000 in
private theorem cosetConditionCanFail :
    ∃ H K : Subgroup SubgroupProductsS4,
      (H : Set SubgroupProductsS4) * (K : Set SubgroupProductsS4) =
        (K : Set SubgroupProductsS4) * (H : Set SubgroupProductsS4) ∧
      (∃ h ∈ H, h • (K : Set SubgroupProductsS4) ≠ op h • (K : Set SubgroupProductsS4)) ∧
      (∃ k ∈ K, k • (H : Set SubgroupProductsS4) ≠ op k • (H : Set SubgroupProductsS4)) := by
  let H : Subgroup SubgroupProductsS4 := Subgroup.ofDiv squareSymmetries
    ⟨1, by decide⟩ (fun x hx y hy => (by decide : ∀ x ∈ squareSymmetries,
      ∀ y ∈ squareSymmetries, x * y⁻¹ ∈ squareSymmetries) x hx y hy)
  let K : Subgroup SubgroupProductsS4 := Subgroup.ofDiv fourthStabilizer
    ⟨1, by decide⟩ (fun x hx y hy => (by decide : ∀ x ∈ fourthStabilizer,
      ∀ y ∈ fourthStabilizer, x * y⁻¹ ∈ fourthStabilizer) x hx y hy)
  have different (S : Finset SubgroupProductsS4) (g : SubgroupProductsS4)
      (ne : S.image (g * ·) ≠ S.image (· * g)) :
      g • (S : Set SubgroupProductsS4) ≠ op g • (S : Set SubgroupProductsS4) := by
    intro eq
    apply ne
    apply Finset.coe_injective
    change (g * ·) '' (S : Set SubgroupProductsS4) = (· * g) '' (S : Set SubgroupProductsS4) at eq
    simpa only [Finset.coe_image] using eq
  refine ⟨H, K, ?_, ⟨productSquareRotation, (by decide : productSquareRotation ∈ squareSymmetries),
    different _ _ (by decide)⟩, ⟨Equiv.swap 0 1, (by decide : Equiv.swap 0 1 ∈ fourthStabilizer),
    different _ _ (by decide)⟩⟩
  change (squareSymmetries : Set SubgroupProductsS4) * (fourthStabilizer : Set SubgroupProductsS4) =
    (fourthStabilizer : Set SubgroupProductsS4) * (squareSymmetries : Set SubgroupProductsS4)
  rw [← Finset.coe_mul, ← Finset.coe_mul]
  exact congrArg (fun S : Finset SubgroupProductsS4 => (S : Set SubgroupProductsS4))
    (by decide : squareSymmetries * fourthStabilizer = fourthStabilizer * squareSymmetries)

/-- Source: grp.cosets.permutable-subgroups. -/
theorem permutableSubgroups :
    (∀ H K : Subgroup G,
      ((∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) →
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
      ((∀ h ∈ H, ∀ k ∈ K, Commute h k) → ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) ∧
      (K.Normal → ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) ∧
      (H.Normal → (∀ k ∈ K, k • (H : Set G) = op k • (H : Set G)) ∧
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))) ∧
    (∀ H : Subgroup G, H.Normal →
      ∀ K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
    (∀ H : Subgroup G,
      (∀ k : G, (H : Set G) * (zpowers k : Set G) = (zpowers k : Set G) * (H : Set G)) ↔
      (∀ K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))) ∧
    (∃ H : Subgroup NCAff8, (∀ K : Subgroup NCAff8, (H : Set NCAff8) * (K : Set NCAff8) =
      (K : Set NCAff8) * (H : Set NCAff8)) ∧ ¬ H.Normal) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 4)),
      (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) =
        (K : Set (Equiv.Perm (Fin 4))) * (H : Set (Equiv.Perm (Fin 4))) ∧
      (∃ h ∈ H, h • (K : Set (Equiv.Perm (Fin 4))) ≠ op h • (K : Set (Equiv.Perm (Fin 4)))) ∧
      (∃ k ∈ K, k • (H : Set (Equiv.Perm (Fin 4))) ≠ op k • (H : Set (Equiv.Perm (Fin 4))))) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 4)), H.Normal ∧
      ∃ h ∈ H, h • (K : Set (Equiv.Perm (Fin 4))) ≠ op h • (K : Set (Equiv.Perm (Fin 4)))) := by
  refine ⟨fun H K => ⟨permutingFromEqualIndividualCosets H K, sameCosetsOfCommute H K,
    fun hn h _ => @leftAndRightNormalCosets G _ K hn h, fun hn => ?_⟩, ?_,
    fun H => ⟨fromCyclic H, fun h k => h (zpowers k)⟩,
    ⟨ncAff8BSub, nonnormalPermutable⟩, cosetConditionCanFail, ?_⟩
  · let equal (k : G) (_ : k ∈ K) := @leftAndRightNormalCosets G _ H hn k
    exact ⟨equal, (permutingFromEqualIndividualCosets K H equal).symm⟩
  · intro H hn K
    exact (@set_mul_normal_comm G _ (K : Set G) H hn).symm
  · obtain ⟨_, K, _, ⟨h, _, hne⟩, _⟩ := cosetConditionCanFail
    exact ⟨⊤, K, inferInstance, h, Subgroup.mem_top h, hne⟩

end Arche.Lessons.Cosets.Statements.PermutableSubgroups
