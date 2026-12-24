import Arche.Lessons.HallAlgebra.Shared
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Subgroups and quotients of a finite abelian group are exchanged by the group of characters

For a finite abelian group `M` the group `M* = Hom(M, ℚ/ℤ)` is isomorphic to `M`, and `N ↦ N^⊥` is a
bijection with `N^⊥ ≅ (M/N)*` and `M*/N^⊥ ≅ N*`.
-/

namespace Arche.Lessons.HallAlgebra.Duality

open Shared TauCeti TauCeti.FinAbPGroupClass
open scoped Classical

attribute [local instance 2000] Fintype.ofFinite

/-- The group `ℚ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℚ)

theorem order_inv (n : ℕ) [NeZero n] : addOrderOf (((1 / n : ℚ)) : QZ) = n := by
  have h : (0 : ℚ) < 1 := one_pos
  have := Fact.mk h
  exact AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (NeZero.pos n)

/-- The group `ℚ/ℤ` has exactly one cyclic subgroup of order `n`, the group of the elements killed by
`n`. -/
instance (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity (Multiplicative QZ) n where
  prim := by
    refine ⟨Multiplicative.ofAdd (((1 / n : ℚ)) : QZ), ?_⟩
    have h : orderOf (Multiplicative.ofAdd (((1 / n : ℚ)) : QZ)) = n :=
      (orderOf_ofAdd_eq_addOrderOf _).trans (order_inv n)
    exact (IsPrimitiveRoot.iff_orderOf).2 h
  cyc := by
    let z : Multiplicative QZ := Multiplicative.ofAdd (((1 / n : ℚ)) : QZ)
    have hz : z ^ n = 1 := by
      have h : orderOf z = n := (orderOf_ofAdd_eq_addOrderOf _).trans (order_inv n)
      rw [← h, pow_orderOf_eq_one]
    refine ⟨⟨rootsOfUnity.mkOfPowEq z hz, fun x => ?_⟩⟩
    have hx : ((x : (Multiplicative QZ)ˣ) : Multiplicative QZ) ^ n = 1 := by
      have := x.2
      rw [mem_rootsOfUnity] at this
      exact_mod_cast congrArg Units.val this
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective
      (Multiplicative.toAdd ((x : (Multiplicative QZ)ˣ) : Multiplicative QZ))
    have h1 : ((n • q : ℚ) : QZ) = 0 := by
      rw [AddCircle.coe_nsmul]
      change n • (QuotientAddGroup.mk q : QZ) = 0
      rw [hq]
      exact hx
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h1
    have h2 : q = k • (1 / n : ℚ) := by
      have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hk
      rw [zsmul_eq_mul, hk]; field_simp
    refine ⟨k, Subtype.ext (Units.ext ?_)⟩
    have h3 : (((rootsOfUnity.mkOfPowEq z hz ^ k : rootsOfUnity n (Multiplicative QZ)) :
        (Multiplicative QZ)ˣ) : Multiplicative QZ) = z ^ k := by
      push_cast
      rfl
    refine h3.trans ?_
    refine Multiplicative.toAdd.injective ?_
    rw [← hq, h2]
    exact (AddCircle.coe_zsmul (1 : ℚ)).symm

variable {M : Type*} [AddCommGroup M] [Finite M]

/-- A finite abelian group is isomorphic to its group of characters. -/
theorem dual_equiv (M : Type*) [AddCommGroup M] [Finite M] : Nonempty (CharacterModule M ≃+ M) := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative M)
    (Multiplicative QZ)
  let f : CharacterModule M ≃+ Additive (Multiplicative M →* (Multiplicative QZ)ˣ) :=
    { toFun := fun χ => Additive.ofMul
        ((toUnits (G := Multiplicative QZ)).toMonoidHom.comp (AddMonoidHom.toMultiplicative χ))
      invFun := fun ψ => AddMonoidHom.toMultiplicative.symm
        ((toUnits (G := Multiplicative QZ)).symm.toMonoidHom.comp ψ.toMul)
      left_inv := fun χ => rfl
      right_inv := fun ψ =>
        congrArg Additive.ofMul (MonoidHom.ext fun a => Units.ext rfl)
      map_add' := fun χ ψ =>
        congrArg Additive.ofMul (MonoidHom.ext fun a => Units.ext rfl) }
  exact ⟨f.trans (MulEquiv.toAdditive e)⟩

instance : Finite (CharacterModule M) := by
  obtain ⟨e⟩ := dual_equiv M
  exact Finite.of_equiv _ e.symm.toEquiv

/-- The group `N^⊥` of the characters that vanish on `N`. -/
def perp (N : AddSubgroup M) : AddSubgroup (CharacterModule M) where
  carrier := {χ | ∀ a ∈ N, χ a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {χ ψ} hχ hψ a ha => by
    change χ a + ψ a = 0
    rw [hχ a ha, hψ a ha, add_zero]
  neg_mem' := fun {χ} hχ a ha => by
    change -(χ a) = 0
    rw [hχ a ha, neg_zero]

/-- The elements of `N^⊥` are the characters of `M / N`. -/
noncomputable def perpEquiv (N : AddSubgroup M) : perp N ≃+ CharacterModule (M ⧸ N) where
  toFun χ := QuotientAddGroup.lift N χ.1 χ.2
  invFun ψ := ⟨(show M ⧸ N →+ QZ from ψ).comp (QuotientAddGroup.mk' N), fun a ha => by
    change ψ (a : M ⧸ N) = 0
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha]; exact map_zero ψ⟩
  left_inv χ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)
  right_inv ψ := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun _ => rfl)
  map_add' χ ψ := QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun _ => rfl)

omit [Finite M] in
/-- Restriction to `N` has the kernel `N^⊥`, and every character of `N` extends to `M`. -/
theorem quotEquiv (N : AddSubgroup M) :
    Nonempty ((CharacterModule M ⧸ perp N) ≃+ CharacterModule N) := by
  let res : CharacterModule M →+ CharacterModule N :=
    { toFun := fun χ => (show M →+ QZ from χ).comp N.subtype
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hs : Function.Surjective res := fun ψ => by
    obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective (R := ℤ)
      (AddMonoidHom.toIntLinearMap N.subtype) N.subtype_injective ψ
    exact ⟨χ, hχ⟩
  have hk : res.ker = perp N := by
    ext χ
    constructor
    · intro h a ha
      exact DFunLike.congr_fun (show res χ = 0 from h) (⟨a, ha⟩ : N)
    · exact fun h => AddMonoidHom.ext fun a => h a a.2
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective res hs)⟩

omit [Finite M] in
/-- `N ↦ N^⊥` is injective, since an element outside `N` is not killed by all characters of
`M / N`. -/
theorem perp_injective : Function.Injective (perp : AddSubgroup M → _) := by
  have key {N K : AddSubgroup M} (h : perp N ≤ perp K) : K ≤ N := by
    intro a ha
    by_contra hn
    obtain ⟨ψ, hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
      (a := (a : M ⧸ N)) fun h0 => hn ((QuotientAddGroup.eq_zero_iff a).1 h0)
    exact hψ (h ((perpEquiv N).symm ψ).2 a ha)
  exact fun N K h => le_antisymm (key h.ge) (key h.le)

theorem perp_bijective : Function.Bijective (perp : AddSubgroup M → _) := by
  obtain ⟨e⟩ := dual_equiv M
  exact (Nat.bijective_iff_injective_and_card _).2
    ⟨perp_injective, (Nat.card_congr e.mapAddSubgroup.toEquiv).symm⟩

/-- Step 3. `G^κ_{μν}(p) = G^κ_{νμ}(p)`. -/
theorem hallNumber_comm {p : ℕ} [Fact p.Prime] (κ μ ν : Par) :
    hallNumber p κ μ ν = hallNumber p κ ν μ := by
  have hM := pgroup_toGroup (p := p) κ
  obtain ⟨e⟩ := dual_equiv (toGroup p κ)
  have hD : IsAddPGroup p (CharacterModule (toGroup p κ)) := hM.of_equiv e.symm
  have hκ : ty p (CharacterModule (toGroup p κ)) = κ := by rw [ty_congr e, ty_toGroup]
  have h1 := hallNumber_eq hM μ ν
  have h2 := hallNumber_eq hD ν μ
  rw [ty_toGroup] at h1
  rw [hκ] at h2
  rw [h1, h2]
  refine Fintype.sum_bijective _ perp_bijective _ _ fun N => ?_
  obtain ⟨f⟩ := dual_equiv (toGroup p κ ⧸ N)
  obtain ⟨g⟩ := quotEquiv N
  obtain ⟨g'⟩ := dual_equiv N
  rw [ty_congr ((perpEquiv N).trans f), ty_congr (g.trans g')]
  simp only [and_comm]

end Arche.Lessons.HallAlgebra.Duality
