import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# The automorphisms of the four-group

Certificates for two proofs of the homomorphisms cluster: by the multiplication table, and by linear
algebra over the field with two elements. The four-group is any group `V` with `IsKleinFour V`, that
is, of order `4` and exponent `2`.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup

open scoped IsKleinFour

variable {V : Type*} [Group V]

/-- The set `{a, b, c}` of non-identity elements. -/
abbrev N (V : Type*) [Group V] := {x : V // x ≠ 1}

/-- An automorphism fixes `e`, so it restricts to a permutation of the non-identity elements. -/
def ρ : MulAut V →* Equiv.Perm (N V) where
  toFun f := f.toEquiv.subtypeEquiv (fun _ => (map_ne_one_iff f f.injective).symm)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ρ_apply (f : MulAut V) (x : N V) : (ρ f x : V) = f x := rfl

/-- An automorphism is determined by its restriction. -/
theorem eq_of_restriction {f g : MulAut V} (h : ∀ x : N V, f x = g x) : f = g := by
  ext x
  by_cases hx : x = 1
  · rw [hx, map_one, map_one]
  · exact h ⟨x, hx⟩

theorem ρ_injective : Function.Injective (ρ : MulAut V →* Equiv.Perm (N V)) := fun _ _ h =>
  eq_of_restriction fun x => congrArg Subtype.val (Equiv.congr_fun h x)

theorem card_N [IsKleinFour V] : Nat.card (N V) = 3 := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    IsKleinFour.card_four']

/-- The statement `grp.homs.automorphisms-of-v4-permute-nonidentity`: restriction is an isomorphism
onto the symmetric group of the three non-identity elements; equivalently, every permutation of them
extends uniquely to an automorphism. -/
def RestrictionClaim (V : Type*) [Group V] : Prop :=
  Nat.card (N V) = 3 ∧
  (∃ r : MulAut V ≃* Equiv.Perm (N V), ∀ f x, (r f x : V) = f x) ∧
  ∀ π : Equiv.Perm (N V), ∃! f : MulAut V, ∀ x : N V, f x = π x

/-- The statement `grp.homs.aut-of-v4`. -/
def AutV₄Claim (V : Type*) [Group V] : Prop :=
  -- the permutations and the automorphisms correspond
  (∀ π : Equiv.Perm (N V), ∃ f : MulAut V, f 1 = 1 ∧ ∀ x : N V, f x = π x) ∧
  (∀ f : MulAut V, ∃! π : Equiv.Perm (N V), f 1 = 1 ∧ ∀ x : N V, f x = π x) ∧
  -- restriction is an isomorphism onto the symmetric group on `{a, b, c}`
  (∃ r : MulAut V ≃* Equiv.Perm (N V), ∀ f x, (r f x : V) = f x) ∧
  -- `Aut(V) ≅ S₃`, non-abelian of order `6`, and `Inn(V)` is trivial
  Nonempty (MulAut V ≃* Equiv.Perm (Fin 3)) ∧
  (∃ f g : MulAut V, f * g ≠ g * f) ∧
  Nat.card (MulAut V) = 6 ∧
  (MulAut.conj : V →* MulAut V).range = ⊥

section Table

open Classical in
/-- The extension of a permutation of `{a, b, c}` by `e ↦ e`. -/
noncomputable def extend (π : Equiv.Perm (N V)) (x : V) : V := if h : x = 1 then 1 else π ⟨x, h⟩

theorem extend_one (π : Equiv.Perm (N V)) : extend π 1 = 1 := dite_eq_left rfl

theorem extend_coe (π : Equiv.Perm (N V)) (x : N V) : extend π x = π x := dite_eq_right x.2

theorem extend_inv (π : Equiv.Perm (N V)) (x : V) : extend π⁻¹ (extend π x) = x := by
  by_cases hx : x = 1
  · rw [hx, extend_one, extend_one]
  · rw [extend_coe π ⟨x, hx⟩, extend_coe]
    exact congrArg Subtype.val (π.symm_apply_apply ⟨x, hx⟩)

variable [IsKleinFour V]

/-- The table is preserved: equal non-identity elements multiply to `e`, different ones to the
third. -/
theorem extend_mul (π : Equiv.Perm (N V)) (x y : V) :
    extend π (x * y) = extend π x * extend π y := by
  by_cases hx : x = 1
  · rw [hx, one_mul, extend_one, one_mul]
  by_cases hy : y = 1
  · rw [hy, mul_one, extend_one, mul_one]
  by_cases hxy : x = y
  · rw [hxy, IsKleinFour.mul_self, IsKleinFour.mul_self, extend_one]
  -- `z = xy` is the third non-identity element
  have hz : x * y ≠ 1 := fun h => hxy (by rw [eq_inv_of_mul_eq_one_left h, IsKleinFour.inv_eq_self])
  have hzx : x * y ≠ x := fun h => hy (mul_eq_left.mp h)
  have hzy : x * y ≠ y := fun h => hx (mul_eq_right.mp h)
  have different : ∀ p q : N V, (p : V) ≠ q → (π p : V) ≠ π q := fun p q h e =>
    h (congrArg Subtype.val (π.injective (Subtype.ext e)))
  rw [extend_coe π ⟨x, hx⟩, extend_coe π ⟨y, hy⟩, extend_coe π ⟨x * y, hz⟩]
  exact IsKleinFour.eq_mul_of_ne_all (π _).2 (π _).2 (different _ _ hxy) (π _).2
    (different _ _ hzx) (different _ _ hzy)

/-- The extension as an automorphism. -/
noncomputable def extendAut (π : Equiv.Perm (N V)) : MulAut V where
  toFun := extend π
  invFun := extend π⁻¹
  left_inv := extend_inv π
  right_inv x := by simpa only [inv_inv] using extend_inv π⁻¹ x
  map_mul' := extend_mul π

/-- `grp.homs.aut-of-v4.proof-by-the-table`.
A permutation of the non-identity elements, extended by `e ↦ e`, preserves the multiplication
table; restriction is multiplicative and is inverse to extension; and `V` is abelian. -/
theorem aut_V₄_by_the_table : AutV₄Claim V := by
  have bij : Function.Bijective (ρ : MulAut V →* Equiv.Perm (N V)) :=
    ⟨ρ_injective, fun π => ⟨extendAut π, Equiv.ext fun x => Subtype.ext (extend_coe π x)⟩⟩
  let r : MulAut V ≃* Equiv.Perm (N V) := MulEquiv.ofBijective ρ bij
  let e : N V ≃ Fin 3 := Finite.equivFinOfCardEq card_N
  let s : MulAut V ≃* Equiv.Perm (Fin 3) := r.trans e.permCongrHom
  refine ⟨fun π => ⟨extendAut π, extend_one π, extend_coe π⟩, ?_, ⟨r, fun f x => rfl⟩, ⟨s⟩, ?_, ?_, ?_⟩
  · intro f
    refine ⟨ρ f, ⟨map_one f, fun x => rfl⟩, ?_⟩
    rintro π ⟨-, h⟩
    exact Equiv.ext fun x => Subtype.ext (h x).symm
  · have : ∃ p q : Equiv.Perm (Fin 3), p * q ≠ q * p := by decide
    obtain ⟨p, q, h⟩ := this
    refine ⟨s.symm p, s.symm q, fun h' => h ?_⟩
    rw [← map_mul, ← map_mul] at h'
    exact s.symm.injective h'
  · rw [Nat.card_congr s.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  · rw [eq_bot_iff]
    rintro _ ⟨g, rfl⟩
    refine MulEquiv.ext fun x => ?_
    have comm : g * x = x * g := IsKleinFour.isMulCommutative.is_comm.comm g x
    rw [MulAut.conj_apply, comm, mul_inv_cancel_right]
    rfl

end Table

section LinearAlgebra

/-- The plane over the field with two elements. -/
abbrev W := ZMod 2 × ZMod 2

/-- Additive bijections of the plane are the same as invertible linear maps, because the only
scalars are `0` and `1`. -/
def additiveIsLinear : (W ≃+ W) ≃ (W ≃ₗ[ZMod 2] W) where
  toFun f := f.toLinearEquiv (by
    intro c x
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl | rfl
    · rw [zero_smul, zero_smul, map_zero]
    · rw [one_smul, one_smul])
  invFun f := f.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl

/-- The possible images of the basis: two different non-zero vectors. -/
abbrev Bases := {p : W × W // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1}

/-- Three choices for the first vector and then two for the second. -/
theorem card_bases : Nat.card Bases = 3 * 2 := by
  -- for each non-zero first vector there are two second vectors
  have second : ∀ v : {v : W // v ≠ 0}, Fintype.card {w : W // w ≠ 0 ∧ w ≠ v} = 2 := by decide
  have first : Fintype.card {v : W // v ≠ 0} = 3 := by decide
  let e : Bases ≃ Σ v : {v : W // v ≠ 0}, {w : W // w ≠ 0 ∧ w ≠ v} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
      invFun := fun q => ⟨(q.1, q.2), q.1.2, q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun v _ => second v, Finset.sum_const, Finset.card_univ, first, smul_eq_mul]

/-- An invertible linear map is the same as the pair of images of the basis vectors `a = (1, 0)` and
`b = (0, 1)`. -/
theorem card_GL : Nat.card (W ≃ₗ[ZMod 2] W) = 6 := by
  have ne : ((1, 0) : W) ≠ 0 ∧ ((0, 1) : W) ≠ 0 ∧ ((0, 1) : W) ≠ (1, 0) := by decide
  let images : (W ≃ₗ[ZMod 2] W) → Bases := fun f =>
    ⟨(f (1, 0), f (0, 1)), (map_ne_zero_iff f f.injective).mpr ne.1,
      (map_ne_zero_iff f f.injective).mpr ne.2.1, f.injective.ne ne.2.2⟩
  have combination : ∀ z : W, z = z.1 • ((1, 0) : W) + z.2 • ((0, 1) : W) := by decide
  have bij : Function.Bijective images := by
    constructor
    · intro f g h
      have h₁ : f (1, 0) = g (1, 0) := congrArg (fun p => p.1.1) h
      have h₂ : f (0, 1) = g (0, 1) := congrArg (fun p => p.1.2) h
      ext1 z
      rw [combination z, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₁, h₂]
    · rintro ⟨⟨v, w⟩, hv, hw, hvw⟩
      -- two different non-zero vectors are independent, hence a basis
      have independent : ∀ v w : W, v ≠ 0 → w ≠ 0 → w ≠ v →
          ∀ z : W, z.1 • v + z.2 • w = 0 → z = 0 := by decide
      let m : W →ₗ[ZMod 2] W :=
        (LinearMap.toSpanSingleton (ZMod 2) W v).coprod (LinearMap.toSpanSingleton (ZMod 2) W w)
      have hm : ∀ z : W, m z = z.1 • v + z.2 • w := fun z => rfl
      have inj : Function.Injective m := (injective_iff_map_eq_zero m).mpr fun z hz =>
        independent v w hv hw hvw z ((hm z).symm.trans hz)
      refine ⟨LinearEquiv.ofBijective m ⟨inj, Finite.injective_iff_surjective.mp inj⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change m (1, 0) = v
        rw [hm, one_smul, zero_smul, add_zero]
      · change m (0, 1) = w
        rw [hm, one_smul, zero_smul, zero_add]
  rw [Nat.card_congr (Equiv.ofBijective images bij), card_bases]

/-- `grp.homs.aut-of-v4.proof-linear-algebra`.
`V` is the additive group of the plane over the field with two elements, so `Aut(V)` is the set of
its invertible linear maps, of which there are `3 × 2 = 6`; the injective restriction map goes into
a symmetric group with six elements, so it is bijective. -/
theorem restriction_by_linear_algebra [IsKleinFour V] : RestrictionClaim V := by
  obtain ⟨i⟩ : Nonempty (V ≃* Multiplicative W) := IsKleinFour.nonempty_mulEquiv
  have card_aut : Nat.card (MulAut V) = 6 := by
    rw [← card_GL]
    exact Nat.card_congr ((MulAut.congr i).toEquiv.trans
      (AddEquiv.toMultiplicative.symm.trans additiveIsLinear))
  have card_sym : Nat.card (Equiv.Perm (N V)) = 6 := by rw [Nat.card_perm, card_N]; rfl
  have bij : Function.Bijective (ρ : MulAut V →* Equiv.Perm (N V)) :=
    ρ_injective.bijective_of_nat_card_le (card_sym.trans card_aut.symm).le
  refine ⟨card_N, ⟨MulEquiv.ofBijective ρ bij, fun f x => rfl⟩, fun π => ?_⟩
  obtain ⟨f, rfl⟩ := bij.2 π
  exact ⟨f, fun x => rfl, fun g hg => eq_of_restriction hg⟩

end LinearAlgebra

end Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup
