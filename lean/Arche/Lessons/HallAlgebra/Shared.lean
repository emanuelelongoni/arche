import TauCeti.GroupTheory.FiniteAbelian.PGroupClass
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic

/-!
# The type of a finite abelian `p`-group and the Hall product

The partitions are the elements of `TauCeti.FinAbPGroupClass`, that is, the pairs of a number `n`
and a partition of `n`, and `FinAbPGroupClass.toGroup p μ` is the group
`M_μ = ℤ/p^μ₁ × ℤ/p^μ₂ × ⋯`.
-/

namespace Arche.Lessons.HallAlgebra.Shared

open TauCeti TauCeti.FinAbPGroupClass
open scoped Classical

attribute [local instance 2000] Fintype.ofFinite

variable (p : ℕ) [hp : Fact p.Prime]

/-- The partitions. -/
abbrev Par := FinAbPGroupClass

/-- The type of a finite abelian `p`-group. -/
noncomputable def ty (G : Type*) [AddCommGroup G] : Par :=
  if h : ∃ μ : Par, Nonempty (G ≃+ toGroup p μ) then h.choose else 0

/-- The Hall number `G^κ_{μν}(p)`: the number of subgroups `N` of `M_κ` of type `μ` with a quotient
`M_κ / N` of type `ν`. -/
noncomputable def hallNumber (κ μ ν : Par) : ℕ :=
  Nat.card {N : AddSubgroup (toGroup p κ) //
    Nonempty (N ≃+ toGroup p μ) ∧ Nonempty ((toGroup p κ ⧸ N) ≃+ toGroup p ν)}

instance (μ : Par) : Finite (toGroup p μ) := by
  have (i : Fin (μ.2.parts.sort (· ≥ ·)).length) : NeZero (p ^ (μ.2.parts.sort (· ≥ ·))[i]) :=
    ⟨(pow_pos hp.out.pos _).ne'⟩
  infer_instance

variable {p}

omit hp in
theorem pgroup_toGroup (μ : Par) : IsAddPGroup p (toGroup p μ) :=
  IsAddPGroup.of_card (card_toGroup p μ)

section
variable {G K : Type*} [AddCommGroup G] [Finite G] [AddCommGroup K]

theorem ty_equiv (hG : IsAddPGroup p G) : Nonempty (G ≃+ toGroup p (ty p G)) := by
  have h := exists_nonempty_addEquiv_toGroup hp.out G hG
  rw [ty, dite_eq_left h]
  exact h.choose_spec

theorem ty_eq_iff (hG : IsAddPGroup p G) (μ : Par) : ty p G = μ ↔ Nonempty (G ≃+ toGroup p μ) := by
  obtain ⟨e⟩ := ty_equiv hG
  constructor
  · rintro rfl; exact ⟨e⟩
  · rintro ⟨f⟩
    exact (nonempty_addEquiv_toGroup_iff hp.out.one_lt).1 ⟨e.symm.trans f⟩

omit [Finite G] hp in
theorem ty_congr (e : G ≃+ K) : ty p G = ty p K := by
  have : (fun μ : Par => Nonempty (G ≃+ toGroup p μ)) = fun μ => Nonempty (K ≃+ toGroup p μ) := by
    funext μ
    exact propext ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  unfold ty
  simp only [this]

theorem ty_toGroup (μ : Par) : ty p (toGroup p μ) = μ :=
  (ty_eq_iff (pgroup_toGroup μ) μ).2 ⟨AddEquiv.refl _⟩

theorem card_eq (hG : IsAddPGroup p G) : Nat.card G = p ^ (ty p G).1 := by
  obtain ⟨e⟩ := ty_equiv hG
  rw [Nat.card_congr e.toEquiv, card_toGroup]

theorem ty_eq_zero_iff (hG : IsAddPGroup p G) : ty p G = 0 ↔ Subsingleton G := by
  obtain ⟨e⟩ := ty_equiv hG
  rw [← subsingleton_toGroup_iff hp.out.one_lt]
  exact ⟨fun _ => e.toEquiv.subsingleton, fun _ => e.symm.toEquiv.subsingleton⟩

omit [Finite G] hp in
theorem pquot (hG : IsAddPGroup p G) (N : AddSubgroup G) : IsAddPGroup p (G ⧸ N) := hG.to_quotient N

omit [Finite G] hp in
theorem psub (hG : IsAddPGroup p G) (N : AddSubgroup G) : IsAddPGroup p N := hG.to_addSubgroup N

/-- `|M| = |N| |M / N|` for the types. -/
theorem size_add (hG : IsAddPGroup p G) (N : AddSubgroup G) :
    (ty p G).1 = (ty p N).1 + (ty p (G ⧸ N)).1 := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N
  rw [card_eq hG, card_eq (psub hG N), card_eq (pquot hG N), ← pow_add] at h
  rw [Nat.pow_right_injective hp.out.two_le h, add_comm]

/-- The Hall number is calculated in any group of the type `κ`. -/
theorem hallNumber_eq (hG : IsAddPGroup p G) (μ ν : Par) :
    hallNumber p (ty p G) μ ν =
      ∑ N : AddSubgroup G, if ty p N = μ ∧ ty p (G ⧸ N) = ν then 1 else 0 := by
  obtain ⟨e⟩ := ty_equiv hG
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.subtypeEquiv e.mapAddSubgroup.toEquiv fun N => ?_)).symm
  have hP := pgroup_toGroup (p := p) (ty p G)
  rw [← ty_eq_iff (psub hP _), ← ty_eq_iff (pquot hP _)]
  exact and_congr (by rw [ty_congr (e.addSubgroupMap N)]; rfl)
    (by rw [ty_congr (QuotientAddGroup.congr N (N.map (e : G →+ _)) e rfl)]; rfl)

end

variable (p)

/-- The group `H(p)`: the free abelian group with the basis `u_μ`. -/
def H (_p : ℕ) := Par →₀ ℤ

noncomputable instance : AddCommGroup (H p) := inferInstanceAs (AddCommGroup (Par →₀ ℤ))

/-- The basis element `u_μ`. -/
noncomputable def u (μ : Par) : H p := Finsupp.single μ 1

/-- The coefficient of `u_κ`. -/
def coeff (κ : Par) : H p →+ ℤ :=
  { toFun := fun x => @DFunLike.coe (Par →₀ ℤ) _ _ _ x κ, map_zero' := rfl, map_add' := fun _ _ => rfl }

variable {p}

omit hp in
theorem coeff_u (κ μ : Par) : coeff p κ (u p μ) = if κ = μ then 1 else 0 := by
  change (Finsupp.single μ (1 : ℤ)) κ = _
  rw [Finsupp.single_apply]

omit hp in
theorem H_ext {x y : H p} (h : ∀ κ, coeff p κ x = coeff p κ y) : x = y := Finsupp.ext h

omit hp in
/-- Homomorphisms on `H(p)` that agree on the basis are equal. -/
theorem hom_ext {B : Type*} [AddCommGroup B] {f g : H p →+ B} (h : ∀ μ, f (u p μ) = g (u p μ)) :
    f = g :=
  Finsupp.addHom_ext' fun μ => AddMonoidHom.ext_int (h μ)

/-- The homomorphism on `H(p)` with given values on the basis. -/
noncomputable def lift {B : Type*} [AddCommGroup B] (f : Par → B) : H p →+ B :=
  (Finsupp.liftAddHom fun μ => zmultiplesHom B (f μ) : (Par →₀ ℤ) →+ B)

omit hp in
theorem lift_u {B : Type*} [AddCommGroup B] (f : Par → B) (μ : Par) : lift f (u p μ) = f μ :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (one_smul ℤ _)

variable (p) in
/-- The product `u_μ u_ν = ∑ G^κ_{μν}(p) u_κ`, where `κ` runs through the finitely many partitions
with `|κ| = |μ| + |ν|`. -/
noncomputable def basisProduct (μ ν : Par) : H p :=
  ∑ κ : Nat.Partition (μ.1 + ν.1), (hallNumber p ⟨_, κ⟩ μ ν : ℤ) • u p ⟨_, κ⟩

theorem hallNumber_eq_zero {κ μ ν : Par} (h : κ.1 ≠ μ.1 + ν.1) : hallNumber p κ μ ν = 0 := by
  rw [← ty_toGroup (p := p) κ, hallNumber_eq (pgroup_toGroup κ)]
  refine Finset.sum_eq_zero fun N _ => ite_eq_right ?_
  rintro ⟨rfl, rfl⟩
  exact h (by rw [← size_add (pgroup_toGroup κ), ty_toGroup])

/-- The coefficients of the product are the Hall numbers; those with `|κ| ≠ |μ| + |ν|` are `0`. -/
theorem coeff_basisProduct (κ μ ν : Par) :
    coeff p κ (basisProduct p μ ν) = hallNumber p κ μ ν := by
  rw [basisProduct, map_sum]
  simp_rw [map_zsmul, coeff_u]
  by_cases h : κ.1 = μ.1 + ν.1
  · obtain ⟨n, κ⟩ := κ
    obtain rfl : n = μ.1 + ν.1 := h
    rw [Finset.sum_eq_single κ]
    · simp
    · intro κ' _ hne
      rw [ite_eq_right (fun h => hne (by simpa using h.symm)), smul_zero]
    · simp
  · rw [hallNumber_eq_zero h, Nat.cast_zero]
    refine Finset.sum_eq_zero fun κ' _ => ?_
    rw [ite_eq_right (fun h' => h (by rw [h'])), smul_zero]

variable (p) in
/-- The bilinear product on `H(p)`. -/
noncomputable def hallMul : H p →+ H p →+ H p :=
  lift fun μ => lift fun ν => basisProduct p μ ν

omit hp in
theorem hallMul_u (μ ν : Par) : hallMul p (u p μ) (u p ν) = basisProduct p μ ν := by
  rw [hallMul, lift_u, lift_u]

section
variable {M : Type} [AddCommGroup M] [Finite M] (hM : IsAddPGroup p M)
include hM

/-- In a product `x u_ϱ` one chooses first the subgroup `N` with a quotient of type `ϱ`. -/
theorem coeff_mul_u (x : H p) (ρ : Par) : coeff p (ty p M) (hallMul p x (u p ρ)) =
    ∑ N : AddSubgroup M, if ty p (M ⧸ N) = ρ then coeff p (ty p N) x else 0 := by
  let f : H p →+ ℤ := (coeff p (ty p M)).comp ((hallMul p).flip (u p ρ))
  let g : H p →+ ℤ := ∑ N : AddSubgroup M, if ty p (M ⧸ N) = ρ then coeff p (ty p N) else 0
  have hg (x : H p) : g x = ∑ N : AddSubgroup M,
      if ty p (M ⧸ N) = ρ then coeff p (ty p N) x else 0 := by
    rw [AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun N _ => by split_ifs <;> rfl
  rw [← hg]
  refine DFunLike.congr_fun (hom_ext (f := f) (g := g) fun μ => ?_) x
  rw [hg]
  change coeff p _ (hallMul p (u p μ) (u p ρ)) = _
  rw [hallMul_u, coeff_basisProduct, hallNumber_eq hM]
  push_cast
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [coeff_u]
  split_ifs <;> simp_all

/-- In a product `u_μ x` one chooses first the subgroup `N` of type `μ`. -/
theorem coeff_u_mul (μ : Par) (x : H p) : coeff p (ty p M) (hallMul p (u p μ) x) =
    ∑ N : AddSubgroup M, if ty p N = μ then coeff p (ty p (M ⧸ N)) x else 0 := by
  let f : H p →+ ℤ := (coeff p (ty p M)).comp (hallMul p (u p μ))
  let g : H p →+ ℤ := ∑ N : AddSubgroup M, if ty p N = μ then coeff p (ty p (M ⧸ N)) else 0
  have hg (x : H p) : g x = ∑ N : AddSubgroup M,
      if ty p N = μ then coeff p (ty p (M ⧸ N)) x else 0 := by
    rw [AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun N _ => by split_ifs <;> rfl
  rw [← hg]
  refine DFunLike.congr_fun (hom_ext (f := f) (g := g) fun ν => ?_) x
  rw [hg]
  change coeff p _ (hallMul p (u p μ) (u p ν)) = _
  rw [hallMul_u, coeff_basisProduct, hallNumber_eq hM]
  push_cast
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [coeff_u]
  split_ifs <;> simp_all

end

end Arche.Lessons.HallAlgebra.Shared
