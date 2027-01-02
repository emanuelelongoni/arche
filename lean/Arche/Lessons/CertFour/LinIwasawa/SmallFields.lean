import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Line
import Arche.Lessons.CertFour.LinIwasawa.Transitivity

set_option linter.unusedSectionVars false

namespace Arche.Lessons.CertFour.LinIwasawa.SmallFields

open Matrix OnePoint MulAction Line
open scoped MatrixGroups Nat

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

instance {X : Type*} [DecidableEq X] : DecidableEq (OnePoint X) :=
  inferInstanceAs (DecidableEq (Option X))

/-- A Möbius map as a permutation of the points of the line. -/
def moeb (F : Type*) [Field F] [DecidableEq F] : PGL(2, F) →* Equiv.Perm (OnePoint F) :=
  toPermHom PGL(2, F) (OnePoint F)

theorem moeb_apply (g : PGL(2, F)) (x : OnePoint F) : moeb F g x = g • x := rfl

/-- The map `SL₂(F) → PGL₂(F)`. -/
def π (F : Type*) [Field F] : SL(2, F) →* PGL(2, F) :=
  (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)).comp SpecialLinearGroup.toGL

/-- Möbius maps that agree at every point are equal. -/
theorem moeb_injective : Function.Injective (moeb F) := by
  refine (injective_iff_map_eq_one (moeb F)).2 fun g hg => ?_
  have h : ∀ x : OnePoint F, g • x = x := fun x => DFunLike.congr_fun hg x
  exact eq_one_of_fix (h _) (h _) (h _)

theorem card_range :
    Nat.card (moeb F).range = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) := by
  rw [← card_pgl]
  exact (Nat.card_congr (MonoidHom.ofInjective moeb_injective).toEquiv).symm

theorem card_perm : Nat.card (Equiv.Perm (OnePoint F)) = (Nat.card F + 1)! := by
  rw [Nat.card_perm, card_line]

theorem line_equiv {n : ℕ} (h : Nat.card F + 1 = n) : Nonempty (OnePoint F ≃ Fin n) :=
  ⟨Finite.equivFinOfCardEq (card_line.trans h)⟩

/-- If the orders agree the injective map is onto. -/
theorem moeb_bijective (h : (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) = (Nat.card F + 1)!) :
    Function.Bijective (moeb F) := by
  refine ⟨moeb_injective, MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ ?_)⟩
  rw [card_range, card_perm, h]

/-- `PSL₂(F)` is isomorphic to its copy `H`. -/
theorem psl_equiv : Nonempty (PSL(2, F) ≃* H F) := by
  have h : (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range = H F := by
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨S, rfl⟩ := QuotientGroup.mk_surjective s
      exact ⟨S, rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨QuotientGroup.mk S, rfl⟩
  exact ⟨(MonoidHom.ofInjective ProjectiveSpecialLinearGroup.toPGL_injective).trans
    (MulEquiv.subgroupCongr h)⟩

theorem two (h : Nat.card F = 2) :
    Function.Bijective (moeb F) ∧ Nonempty (PGL(2, F) ≃* Equiv.Perm (Fin 3)) ∧
    Function.Bijective (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)) ∧
    Function.Bijective (SpecialLinearGroup.toGL : SL(2, F) →* GL (Fin 2) F) ∧
    Function.Bijective (QuotientGroup.mk' (Subgroup.center SL(2, F))) := by
  have hb : Function.Bijective (moeb F) := moeb_bijective (by rw [h]; rfl)
  have hu : ∀ u : Fˣ, u = 1 := by
    have : Nat.card Fˣ = 1 := by rw [Nat.card_units, h]
    have := (Nat.card_eq_one_iff_unique.1 this).1
    exact fun u => Subsingleton.elim _ _
  have hmk : Function.Injective (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)) := by
    intro A B hAB
    obtain ⟨u, hu'⟩ := mk_eq.1 hAB
    ext i j
    rw [← hu' i j, hu u, Units.val_one, mul_one]
  have htoGL : Function.Injective (SpecialLinearGroup.toGL : SL(2, F) →* GL (Fin 2) F) :=
    SpecialLinearGroup.toGL_injective
  obtain ⟨e⟩ := line_equiv (F := F) (n := 3) (by rw [h])
  refine ⟨hb, ⟨(MulEquiv.ofBijective _ hb).trans e.permCongrHom⟩,
    ⟨hmk, ProjGenLinGroup.mk_surjective⟩, ⟨htoGL, fun A => ?_⟩,
    ⟨?_, QuotientGroup.mk'_surjective _⟩⟩
  · exact ⟨⟨A.1, congrArg Units.val (hu (GeneralLinearGroup.det A))⟩, Units.ext rfl⟩
  · rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', ← SpecialLinearGroup.toPGL_ker,
      MonoidHom.ker_eq_bot_iff]
    exact hmk.comp htoGL

theorem three (h : Nat.card F = 3) :
    Function.Bijective (moeb F) ∧ (H F).map (moeb F) = alternatingGroup (OnePoint F) ∧
    Nonempty (PGL(2, F) ≃* Equiv.Perm (Fin 4)) ∧
    Nonempty (PSL(2, F) ≃* alternatingGroup (Fin 4)) := by
  have hb : Function.Bijective (moeb F) := moeb_bijective (by rw [h]; rfl)
  -- the image of `H` has index two
  have hA : (H F).map (moeb F) = alternatingGroup (OnePoint F) := by
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    rw [Subgroup.index_map_of_bijective hb, index_H]
    exact squares_odd (by rw [h]; decide)
  obtain ⟨e⟩ := line_equiv (F := F) (n := 4) (by rw [h])
  obtain ⟨p⟩ := psl_equiv (F := F)
  exact ⟨hb, hA, ⟨(MulEquiv.ofBijective _ hb).trans e.permCongrHom⟩,
    ⟨p.trans (((H F).equivMapOfInjective _ moeb_injective).trans
      ((MulEquiv.subgroupCongr hA).trans e.altCongrHom))⟩⟩

theorem four (h : Nat.card F = 4) :
    Function.Injective (moeb F) ∧ (moeb F).range = alternatingGroup (OnePoint F) ∧
    Nonempty (PGL(2, F) ≃* alternatingGroup (Fin 5)) ∧ H F = ⊤ ∧
    Function.Bijective (π F) := by
  have hA : (moeb F).range = alternatingGroup (OnePoint F) := by
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    have := (moeb F).range.card_mul_index
    rw [card_range, card_perm, h] at this
    have h5 : (4 + 1)! = 120 := rfl
    rw [h5] at this
    omega
  -- every unit is a square: `a = a⁴ = (a²)²`
  have hsq : squares F = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun a => ⟨a ^ 2, ?_⟩
    have h4 : (a : F) ^ 4 = a := by
      have := FiniteField.pow_card (a : F)
      rwa [← Nat.card_eq_fintype_card, h] at this
    ext
    change ((a : F) ^ 2) ^ 2 = a
    rw [← pow_mul]
    exact h4
  have hH : H F = ⊤ := by rw [← Subgroup.index_eq_one, index_H, hsq, Subgroup.index_top]
  obtain ⟨e⟩ := line_equiv (F := F) (n := 5) (by rw [h])
  refine ⟨moeb_injective, hA, ⟨(MonoidHom.ofInjective moeb_injective).trans
    ((MulEquiv.subgroupCongr hA).trans e.altCongrHom)⟩, hH, ?_, MonoidHom.range_eq_top.1 hH⟩
  exact (MonoidHom.ker_eq_bot_iff _).1 (Transitivity.ker_even (by rw [h]; decide))

/-- `(q+1)q(q-1) < (q+1)!/2` for `q ≥ 5`. -/
theorem order_lt {q : ℕ} (h : 5 ≤ q) : (q + 1) * q * (q - 1) < (q + 1)! / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have h1 : (n + 5 + 1)! = (n + 5 + 1) * (n + 5) * (n + 5 - 1) * (n + 3)! := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    change _ = (n + 5 + 1) * (n + 5) * (n + 4) * _
    ring
  have h2 : 6 ≤ (n + 3)! := Nat.factorial_le (show 3 ≤ n + 3 by omega)
  have h3 : 0 < (n + 5 + 1) * (n + 5) * (n + 5 - 1) := by
    change 0 < (n + 5 + 1) * (n + 5) * (n + 4)
    positivity
  have h4 := Nat.mul_le_mul_left ((n + 5 + 1) * (n + 5) * (n + 5 - 1)) h2
  rw [h1]
  omega

/-- For even `q ≥ 5` the group is all of `H`, perfect, and all its permutations are even. -/
theorem even_case (h5 : 5 ≤ Nat.card F) (he : Even (Nat.card F)) :
    H F = ⊤ ∧ commutator PGL(2, F) = ⊤ ∧ ∀ g, Equiv.Perm.sign (moeb F g) = 1 := by
  have hsq := squares_even he
  have hH : H F = ⊤ := by rw [← Subgroup.index_eq_one, index_H, hsq, Subgroup.index_top]
  -- some unit has a square different from `1`
  obtain ⟨a, ha⟩ : ∃ a : Fˣ, a ^ 2 ≠ 1 := by
    have hinj : Function.Injective (powMonoidHom 2 : Fˣ →* Fˣ) :=
      Finite.injective_iff_surjective.2 (MonoidHom.range_eq_top.1 hsq)
    have : Nontrivial Fˣ := by
      rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_units]
      omega
    obtain ⟨a, ha⟩ := exists_ne (1 : Fˣ)
    exact ⟨a, fun e => ha (hinj (e.trans (one_pow 2).symm))⟩
  have hsl : commutator SL(2, F) = ⊤ :=
    SL2.commutator_eq_top a.ne_zero fun e => ha (Units.ext e)
  have hp : commutator PGL(2, F) = ⊤ := by
    rw [commutator_def, ← MonoidHom.range_eq_top.2 (MonoidHom.range_eq_top.1 hH),
      MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hsl]
  refine ⟨hH, hp, fun g => ?_⟩
  have : commutator PGL(2, F) ≤ (Equiv.Perm.sign.comp (moeb F)).ker :=
    Group.Abelianization.commutator_le_ker _
  exact this (hp ▸ Subgroup.mem_top g)

/-- `a ↦ (z ↦ az)`. -/
def dil (F : Type*) [Field F] [DecidableEq F] : Fˣ →* PGL(2, F) :=
  MonoidHom.mk' (fun a => aff a 0) fun a a' => by rw [aff_mul, mul_zero, zero_add]

theorem dil_coe (a : Fˣ) (z : F) : dil F a • (z : OnePoint F) = ((a * z : F) : OnePoint F) := by
  change aff a 0 • _ = _
  rw [aff_coe, add_zero]

theorem dil_infty (a : Fˣ) : dil F a • (∞ : OnePoint F) = ∞ := aff_infty a 0

/-- For odd `q ≥ 5`, multiplication by a generator is one cycle on the points other than `0`, `∞`. -/
theorem odd_case (h5 : 5 ≤ Nat.card F) (ho : Odd (Nat.card F)) (a : Fˣ)
    (ha : ∀ u : Fˣ, u ∈ Subgroup.zpowers a) :
    moeb F (aff a 0) ∞ = ∞ ∧ moeb F (aff a 0) ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) ∧
    (∀ z : F, moeb F (aff a 0) (z : OnePoint F) = ((a * z : F) : OnePoint F)) ∧
    (moeb F (aff a 0)).IsCycle ∧
    (∀ x, moeb F (aff a 0) x ≠ x ↔ x ≠ ∞ ∧ x ≠ ((0 : F) : OnePoint F)) ∧
    (moeb F (aff a 0)).supportFinset.card = Nat.card F - 1 ∧ Even (Nat.card F - 1) ∧
    Equiv.Perm.sign (moeb F (aff a 0)) = -1 := by
  have hne : (a : F) ≠ 1 := by
    intro e
    have ha1 : a = 1 := Units.ext e
    have : Nontrivial Fˣ := by
      rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_units]
      omega
    obtain ⟨b, hb⟩ := exists_ne (1 : Fˣ)
    have := ha b
    rw [ha1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
    exact hb this
  have hcoe : ∀ z : F, moeb F (aff a 0) (z : OnePoint F) = ((a * z : F) : OnePoint F) := dil_coe a
  have h0 : moeb F (aff a 0) ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) := by
    rw [hcoe, mul_zero]
  have hmove : ∀ x, moeb F (aff a 0) x ≠ x ↔ x ≠ ∞ ∧ x ≠ ((0 : F) : OnePoint F) := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun h => absurd (aff_infty a 0) h, fun h => absurd rfl h.1⟩
    | coe z =>
      rw [hcoe, Ne, Ne, Ne, coe_eq_coe, coe_eq_coe]
      constructor
      · exact fun h => ⟨coe_ne_infty z, fun e => h (by rw [e, mul_zero])⟩
      · exact fun h e => hne (mul_right_cancel₀ h.2 (e.trans (one_mul z).symm))
  have hcyc : (moeb F (aff a 0)).IsCycle := by
    refine ⟨((1 : F) : OnePoint F), (hmove _).2 ⟨coe_ne_infty _, fun e =>
      one_ne_zero (coe_injective e)⟩, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := (hmove y).1 hy
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h1
    have hz : z ≠ 0 := fun e => h2 (by rw [e])
    -- `z = aⁿ`
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (ha (Units.mk0 z hz))
    refine ⟨n, ?_⟩
    change ((moeb F (dil F a)) ^ n) _ = _
    rw [← map_zpow, ← map_zpow, hn]
    change dil F (Units.mk0 z hz) • ((1 : F) : OnePoint F) = _
    rw [dil_coe, mul_one]
    rfl
  have hcard : (moeb F (aff a 0)).supportFinset.card = Nat.card F - 1 := by
    have e : (moeb F (aff a 0)).supportFinset =
        (Finset.univ.erase ∞).erase ((0 : F) : OnePoint F) := by
      ext x
      rw [Equiv.Perm.mem_supportFinset_iff, hmove, Finset.mem_erase, Finset.mem_erase, and_comm]
      simp
    rw [e, Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, card_line]
    omega
  have hev : Even (Nat.card F - 1) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  refine ⟨aff_infty a 0, h0, hcoe, hcyc, hmove, hcard, hev, ?_⟩
  rw [hcyc.sign, hcard, hev.neg_one_pow]

/-- Source: grp.linear.small-projective-groups-by-the-line.proof-faithful-action-and-order. -/
theorem faithfulActionAndOrder (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Nat.card F = 2 →
      Function.Bijective (moeb F) ∧ Nonempty (PGL(2, F) ≃* Equiv.Perm (Fin 3)) ∧
      Function.Bijective (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)) ∧
      Function.Bijective (SpecialLinearGroup.toGL : SL(2, F) →* GL (Fin 2) F) ∧
      Function.Bijective (QuotientGroup.mk' (Subgroup.center SL(2, F)))) ∧
    (Nat.card F = 3 →
      Function.Bijective (moeb F) ∧ (H F).map (moeb F) = alternatingGroup (OnePoint F) ∧
      Nonempty (PGL(2, F) ≃* Equiv.Perm (Fin 4)) ∧
      Nonempty (PSL(2, F) ≃* alternatingGroup (Fin 4))) ∧
    (Nat.card F = 4 →
      Function.Injective (moeb F) ∧ (moeb F).range = alternatingGroup (OnePoint F) ∧
      Nonempty (PGL(2, F) ≃* alternatingGroup (Fin 5)) ∧ H F = ⊤ ∧
      Function.Bijective (π F)) ∧
    (5 ≤ Nat.card F →
      Function.Injective (moeb F) ∧
      Nat.card (moeb F).range = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) ∧
      (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) < (Nat.card F + 1)! / 2 ∧
      (Even (Nat.card F) →
        H F = ⊤ ∧ commutator PGL(2, F) = ⊤ ∧ ∀ g, Equiv.Perm.sign (moeb F g) = 1) ∧
      (Odd (Nat.card F) →
        (∀ a : Fˣ, (∀ u : Fˣ, u ∈ Subgroup.zpowers a) →
          moeb F (aff a 0) ∞ = ∞ ∧ moeb F (aff a 0) ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) ∧
          (∀ z : F, moeb F (aff a 0) (z : OnePoint F) = ((a * z : F) : OnePoint F)) ∧
          (moeb F (aff a 0)).IsCycle ∧
          (∀ x, moeb F (aff a 0) x ≠ x ↔ x ≠ ∞ ∧ x ≠ ((0 : F) : OnePoint F)) ∧
          (moeb F (aff a 0)).supportFinset.card = Nat.card F - 1 ∧ Even (Nat.card F - 1) ∧
          Equiv.Perm.sign (moeb F (aff a 0)) = -1) ∧
        ∃ σ ∈ (moeb F).range, Equiv.Perm.sign σ = -1)) := by
  refine ⟨two, three, four, fun h5 => ⟨moeb_injective, card_range, order_lt h5, even_case h5,
    fun ho => ⟨odd_case h5 ho, ?_⟩⟩⟩
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨_, ⟨aff a 0, rfl⟩, (odd_case h5 ho a ha).2.2.2.2.2.2.2⟩

end Arche.Lessons.CertFour.LinIwasawa.SmallFields
