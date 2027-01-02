import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Line

set_option linter.unusedSectionVars false

namespace Arche.Lessons.CertFour.LinIwasawa.Stabilisers

open Matrix OnePoint MulAction Line
open scoped MatrixGroups

variable {F : Type*} [Field F] [DecidableEq F]

/-- The invertible upper triangular matrices `B₂(F)`. -/
def B2 (F : Type*) [Field F] : Set (GL (Fin 2) F) := {A | A 1 0 = 0}

/-- The invertible diagonal matrices `T₂(F)`. -/
def T2 (F : Type*) [Field F] : Set (GL (Fin 2) F) := {A | A 1 0 = 0 ∧ A 0 1 = 0}

/-! ### Solving for the entries -/

theorem stab_infty :
    (stabilizer PGL(2, F) (∞ : OnePoint F) : Set PGL(2, F)) = {g | ∃ a b, g = aff a b} := by
  ext g
  constructor
  · intro hg
    obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
    obtain ⟨a, b, -, -, e⟩ := eq_aff ((fix_infty A).1 hg)
    exact ⟨a, b, e⟩
  · rintro ⟨a, b, rfl⟩
    exact aff_infty a b

theorem stab_infty_borel :
    (stabilizer PGL(2, F) (∞ : OnePoint F) : Set PGL(2, F)) = ProjGenLinGroup.mk '' B2 F := by
  ext g
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  constructor
  · exact fun hg => ⟨A, (fix_infty A).1 hg, rfl⟩
  · rintro ⟨B, hB, e⟩
    rw [← e]
    exact (fix_infty B).2 hB

theorem card_affine_pairs [Finite F] :
    Nat.card (Fˣ × F) = Nat.card F * (Nat.card F - 1) := by
  rw [Nat.card_prod, Nat.card_units, mul_comm]

theorem aff_fix_zero {a : Fˣ} {b : F} :
    aff a b • ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) ↔ b = 0 := by
  rw [aff_coe, coe_eq_coe, mul_zero, zero_add]

theorem stab_two :
    ((stabilizer PGL(2, F) (∞ : OnePoint F) ⊓ stabilizer PGL(2, F) ((0 : F) : OnePoint F) :
      Subgroup PGL(2, F)) : Set PGL(2, F)) = {g | ∃ a, g = aff a 0} := by
  ext g
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, rfl⟩ := (Set.ext_iff.1 stab_infty g).1 h1
    exact ⟨a, by rw [aff_fix_zero.1 h2]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨aff_infty a 0, aff_fix_zero.2 rfl⟩

theorem stab_two_torus :
    ((stabilizer PGL(2, F) (∞ : OnePoint F) ⊓ stabilizer PGL(2, F) ((0 : F) : OnePoint F) :
      Subgroup PGL(2, F)) : Set PGL(2, F)) = ProjGenLinGroup.mk '' T2 F := by
  rw [stab_two]
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨mat a 0 0 1 (by simp), ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
    obtain ⟨a, b, -, hb, e⟩ := eq_aff h1
    exact ⟨a, by rw [e, hb, h2, zero_div]⟩

/-- The isomorphism `a ↦ (z ↦ az)` of `F*` with the elements that fix `∞` and `0`. -/
noncomputable def torus (F : Type*) [Field F] [DecidableEq F] :
    Fˣ ≃* (stabilizer PGL(2, F) (∞ : OnePoint F) ⊓ stabilizer PGL(2, F) ((0 : F) : OnePoint F) :
      Subgroup PGL(2, F)) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun a => (⟨aff a 0, aff_infty a 0, aff_fix_zero.2 rfl⟩ :
      (stabilizer PGL(2, F) (∞ : OnePoint F) ⊓ stabilizer PGL(2, F) ((0 : F) : OnePoint F) :
        Subgroup PGL(2, F)))) fun a a' => Subtype.ext (by
        change aff (a * a') 0 = aff a 0 * aff a' 0
        rw [aff_mul, mul_zero, zero_add]))
    ⟨fun a a' h => (aff_injective (congrArg Subtype.val h)).1, fun ⟨g, hg⟩ => by
      obtain ⟨a, rfl⟩ := (Set.ext_iff.1 stab_two g).1 hg
      exact ⟨a, rfl⟩⟩

/-- Statement 3. -/
theorem fix_three {x y w : OnePoint F} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    stabilizer PGL(2, F) x ⊓ stabilizer PGL(2, F) y ⊓ stabilizer PGL(2, F) w = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  let T : Triple F := ⟨![x, y, w], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  -- `n` sends the three points to `∞, 0, 1`
  obtain ⟨n, hn⟩ := to_std T
  have h0 : n • x = (∞ : OnePoint F) := DFunLike.congr_fun hn 0
  have h1 : n • y = ((0 : F) : OnePoint F) := DFunLike.congr_fun hn 1
  have h2 : n • w = ((1 : F) : OnePoint F) := DFunLike.congr_fun hn 2
  have key : ∀ p : OnePoint F, g • p = p → (n * g * n⁻¹) • (n • p) = n • p := fun p hp => by
    rw [mul_smul, mul_smul, inv_smul_smul, hp]
  have k0 := key x hg.1.1
  have k1 := key y hg.1.2
  have k2 := key w hg.2
  rw [h0] at k0
  rw [h1] at k1
  rw [h2] at k2
  exact conj_eq_one_iff.1 (eq_one_of_fix k0 k1 k2)

/-- The stabiliser of `h·x` is the conjugate by `h` of the stabiliser of `x`. -/
theorem mem_stab_smul (h k : PGL(2, F)) (x : OnePoint F) :
    k ∈ stabilizer PGL(2, F) (h • x) ↔ h⁻¹ * k * h ∈ stabilizer PGL(2, F) x := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

/-- Source: grp.linear.stabilisers-on-the-line.proof-solve-for-the-entries. -/
theorem solveForTheEntries (F : Type*) [Field F] [DecidableEq F] :
    ((∀ (a : Fˣ) (b : F), aff a b • (∞ : OnePoint F) = ∞ ∧
        ∀ z : F, aff a b • (z : OnePoint F) = ((a * z + b : F) : OnePoint F)) ∧
      (stabilizer PGL(2, F) (∞ : OnePoint F) : Set PGL(2, F)) = {g | ∃ a b, g = aff a b} ∧
      (stabilizer PGL(2, F) (∞ : OnePoint F) : Set PGL(2, F)) = ProjGenLinGroup.mk '' B2 F ∧
      (∀ (a a' : Fˣ) (b b' : F), aff a b = aff a' b' → a = a' ∧ b = b') ∧
      (∀ (a a' : Fˣ) (b b' : F), aff a b * aff a' b' = aff (a * a') (a * b' + b)) ∧
      (Finite F → Nat.card (stabilizer PGL(2, F) (∞ : OnePoint F)) =
        Nat.card F * (Nat.card F - 1))) ∧
    (((stabilizer PGL(2, F) (∞ : OnePoint F) ⊓ stabilizer PGL(2, F) ((0 : F) : OnePoint F) :
        Subgroup PGL(2, F)) : Set PGL(2, F)) = {g | ∃ a, g = aff a 0} ∧
      ((stabilizer PGL(2, F) (∞ : OnePoint F) ⊓ stabilizer PGL(2, F) ((0 : F) : OnePoint F) :
        Subgroup PGL(2, F)) : Set PGL(2, F)) = ProjGenLinGroup.mk '' T2 F ∧
      ∃ e : Fˣ ≃* (stabilizer PGL(2, F) (∞ : OnePoint F) ⊓
          stabilizer PGL(2, F) ((0 : F) : OnePoint F) : Subgroup PGL(2, F)),
        ∀ a, (e a : PGL(2, F)) = aff a 0) ∧
    (∀ x y w : OnePoint F, x ≠ y → x ≠ w → y ≠ w →
      stabilizer PGL(2, F) x ⊓ stabilizer PGL(2, F) y ⊓ stabilizer PGL(2, F) w = ⊥) ∧
    ((∀ x : OnePoint F, ∃ h : PGL(2, F), stabilizer PGL(2, F) x =
        (stabilizer PGL(2, F) (∞ : OnePoint F)).map (MulAut.conj h).toMonoidHom) ∧
      ∀ x y : OnePoint F, x ≠ y → ∃ h : PGL(2, F),
        stabilizer PGL(2, F) x ⊓ stabilizer PGL(2, F) y =
          (stabilizer PGL(2, F) (∞ : OnePoint F) ⊓
            stabilizer PGL(2, F) ((0 : F) : OnePoint F)).map (MulAut.conj h).toMonoidHom) := by
  have hconj : ∀ (S : Subgroup PGL(2, F)) (h k : PGL(2, F)),
      k ∈ S.map (MulAut.conj h).toMonoidHom ↔ h⁻¹ * k * h ∈ S := by
    intro S h k
    constructor
    · rintro ⟨s, hs, rfl⟩
      change h⁻¹ * (h * s * h⁻¹) * h ∈ S
      rwa [show h⁻¹ * (h * s * h⁻¹) * h = s by group]
    · intro hk
      refine ⟨_, hk, ?_⟩
      change h * (h⁻¹ * k * h) * h⁻¹ = k
      group
  refine ⟨⟨fun a b => ⟨aff_infty a b, aff_coe a b⟩, stab_infty, stab_infty_borel,
    fun _ _ _ _ => aff_injective, aff_mul, fun _ => ?_⟩,
    ⟨stab_two, stab_two_torus, torus F, fun _ => rfl⟩, fun _ _ _ => fix_three,
    fun x => ?_, fun x y hxy => ?_⟩
  · -- `q - 1` choices of `a` and `q` of `b`
    rw [← card_affine_pairs]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun p : Fˣ × F => (⟨aff p.1 p.2, aff_infty p.1 p.2⟩ :
        stabilizer PGL(2, F) (∞ : OnePoint F))) ⟨?_, ?_⟩)).symm
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      obtain ⟨rfl, rfl⟩ := aff_injective (congrArg Subtype.val h)
      rfl
    · rintro ⟨g, hg⟩
      obtain ⟨a, b, rfl⟩ := (Set.ext_iff.1 stab_infty g).1 hg
      exact ⟨(a, b), rfl⟩
  · obtain ⟨h, -, rfl⟩ := from_infty x
    refine ⟨h, Subgroup.ext fun k => ?_⟩
    rw [hconj, mem_stab_smul]
  · obtain ⟨T, rfl, rfl⟩ := exists_triple hxy
    obtain ⟨h, hh, -⟩ := sharp (std F) T
    have h0 : h • (∞ : OnePoint F) = T 0 := DFunLike.congr_fun hh 0
    have h1 : h • ((0 : F) : OnePoint F) = T 1 := DFunLike.congr_fun hh 1
    refine ⟨h, Subgroup.ext fun k => ?_⟩
    rw [hconj, Subgroup.mem_inf, Subgroup.mem_inf, ← h0, ← h1, mem_stab_smul, mem_stab_smul]

/-! ### Counting -/

/-- Two different pairs `(a, b)` give maps that differ at `0` or at `1`. -/
theorem aff_injective_by_values {a a' : Fˣ} {b b' : F}
    (h0 : aff a b • ((0 : F) : OnePoint F) = aff a' b' • ((0 : F) : OnePoint F))
    (h1 : aff a b • ((1 : F) : OnePoint F) = aff a' b' • ((1 : F) : OnePoint F)) :
    a = a' ∧ b = b' := by
  rw [aff_coe, aff_coe, coe_eq_coe, mul_zero, zero_add, mul_zero, zero_add] at h0
  rw [aff_coe, aff_coe, coe_eq_coe, mul_one, mul_one, h0] at h1
  exact ⟨Units.ext (add_right_cancel h1), h0⟩

/-- Orbit and stabiliser: `|G_∞| = q(q² - 1)/(q + 1) = q(q - 1)`. -/
theorem card_stab [Finite F] :
    Nat.card (stabilizer PGL(2, F) (∞ : OnePoint F)) = Nat.card F * (Nat.card F - 1) := by
  have h := (stabilizer PGL(2, F) (∞ : OnePoint F)).card_mul_index
  have ho : orbit PGL(2, F) (∞ : OnePoint F) = Set.univ :=
    Set.eq_univ_of_forall fun x => (from_infty x).elim fun g hg => ⟨g, hg.2⟩
  rw [index_stabilizer, ho, Set.ncard_univ, card_line, card_pgl, mul_comm, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h

/-- Source: grp.linear.stabilisers-on-the-line.proof-count-and-compare. -/
theorem countAndCompare (F : Type*) [Field F] [DecidableEq F] [Finite F] :
    (∀ (a : Fˣ) (b : F), aff a b • (∞ : OnePoint F) = ∞ ∧
      ∀ z : F, aff a b • (z : OnePoint F) = ((a * z + b : F) : OnePoint F)) ∧
    (stabilizer PGL(2, F) (∞ : OnePoint F) : Set PGL(2, F)) = {g | ∃ a b, g = aff a b} ∧
    Nat.card (stabilizer PGL(2, F) (∞ : OnePoint F)) = Nat.card F * (Nat.card F - 1) := by
  refine ⟨fun a b => ⟨aff_infty a b, aff_coe a b⟩, ?_, card_stab⟩
  let f : Fˣ × F → PGL(2, F) := fun p => aff p.1 p.2
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h : aff a b = aff a' b' := h
    obtain ⟨h1, h2⟩ := aff_injective_by_values (a := a) (a' := a') (b := b) (b' := b')
      (by rw [h]) (by rw [h])
    exact Prod.ext h1 h2
  have hr : Set.range f = {g | ∃ a b, g = aff a b} := by
    ext g
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp.symm⟩, fun ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩⟩
  rw [← hr]
  -- a subset of `G_∞` with `|G_∞|` elements is all of it
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
  · rintro _ ⟨p, rfl⟩
    exact aff_infty p.1 p.2
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (stabilizer PGL(2, F) (∞ : OnePoint F)) ≤ _
    rw [card_stab, ← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_prod, Nat.card_units,
      mul_comm]

end Arche.Lessons.CertFour.LinIwasawa.Stabilisers
