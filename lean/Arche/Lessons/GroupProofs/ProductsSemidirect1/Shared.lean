import Arche.Lessons.Products.SemidirectProducts

/-!
The affine group of a line as a group of permutations, and what the two proofs of
`grp.products.affine-group-classes` have in common. The group is the image of `F ⋊ Fˣ` in
`Equiv.Perm F` that is defined in `Arche.Lessons.Products.SemidirectProducts`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.Shared

open Arche.Lessons.Products.SemidirectProducts

variable {F : Type*} [Field F]

/-- `Aff(F)`: the group of the maps `x ↦ a x + b` with `a ≠ 0`, under composition. -/
abbrev Aff (F : Type*) [Field F] : Subgroup (Equiv.Perm F) := SemiNamedAffineMaps F

/-- The map `x ↦ a x + b`. -/
def aff (a : Fˣ) (b : F) : Aff F := ⟨semiNamedAffinePerm F b a, ⟨semiNamedAffinePair F b a, rfl⟩⟩

@[simp] theorem aff_apply (a : Fˣ) (b x : F) : (aff a b).1 x = a * x + b := rfl

@[simp] theorem aff_smul (a : Fˣ) (b x : F) : aff a b • x = a * x + b := rfl

theorem exists_aff (g : Aff F) : ∃ a b, g = aff a b := by
  obtain ⟨_, ⟨p, rfl⟩⟩ := g
  exact ⟨p.right, p.left.toAdd, rfl⟩

theorem aff_ext {g h : Aff F} (e : ∀ x, g.1 x = h.1 x) : g = h := Subtype.ext (Equiv.ext e)

/-- A map determines its coefficients: `b = f(0)` and `a = f(1) - b`. -/
theorem aff_inj {a c : Fˣ} {b d : F} : aff a b = aff c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 : (aff a b).1 0 = (aff c d).1 0 := by rw [h]
    have h1 : (aff a b).1 1 = (aff c d).1 1 := by rw [h]
    simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
    subst h0
    exact ⟨Units.ext (add_right_cancel h1), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem aff_mul (a c : Fˣ) (b d : F) : aff a b * aff c d = aff (a * c) (a * d + b) := by
  refine aff_ext fun x => ?_
  change (a : F) * (c * x + d) + b = (a * c : Fˣ) * x + (a * d + b)
  push_cast; ring

theorem aff_one : aff 1 0 = (1 : Aff F) := aff_ext fun x => by
  change ((1 : Fˣ) : F) * x + 0 = x
  simp

/-- The conjugation formula of `grp.products.affine-group`. -/
theorem aff_conj (a c : Fˣ) (b d : F) :
    aff c d * aff a b * (aff c d)⁻¹ = aff a (c * b + d * (1 - a)) := by
  rw [mul_inv_eq_iff_eq_mul, aff_mul, aff_mul, aff_inj]
  exact ⟨mul_comm _ _, by ring⟩

/-- `Aff(F)` has the coordinates `(a, b)`. -/
noncomputable def affEquiv : Fˣ × F ≃ Aff F :=
  Equiv.ofBijective (fun p => aff p.1 p.2)
    ⟨fun _ _ h => Prod.ext (aff_inj.1 h).1 (aff_inj.1 h).2,
      fun g => by obtain ⟨a, b, rfl⟩ := exists_aff g; exact ⟨(a, b), rfl⟩⟩

/-- The multiplier `f_{a,b} ↦ a`, a homomorphism to `Fˣ`. -/
noncomputable def multiplier : Aff F →* Fˣ where
  toFun g := (affEquiv.symm g).1
  map_one' := by
    rw [← aff_one]; exact congrArg Prod.fst (affEquiv.symm_apply_apply ((1 : Fˣ), (0 : F)))
  map_mul' g h := by
    obtain ⟨a, b, rfl⟩ := exists_aff g
    obtain ⟨c, d, rfl⟩ := exists_aff h
    have key (a : Fˣ) (b : F) : (affEquiv.symm (aff a b)).1 = a :=
      congrArg Prod.fst (affEquiv.symm_apply_apply (a, b))
    rw [aff_mul, key, key, key]

@[simp] theorem multiplier_aff (a : Fˣ) (b : F) : multiplier (aff a b) = a :=
  congrArg Prod.fst (affEquiv.symm_apply_apply (a, b))

/-- Conjugate elements have the same multiplier: `Fˣ` is abelian. -/
theorem multiplier_of_isConj {g h : Aff F} (e : IsConj g h) : multiplier g = multiplier h :=
  isConj_iff_eq.1 (multiplier.map_isConj e)

theorem one_sub_ne_zero {a : Fˣ} (ha : a ≠ 1) : (1 : F) - a ≠ 0 :=
  sub_ne_zero.2 fun h => ha (Units.ext h.symm)

/-- Part 1: a map with multiplier `a ≠ 1` fixes `b / (1 - a)` and nothing else. -/
theorem fixed_iff {a : Fˣ} (ha : a ≠ 1) (b x : F) : (aff a b).1 x = x ↔ x = b / (1 - a) := by
  rw [aff_apply, eq_div_iff (one_sub_ne_zero ha)]
  constructor <;> intro h <;> linear_combination -h

/-- The translations other than the identity are the maps `f_{1,b}` with `b ≠ 0`. -/
theorem translation_iff {g : Aff F} : multiplier g = 1 ∧ g ≠ 1 ↔ ∃ b : F, b ≠ 0 ∧ g = aff 1 b := by
  constructor
  · rintro ⟨h, h1⟩
    obtain ⟨a, b, rfl⟩ := exists_aff g
    rw [multiplier_aff] at h
    subst h
    exact ⟨b, fun hb => h1 (by rw [hb, aff_one]), rfl⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨multiplier_aff _ _, fun h => hb ?_⟩
    rw [← aff_one] at h
    exact (aff_inj.1 h).2

theorem card_units_field [Finite F] : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F

theorem card_Aff [Finite F] : Nat.card (Aff F) = Nat.card F * (Nat.card F - 1) := by
  rw [← Nat.card_congr affEquiv, Nat.card_prod, card_units_field, mul_comm]

/-- There are `q` maps with a given multiplier. -/
theorem ncard_fibre [Finite F] (a : Fˣ) : {g : Aff F | multiplier g = a}.ncard = Nat.card F := by
  have : {g : Aff F | multiplier g = a} = Set.range (aff a) := by
    ext g
    constructor
    · intro h
      obtain ⟨c, b, rfl⟩ := exists_aff g
      exact ⟨b, by rw [← show c = a from (multiplier_aff c b).symm.trans h]⟩
    · rintro ⟨b, rfl⟩; exact multiplier_aff a b
  rw [this, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofInjective _ fun _ _ h => (aff_inj.1 h).2)).symm

/-- There are `q - 1` translations other than the identity. -/
theorem ncard_translations [Finite F] :
    {g : Aff F | multiplier g = 1 ∧ g ≠ 1}.ncard = Nat.card F - 1 := by
  have : {g : Aff F | multiplier g = 1 ∧ g ≠ 1} = {g : Aff F | multiplier g = 1} \ {1} := rfl
  rw [this, Set.ncard_sdiff_singleton_of_mem (map_one multiplier), ncard_fibre]

/-- The list of the conjugacy classes: the identity alone, the other translations, and the set of
all maps with multiplier `a` for each `a ≠ 1`. -/
structure Classes (F : Type*) [Field F] : Prop where
  identity : conjugatesOf (1 : Aff F) = {1}
  translations : ∀ b : F, b ≠ 0 →
    conjugatesOf (aff 1 b) = {g : Aff F | multiplier g = 1 ∧ g ≠ 1}
  fibre : ∀ a : Fˣ, a ≠ 1 → ∀ b : F, conjugatesOf (aff a b) = {g : Aff F | multiplier g = a}

/-- The counts for a finite field of order `q`: classes of sizes `1`, `q - 1`, and `q` for each of
the `q - 2` multipliers `a ≠ 1`; `q` classes in all; and the class equation. -/
structure Counts (F : Type*) [Field F] : Prop where
  size_identity : (conjugatesOf (1 : Aff F)).ncard = 1
  size_translations : ∀ b : F, b ≠ 0 → (conjugatesOf (aff 1 b)).ncard = Nat.card F - 1
  size_fibre : ∀ a : Fˣ, a ≠ 1 → ∀ b : F, (conjugatesOf (aff a b)).ncard = Nat.card F
  multipliers : Nat.card {a : Fˣ // a ≠ 1} = Nat.card F - 2
  number : Nat.card (ConjClasses (Aff F)) = Nat.card F
  order : Nat.card (Aff F) = Nat.card F * (Nat.card F - 1)
  equation : Nat.card F * (Nat.card F - 1) =
    1 + (Nat.card F - 1) + (Nat.card F - 2) * Nat.card F

/-- The counts follow from the list of the classes: one class for the identity and one for each
multiplier, that of the multiplier `1` being the class of the other translations. -/
theorem Classes.counts [Finite F] (h : Classes F) : Counts F := by
  have two : 2 ≤ Nat.card F := Finite.one_lt_card
  refine ⟨by rw [h.identity, Set.ncard_singleton],
    fun b hb => by rw [h.translations b hb, ncard_translations],
    fun a ha b => by rw [h.fibre a ha b, ncard_fibre], ?_, ?_, card_Aff, ?_⟩
  · have := Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (1 : Fˣ))
    rw [Set.ncard_univ, card_units_field, ← Nat.card_coe_set_eq] at this
    rw [show Nat.card F - 2 = Nat.card F - 1 - 1 by omega, ← this]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)
  · let f : Option Fˣ → ConjClasses (Aff F)
      | none => ConjClasses.mk 1
      | some a => ConjClasses.mk (aff a 1)
    have ne (a : Fˣ) : ¬ IsConj (1 : Aff F) (aff a 1) := fun hc => by
      have := isConj_one_right.1 hc
      rw [← aff_one] at this
      exact one_ne_zero (aff_inj.1 this).2
    have inj : Function.Injective f := by
      rintro (_ | a) (_ | c) e
      · rfl
      · exact (ne c (ConjClasses.mk_eq_mk_iff_isConj.1 e)).elim
      · exact (ne a (ConjClasses.mk_eq_mk_iff_isConj.1 e).symm).elim
      · have := multiplier_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 e)
        rw [multiplier_aff, multiplier_aff] at this
        rw [this]
    have surj : Function.Surjective f := by
      intro c
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      obtain ⟨a, b, rfl⟩ := exists_aff g
      by_cases ha : a = 1
      · subst ha
        by_cases hb : b = 0
        · exact ⟨none, by rw [hb, aff_one]⟩
        · refine ⟨some 1, ConjClasses.mk_eq_mk_iff_isConj.2 ?_⟩
          have : aff 1 b ∈ conjugatesOf (aff 1 (1 : F)) := by
            rw [h.translations 1 one_ne_zero]
            exact translation_iff.2 ⟨b, hb, rfl⟩
          exact this
      · refine ⟨some a, ConjClasses.mk_eq_mk_iff_isConj.2 ?_⟩
        have : aff a b ∈ conjugatesOf (aff a (1 : F)) := by
          rw [h.fibre a ha 1]; exact multiplier_aff a b
        exact this
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩), Finite.card_option, card_units_field]
    omega
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le two
    rw [hn, show 2 + n - 1 = n + 1 by omega, show 2 + n - 2 = n by omega]
    ring

end Arche.Lessons.GroupProofs.ProductsSemidirect1.Shared
