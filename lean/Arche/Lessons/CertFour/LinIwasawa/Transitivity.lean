import Mathlib
import Arche.Lessons.Linear.SylowOfSL2
import Arche.Lessons.CertFour.LinIwasawa.Line

set_option linter.unusedSectionVars false

namespace Arche.Lessons.CertFour.LinIwasawa.Transitivity

open Matrix OnePoint MulAction Shared Line
open scoped MatrixGroups

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### Proof A: the determinant of the one map that works -/

/-- Statement 3, first half. -/
theorem same_orbit (T : Triple F) (g : PGL(2, F)) : g • T ∈ orbit (H F) T ↔ δ F g = 1 := by
  rw [← MonoidHom.mem_ker, δ_ker]
  constructor
  · rintro ⟨h, hh⟩
    have : (h : PGL(2, F)) = g := smul_left_cancel hh
    exact this ▸ h.2
  · exact fun hg => ⟨⟨g, hg⟩, rfl⟩

/-- Statement 3, second half: the orbits of `H` are the classes modulo squares. -/
theorem orbits_bijection (T : Triple F) :
    ∃ e : orbitRel.Quotient (H F) (Triple F) ≃ Fˣ ⧸ squares F,
      ∀ g : PGL(2, F), e (Quotient.mk _ (g • T)) = δ F g := by
  -- `g_{T'}`, the element that sends `T` to `T'`
  let γ : Triple F → PGL(2, F) := fun T' => (sharp T T').choose
  have hγ : ∀ T', γ T' • T = T' := fun T' => (sharp T T').choose_spec.1
  have hγ' : ∀ g, γ (g • T) = g := fun g => smul_left_cancel (hγ _)
  have hconst : ∀ a b : Triple F, (orbitRel (H F) (Triple F)) a b → δ F (γ a) = δ F (γ b) := by
    rintro _ b ⟨h, rfl⟩
    have h1 : γ (h • b) = h * γ b := smul_left_cancel (T := T) (by
      rw [hγ, mul_smul, hγ]; rfl)
    have h2 : δ F (h : PGL(2, F)) = 1 := by rw [← MonoidHom.mem_ker, δ_ker]; exact h.2
    change δ F (γ (h • b)) = _
    rw [h1, map_mul, h2]
    exact one_mul (δ F (γ b))
  let f : orbitRel.Quotient (H F) (Triple F) → Fˣ ⧸ squares F :=
    Quotient.lift (fun T' => δ F (γ T')) hconst
  have hf : ∀ g : PGL(2, F), f (Quotient.mk _ (g • T)) = δ F g := fun g => by
    change δ F (γ (g • T)) = _
    rw [hγ']
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro p q
    induction p using Quotient.inductionOn with | h a =>
    induction q using Quotient.inductionOn with | h b =>
    intro h
    have h : δ F (γ a) = δ F (γ b) := h
    have hm : γ a * (γ b)⁻¹ ∈ H F := by
      rw [← δ_ker, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    refine Quotient.sound ⟨⟨_, hm⟩, ?_⟩
    change (γ a * (γ b)⁻¹) • b = a
    calc (γ a * (γ b)⁻¹) • b = (γ a * (γ b)⁻¹) • (γ b • T) := by rw [hγ]
      _ = a := by rw [mul_smul, inv_smul_smul, hγ]
  · -- `z ↦ az` realises the class of `a`
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨Quotient.mk _ (aff a 0 • T), (hf _).trans (δ_aff a 0)⟩

/-- Statement 1. -/
theorem two_transitive_det : TwoTransitive (H F) (OnePoint F) := by
  refine ⟨⟨∞, ((0 : F) : OnePoint F), infty_ne_coe _⟩, fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  obtain ⟨T, rfl, rfl⟩ := exists_triple hx
  obtain ⟨T', rfl, rfl⟩ := exists_triple hy
  obtain ⟨g, hg, -⟩ := sharp T T'
  -- `s` sends `∞` and `0` to the two targets
  obtain ⟨s, hs, -⟩ := sharp (std F) T'
  have hs0 : s • (∞ : OnePoint F) = T' 0 := DFunLike.congr_fun hs 0
  have hs1 : s • ((0 : F) : OnePoint F) = T' 1 := DFunLike.congr_fun hs 1
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective ((δ F g)⁻¹)
  let k := s * aff a 0 * s⁻¹
  have hk0 : k • T' 0 = T' 0 := by
    rw [← hs0, mul_smul, mul_smul, inv_smul_smul, aff_infty]
  have hk1 : k • T' 1 = T' 1 := by
    rw [← hs1, mul_smul, mul_smul, inv_smul_smul, aff_coe, mul_zero, zero_add]
  have hkd : δ F k = (δ F g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, δ_aff, mul_comm (δ F s), mul_inv_cancel_right]
    exact ha
  have hm : k * g ∈ H F := by
    rw [← δ_ker, MonoidHom.mem_ker, map_mul, hkd, inv_mul_cancel]
  have h0 : g • T 0 = T' 0 := DFunLike.congr_fun hg 0
  have h1 : g • T 1 = T' 1 := DFunLike.congr_fun hg 1
  refine ⟨⟨_, hm⟩, ?_, ?_⟩
  · change (k * g) • T 0 = _
    rw [mul_smul, h0, hk0]
  · change (k * g) • T 1 = _
    rw [mul_smul, h1, hk1]

/-- If `H` is everything it is sharply three-transitive. -/
theorem sharp_of_top (h : H F = ⊤) (T T' : Triple F) : ∃! k : H F, k • T = T' := by
  obtain ⟨g, hg, hu⟩ := sharp T T'
  exact ⟨⟨g, h ▸ Subgroup.mem_top g⟩, hg, fun k hk => Subtype.ext (hu k hk)⟩

/-- Statement 4, first sentence. -/
theorem three_transitive_iff :
    (∀ T T' : Triple F, ∃ h ∈ H F, h • T = T') ↔ ∀ a : F, IsSquare a := by
  have h1 : (∀ T T' : Triple F, ∃ h ∈ H F, h • T = T') ↔ ∀ q : Fˣ ⧸ squares F, q = 1 := by
    constructor
    · intro h q
      obtain ⟨g, rfl⟩ := δ_surjective q
      obtain ⟨k, hk, e⟩ := h (std F) (g • std F)
      exact (same_orbit (std F) g).1 ⟨⟨k, hk⟩, e⟩
    · intro h T T'
      obtain ⟨g, rfl, -⟩ := sharp T T'
      obtain ⟨k, e⟩ := (same_orbit T g).2 (h _)
      exact ⟨k, k.2, e⟩
  rw [h1]
  constructor
  · intro h a
    by_cases ha : a = 0
    · exact ⟨0, by rw [ha, mul_zero]⟩
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).1 (h (Units.mk0 a ha : Fˣ))
    exact ⟨u, by rw [← pow_two]; exact (congrArg Units.val hu).symm⟩
  · intro h q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨r, hr⟩ := h a
    have hr0 : r ≠ 0 := fun e => a.ne_zero (by rw [hr, e, mul_zero])
    refine (QuotientGroup.eq_one_iff _).2 ⟨Units.mk0 r hr0, Units.ext ?_⟩
    change r ^ 2 = a
    rw [hr, pow_two]

theorem half {n m : ℕ} (h : m * 2 = n) : m = n / 2 := by omega

/-- Source: grp.linear.psl2-two-transitive.proof-determinant-of-the-normalising-map. -/
theorem determinantOfTheNormalisingMap (F : Type*) [Field F] [DecidableEq F] :
    TwoTransitive (H F) (OnePoint F) ∧
    (∃ d : PGL(2, F) →* Fˣ ⧸ squares F,
      ((∀ A : GL (Fin 2) F, d (ProjGenLinGroup.mk A) = (GeneralLinearGroup.det A : Fˣ ⧸ squares F)) ∧
        d.ker = H F) ∧
      (∀ T T' : Triple F, ∃ g : PGL(2, F), g • T = T' ∧ (∀ k : PGL(2, F), k • T = T' → k = g) ∧
        (T' ∈ orbit (H F) T ↔ d g = 1)) ∧
      ∀ T : Triple F, ∃ e : orbitRel.Quotient (H F) (Triple F) ≃ Fˣ ⧸ squares F,
        ∀ g : PGL(2, F), e (Quotient.mk _ (g • T)) = d g) ∧
    ((∀ T T' : Triple F, ∃ h ∈ H F, h • T = T') ↔ ∀ a : F, IsSquare a) ∧
    (Finite F →
      (Even (Nat.card F) → H F = ⊤ ∧ ∀ T T' : Triple F, ∃! h : H F, h • T = T') ∧
      (Odd (Nat.card F) → Nat.card (orbitRel.Quotient (H F) (Triple F)) = 2 ∧
        ∀ T : Triple F, Nat.card (orbit (H F) T) =
          (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) / 2)) := by
  refine ⟨two_transitive_det, ⟨δ F, ⟨δ_mk, δ_ker⟩, fun T T' => ?_, orbits_bijection⟩,
    three_transitive_iff, fun _ => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · obtain ⟨g, rfl, hu⟩ := sharp T T'
    exact ⟨g, rfl, hu, same_orbit T g⟩
  · have h : H F = ⊤ := by rw [← Subgroup.index_eq_one, index_H, squares_even hq, Subgroup.index_top]
    exact ⟨h, sharp_of_top h⟩
  · constructor
    · obtain ⟨e, -⟩ := orbits_bijection (std F)
      rw [Nat.card_congr e]
      exact squares_odd hq
    · intro T
      rw [card_orbit]
      have h := (H F).card_mul_index
      rw [index_H, squares_odd hq, card_pgl] at h
      exact half h

/-! ### Proof B: translations, an inversion, and orbit counting -/

/-- An element of `H` that sends a given point to `∞`. -/
theorem to_infty (x : OnePoint F) : ∃ h ∈ H F, h • x = ∞ := by
  obtain ⟨h, hh, e⟩ := from_infty x
  exact ⟨h⁻¹, inv_mem hh, by rw [← e, inv_smul_smul]⟩

theorem two_transitive_translations : TwoTransitive (H F) (OnePoint F) := by
  refine ⟨⟨∞, ((0 : F) : OnePoint F), infty_ne_coe _⟩, fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  obtain ⟨h₁, hh₁, e₁⟩ := to_infty x₁
  obtain ⟨h₂, hh₂, e₂⟩ := to_infty y₁
  obtain ⟨u, hu⟩ := ne_infty_iff_exists.1
    (fun e => hx (MulAction.injective h₁ (e₁.trans e.symm)))
  obtain ⟨v, hv⟩ := ne_infty_iff_exists.1
    (fun e => hy (MulAction.injective h₂ (e₂.trans e.symm)))
  have hu : (u : OnePoint F) = h₁ • x₂ := hu
  have hv : (v : OnePoint F) = h₂ • y₂ := hv
  refine ⟨⟨h₂⁻¹ * aff 1 (v - u) * h₁,
    mul_mem (mul_mem (inv_mem hh₂) (translation_mem _)) hh₁⟩, ?_, ?_⟩
  · change (h₂⁻¹ * aff 1 (v - u) * h₁) • x₁ = y₁
    rw [mul_smul, mul_smul, e₁, aff_infty, ← e₂, inv_smul_smul]
  · change (h₂⁻¹ * aff 1 (v - u) * h₁) • x₂ = y₂
    rw [mul_smul, mul_smul, ← hu, aff_coe, Units.val_one, one_mul, add_sub_cancel, hv,
      inv_smul_smul]

/-- The kernel of `SL₂(F) → PGL₂(F)` is `{I, -I}`. -/
theorem ker_sl (S : SL(2, F)) :
    S ∈ ((ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)).comp SpecialLinearGroup.toGL).ker ↔
      S = 1 ∨ S = -1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := mk_eq.1 (h.symm : ProjGenLinGroup.mk 1 = _)
    have h00 : (1 : F) * u = S 0 0 := hu 0 0
    have h01 : (0 : F) * u = S 0 1 := hu 0 1
    have h10 : (0 : F) * u = S 1 0 := hu 1 0
    have h11 : (1 : F) * u = S 1 1 := hu 1 1
    rw [one_mul] at h00 h11
    rw [zero_mul] at h01 h10
    have hd : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact S.2
    rw [← h00, ← h11, ← h01, zero_mul, sub_zero] at hd
    rcases mul_self_eq_one_iff.1 hd with e | e
    · left
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00.symm.trans e
      · exact h01.symm
      · exact h10.symm
      · exact h11.symm.trans e
    · right
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00.symm.trans e
      · exact h01.symm.trans neg_zero.symm
      · exact h10.symm.trans neg_zero.symm
      · exact h11.symm.trans e
  · rintro (rfl | rfl)
    · exact map_one _
    · refine (mk_eq.2 ⟨-1, fun i j => ?_⟩ :
        ProjGenLinGroup.mk 1 = ProjGenLinGroup.mk (SpecialLinearGroup.toGL (-1))).symm
      fin_cases i <;> fin_cases j <;> simp

theorem neg_one_ne [Finite F] (h : Odd (Nat.card F)) : (1 : SL(2, F)) ≠ -1 := by
  intro e
  exact one_ne_neg h (congrArg (fun S : SL(2, F) => S 0 0) e)

/-- `|H|` times the order of the kernel is `|SL₂(F_q)|`. -/
theorem card_H [Finite F] :
    Nat.card ((ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)).comp SpecialLinearGroup.toGL).ker *
      Nat.card (H F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) := by
  have h := ((ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)).comp
    SpecialLinearGroup.toGL).ker.card_mul_index
  rw [Subgroup.index_ker] at h
  rw [H, h]
  refine Linear.SylowOfSL2.cardSL2.trans ?_
  ring

theorem card_H_odd [Finite F] (h : Odd (Nat.card F)) :
    2 * Nat.card (H F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) := by
  rw [← card_H]
  congr 1
  have e : ((((ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)).comp
      SpecialLinearGroup.toGL).ker : Subgroup SL(2, F)) : Set SL(2, F)) = {1, -1} :=
    Set.ext fun S => ker_sl S
  rw [← SetLike.coe_sort_coe, e, Nat.card_coe_set_eq, Set.ncard_pair (neg_one_ne h)]

/-- In characteristic two `I = -I`, and `SL₂(F) → PGL₂(F)` is injective. -/
theorem ker_even [Finite F] (h : Even (Nat.card F)) :
    ((ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(2, F)).comp SpecialLinearGroup.toGL).ker = ⊥ := by
  have h2 : (1 : F) = -1 := by
    have := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card] at h
    have h2 := FiniteField.even_card_iff_char_two.2 (Nat.even_iff.1 h)
    have : CharP F 2 := h2 ▸ ringChar.charP F
    exact (CharTwo.neg_eq 1).symm
  refine (Subgroup.eq_bot_iff_forall _).2 fun S hS => ?_
  rcases (ker_sl S).1 hS with e | e
  · exact e
  · rw [e]
    ext i j
    fin_cases i <;> fin_cases j
    · exact h2.symm
    · exact neg_zero
    · exact neg_zero
    · exact h2.symm

theorem card_H_even [Finite F] (h : Even (Nat.card F)) :
    Nat.card (H F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) := by
  rw [← card_H, ker_even h, Subgroup.card_bot, one_mul]

/-- Source: grp.linear.psl2-two-transitive.proof-translations-and-an-inversion. -/
theorem translationsAndAnInversion (F : Type*) [Field F] [DecidableEq F] :
    TwoTransitive (H F) (OnePoint F) ∧
    (Finite F →
      (Even (Nat.card F) → H F = ⊤ ∧ ∀ T T' : Triple F, ∃! h : H F, h • T = T') ∧
      (Odd (Nat.card F) → Nat.card (orbitRel.Quotient (H F) (Triple F)) = 2 ∧
        ∀ T : Triple F, Nat.card (orbit (H F) T) =
          (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) / 2)) := by
  refine ⟨two_transitive_translations, fun _ => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have h : H F = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [card_H_even hq, card_pgl])
    exact ⟨h, sharp_of_top h⟩
  · have hH := card_H_odd (F := F) hq
    have horb : ∀ T : Triple F, Nat.card (orbit (H F) T) = Nat.card (H F) := card_orbit (H F)
    constructor
    · -- all orbits have `|H|` elements
      have : Finite (OnePoint F) := inferInstanceAs (Finite (Option F))
      have := Fintype.ofFinite (orbitRel.Quotient (H F) (Triple F))
      have h := Nat.card_congr (selfEquivSigmaOrbits (H F) (Triple F))
      rw [Nat.card_sigma, Finset.sum_congr rfl fun ω _ => horb ω.out, Finset.sum_const, card_triple,
        ← hH, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
      exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h).symm
    · intro T
      rw [horb]
      exact half ((mul_comm _ _).trans hH)

end Arche.Lessons.CertFour.LinIwasawa.Transitivity
