import Mathlib
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Simple
import Arche.Lessons.Linear.EulerRotation
import Arche.Lessons.CertFour.LinBasics.RegularAction

/-! Witnesses for false claims on linear groups (batch B13). -/

namespace Arche.Lessons.Sol.L4.B13

open Matrix
open scoped MatrixGroups commutatorElement

set_option maxRecDepth 20000
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2000000

/-! ### SL₂(F₅) and S₅ -/

private theorem sl_invol :
    ∀ g : SL(2,ZMod 5), g * g = 1 → g ≠ 1 → g = -1 := by
  have h : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
      a * a + b * c = 1 → a * b + b * d = 0 → c * a + d * c = 0 → c * b + d * d = 1 →
      ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) → a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1 := by
    decide
  intro g hg hne
  have e (i j : Fin 2) := congrArg (fun T : SL(2,ZMod 5) => T.val i j) hg
  have hd := g.2
  rw [det_fin_two] at hd
  have r := h (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) hd
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 0)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 1)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 0)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 1)
    (fun ⟨h1, h2, h3, h4⟩ => hne (by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]))
  obtain ⟨h1, h2, h3, h4⟩ := r
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

private theorem sl_neg_one :
    (-1 : SL(2,ZMod 5)) ≠ 1 ∧ (-1 : SL(2,ZMod 5)) * (-1) = 1 := by
  constructor
  · intro h
    have := congrArg (fun T : SL(2,ZMod 5) => T.val 0 0) h
    revert this
    simp [Matrix.SpecialLinearGroup.coe_neg]
    decide
  · simp

/-- grp.linear.false-sl2-f5-is-s5.witness -/
theorem slTwoFiveNotS5 :
    (∀ g : SL(2,ZMod 5), orderOf g = 2 ↔ g = -1) ∧
    (-1 : SL(2,ZMod 5)) ∈ Subgroup.center (SL(2,ZMod 5)) ∧
    {g : Equiv.Perm (Fin 5) | orderOf g = 2}.ncard = 25 ∧
    Subgroup.center (Equiv.Perm (Fin 5)) = ⊥ ∧
    (∃ f : SL(2,ZMod 5) →* alternatingGroup (Fin 5), Function.Surjective f) ∧
    (∃ f : alternatingGroup (Fin 5) →* Equiv.Perm (Fin 5), Function.Injective f) ∧
    Nat.card (SL(2,ZMod 5)) = 120 ∧ Nat.card (Equiv.Perm (Fin 5)) = 120 ∧
    ¬ Nonempty (SL(2,ZMod 5) ≃* Equiv.Perm (Fin 5)) ∧
    ¬ Nonempty (SL(2,ZMod 5) ≃* alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) ∧
    ¬ Nonempty (Equiv.Perm (Fin 5) ≃* alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) := by
  have ord : ∀ g : SL(2,ZMod 5), orderOf g = 2 ↔ g = -1 := by
    intro g
    rw [orderOf_eq_prime_iff, pow_two]
    constructor
    · rintro ⟨h1, h2⟩; exact sl_invol g h1 h2
    · rintro rfl; exact ⟨sl_neg_one.2, sl_neg_one.1⟩
  have s5 : {g : Equiv.Perm (Fin 5) | orderOf g = 2}.ncard = 25 := by
    have e : {g : Equiv.Perm (Fin 5) | orderOf g = 2} =
        ↑(Finset.univ.filter (fun g : Equiv.Perm (Fin 5) => g * g = 1 ∧ g ≠ 1)) := by
      ext g
      simp [orderOf_eq_prime_iff, pow_two]
    rw [e, Set.ncard_coe_finset]
    decide
  have zc : Subgroup.center (Equiv.Perm (Fin 5)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    have key : ∀ g : Equiv.Perm (Fin 5),
        (∀ i j : Fin 5, Equiv.swap i j * g = g * Equiv.swap i j) → g = 1 := by decide
    exact key g (fun i j => Subgroup.mem_center_iff.mp hg _)
  have surj : ∃ f : SL(2,ZMod 5) →* alternatingGroup (Fin 5), Function.Surjective f := by
    obtain ⟨e⟩ := Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Simple.five
    exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' _),
      e.surjective.comp (QuotientGroup.mk'_surjective _)⟩
  have c5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have csl : Nat.card (SL(2,ZMod 5)) = 120 := by
    rw [Nat.card_eq_fintype_card]; decide
  have zc2 : ∃ z : alternatingGroup (Fin 5) × Multiplicative (ZMod 2),
      z ≠ 1 ∧ ∀ x, x * z = z * x := by
    refine ⟨(1, Multiplicative.ofAdd 1), ?_, fun x => ?_⟩
    · intro h
      exact absurd (congrArg Prod.snd h) (by decide)
    · exact Prod.ext (by simp) (mul_comm _ _)
  refine ⟨ord, ?_, s5, zc, surj, ⟨(alternatingGroup (Fin 5)).subtype, Subtype.val_injective⟩,
    csl, c5, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro g
    rw [mul_neg, neg_mul, mul_one, one_mul]
  · rintro ⟨e⟩
    have : {g : Equiv.Perm (Fin 5) | orderOf g = 2} ⊆ {e (-1)} := by
      intro g hg
      have : orderOf (e.symm g) = 2 := by rw [MulEquiv.orderOf_eq]; exact hg
      rw [ord] at this
      rw [Set.mem_singleton_iff, ← this, e.apply_symm_apply]
    have := Set.ncard_le_ncard this
    rw [s5, Set.ncard_singleton] at this
    omega
  · rintro ⟨e⟩
    have key : ∃ a b : alternatingGroup (Fin 5) × Multiplicative (ZMod 2),
        a * a = 1 ∧ a ≠ 1 ∧ b * b = 1 ∧ b ≠ 1 ∧ a ≠ b := by
      refine ⟨(1, Multiplicative.ofAdd 1),
        (⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
          rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, 1), ?_, ?_, ?_, ?_, ?_⟩
      · exact Prod.ext (by simp) (by decide)
      · intro h; exact absurd (congrArg Prod.snd h) (by decide)
      · refine Prod.ext (Subtype.ext ?_) (by simp)
        show (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) * (Equiv.swap 0 1 * Equiv.swap 2 3) = 1
        decide
      · intro h
        have := congrArg (fun p => (p.1 : Equiv.Perm (Fin 5))) h
        revert this
        show Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3 = 1 → False
        decide
      · intro h; exact absurd (congrArg Prod.snd h) (by decide)
    obtain ⟨a, b, ha, ha1, hb, hb1, hab⟩ := key
    have inv : ∀ x : alternatingGroup (Fin 5) × Multiplicative (ZMod 2),
        x * x = 1 → x ≠ 1 → e.symm x = -1 := by
      intro x hx hx1
      apply sl_invol
      · rw [← map_mul, hx, map_one]
      · intro h
        exact hx1 (e.symm.injective (h.trans (map_one e.symm).symm))
    exact hab (e.symm.injective ((inv a ha ha1).trans (inv b hb hb1).symm))
  · rintro ⟨e⟩
    obtain ⟨z, hz, hc⟩ := zc2
    have : e.symm z ∈ Subgroup.center (Equiv.Perm (Fin 5)) := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact hc _
    rw [zc, Subgroup.mem_bot] at this
    exact hz (by rw [← e.apply_symm_apply z, this, map_one])

/-! ### S₄ with A = S₃ -/

private abbrev S4 := Equiv.Perm (Fin 4)

private def V4 : Subgroup S4 where
  carrier := {g | g * g = 1 ∧ Equiv.Perm.sign g = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a b : S4, a * a = 1 → Equiv.Perm.sign a = 1 → b * b = 1 →
        Equiv.Perm.sign b = 1 → (a * b) * (a * b) = 1 ∧ Equiv.Perm.sign (a * b) = 1 := by decide
    exact key a b ha.1 ha.2 hb.1 hb.2
  inv_mem' := by
    intro a ha
    have : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha.1
    rw [this]; exact ha

private instance : DecidablePred (· ∈ V4) := fun g =>
  inferInstanceAs (Decidable (g * g = 1 ∧ Equiv.Perm.sign g = 1))

private abbrev A3 : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

private instance : DecidablePred (· ∈ A3) := fun g =>
  inferInstanceAs (Decidable (g (3 : Fin 4) = 3))

/-- grp.linear.false-solvable-version-without-perfect.witness -/
theorem solvableWithoutPerfect :
    MulAction.IsPreprimitive S4 (Fin 4) ∧
    (∀ g : S4, (∀ x : Fin 4, g • x = x) → g = 1) ∧
    Group.IsSolvable A3 ∧
    Nonempty (Equiv.Perm (Fin 3) ≃* A3) ∧
    (∃ B : Subgroup S4, B ≤ A3 ∧ Nat.card B = 3 ∧ (∀ a ∈ A3, ∀ b ∈ B, a * b * a⁻¹ ∈ B) ∧
      (∀ a ∈ A3, ∀ b ∈ A3, ⁅a, b⁆ ∈ B) ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a)) ∧
    (∀ i j : Fin 4, ∃ g h : S4, h ∈ A3 ∧ g * h * g⁻¹ = Equiv.swap i j) ∧
    Subgroup.closure {x : S4 | ∃ g h : S4, h ∈ A3 ∧ x = g * h * g⁻¹} = ⊤ ∧
    V4.Normal ∧ ¬ V4 ≤ ⊥ ∧ ¬ commutator S4 ≤ V4 ∧
    commutator S4 = alternatingGroup (Fin 4) ∧
    V4 ⊓ A3 = ⊥ ∧
    (∀ [V4.Normal], Nonempty (S4 ⧸ V4 ≃* Equiv.Perm (Fin 3)) ∧
      Group.IsSolvable (S4 ⧸ V4) ∧ ¬ ∀ a b : S4 ⧸ V4, a * b = b * a) ∧
    ¬ (∀ (G : Type) [Group G] (X : Type) [MulAction G X] [MulAction.IsPreprimitive G X]
        (x : X) (A : Subgroup G), A ≤ MulAction.stabilizer G x →
        (A.subgroupOf (MulAction.stabilizer G x)).Normal → Group.IsSolvable A →
        Subgroup.closure {y : G | ∃ g h : G, h ∈ A ∧ y = g * h * g⁻¹} = ⊤ →
        ∀ N : Subgroup G, N.Normal →
          N ≤ (MulAction.toPermHom G X).ker ∨ commutator G ≤ N) := by
  have prim : MulAction.IsPreprimitive S4 (Fin 4) := by
    have : MulAction.IsMultiplyPretransitive S4 (Fin 4) 2 :=
      Equiv.Perm.isMultiplyPretransitive (Fin 4) 2
    exact MulAction.isPreprimitive_of_is_two_pretransitive this
  have ker : ∀ g : S4, (∀ x : Fin 4, g • x = x) → g = 1 := fun g h => Equiv.ext h
  have solv : Group.IsSolvable A3 := by
    have key : ∀ a b c d : A3, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 1 := by decide +kernel
    refine ⟨⟨2, ?_⟩⟩
    rw [eq_bot_iff, derivedSeries_succ, derivedSeries_one, Subgroup.commutator_le]
    intro x hx y hy
    have c : ∀ z : A3, z ∈ commutator A3 → z ∈ commutatorSet A3 := by
      intro z hz
      have set : ∀ a b c d : A3, ∃ e f : A3, ⁅a, b⁆ * ⁅c, d⁆ = ⁅e, f⁆ := by decide +kernel
      rw [commutator_eq_closure] at hz
      refine Subgroup.closure_induction (p := fun z _ => z ∈ commutatorSet A3)
        (fun _ h => h) ⟨1, 1, by simp⟩ ?_ ?_ hz
      · rintro u v _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        obtain ⟨e, f, h⟩ := set a b c d
        exact ⟨e, f, h.symm⟩
      · rintro u _ ⟨a, b, rfl⟩
        exact ⟨b, a, (commutatorElement_inv a b).symm⟩
    obtain ⟨a, b, rfl⟩ := c x hx
    obtain ⟨c', d, rfl⟩ := c y hy
    rw [Subgroup.mem_bot]
    exact key a b c' d
  have s3 : Nonempty (Equiv.Perm (Fin 3) ≃* A3) := by
    let f : Equiv.Perm (Fin 3) →* S4 := Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb
    have mem : ∀ s, f s ∈ A3 := by
      intro s
      show f s 3 = 3
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨i, hi⟩
      exact absurd hi (Fin.castSucc_lt_last i).ne
    let f' := f.codRestrict A3 mem
    have inj : Function.Injective f' := fun a b h =>
      Equiv.Perm.viaEmbeddingHom_injective Fin.castSuccEmb (congrArg Subtype.val h)
    have card : Fintype.card (Equiv.Perm (Fin 3)) = Fintype.card A3 := by decide
    exact ⟨MulEquiv.ofBijective f'
      ((Fintype.bijective_iff_injective_and_card f').mpr ⟨inj, card⟩)⟩
  have ser : ∃ B : Subgroup S4, B ≤ A3 ∧ Nat.card B = 3 ∧
      (∀ a ∈ A3, ∀ b ∈ B, a * b * a⁻¹ ∈ B) ∧
      (∀ a ∈ A3, ∀ b ∈ A3, ⁅a, b⁆ ∈ B) ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) := by
    refine ⟨alternatingGroup (Fin 4) ⊓ A3, inf_le_right, ?_, ?_, ?_, ?_⟩
    · have e : ∀ g : S4, g ∈ alternatingGroup (Fin 4) ⊓ A3 ↔ (Equiv.Perm.sign g = 1 ∧ g 3 = 3) :=
        fun g => Iff.rfl
      rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
      decide
    · intro a ha b hb
      refine ⟨?_, A3.mul_mem (A3.mul_mem ha hb.2) (A3.inv_mem ha)⟩
      have : Equiv.Perm.sign b = 1 := hb.1
      show Equiv.Perm.sign (a * b * a⁻¹) = 1
      rw [map_mul, map_mul, map_inv, this, mul_one, mul_inv_cancel]
    · intro a ha b hb
      refine ⟨?_, ?_⟩
      · show Equiv.Perm.sign ⁅a, b⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
      · rw [commutatorElement_def]
        exact A3.mul_mem (A3.mul_mem (A3.mul_mem ha hb) (A3.inv_mem ha)) (A3.inv_mem hb)
    · have key : ∀ a b : S4, Equiv.Perm.sign a = 1 → a 3 = 3 → Equiv.Perm.sign b = 1 → b 3 = 3 →
          a * b = b * a := by decide
      intro a ha b hb
      exact key a b ha.1 ha.2 hb.1 hb.2
  have sw : ∀ i j : Fin 4, ∃ g h : S4, h ∈ A3 ∧ g * h * g⁻¹ = Equiv.swap i j := by
    have key : ∀ i j : Fin 4, ∃ g h : S4, h 3 = 3 ∧ g * h * g⁻¹ = Equiv.swap i j := by decide
    exact key
  have gen : Subgroup.closure {x : S4 | ∃ g h : S4, h ∈ A3 ∧ x = g * h * g⁻¹} = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro x ⟨i, j, -, rfl⟩
    obtain ⟨g, h, hh, e⟩ := sw i j
    exact Subgroup.subset_closure ⟨g, h, hh, e.symm⟩
  have vn : V4.Normal := by
    refine ⟨fun a ha g => ?_⟩
    have key : ∀ a g : S4, a * a = 1 → (g * a * g⁻¹) * (g * a * g⁻¹) = 1 := by decide
    refine ⟨key a g ha.1, ?_⟩
    rw [map_mul, map_mul, map_inv, ha.2, mul_one, mul_inv_cancel]
  have v1 : ¬ V4 ≤ ⊥ := by
    intro h
    have m : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∈ V4 := by decide
    have := h m
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)
  have com : commutator S4 = alternatingGroup (Fin 4) := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      show Equiv.Perm.sign ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    · intro g hg
      have key : ∀ g : S4, Equiv.Perm.sign g = 1 → ∃ a b : S4, ⁅a, b⁆ = g := by decide
      obtain ⟨a, b, rfl⟩ := key g hg
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have v2 : ¬ commutator S4 ≤ V4 := by
    intro h
    have m : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ∈ commutator S4 := by
      rw [com]; show Equiv.Perm.sign _ = 1; decide
    exact absurd (h m) (by decide)
  have va : V4 ⊓ A3 = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have key : ∀ g : S4, g * g = 1 → Equiv.Perm.sign g = 1 → g 3 = 3 → g = 1 := by decide
    exact Subgroup.mem_bot.mpr (key g hg.1.1 hg.1.2 hg.2)
  refine ⟨prim, ker, solv, s3, ser, sw, gen, vn, v1, v2, com, va, ?_, ?_⟩
  · intro _
    let p : A3 →* S4 ⧸ V4 := (QuotientGroup.mk' V4).comp A3.subtype
    have inj : Function.Injective p := by
      rw [injective_iff_map_eq_one]
      intro a ha
      have m : (a : S4) ∈ V4 ⊓ A3 := ⟨(QuotientGroup.eq_one_iff _).mp ha, a.2⟩
      rw [va, Subgroup.mem_bot] at m
      exact Subtype.ext m
    have surj : Function.Surjective p := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V4 q
      have key : ∀ g : S4, ∃ a : S4, a 3 = 3 ∧ (a⁻¹ * g) * (a⁻¹ * g) = 1 ∧
          Equiv.Perm.sign (a⁻¹ * g) = 1 := by decide
      obtain ⟨a, h3, h1, h2⟩ := key g
      exact ⟨⟨a, h3⟩, QuotientGroup.eq.mpr ⟨h1, h2⟩⟩
    let e := MulEquiv.ofBijective p ⟨inj, surj⟩
    obtain ⟨t⟩ := s3
    refine ⟨⟨e.symm.trans t.symm⟩, ?_, ?_⟩
    · have := solv
      exact Group.isSolvable_of_surjective surj
    · intro h
      have nc : ∃ a b : A3, a * b ≠ b * a := by decide
      obtain ⟨a, b, hab⟩ := nc
      exact hab (inj (by rw [map_mul, map_mul]; exact h _ _))
  · intro h
    have nrm : (A3.subgroupOf (MulAction.stabilizer S4 (3 : Fin 4))).Normal := by
      rw [Subgroup.subgroupOf_self]; infer_instance
    have := prim
    rcases h S4 (Fin 4) (3 : Fin 4) A3 le_rfl nrm solv gen V4 vn with h1 | h2
    · apply v1
      intro g hg
      have := h1 hg
      rw [MonoidHom.mem_ker] at this
      exact Subgroup.mem_bot.mpr (ker g (fun x => Equiv.congr_fun this x))
    · exact v2 h2

/-! ### Special orthogonal matrices -/

private abbrev J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
private abbrev J4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- grp.linear.false-special-orthogonal-matrices-fix-a-vector.witness -/
theorem minusIdentity :
    (∀ n : ℕ, Even n →
      (-1 : Matrix (Fin n) (Fin n) ℝ) ∈ specialOrthogonalGroup (Fin n) ℝ ∧
      ∀ x : Fin n → ℝ, (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = x → x = 0) ∧
    (J ∈ specialOrthogonalGroup (Fin 2) ℝ ∧ (∀ x : Fin 2 → ℝ, J *ᵥ x = ![-(x 1), x 0]) ∧
      ∀ x : Fin 2 → ℝ, J *ᵥ x = x → x = 0) ∧
    (J4 ∈ specialOrthogonalGroup (Fin 4) ℝ ∧ J4 ≠ 1 ∧ J4 ≠ -1 ∧
      ∀ x : Fin 4 → ℝ, J4 *ᵥ x = x → x = 0) ∧
    (∀ n : ℕ, ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ,
      Aᵀ * (A - 1) = (1 - A)ᵀ ∧ (A - 1).det = (-1) ^ n * (A - 1).det) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ x ≠ 0, A *ᵥ x = x) ↔ Odd n)) ∧
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ x ≠ 0, A *ᵥ x = x) := by
  have neg := fun (n : ℕ) (hn : Even n) =>
    Arche.Lessons.Linear.EulerRotation.negIdentity (n := n) hn
  have equiv : ∀ n : ℕ, 1 ≤ n →
      ((∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ x ≠ 0, A *ᵥ x = x) ↔ Odd n) := by
    intro n hn
    constructor
    · intro h
      rw [← Nat.not_even_iff_odd]
      intro he
      obtain ⟨x, hx, e⟩ := h _ (neg n he).1
      exact hx ((neg n he).2 x e)
    · intro ho A hA
      obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.mp hA
      exact (Arche.Lessons.Linear.EulerRotation.fixedVectors A h1).1 ho h2
  refine ⟨neg, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, equiv, ?_⟩
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [J, det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x
    ext i
    fin_cases i <;> simp [J, mulVec, dotProduct, Fin.sum_univ_two]
  · intro x hx
    have a := congrFun hx 0
    have b := congrFun hx 1
    simp [J, mulVec, dotProduct, Fin.sum_univ_two] at a b
    ext i
    fin_cases i <;> simp <;> linarith
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]
    · simp [J4, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [J4] at this
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [J4] at this
  · intro x hx
    have a := congrFun hx 0
    have b := congrFun hx 1
    have c := congrFun hx 2
    have d := congrFun hx 3
    simp [J4, mulVec, dotProduct, Fin.sum_univ_four] at a b c d
    ext i
    fin_cases i <;> simp <;> linarith
  · intro n A hA
    obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.mp hA
    have h := (mem_orthogonalGroup_iff' _ _).mp h1
    have e : Aᵀ * (A - 1) = (1 - A)ᵀ := by
      rw [mul_sub, mul_one, transpose_sub, transpose_one]
      congr 1
    refine ⟨e, ?_⟩
    have := congrArg det e
    rw [det_mul, det_transpose, det_transpose, h2, one_mul] at this
    rw [show (1 : Matrix (Fin n) (Fin n) ℝ) - A = -(A - 1) by rw [neg_sub], det_neg,
      Fintype.card_fin] at this
    exact this
  · intro h
    obtain ⟨x, hx, e⟩ := h 2 (by norm_num) _ (neg 2 even_two).1
    exact hx ((neg 2 even_two).2 x e)

/-! ### Subspaces and binomial coefficients -/

private theorem mem_coord (F : Type*) [Field F] (n : ℕ) (s : Finset (Fin n)) (i : Fin n) :
    (Pi.single i 1 : Fin n → F) ∈ Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' s)
      ↔ i ∈ s := by
  constructor
  · intro h
    by_contra hi
    have : Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' s) ≤
        LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin n => F) i) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have : i ≠ j := fun e => hi (e ▸ hj)
      simp [this]
    have := this h
    simp at this
  · exact fun h => Submodule.subset_span ⟨i, h, rfl⟩

/-- grp.linear.false-subspaces-counted-by-binomials.witness -/
theorem subspacesNotBinomial :
    Nat.card {W : Submodule (ZMod 2) (Fin 2 → ZMod 2) // Module.finrank (ZMod 2) W = 1} = 3 ∧
    (∀ W : Submodule (ZMod 2) (Fin 2 → ZMod 2), Module.finrank (ZMod 2) W = 1 ↔
      W = Submodule.span (ZMod 2) {![1, 0]} ∨ W = Submodule.span (ZMod 2) {![0, 1]} ∨
      W = Submodule.span (ZMod 2) {![1, 1]}) ∧
    Nat.choose 2 1 = 2 ∧
    (∀ s : Finset (Fin 2), Submodule.span (ZMod 2) {![1, 1]} ≠
      Submodule.span (ZMod 2) ((fun j => (Pi.single j 1 : Fin 2 → ZMod 2)) '' s)) ∧
    (∀ (F : Type) [Field F] (n k : ℕ),
      {W : Submodule F (Fin n → F) | ∃ s : Finset (Fin n), s.card = k ∧
        W = Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' s)}.ncard = n.choose k) ∧
    ¬ (∀ (F : Type) [Field F] [Finite F] (n k : ℕ),
      Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} = n.choose k) := by
  have card : Nat.card {W : Submodule (ZMod 2) (Fin 2 → ZMod 2) //
      Module.finrank (ZMod 2) W = 1} = 3 := by
    rw [Nat.card_congr (Projectivization.equivSubmodule (ZMod 2) (Fin 2 → ZMod 2)).symm,
      Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod]
  have one (v : Fin 2 → ZMod 2) (hv : v ≠ 0) :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 := finrank_span_singleton hv
  have ne (v w : Fin 2 → ZMod 2) (h : ∀ c : ZMod 2, c • w ≠ v) :
      Submodule.span (ZMod 2) {v} ≠ Submodule.span (ZMod 2) {w} := by
    intro e
    have : v ∈ Submodule.span (ZMod 2) {w} := e ▸ Submodule.mem_span_singleton_self v
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact h c hc
  have list : ∀ W : Submodule (ZMod 2) (Fin 2 → ZMod 2), Module.finrank (ZMod 2) W = 1 ↔
      W = Submodule.span (ZMod 2) {![1, 0]} ∨ W = Submodule.span (ZMod 2) {![0, 1]} ∨
      W = Submodule.span (ZMod 2) {![1, 1]} := by
    intro W
    constructor
    · intro h
      have nz : W ≠ ⊥ := by
        rintro rfl
        rw [finrank_bot] at h
        exact zero_ne_one h
      obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp nz
      have e : Submodule.span (ZMod 2) {v} = W :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
          (by rw [one v hv0, h])
      have key : ∀ v : Fin 2 → ZMod 2, v ≠ 0 → v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
        decide
      rw [← e]
      rcases key v hv0 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      all_goals exact one _ (by decide)
  refine ⟨card, list, by decide, ?_, ?_, ?_⟩
  · intro s e
    have mem (i : Fin 2) (hi : i ∈ s) :
        (Pi.single i 1 : Fin 2 → ZMod 2) ∈ Submodule.span (ZMod 2) {![1, 1]} := by
      rw [e]; exact (mem_coord _ _ s i).mpr hi
    have no : ∀ i : Fin 2, ∀ c : ZMod 2, c • ![1, 1] ≠ (Pi.single i 1 : Fin 2 → ZMod 2) := by decide
    have se : s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem i hi)
      exact no i c hc
    rw [se, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
      Submodule.span_singleton_eq_bot] at e
    exact absurd e (by decide)
  · intro F _ n k
    let f : Finset (Fin n) → Submodule F (Fin n → F) := fun s =>
      Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' s)
    have inj : Function.Injective f := by
      intro s t h
      ext i
      rw [← mem_coord F n s i, ← mem_coord F n t i]
      show _ ∈ f s ↔ _ ∈ f t
      rw [h]
    have img : {W : Submodule F (Fin n → F) | ∃ s : Finset (Fin n), s.card = k ∧
        W = Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' s)} =
        f '' ((Finset.univ.powersetCard k : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
      ext W
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, f]
      exact exists_congr fun s => and_congr_right fun _ => eq_comm
    rw [img, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro h
    have := h (ZMod 2) 2 1
    rw [card] at this
    exact absurd this (by decide)

/-! ### The Sylow 2-subgroup of SL₂(F₃) -/

private abbrev G3 := SL(2,ZMod 3)

private theorem card_G3 : Nat.card G3 = 24 := by
  rw [Nat.card_eq_fintype_card]; decide

private def Q : Subgroup G3 where
  carrier := {g | g ^ 4 = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a b : G3, a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel
    exact key a b ha hb
  inv_mem' := by
    intro a (ha : a ^ 4 = 1)
    show a⁻¹ ^ 4 = 1
    rw [inv_pow, ha, inv_one]

private instance : DecidablePred (· ∈ Q) := fun g =>
  inferInstanceAs (Decidable (g ^ 4 = 1))

private theorem card_Q : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

private theorem sylow_eq (P : Sylow 2 G3) : (P : Subgroup G3) = Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, card_G3]
    have : Nat.factorization 24 2 = 3 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [this]; norm_num
  have le : (P : Subgroup G3) ≤ Q := by
    intro g hg
    have h8 : g ^ 8 = 1 := by
      have : (⟨g, hg⟩ : (P : Subgroup G3)) ^ Nat.card P = 1 := pow_card_eq_one'
      rw [c] at this
      exact congrArg Subtype.val this
    have key : ∀ g : G3, g ^ 8 = 1 → g ^ 4 = 1 := by decide +kernel
    exact key g h8
  exact Subgroup.eq_of_le_of_card_ge le (by rw [card_Q]; exact c.symm.le)

private def mI : G3 := ⟨!![0, -1; 1, 0], by rw [det_fin_two]; decide⟩
private def mJ : G3 := ⟨!![1, 1; 1, -1], by rw [det_fin_two]; decide⟩

private def quat : QuaternionGroup 2 → G3
  | .a i => mI ^ i.val
  | .xa i => mJ * mI ^ i.val

/-- grp.linear.false-sylow-2-of-sl2-dihedral.witness -/
theorem sylowNotDihedral :
    (∃! H : Subgroup (SL(2,ZMod 3)), ∃ P : Sylow 2 (SL(2,ZMod 3)), (P : Subgroup _) = H) ∧
    (∀ P : Sylow 2 (SL(2,ZMod 3)), Nat.card P = 8 ∧ Nonempty (QuaternionGroup 2 ≃* P) ∧
      ¬ Nonempty (P ≃* DihedralGroup 4) ∧ ∀ n, ¬ Nonempty (P ≃* DihedralGroup n)) ∧
    (∀ g : QuaternionGroup 2, orderOf g = 2 ↔ g = QuaternionGroup.a 2) ∧
    (QuaternionGroup.a 2 : QuaternionGroup 2) ∈ Subgroup.center (QuaternionGroup 2) ∧
    (∀ i : ZMod 4, orderOf (DihedralGroup.sr i : DihedralGroup 4) = 2) ∧
    ¬ (∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) →
      ∀ P : Sylow 2 (SL(2,F)), ∃ n, Nonempty (P ≃* DihedralGroup n)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have q8 : Nonempty (QuaternionGroup 2 ≃* Q) := by
    have mem : ∀ x, quat x ∈ Q := by
      have key : ∀ x, quat x ^ 4 = 1 := by decide +kernel
      exact key
    have mul : ∀ x y, quat (x * y) = quat x * quat y := by decide +kernel
    let f : QuaternionGroup 2 →* Q :=
      MonoidHom.mk' (fun x => ⟨quat x, mem x⟩) (fun x y => Subtype.ext (mul x y))
    have inj : Function.Injective f := by
      have key : Function.Injective quat := by
        unfold Function.Injective; decide +kernel
      exact fun a b h => key (congrArg Subtype.val h)
    have card : Fintype.card (QuaternionGroup 2) = Fintype.card Q := by
      rw [← Nat.card_eq_fintype_card (α := Q), card_Q, QuaternionGroup.card]
    exact ⟨MulEquiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, card⟩)⟩
  have invol : ∀ a b : Q, a * a = 1 → a ≠ 1 → b * b = 1 → b ≠ 1 → a = b := by
    have key : ∀ g : G3, g * g = 1 → g ≠ 1 → g = mI * mI := by decide +kernel
    intro a b ha ha1 hb hb1
    have h : ∀ x : Q, x * x = 1 → x ≠ 1 → (x : G3) = mI * mI := fun x hx hx1 =>
      key _ (congrArg Subtype.val hx) (fun e => hx1 (Subtype.ext e))
    exact Subtype.ext ((h a ha ha1).trans (h b hb hb1).symm)
  have sr : ∀ i : ZMod 4, orderOf (DihedralGroup.sr i : DihedralGroup 4) = 2 :=
    fun i => DihedralGroup.orderOf_sr i
  have nd : ∀ P : Sylow 2 G3, ∀ n, ¬ Nonempty (P ≃* DihedralGroup n) := by
    rintro P n ⟨e⟩
    have e' : Q ≃* DihedralGroup n := (MulEquiv.subgroupCongr (sylow_eq P)).symm.trans e
    have c : Nat.card (DihedralGroup n) = 8 := by rw [← Nat.card_congr e'.toEquiv, card_Q]
    rw [DihedralGroup.nat_card] at c
    obtain rfl : n = 4 := by omega
    have h : ∀ i : ZMod 4, e'.symm (.sr i) * e'.symm (.sr i) = 1 ∧ e'.symm (.sr i) ≠ 1 := by
      intro i
      constructor
      · rw [← map_mul, DihedralGroup.sr_mul_self, map_one]
      · intro h
        have : (DihedralGroup.sr i : DihedralGroup 4) = 1 :=
          e'.symm.injective (h.trans (map_one e'.symm).symm)
        have o := sr i
        rw [this, orderOf_one] at o
        omega
    have := e'.symm.injective (invol _ _ (h 0).1 (h 0).2 (h 1).1 (h 1).2)
    exact absurd (DihedralGroup.sr.inj this) (by decide)
  have ex : Nonempty (Sylow 2 G3) := inferInstance
  refine ⟨?_, ?_, ?_, ?_, sr, ?_⟩
  · obtain ⟨P⟩ := ex
    refine ⟨Q, ⟨P, sylow_eq P⟩, ?_⟩
    rintro H ⟨P', rfl⟩
    exact sylow_eq P'
  · intro P
    refine ⟨?_, ?_, nd P 4, nd P⟩
    · rw [← card_Q]
      exact Nat.card_congr (MulEquiv.subgroupCongr (sylow_eq P)).toEquiv
    · obtain ⟨e⟩ := q8
      exact ⟨e.trans (MulEquiv.subgroupCongr (sylow_eq P)).symm⟩
  · have key : ∀ g : QuaternionGroup 2, (g * g = 1 ∧ g ≠ 1) ↔ g = QuaternionGroup.a 2 := by decide
    intro g
    rw [orderOf_eq_prime_iff, pow_two]
    exact key g
  · rw [Subgroup.mem_center_iff]
    have key : ∀ g : QuaternionGroup 2, g * QuaternionGroup.a 2 = QuaternionGroup.a 2 * g := by
      decide
    exact key
  · intro h
    obtain ⟨P⟩ := ex
    obtain ⟨n, hn⟩ := h (ZMod 3) (by decide) P
    exact nd P n hn

/-! ### Three fixed lines -/

private theorem three_lines {F : Type*} [Field F] (g : Matrix (Fin 2) (Fin 2) F)
    (u v w : Fin 2 → F) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : ∀ c : F, v ≠ c • u) (huw : ∀ c : F, w ≠ c • u) (hvw : ∀ c : F, w ≠ c • v)
    (gu : ∃ c : F, g *ᵥ u = c • u) (gv : ∃ c : F, g *ᵥ v = c • v)
    (gw : ∃ c : F, g *ᵥ w = c • w) : ∃ a : F, g = a • 1 := by
  have li : LinearIndependent F ![u, v] :=
    (LinearIndependent.pair_iff' hu).mpr (fun c h => huv c h.symm)
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have hb : ⇑b = ![u, v] := coe_basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have rep := b.sum_repr w
  rw [Fin.sum_univ_two, hb] at rep
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at rep
  set α := b.repr w 0
  set β := b.repr w 1
  have α0 : α ≠ 0 := by
    intro h; rw [h, zero_smul, zero_add] at rep; exact hvw β rep.symm
  have β0 : β ≠ 0 := by
    intro h; rw [h, zero_smul, add_zero] at rep; exact huw α rep.symm
  obtain ⟨l, hl⟩ := gu
  obtain ⟨m, hm⟩ := gv
  obtain ⟨k, hk⟩ := gw
  have eq : (α * l - k * α) • u + (β * m - k * β) • v = 0 := by
    have : g *ᵥ w = k • (α • u + β • v) := by rw [hk, rep]
    rw [← rep, mulVec_add, mulVec_smul, mulVec_smul, hl, hm, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul] at this
    rw [sub_smul, sub_smul, sub_add_sub_comm, this, sub_self]
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.mp li _ _ eq
  have lk : l = k := by
    have : α * (l - k) = 0 := by rw [← e1]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left α0)
  have mk : m = k := by
    have : β * (m - k) = 0 := by rw [← e2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left β0)
  refine ⟨k, ?_⟩
  apply Matrix.toLin'.injective
  apply b.ext
  intro i
  rw [hb]
  fin_cases i <;> simp [Matrix.toLin'_apply, hl, hm, lk, mk, smul_mulVec]

/-- grp.linear.false-three-fixed-lines-means-identity-matrix.witness -/
theorem threeFixedLines :
    ((-1 : GL (Fin 2) (ZMod 3)) ≠ 1 ∧
      Nat.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) = 4 ∧
      ∀ v : Fin 2 → ZMod 3, ∃ c : ZMod 3, (-1 : GL (Fin 2) (ZMod 3)).val *ᵥ v = c • v) ∧
    (∀ (F : Type*) [Field F] (a : Fˣ), a ≠ 1 →
      ∃ g : GL (Fin 2) F, g.val = (a : F) • 1 ∧ g ≠ 1 ∧ ∀ v : Fin 2 → F, ∃ c : F, g.val *ᵥ v = c • v) ∧
    (∀ (F : Type*) [Field F] (u v w : Fin 2 → F), u ≠ 0 → v ≠ 0 → w ≠ 0 →
      (∀ c : F, v ≠ c • u) → (∀ c : F, w ≠ c • u) → (∀ c : F, w ≠ c • v) →
      ∀ g : GL (Fin 2) F,
        ((∃ c : F, g.val *ᵥ u = c • u) ∧ (∃ c : F, g.val *ᵥ v = c • v) ∧
          (∃ c : F, g.val *ᵥ w = c • w)) ↔ ∃ a : Fˣ, g.val = (a : F) • 1) ∧
    (∀ (F : Type*) [Field F], (∀ a : Fˣ, a = 1) ↔ Nat.card F = 2) ∧
    ¬ (∀ (F : Type) [Field F] (g : GL (Fin 2) F) (u v w : Fin 2 → F), u ≠ 0 → v ≠ 0 → w ≠ 0 →
      (∀ c : F, v ≠ c • u) → (∀ c : F, w ≠ c • u) → (∀ c : F, w ≠ c • v) →
      (∃ c : F, g.val *ᵥ u = c • u) → (∃ c : F, g.val *ᵥ v = c • v) →
      (∃ c : F, g.val *ᵥ w = c • w) → g = 1) := by
  have neg1 : (-1 : GL (Fin 2) (ZMod 3)) ≠ 1 := by
    intro h
    have := congrArg (fun T : GL (Fin 2) (ZMod 3) => T.val 0 0) h
    revert this
    simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, one_apply_eq]
    decide
  have fix : ∀ v : Fin 2 → ZMod 3, ∃ c : ZMod 3,
      (-1 : GL (Fin 2) (ZMod 3)).val *ᵥ v = c • v :=
    fun v => ⟨-1, by rw [Units.val_neg, Units.val_one, neg_mulVec, one_mulVec, neg_one_smul]⟩
  refine ⟨⟨neg1, ?_, fix⟩, ?_, ?_, ?_, ?_⟩
  · rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod]
  · intro F _ a ha
    refine ⟨Units.map (Matrix.scalar (Fin 2)).toMonoidHom a, ?_, ?_, fun v => ⟨a, ?_⟩⟩
    · simp [smul_one_eq_diagonal]
    · intro h
      have := congrArg (fun T : GL (Fin 2) F => T.val 0 0) h
      simp at this
      exact ha this
    · have : (Units.map (Matrix.scalar (Fin 2)).toMonoidHom a).val = (a : F) • 1 := by
        simp [smul_one_eq_diagonal]
      rw [this, smul_mulVec, one_mulVec]
  · intro F _ u v w hu hv hw huv huw hvw g
    constructor
    · rintro ⟨gu, gv, gw⟩
      obtain ⟨a, ha⟩ := three_lines g.val u v w hu hv hw huv huw hvw gu gv gw
      have a0 : a ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ha
        have := g.mul_inv
        rw [ha, zero_mul] at this
        exact zero_ne_one this
      exact ⟨Units.mk0 a a0, ha⟩
    · rintro ⟨a, ha⟩
      have h (x : Fin 2 → F) : ∃ c : F, g.val *ᵥ x = c • x :=
        ⟨a, by rw [ha, smul_mulVec, one_mulVec]⟩
      exact ⟨h u, h v, h w⟩
  · intro F _
    constructor
    · intro h
      have two : ∀ x : F, x = 0 ∨ x = 1 := by
        intro x
        by_cases hx : x = 0
        · exact Or.inl hx
        · exact Or.inr (congrArg Units.val (h (Units.mk0 x hx)))
      rw [Nat.card_eq_two_iff]
      refine ⟨0, 1, zero_ne_one, ?_⟩
      ext x
      simpa using two x
    · intro h a
      have : Finite F := Nat.finite_of_card_ne_zero (by omega)
      have c : Nat.card Fˣ = 1 := by rw [Nat.card_units, h]
      have := (Nat.card_eq_one_iff_unique.mp c).1
      exact Subsingleton.elim _ _
  · intro h
    refine neg1 (h (ZMod 3) (-1) ![1, 0] ![0, 1] ![1, 1] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fix _) (fix _) (fix _))

/-! ### Pairs of distinct non-zero vectors -/

private theorem carry_bases {F : Type*} [Field F] (v w v' w' : Fin 2 → F)
    (h : (Matrix.of ![v, w]).det ≠ 0) (h' : (Matrix.of ![v', w']).det ≠ 0) :
    ∃ g : GL (Fin 2) F, g.val *ᵥ v = v' ∧ g.val *ᵥ w = w' := by
  let M : Matrix (Fin 2) (Fin 2) F := (Matrix.of ![v, w])ᵀ
  let M' : Matrix (Fin 2) (Fin 2) F := (Matrix.of ![v', w'])ᵀ
  have hM : IsUnit M.det := by rw [det_transpose]; exact h.isUnit
  have hM' : M'.det ≠ 0 := by rw [det_transpose]; exact h'
  have d : (M' * M⁻¹).det ≠ 0 := by
    rw [det_mul, det_nonsing_inv]
    refine mul_ne_zero hM' ?_
    rw [Ring.inverse_eq_inv']
    exact inv_ne_zero hM.ne_zero
  have key : M' * M⁻¹ * M = M' := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  have c0 : M *ᵥ Pi.single 0 1 = v := by
    ext i; rw [mulVec_single_one]; rfl
  have c1 : M *ᵥ Pi.single 1 1 = w := by
    ext i; rw [mulVec_single_one]; rfl
  have c0' : M' *ᵥ Pi.single 0 1 = v' := by
    ext i; rw [mulVec_single_one]; rfl
  have c1' : M' *ᵥ Pi.single 1 1 = w' := by
    ext i; rw [mulVec_single_one]; rfl
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ d, ?_, ?_⟩
  · show (M' * M⁻¹) *ᵥ v = v'
    rw [← c0, mulVec_mulVec, key, c0']
  · show (M' * M⁻¹) *ᵥ w = w'
    rw [← c1, mulVec_mulVec, key, c1']

/-- grp.linear.false-transitive-on-pairs-of-vectors.witness -/
theorem pairsNotTransitive :
    (∀ g : GL (Fin 2) (ZMod 3),
      ¬ (g.val *ᵥ ![1, 0] = ![1, 0] ∧ g.val *ᵥ ((2 : ZMod 3) • ![1, 0]) = ![0, 1])) ∧
    ((![1, 0] : Fin 2 → ZMod 3) ≠ 0 ∧ (2 : ZMod 3) • (![1, 0] : Fin 2 → ZMod 3) ≠ 0 ∧
      (![1, 0] : Fin 2 → ZMod 3) ≠ (2 : ZMod 3) • ![1, 0]) ∧
    (∀ v w : Fin 2 → ZMod 3, v ≠ 0 → w ≠ 0 → v ≠ w →
      w = (2 : ZMod 3) • v ∨ (Matrix.of ![v, w]).det ≠ 0) ∧
    (∀ v v' : Fin 2 → ZMod 3, v ≠ 0 → v' ≠ 0 → ∃ g : GL (Fin 2) (ZMod 3),
      g.val *ᵥ v = v' ∧ g.val *ᵥ ((2 : ZMod 3) • v) = (2 : ZMod 3) • v') ∧
    (∀ v w v' w' : Fin 2 → ZMod 3, (Matrix.of ![v, w]).det ≠ 0 → (Matrix.of ![v', w']).det ≠ 0 →
      ∃ g : GL (Fin 2) (ZMod 3), g.val *ᵥ v = v' ∧ g.val *ᵥ w = w') ∧
    (∀ (n : ℕ) (v w v' w' : Fin n → ZMod 2), v ≠ 0 → w ≠ 0 → v ≠ w → v' ≠ 0 → w' ≠ 0 → v' ≠ w' →
      ∃ g : GL (Fin n) (ZMod 2), g.val *ᵥ v = v' ∧ g.val *ᵥ w = w') ∧
    (∀ n : ℕ, 3 ≤ n → ∃ t t' : Fin 3 → (Fin n → ZMod 2),
      (∀ i, t i ≠ 0) ∧ (∀ i, t' i ≠ 0) ∧ Function.Injective t ∧ Function.Injective t' ∧
      ¬ ∃ g : GL (Fin n) (ZMod 2), ∀ i, g.val *ᵥ t i = t' i) ∧
    (∀ t t' : Fin 3 → (Fin 2 → ZMod 2), (∀ i, t i ≠ 0) → (∀ i, t' i ≠ 0) →
      Function.Injective t → Function.Injective t' →
      ∃ g : GL (Fin 2) (ZMod 2), ∀ i, g.val *ᵥ t i = t' i) ∧
    ¬ (∀ (F : Type) [Field F] (n : ℕ) (v w v' w' : Fin n → F), v ≠ 0 → w ≠ 0 → v ≠ w →
      v' ≠ 0 → w' ≠ 0 → v' ≠ w' → ∃ g : GL (Fin n) F, g.val *ᵥ v = v' ∧ g.val *ᵥ w = w') := by
  have no : ∀ g : GL (Fin 2) (ZMod 3),
      ¬ (g.val *ᵥ ![1, 0] = ![1, 0] ∧ g.val *ᵥ ((2 : ZMod 3) • ![1, 0]) = ![0, 1]) := by
    rintro g ⟨h1, h2⟩
    rw [mulVec_smul, h1] at h2
    exact absurd h2 (by decide)
  have dich : ∀ v w : Fin 2 → ZMod 3, v ≠ 0 → w ≠ 0 → v ≠ w →
      w = (2 : ZMod 3) • v ∨ (Matrix.of ![v, w]).det ≠ 0 := by
    have key : ∀ v w : Fin 2 → ZMod 3, v ≠ 0 → w ≠ 0 → v ≠ w →
        w = (2 : ZMod 3) • v ∨ v 0 * w 1 - v 1 * w 0 ≠ 0 := by decide
    intro v w a b c
    rw [det_fin_two]
    exact key v w a b c
  have dep : ∀ v v' : Fin 2 → ZMod 3, v ≠ 0 → v' ≠ 0 → ∃ g : GL (Fin 2) (ZMod 3),
      g.val *ᵥ v = v' ∧ g.val *ᵥ ((2 : ZMod 3) • v) = (2 : ZMod 3) • v' := by
    intro v v' hv hv'
    have ext : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ x : Fin 2 → ZMod 3, v 0 * x 1 - v 1 * x 0 ≠ 0 := by
      decide
    obtain ⟨x, hx⟩ := ext v hv
    obtain ⟨x', hx'⟩ := ext v' hv'
    obtain ⟨g, h, -⟩ := carry_bases v x v' x' (by rw [det_fin_two]; exact hx)
      (by rw [det_fin_two]; exact hx')
    exact ⟨g, h, by rw [mulVec_smul, h]⟩
  have two : ∀ (n : ℕ) (v w v' w' : Fin n → ZMod 2), v ≠ 0 → w ≠ 0 → v ≠ w → v' ≠ 0 → w' ≠ 0 →
      v' ≠ w' → ∃ g : GL (Fin n) (ZMod 2), g.val *ᵥ v = v' ∧ g.val *ᵥ w = w' := by
    intro n v w v' w' hv hw hvw hv' hw' hvw'
    have li : ∀ v w : Fin n → ZMod 2, v ≠ 0 → w ≠ 0 → v ≠ w → LinearIndependent (ZMod 2) ![v, w] := by
      intro v w hv hw hvw
      refine (LinearIndependent.pair_iff' hv).mpr (fun c h => ?_)
      have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases key c with rfl | rfl
      · rw [zero_smul] at h; exact hw h.symm
      · rw [one_smul] at h; exact hvw h
    have hn : 2 ≤ n := by
      have := (li v w hv hw hvw).fintype_card_le_finrank
      simpa using this
    have r := ((Arche.Lessons.CertFour.LinBasics.RegularAction.regular (ZMod 2) n).2.1 2 hn)
    obtain ⟨g, hg⟩ := r.2.2.2 ⟨![v, w], li v w hv hw hvw⟩ ⟨![v', w'], li v' w' hv' hw' hvw'⟩
    have e (j : Fin 2) : g.val *ᵥ ![v, w] j = ![v', w'] j := by
      have h := r.1 g ⟨![v, w], li v w hv hw hvw⟩ j
      rw [hg] at h
      exact h.symm
    exact ⟨g, e 0, e 1⟩
  have three : ∀ n : ℕ, 3 ≤ n → ∃ t t' : Fin 3 → (Fin n → ZMod 2),
      (∀ i, t i ≠ 0) ∧ (∀ i, t' i ≠ 0) ∧ Function.Injective t ∧ Function.Injective t' ∧
      ¬ ∃ g : GL (Fin n) (ZMod 2), ∀ i, g.val *ᵥ t i = t' i := by
    intro n hn
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let a : Fin n → ZMod 2 := Pi.single i0 1
    let b : Fin n → ZMod 2 := Pi.single i1 1
    let c : Fin n → ZMod 2 := Pi.single i2 1
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    have h02 : i0 ≠ i2 := by simp [i0, i2]
    have h12 : i1 ≠ i2 := by simp [i1, i2]
    have a0 : a i0 = 1 := by simp [a]
    have a1 : a i1 = 0 := by simp [a, h01.symm]
    have a2 : a i2 = 0 := by simp [a, h02.symm]
    have b0 : b i0 = 0 := by simp [b, h01]
    have b1 : b i1 = 1 := by simp [b]
    have b2 : b i2 = 0 := by simp [b, h12.symm]
    have c0 : c i0 = 0 := by simp [c, h02]
    have c1 : c i1 = 0 := by simp [c, h12]
    have c2 : c i2 = 1 := by simp [c]
    have ne {x y : Fin n → ZMod 2} (i : Fin n) (h : x i ≠ y i) : x ≠ y := fun e => h (e ▸ rfl)
    have inj3 (x y z : Fin n → ZMod 2) (p : x ≠ y) (q : x ≠ z) (r : y ≠ z) :
        Function.Injective ![x, y, z] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h p
        | exact absurd h.symm p
        | exact absurd h q
        | exact absurd h.symm q
        | exact absurd h r
        | exact absurd h.symm r
    refine ⟨![a, b, a + b], ![a, b, c], ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ne i0 (by simp [a0])
      · exact ne i1 (by simp [b1])
      · exact ne i0 (by simp [a0, b0])
    · intro i
      fin_cases i
      · exact ne i0 (by simp [a0])
      · exact ne i1 (by simp [b1])
      · exact ne i2 (by simp [c2])
    · exact inj3 _ _ _ (ne i0 (by simp [a0, b0])) (ne i1 (by simp [a1, b1]))
        (ne i0 (by simp [a0, b0]))
    · exact inj3 _ _ _ (ne i0 (by simp [a0, b0])) (ne i0 (by simp [a0, c0]))
        (ne i1 (by simp [b1, c1]))
    · rintro ⟨g, h⟩
      have p : g.val *ᵥ a = a := h 0
      have q : g.val *ᵥ b = b := h 1
      have r : g.val *ᵥ (a + b) = c := h 2
      rw [mulVec_add, p, q] at r
      have := congrFun r i2
      rw [Pi.add_apply, a2, b2, c2, add_zero] at this
      exact zero_ne_one this
  have six : ∀ t t' : Fin 3 → (Fin 2 → ZMod 2), (∀ i, t i ≠ 0) → (∀ i, t' i ≠ 0) →
      Function.Injective t → Function.Injective t' →
      ∃ g : GL (Fin 2) (ZMod 2), ∀ i, g.val *ᵥ t i = t' i := by
    intro t t' h h' inj inj'
    have d : ∀ v w : Fin 2 → ZMod 2, v ≠ 0 → w ≠ 0 → v ≠ w → v 0 * w 1 - v 1 * w 0 ≠ 0 := by
      decide
    have s : ∀ v w u : Fin 2 → ZMod 2, v ≠ 0 → w ≠ 0 → u ≠ 0 → v ≠ w → v ≠ u → w ≠ u →
        u = v + w := by decide
    have n01 : t 0 ≠ t 1 := fun e => absurd (inj e) (by decide)
    have n02 : t 0 ≠ t 2 := fun e => absurd (inj e) (by decide)
    have n12 : t 1 ≠ t 2 := fun e => absurd (inj e) (by decide)
    have m01 : t' 0 ≠ t' 1 := fun e => absurd (inj' e) (by decide)
    have m02 : t' 0 ≠ t' 2 := fun e => absurd (inj' e) (by decide)
    have m12 : t' 1 ≠ t' 2 := fun e => absurd (inj' e) (by decide)
    obtain ⟨g, p, q⟩ := carry_bases (t 0) (t 1) (t' 0) (t' 1)
      (by rw [det_fin_two]; exact d _ _ (h 0) (h 1) n01)
      (by rw [det_fin_two]; exact d _ _ (h' 0) (h' 1) m01)
    refine ⟨g, fun i => ?_⟩
    fin_cases i
    · exact p
    · exact q
    · show g.val *ᵥ t 2 = t' 2
      rw [s _ _ _ (h 0) (h 1) (h 2) n01 n02 n12, s _ _ _ (h' 0) (h' 1) (h' 2) m01 m02 m12,
        mulVec_add, p, q]
  refine ⟨no, ⟨by decide, by decide, by decide⟩, dich, dep, fun v w v' w' => carry_bases v w v' w',
    two, three, six, ?_⟩
  intro h
  obtain ⟨g, p, q⟩ := h (ZMod 3) 2 ![1, 0] ((2 : ZMod 3) • ![1, 0]) ![1, 0] ![0, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact no g ⟨p, q⟩

/-! ### Transvections in SL₂ -/

private def E {R : Type*} [CommRing R] (c : R) : SL(2,R) :=
  ⟨!![1, c; 0, 1], by simp [det_fin_two]⟩

private theorem not_conj_real : ¬ IsConj (E (1 : ℝ)) (E (-1)) := by
  intro h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [mul_inv_eq_iff_eq_mul] at hg
  have hg' : g.val * !![1, 1; 0, 1] = !![1, -1; 0, 1] * g.val := congrArg Subtype.val hg
  have a := congrFun (congrFun hg' 0) 0
  have b := congrFun (congrFun hg' 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b
  have d : g.val.det = 1 := g.2
  rw [det_fin_two, a] at d
  have : g.val 1 1 = - g.val 0 0 := by linarith
  rw [this] at d
  nlinarith [sq_nonneg (g.val 0 0)]

/-- grp.linear.false-transvections-conjugate-in-sl2.witness -/
theorem transvectionsNotConjugate :
    (∀ x : Fin 2 → ZMod 3,
      (E (1 : ZMod 3)).val *ᵥ x = x + x 1 • ![1, 0] ∧
      (E (-1 : ZMod 3)).val *ᵥ x = x + (-(x 1)) • ![1, 0]) ∧
    (∀ a : (ZMod 3)ˣ, (a : ZMod 3) ^ 2 = 1) ∧ ¬ IsSquare (-1 : ZMod 3) ∧
    ¬ IsConj (E (1 : ZMod 3)) (E (-1)) ∧
    (∀ g : SL(2,ZMod 3), g * E 1 = E 1 * g ↔
      (g.val 0 0 = 1 ∨ g.val 0 0 = -1) ∧ g.val 1 0 = 0 ∧ g.val 1 1 = g.val 0 0) ∧
    Nat.card {g : SL(2,ZMod 3) // g * E 1 = E 1 * g} = 6 ∧
    Nat.card {h : SL(2,ZMod 3) // IsConj (E 1) h} = 4 ∧
    Nat.card (SL(2,ZMod 3)) = 24 ∧
    Nat.card {g : SL(2,ZMod 3) // ∃ u f : Fin 2 → ZMod 3, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧
      ∀ x, g.val *ᵥ x = x + (f ⬝ᵥ x) • u} = 8 ∧
    ¬ IsConj (E (1 : ℝ)) (E (-1)) ∧ ¬ IsSquare (-1 : ℝ) ∧
    (∀ (F : Type*) [Field F] (δ : F), δ ≠ 0 →
      !![δ⁻¹, 0; 0, 1] * !![1, δ; 0, 1] = !![1, 1; 0, 1] * !![δ⁻¹, 0; 0, 1]) ∧
    ¬ (∀ (F : Type) [Field F] (g h : SL(2,F)),
      (∃ u f : Fin 2 → F, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∀ x, g.val *ᵥ x = x + (f ⬝ᵥ x) • u) →
      (∃ u f : Fin 2 → F, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∀ x, h.val *ᵥ x = x + (f ⬝ᵥ x) • u) →
      IsConj g h) := by
  have act : ∀ x : Fin 2 → ZMod 3,
      (E (1 : ZMod 3)).val *ᵥ x = x + x 1 • ![1, 0] ∧
      (E (-1 : ZMod 3)).val *ᵥ x = x + (-(x 1)) • ![1, 0] := by
    intro x
    constructor <;> ext i <;> fin_cases i <;> simp [E, mulVec, dotProduct, Fin.sum_univ_two]
  have nc : ¬ IsConj (E (1 : ZMod 3)) (E (-1)) := by
    rw [isConj_iff]
    have key : ∀ g : SL(2,ZMod 3), g * E 1 * g⁻¹ ≠ E (-1) := by decide +kernel
    rintro ⟨g, h⟩
    exact key g h
  have cen : ∀ g : SL(2,ZMod 3), g * E 1 = E 1 * g ↔
      (g.val 0 0 = 1 ∨ g.val 0 0 = -1) ∧ g.val 1 0 = 0 ∧ g.val 1 1 = g.val 0 0 := by
    decide +kernel
  have c6 : Nat.card {g : SL(2,ZMod 3) // g * E 1 = E 1 * g} = 6 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have c4 : Nat.card {h : SL(2,ZMod 3) // IsConj (E 1) h} = 4 := by
    have e : ∀ h : SL(2,ZMod 3), IsConj (E 1) h ↔ ∃ g : SL(2,ZMod 3), g * E 1 * g⁻¹ = h :=
      fun h => isConj_iff
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide +kernel
  have c8 : Nat.card {g : SL(2,ZMod 3) // ∃ u f : Fin 2 → ZMod 3, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧
      ∀ x, g.val *ᵥ x = x + (f ⬝ᵥ x) • u} = 8 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have isT (F : Type) [Field F] (c : F) (hc : c ≠ 0) :
      ∃ u f : Fin 2 → F, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∀ x, (E c).val *ᵥ x = x + (f ⬝ᵥ x) • u := by
    refine ⟨![1, 0], ![0, c], ?_, ?_, ?_, fun x => ?_⟩
    · intro h; exact one_ne_zero (congrFun h 0)
    · intro h; exact hc (congrFun h 1)
    · simp [dotProduct, Fin.sum_univ_two]
    · ext i
      fin_cases i <;> simp [E, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨act, by decide, ?_, nc, cen, c6, c4, ?_, c8, not_conj_real, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    revert hr
    revert r
    decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  · intro F _ δ hδ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hδ]
  · intro h
    exact nc (h (ZMod 3) _ _ (isT _ 1 one_ne_zero) (isT _ (-1) (by decide)))

end Arche.Lessons.Sol.L4.B13
