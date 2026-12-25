import Arche.Lessons.First.W2Sequences.Short
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The groups that can stand at the empty places of four exact sequences of abelian groups. -/

namespace Arche.Lessons.First.W2Sequences.Missing

open Function Ends Short

section Transport

variable {A B B' C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B'] [AddCommGroup C]

/-- An isomorphic group can stand in the middle as well. -/
theorem transport {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C} (h : ShortExact f g) (e : B' ≃+ B) :
    ∃ (f' : A →ₗ[ℤ] B') (g' : B' →ₗ[ℤ] C), ShortExact f' g' := by
  let e' : B' ≃ₗ[ℤ] B := e.toIntLinearEquiv
  refine ⟨e'.symm.toLinearMap ∘ₗ f, g ∘ₗ e'.toLinearMap, (exact_left _).mpr ?_,
    Submodule.ext fun x => ?_, (exact_right _).mpr ?_⟩
  · exact e'.symm.injective.comp ((exact_left f).mp h.1)
  · change (∃ a, e'.symm (f a) = x) ↔ g (e' x) = 0
    rw [h.2.1.mem_iff]
    exact exists_congr fun a => e'.symm_apply_eq
  · exact ((exact_right g).mp h.2.2).comp e'.surjective

/-- Two surjective maps with the same kernel have isomorphic targets: both are the quotient by it. -/
theorem same_cokernel (p : B →ₗ[ℤ] A) (q : B →ₗ[ℤ] C) (hp : Surjective p) (hq : Surjective q)
    (h : LinearMap.ker p = LinearMap.ker q) : Nonempty (A ≃+ C) :=
  ⟨((p.quotKerEquivOfSurjective hp).symm.trans ((Submodule.quotEquivOfEq _ _ h).trans
    (q.quotKerEquivOfSurjective hq))).toAddEquiv⟩

/-- Two injective maps with the same image have isomorphic sources. -/
theorem same_kernel (i : A →ₗ[ℤ] B) (j : C →ₗ[ℤ] B) (hi : Injective i) (hj : Injective j)
    (h : LinearMap.range i = LinearMap.range j) : Nonempty (A ≃+ C) :=
  ⟨((LinearEquiv.ofInjective i hi).trans ((LinearEquiv.ofEq _ _ h).trans
    (LinearEquiv.ofInjective j hj).symm)).toAddEquiv⟩

end Transport

/-- Step 1: in (a) both groups are isomorphic to `ℤ/4`, and `ℤ/4` can stand at both places. The
kernel `{0,3,6,9}` is the image of the map `1 ↦ 3`, and the image `{0,4,8}` is the kernel of the
remainder modulo `4`. -/
theorem part_a (K L : Type*) [AddCommGroup K] [AddCommGroup L] :
    (∃ (i : K →ₗ[ℤ] ZMod 12) (p : ZMod 12 →ₗ[ℤ] L), ExactAt (fromZero ℤ K) i ∧
      ExactAt i (mul 12 8) ∧ ExactAt (mul 12 8) p ∧ ExactAt p (toZero ℤ L)) ↔
    Nonempty (K ≃+ ZMod 4) ∧ Nonempty (L ≃+ ZMod 4) := by
  obtain ⟨h0, h1, h2, h3⟩ := exact_eight
  constructor
  · rintro ⟨i, p, e0, e1, e2, e3⟩
    exact ⟨same_kernel i three ((exact_left _).mp e0) ((exact_left _).mp h0) (e1.trans h1.symm),
      same_cokernel p rem4 ((exact_right _).mp e3) ((exact_right _).mp h3) (e2.symm.trans h2)⟩
  · rintro ⟨⟨a⟩, ⟨c⟩⟩
    let a' : K ≃ₗ[ℤ] ZMod 4 := a.toIntLinearEquiv
    let c' : ZMod 4 ≃ₗ[ℤ] L := c.symm.toIntLinearEquiv
    refine ⟨three ∘ₗ a'.toLinearMap, c'.toLinearMap ∘ₗ rem4, (exact_left _).mpr ?_, ?_, ?_,
      (exact_right _).mpr ?_⟩
    · exact ((exact_left _).mp h0).comp a'.injective
    · exact (LinearMap.range_comp_of_range_eq_top three a'.range).trans h1
    · exact h2.trans (LinearMap.ker_comp_of_ker_eq_bot rem4 c'.ker).symm
    · exact c'.surjective.comp ((exact_right _).mp h3)

/-- Step 2: in (b) the group is isomorphic to the cokernel `ℤ/6ℤ`. -/
theorem part_b (G : Type*) [AddCommGroup G] :
    (∃ p : ℤ →ₗ[ℤ] G, ShortExact (times 6) p) ↔ Nonempty (G ≃+ ZMod 6) := by
  have h : ShortExact (times 6) (residue 6) := exact_times 6 (by norm_num)
  constructor
  · rintro ⟨p, e⟩
    exact same_cokernel p (residue 6) ((exact_right _).mp e.2.2) ((exact_right _).mp h.2.2)
      (e.2.1.symm.trans h.2.1)
  · rintro ⟨c⟩
    let c' : ZMod 6 ≃ₗ[ℤ] G := c.symm.toIntLinearEquiv
    exact ⟨c'.toLinearMap ∘ₗ residue 6, h.1,
      h.2.1.trans (LinearMap.ker_comp_of_ker_eq_bot _ c'.ker).symm,
      (exact_right _).mpr (c'.surjective.comp ((exact_right _).mp h.2.2))⟩

/-- `ℤ/3 → ℤ/15`, `1 ↦ 5`: its image is the subgroup of order `3`. -/
def five : ZMod 3 →ₗ[ℤ] ZMod 15 :=
  (AddMonoidHom.mk' (fun x : ZMod 3 => ((5 * x.val : ℕ) : ZMod 15)) (by decide)).toIntLinearMap

/-- `ℤ/15 → ℤ/5`, the remainder. -/
def rem5 : ZMod 15 →ₗ[ℤ] ZMod 5 :=
  (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5)).toAddMonoidHom.toIntLinearMap

theorem exact_fifteen : ShortExact five rem5 :=
  ⟨(exact_left _).mpr (by decide), Submodule.ext (by
    change ∀ x, (∃ y, five y = x) ↔ rem5 x = 0
    decide), (exact_right _).mpr (by decide)⟩

/-- Step 3: in (c) the group has `15` elements and is cyclic. -/
theorem fifteen {B : Type*} [AddCommGroup B] (f : ZMod 3 →ₗ[ℤ] B) (g : B →ₗ[ℤ] ZMod 5)
    (h : ShortExact f g) : Nat.card B = 15 ∧ ∃ x : B, addOrderOf x = 15 := by
  obtain ⟨fin, card⟩ := (counting f g h).2 inferInstance inferInstance
  rw [Nat.card_zmod, Nat.card_zmod] at card
  refine ⟨card, ?_⟩
  -- `a` has order `3`
  have ha : addOrderOf (f 1) = 3 :=
    (addOrderOf_injective f.toAddMonoidHom ((exact_left f).mp h.1) 1).trans (ZMod.addOrderOf_one 3)
  -- the order of `b` divides `15` and is a multiple of `5`
  obtain ⟨b, hb⟩ := (exact_right g).mp h.2.2 1
  have d15 : addOrderOf b ∣ 15 := by
    have := addOrderOf_dvd_natCard b
    rwa [card] at this
  have d5 : 5 ∣ addOrderOf b := by
    have := addOrderOf_map_dvd g.toAddMonoidHom b
    rwa [show g.toAddMonoidHom b = 1 from hb, ZMod.addOrderOf_one] at this
  -- an element of order `5`, namely `b` or `3b`
  obtain ⟨b', hb'⟩ : ∃ b' : B, addOrderOf b' = 5 := by
    obtain ⟨c, hc⟩ := d5
    have c3 : c ∣ 3 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 5) (hc ▸ d15)
    rcases (Nat.dvd_prime Nat.prime_three).mp c3 with rfl | rfl
    · exact ⟨b, hc⟩
    · refine ⟨3 • b, ?_⟩
      rw [addOrderOf_nsmul, hc]
      norm_num
  -- the order of `a + b'` is `15`
  have key : ∀ k : ℕ, k • (f 1 + b') = 0 → 15 ∣ k := by
    intro k hk
    rw [smul_add] at hk
    have e : k • f 1 = -(k • b') := eq_neg_of_add_eq_zero_left hk
    have t3 : 3 • (k • f 1) = 0 := by
      rw [smul_comm, addOrderOf_dvd_iff_nsmul_eq_zero.mp ha.dvd, smul_zero]
    have t5 : 5 • (k • f 1) = 0 := by
      rw [e, smul_neg, smul_comm, addOrderOf_dvd_iff_nsmul_eq_zero.mp hb'.dvd, smul_zero, neg_zero]
    have z : k • f 1 = 0 := by
      calc k • f 1 = 2 • (3 • (k • f 1)) - 5 • (k • f 1) := by abel
        _ = 0 := by rw [t3, t5, smul_zero, sub_zero]
    have z' : k • b' = 0 := by rwa [z, zero_add] at hk
    have k3 : 3 ∣ k := ha ▸ addOrderOf_dvd_of_nsmul_eq_zero z
    have k5 : 5 ∣ k := hb' ▸ addOrderOf_dvd_of_nsmul_eq_zero z'
    omega
  refine ⟨f 1 + b', Nat.dvd_antisymm ?_ (key _ (addOrderOf_nsmul_eq_zero _))⟩
  have := addOrderOf_dvd_natCard (f 1 + b')
  rwa [card] at this

/-- A group with `n` elements, one of which has order `n`, is `ℤ/n`. -/
theorem cyclic {B : Type*} [AddCommGroup B] {n : ℕ} (hn : n ≠ 0) (card : Nat.card B = n) (x : B)
    (hx : addOrderOf x = n) : Nonempty (B ≃+ ZMod n) := by
  have : Finite B := Nat.finite_of_card_ne_zero (card ▸ hn)
  have : IsAddCyclic B := isAddCyclic_of_addOrderOf_eq_card x (hx.trans card.symm)
  subst card
  exact ⟨(zmodAddCyclicAddEquiv this).symm⟩

theorem part_c (B : Type*) [AddCommGroup B] :
    (∃ (f : ZMod 3 →ₗ[ℤ] B) (g : B →ₗ[ℤ] ZMod 5), ShortExact f g) ↔ Nonempty (B ≃+ ZMod 15) := by
  constructor
  · rintro ⟨f, g, h⟩
    obtain ⟨card, x, hx⟩ := fifteen f g h
    exact cyclic (by norm_num) card x hx
  · rintro ⟨e⟩
    exact transport exact_fifteen e

/-- Step 4: a group with `4` elements is `ℤ/4` or `ℤ/2 ⊕ ℤ/2`. -/
theorem four {G : Type*} [AddCommGroup G] (card : Nat.card G = 4) :
    Nonempty (G ≃+ ZMod 4) ∨ Nonempty (G ≃+ ZMod 2 × ZMod 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_cases h : ∃ x : G, addOrderOf x = 4
  · obtain ⟨x, hx⟩ := h
    exact Or.inl (cyclic (by norm_num) card x hx)
  right
  -- otherwise `2x = 0` for all `x`
  have two0 : ∀ x : G, 2 • x = 0 := by
    intro x
    have d : addOrderOf x ∣ 2 ^ 2 := by
      have := addOrderOf_dvd_natCard x
      rwa [card] at this
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    have : k ≠ 2 := fun k2 => h ⟨x, by rw [e, k2]; norm_num⟩
    refine addOrderOf_dvd_iff_nsmul_eq_zero.mp ?_
    rw [e]
    exact pow_dvd_pow 2 (by omega : k ≤ 1)
  -- two different nonzero elements
  obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y : G, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
    have := Fintype.ofFinite G
    have c : 2 < (Finset.univ : Finset G).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨x, hx, hx0⟩ := Finset.exists_mem_ne (by omega : 1 < (Finset.univ : Finset G).card) 0
    classical
    obtain ⟨y, hy⟩ : ∃ y, y ∉ ({0, x} : Finset G) := by
      by_contra! all
      have := Finset.card_le_card (fun y _ => all y : (Finset.univ : Finset G) ⊆ {0, x})
      have := Finset.card_le_two (a := (0 : G)) (b := x)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact ⟨x, y, hx0, hy.1, Ne.symm hy.2⟩
  -- the homomorphism `(m, n) ↦ m x + n y`
  let l (x : G) : ZMod 2 →+ G := ZMod.lift 2 ⟨(zmultiplesHom G) x, (natCast_zsmul x 2).trans (two0 x)⟩
  have l1 : ∀ x, l x 1 = x := fun x => by
    have := ZMod.lift_coe 2 ⟨(zmultiplesHom G) x, (natCast_zsmul x 2).trans (two0 x)⟩ 1
    simpa [l] using this
  let F : ZMod 2 × ZMod 2 →+ G := (l x).coprod (l y)
  have F00 : F (0, 0) = 0 := map_zero F
  have F10 : F (1, 0) = x := by simp [F, l1]
  have F01 : F (0, 1) = y := by simp [F, l1]
  have F11 : F (1, 1) = x + y := by simp [F, l1]
  -- the elements `0, x, y, x + y` are different
  have inj : Injective F := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain rfl | rfl | rfl | rfl := (by decide : ∀ p : ZMod 2 × ZMod 2,
      p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1)) p
    · rfl
    · exact absurd (F10.symm.trans hp) hx
    · exact absurd (F01.symm.trans hp) hy
    · refine absurd ?_ hxy
      have s : x + y = 0 := F11.symm.trans hp
      have t : y + y = 0 := by rw [← two_nsmul]; exact two0 y
      exact add_right_cancel (s.trans t.symm)
  have bij : Bijective F := (Nat.bijective_iff_injective_and_card F).mpr
    ⟨inj, by rw [card, Nat.card_prod, Nat.card_zmod]⟩
  exact ⟨(AddEquiv.ofBijective F bij).symm⟩

theorem part_d (G : Type*) [AddCommGroup G] :
    (∃ (f : ZMod 2 →ₗ[ℤ] G) (g : G →ₗ[ℤ] ZMod 2), ShortExact f g) ↔
      Nonempty (G ≃+ ZMod 4) ∨ Nonempty (G ≃+ ZMod 2 × ZMod 2) := by
  constructor
  · rintro ⟨f, g, h⟩
    refine four ?_
    rw [((counting f g h).2 inferInstance inferInstance).2, Nat.card_zmod]
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact transport exact_four e
    · exact transport (exact_sum (ZMod 2) (ZMod 2)) e

/-- Certifies `x.mod.sequences.missing.solution`: for each of the four sequences, a group (a pair of
groups in (a)) can stand at the empty places exactly if it is isomorphic to one in the answer. -/
theorem missing :
    (∀ (K L : Type*) [AddCommGroup K] [AddCommGroup L],
      (∃ (i : K →ₗ[ℤ] ZMod 12) (p : ZMod 12 →ₗ[ℤ] L), ExactAt (fromZero ℤ K) i ∧
        ExactAt i (mul 12 8) ∧ ExactAt (mul 12 8) p ∧ ExactAt p (toZero ℤ L)) ↔
      Nonempty (K ≃+ ZMod 4) ∧ Nonempty (L ≃+ ZMod 4)) ∧
    (∀ (G : Type*) [AddCommGroup G],
      (∃ p : ℤ →ₗ[ℤ] G, ShortExact (times 6) p) ↔ Nonempty (G ≃+ ZMod 6)) ∧
    (∀ (G : Type*) [AddCommGroup G],
      (∃ (f : ZMod 3 →ₗ[ℤ] G) (g : G →ₗ[ℤ] ZMod 5), ShortExact f g) ↔
        Nonempty (G ≃+ ZMod 15)) ∧
    (∀ (G : Type*) [AddCommGroup G],
      (∃ (f : ZMod 2 →ₗ[ℤ] G) (g : G →ₗ[ℤ] ZMod 2), ShortExact f g) ↔
        Nonempty (G ≃+ ZMod 4) ∨ Nonempty (G ≃+ ZMod 2 × ZMod 2)) ∧
    IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) :=
  ⟨fun K L _ _ => part_a K L, fun G _ => part_b G, fun G _ => part_c G, fun G _ => part_d G,
    not_iso⟩

end Arche.Lessons.First.W2Sequences.Missing
