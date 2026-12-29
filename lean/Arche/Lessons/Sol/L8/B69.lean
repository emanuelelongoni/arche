import Mathlib

/-!
Worked solutions of the exercises `x.tech.define-the-smallest-such-object.15` and
`x.tech.distinguish-by-an-invariant.01` to `.08` (except `.04`).
-/

namespace Arche.Lessons.Sol.L8.B69

open Subgroup

/-! ### Smallest characteristic subgroup -/

theorem smallest_characteristic_general {G : Type*} [Group G] (S : Set G) :
    let K := closure {y : G | ∃ α : G ≃* G, ∃ x ∈ S, α x = y}
    K.Characteristic ∧ S ⊆ K ∧ ∀ L : Subgroup G, L.Characteristic → S ⊆ L → K ≤ L := by
  intro K
  refine ⟨?_, ?_, ?_⟩
  · refine characteristic_iff_map_le.mpr fun β => ?_
    rw [MonoidHom.map_closure, closure_le]
    rintro _ ⟨y, ⟨α, x, hx, rfl⟩, rfl⟩
    exact subset_closure ⟨α.trans β, x, hx, rfl⟩
  · exact fun x hx => subset_closure ⟨MulEquiv.refl G, x, hx, rfl⟩
  · intro L hL hS
    rw [closure_le]
    rintro _ ⟨α, x, hx, rfl⟩
    have h := (characteristic_iff_map_le.mp hL) α
    exact h ⟨x, hS hx, rfl⟩

open DihedralGroup in
def alphaFun : DihedralGroup 4 → DihedralGroup 4
  | r i => r i
  | sr i => sr (i - 1)

open DihedralGroup in
def alpha : DihedralGroup 4 ≃* DihedralGroup 4 where
  toFun := alphaFun
  invFun g := alphaFun (alphaFun (alphaFun g))
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

open DihedralGroup in
def V : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = sr 0 ∨ g = r 2 ∨ g = sr 2}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

open DihedralGroup in
/-- `x.tech.define-the-smallest-such-object.15.solution` -/
theorem smallest_characteristic :
    (∀ (G : Type*) [Group G] (S : Set G),
      let K := closure {y : G | ∃ α : G ≃* G, ∃ x ∈ S, α x = y}
      K.Characteristic ∧ S ⊆ K ∧ ∀ L : Subgroup G, L.Characteristic → S ⊆ L → K ≤ L) ∧
    (∃ α : DihedralGroup 4 ≃* DihedralGroup 4, α (r 1) = r 1 ∧ α (sr 0) = r 1 * sr 0) ∧
    (∀ K : Subgroup (DihedralGroup 4), K.Characteristic → sr 0 ∈ K → K = ⊤) ∧
    (normalClosure {(sr 0 : DihedralGroup 4)} : Set (DihedralGroup 4))
      = {1, sr 0, r 2, r 2 * sr 0} ∧
    Nat.card (normalClosure {(sr 0 : DihedralGroup 4)}) = 4 ∧
    ¬ (normalClosure {(sr 0 : DihedralGroup 4)}).Characteristic := by
  have hα : alpha (sr 0) = r 1 * sr 0 := by decide
  have e2 : (r 2 * sr 0 : DihedralGroup 4) = sr 2 := by decide
  have hVn : V.Normal := by
    constructor
    intro n hn g
    change n = 1 ∨ n = sr 0 ∨ n = r 2 ∨ n = sr 2 at hn
    change g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = sr 0 ∨ g * n * g⁻¹ = r 2 ∨ g * n * g⁻¹ = sr 2
    revert g
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  have hN : normalClosure {(sr 0 : DihedralGroup 4)} = V := by
    apply le_antisymm
    · exact normalClosure_le_normal (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))
    · intro g hg
      have h0 : (sr 0 : DihedralGroup 4) ∈ normalClosure {(sr 0 : DihedralGroup 4)} :=
        subset_normalClosure rfl
      have h1 := normalClosure_normal.conj_mem _ h0 (r 1)
      have h2 : (r 2 : DihedralGroup 4) ∈ normalClosure {(sr 0 : DihedralGroup 4)} := by
        have := mul_mem h0 h1
        have e : (sr 0 * (r 1 * sr 0 * (r 1)⁻¹) : DihedralGroup 4) = r 2 := by decide
        rwa [e] at this
      rcases hg with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact h0
      · exact h2
      · have := mul_mem h2 h0
        rwa [e2] at this
  have hset : (V : Set (DihedralGroup 4)) = {1, sr 0, r 2, r 2 * sr 0} := by
    rw [e2]; rfl
  refine ⟨fun G _ S => smallest_characteristic_general S, ⟨alpha, rfl, hα⟩, ?_, ?_, ?_, ?_⟩
  · intro K hK hs
    have h1 : r 1 * sr 0 ∈ K := by
      rw [← hα]
      exact (characteristic_iff_map_le.mp hK) alpha ⟨sr 0, hs, rfl⟩
    have hr : (r 1 : DihedralGroup 4) ∈ K := by
      have := mul_mem h1 (inv_mem hs)
      simpa using this
    have hrs : ∀ g : DihedralGroup 4, ∃ i : Fin 4,
        g = r 1 ^ (i : ℕ) ∨ g = sr 0 * r 1 ^ (i : ℕ) := by decide
    rw [eq_top_iff]
    intro g _
    obtain ⟨i, rfl | rfl⟩ := hrs g
    · exact pow_mem hr _
    · exact mul_mem hs (pow_mem hr _)
  · rw [hN, hset]
  · rw [hN]
    change Nat.card (V : Set (DihedralGroup 4)) = 4
    rw [hset, Nat.card_eq_card_toFinset]
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    decide
  · rw [hN]
    intro h
    have : alpha (sr 0) ∈ V :=
      (characteristic_iff_map_le.mp h) alpha ⟨sr 0, Or.inr (Or.inl rfl), rfl⟩
    rw [hα] at this
    change _ = 1 ∨ _ = sr 0 ∨ _ = r 2 ∨ _ = sr 2 at this
    revert this
    decide

/-! ### Four abelian groups of order 24 -/

theorem sols_eq {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃+ B) :
    (Finset.univ.filter fun x : A => x + x = 0).card
      = (Finset.univ.filter fun x : B => x + x = 0).card := by
  apply Finset.card_equiv e.toEquiv
  intro x
  simp [← map_add]

/-- `x.tech.distinguish-by-an-invariant.01.solution` -/
theorem abelian24 :
    Nonempty (ZMod 2 × ZMod 12 ≃+ ZMod 4 × ZMod 6) ∧
    IsEmpty (ZMod 2 × ZMod 12 ≃+ ZMod 24) ∧
    IsEmpty (ZMod 2 × ZMod 12 ≃+ ZMod 2 × ZMod 2 × ZMod 6) ∧
    IsEmpty (ZMod 24 ≃+ ZMod 2 × ZMod 2 × ZMod 6) ∧
    ((Finset.univ.filter fun x : ZMod 2 × ZMod 12 => x + x = 0).card = 4 ∧
      (Finset.univ.filter fun x : ZMod 4 × ZMod 6 => x + x = 0).card = 4 ∧
      (Finset.univ.filter fun x : ZMod 24 => x + x = 0).card = 2 ∧
      (Finset.univ.filter fun x : ZMod 2 × ZMod 2 × ZMod 6 => x + x = 0).card = 8) ∧
    ((Finset.univ.filter fun x : ZMod 2 × ZMod 12 => x + x = 0 ∧ x ≠ 0).card = 3 ∧
      (Finset.univ.filter fun x : ZMod 4 × ZMod 6 => x + x = 0 ∧ x ≠ 0).card = 3 ∧
      (Finset.univ.filter fun x : ZMod 24 => x + x = 0 ∧ x ≠ 0).card = 1 ∧
      (Finset.univ.filter fun x : ZMod 2 × ZMod 2 × ZMod 6 => x + x = 0 ∧ x ≠ 0).card = 7) := by
  have c1 : (Finset.univ.filter fun x : ZMod 2 × ZMod 12 => x + x = 0).card = 4 := by decide
  have c3 : (Finset.univ.filter fun x : ZMod 24 => x + x = 0).card = 2 := by decide
  have c4 : (Finset.univ.filter fun x : ZMod 2 × ZMod 2 × ZMod 6 => x + x = 0).card = 8 := by
    decide
  refine ⟨?_, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨c1, by decide, c3, c4⟩,
    by decide, by decide, by decide, by decide⟩
  · have e12 : ZMod 12 ≃+ ZMod 4 × ZMod 3 :=
      (ZMod.chineseRemainder (m := 4) (n := 3) (by decide)).toAddEquiv
    have e6 : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
      (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).toAddEquiv
    have f : ZMod 2 × (ZMod 4 × ZMod 3) ≃+ ZMod 4 × (ZMod 2 × ZMod 3) :=
      (AddEquiv.prodAssoc.symm.trans
        ((AddEquiv.prodComm.prodCongr (AddEquiv.refl _)).trans AddEquiv.prodAssoc))
    exact ⟨((AddEquiv.refl _).prodCongr e12).trans
      (f.trans ((AddEquiv.refl _).prodCongr e6.symm))⟩
  · have := sols_eq e; omega
  · have := sols_eq e; omega
  · have := sols_eq e; omega

/-- `x.tech.distinguish-by-an-invariant.02.solution` -/
theorem int_iso_three : Nonempty (ℤ ≃+ AddSubgroup.zmultiples (3 : ℤ)) := by
  let f : ℤ →+ AddSubgroup.zmultiples (3 : ℤ) :=
    { toFun := fun n => ⟨3 * n, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp [mul_comm]⟩⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [mul_add] }
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b h
    have : 3 * a = 3 * b := congrArg Subtype.val h
    omega
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨n, by ext; simp [f, mul_comm]⟩

/-! ### The centre of `S₄` -/

theorem center_perm (n : ℕ) (hn : 3 ≤ n) : center (Equiv.Perm (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [mem_bot]
  by_contra h
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h'
    push Not at h'
    exact h (Equiv.ext h')
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, σ i} : Finset (Fin n))) (t := Finset.univ) (by
      have := Finset.card_le_two (a := i) (b := σ i)
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hc := DFunLike.congr_fun (mem_center_iff.mp hσ (Equiv.swap (σ i) k)) i
  simp only [Equiv.Perm.mul_apply] at hc
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hk.1)] at hc
  exact hk.2 hc

/-- `x.tech.distinguish-by-an-invariant.03.solution` -/
theorem s4_center :
    (∀ n : ℕ, 3 ≤ n → center (Equiv.Perm (Fin n)) = ⊥) ∧
    IsEmpty (Equiv.Perm (Fin 4) ≃*
      alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) := by
  refine ⟨center_perm, ⟨fun e => ?_⟩⟩
  have h : ((1, Multiplicative.ofAdd (1 : ZMod 2)) :
      alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) ∈ center _ := by
    rw [mem_center_iff]
    intro g
    ext <;> simp [mul_comm]
  have h' : e.symm (1, Multiplicative.ofAdd (1 : ZMod 2)) ∈ center (Equiv.Perm (Fin 4)) := by
    rw [mem_center_iff]
    intro g
    apply e.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact mem_center_iff.mp h (e g)
  rw [center_perm 4 (by norm_num), mem_bot] at h'
  have h1 : (1, Multiplicative.ofAdd (1 : ZMod 2))
      = (1 : alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) :=
    (e.apply_symm_apply _).symm.trans ((congrArg e h').trans e.map_one)
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.snd h1
  exact absurd (ofAdd_eq_one.mp h2) (by decide)

/-! ### Two presentations -/

abbrev a : FreeGroup (Fin 2) := FreeGroup.of 0
abbrev x : FreeGroup (Fin 2) := FreeGroup.of 1

def relG : Set (FreeGroup (Fin 2)) := {a ^ 6, x ^ 2, x * a * x⁻¹ * a}
def relH : Set (FreeGroup (Fin 2)) := {a ^ 6, x ^ 2 * (a ^ 3)⁻¹, x * a * x⁻¹ * a}

def zhom {A : Type*} [CommGroup A] (n : ℕ) [NeZero n] (g : A) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* A :=
  MonoidHom.mk' (fun k => g ^ (Multiplicative.toAdd k).val) (fun i j => by
    change g ^ (Multiplicative.toAdd i + Multiplicative.toAdd j).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hg, pow_add])

theorem abG : Nonempty (Group.Abelianization (PresentedGroup relG)
    ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  let im : Fin 2 → Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)]
  have hr : ∀ r ∈ relG, FreeGroup.lift im r = 1 := by
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of] <;> decide
  let f := Group.Abelianization.lift (PresentedGroup.toGroup hr)
  let q : PresentedGroup relG →* Group.Abelianization (PresentedGroup relG) := Group.Abelianization.of
  set A := q (PresentedGroup.of 0) with hA
  set X := q (PresentedGroup.of 1) with hX
  have rel : ∀ r ∈ relG, q (PresentedGroup.mk relG r) = 1 := fun r hr => by
    rw [PresentedGroup.one_of_mem hr, map_one]
  have hX2 : X ^ 2 = 1 := by
    have := rel (x ^ 2) (Or.inr (Or.inl rfl))
    rwa [map_pow, map_pow] at this
  have hA2 : A ^ 2 = 1 := by
    have := rel (x * a * x⁻¹ * a) (Or.inr (Or.inr rfl))
    simp only [map_mul, map_inv] at this
    change X * A * X⁻¹ * A = 1 at this
    rwa [mul_comm X A, mul_inv_cancel_right, ← sq] at this
  let g := (zhom 2 A hA2).coprod (zhom 2 X hX2)
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_⟩
  · apply Group.Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    change g (f (q (PresentedGroup.of i))) = q (PresentedGroup.of i)
    have hf : f (q (PresentedGroup.of i)) = im i := by
      simp [f, q, PresentedGroup.toGroup.of]
    rw [hf]
    fin_cases i
    · change A ^ (1 : ZMod 2).val * X ^ (0 : ZMod 2).val = A
      simp [ZMod.val_one]
    · change A ^ (0 : ZMod 2).val * X ^ (1 : ZMod 2).val = X
      simp [ZMod.val_one]
  · have h1 : f A = im 0 := by simp [f, A, q, PresentedGroup.toGroup.of]
    have h2 : f X = im 1 := by simp [f, X, q, PresentedGroup.toGroup.of]
    apply MonoidHom.ext
    rintro ⟨i, j⟩
    change f (A ^ (Multiplicative.toAdd i).val * X ^ (Multiplicative.toAdd j).val) = (i, j)
    rw [map_mul, map_pow, map_pow, h1, h2]
    revert i j
    decide

theorem abH : Nonempty (Group.Abelianization (PresentedGroup relH) ≃* Multiplicative (ZMod 4)) := by
  let im : Fin 2 → Multiplicative (ZMod 4) := ![Multiplicative.ofAdd 2, Multiplicative.ofAdd 1]
  have hr : ∀ r ∈ relH, FreeGroup.lift im r = 1 := by
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of] <;> decide
  let f := Group.Abelianization.lift (PresentedGroup.toGroup hr)
  let q : PresentedGroup relH →* Group.Abelianization (PresentedGroup relH) := Group.Abelianization.of
  set A := q (PresentedGroup.of 0) with hA
  set X := q (PresentedGroup.of 1) with hX
  have rel : ∀ r ∈ relH, q (PresentedGroup.mk relH r) = 1 := fun r hr => by
    rw [PresentedGroup.one_of_mem hr, map_one]
  have hA2 : A ^ 2 = 1 := by
    have := rel (x * a * x⁻¹ * a) (Or.inr (Or.inr rfl))
    simp only [map_mul, map_inv] at this
    change X * A * X⁻¹ * A = 1 at this
    rwa [mul_comm X A, mul_inv_cancel_right, ← sq] at this
  have hXA : X ^ 2 = A := by
    have := rel (x ^ 2 * (a ^ 3)⁻¹) (Or.inr (Or.inl rfl))
    simp only [map_mul, map_inv, map_pow] at this
    change X ^ 2 * (A ^ 3)⁻¹ = 1 at this
    rw [mul_inv_eq_one, pow_succ A, hA2, one_mul] at this
    exact this
  have hX4 : X ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hXA, hA2]
  let g := zhom 4 X hX4
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_⟩
  · apply Group.Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    change g (f (q (PresentedGroup.of i))) = q (PresentedGroup.of i)
    have hf : f (q (PresentedGroup.of i)) = im i := by
      simp [f, q, PresentedGroup.toGroup.of]
    rw [hf]
    fin_cases i
    · change X ^ (2 : ZMod 4).val = A
      rw [show (2 : ZMod 4).val = 2 from rfl]; exact hXA
    · change X ^ (1 : ZMod 4).val = X
      rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  · have h2 : f X = im 1 := by simp [f, X, q, PresentedGroup.toGroup.of]
    apply MonoidHom.ext
    intro i
    change f (X ^ (Multiplicative.toAdd i).val) = i
    rw [map_pow, h2]
    revert i
    decide

/-- `x.tech.distinguish-by-an-invariant.05.solution` -/
theorem two_presentations :
    Nonempty (Group.Abelianization (PresentedGroup relG)
      ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    Nonempty (Group.Abelianization (PresentedGroup relH) ≃* Multiplicative (ZMod 4)) ∧
    IsEmpty (PresentedGroup relG ≃* PresentedGroup relH) ∧
    (Finset.univ.filter fun u : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) =>
      u ^ 2 = 1 ∧ u ≠ 1).card = 3 ∧
    (Finset.univ.filter fun v : Multiplicative (ZMod 4) => v ^ 2 = 1 ∧ v ≠ 1).card = 1 := by
  refine ⟨abG, abH, ⟨fun e => ?_⟩, by decide, by decide⟩
  obtain ⟨g⟩ := abG
  obtain ⟨h⟩ := abH
  let k := (g.symm.trans e.abelianizationCongr).trans h
  have h2 : ∀ u : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), u ^ 2 = 1 := by decide
  have : ∀ v : Multiplicative (ZMod 4), v ^ 2 = 1 := fun v => by
    obtain ⟨u, rfl⟩ := k.surjective v
    rw [← map_pow, h2, map_one]
  exact absurd (this (Multiplicative.ofAdd 1)) (by decide)

/-! ### Elements of order two -/

theorem even_nonsq (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Even (Finset.univ.filter fun g : G => g ^ 2 ≠ 1).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
  have inv_ne : ∀ g : G, g ^ 2 ≠ 1 → g⁻¹ ≠ g := fun g hg h => hg (by
    rw [sq]; nth_rewrite 1 [← h]; exact inv_mul_cancel g)
  refine Finset.sum_involution (fun g _ => g⁻¹) (fun _ _ => by decide)
    (fun g hg _ => inv_ne g (by simpa using hg)) (fun g hg => by simpa using hg)
    (fun g _ => inv_inv g)

/-- `x.tech.distinguish-by-an-invariant.06.solution` -/
theorem involution_count (G : Type*) [Group G] [Finite G] :
    (Odd (Nat.card G) → Nat.card {g : G // orderOf g = 2} = 0) ∧
    (Even (Nat.card G) → Odd (Nat.card {g : G // orderOf g = 2})) ∧
    Nat.card {g : G // orderOf g = 2} ≠ 2 := by
  classical
  have := Fintype.ofFinite G
  have key : Nat.card G = 1 + Nat.card {g : G // orderOf g = 2}
      + (Finset.univ.filter fun g : G => g ^ 2 ≠ 1).card := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : G => g ^ 2 = 1)]
    congr 1
    have : (Finset.univ.filter fun g : G => g ^ 2 = 1)
        = insert 1 (Finset.univ.filter fun g : G => orderOf g = 2) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases h1 : g = 1
        · exact Or.inl h1
        · exact Or.inr (orderOf_eq_prime h h1)
      · rintro (rfl | h)
        · exact one_pow _
        · rw [← h]; exact pow_orderOf_eq_one g
    rw [this, Finset.card_insert_of_notMem (by simp), add_comm]
  have zero : Odd (Nat.card G) → Nat.card {g : G // orderOf g = 2} = 0 := by
    intro hodd
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨g, hg⟩ => ?_⟩
    have := orderOf_dvd_natCard g
    rw [hg] at this
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  have odd : Even (Nat.card G) → Odd (Nat.card {g : G // orderOf g = 2}) := by
    intro he
    have h2 := even_nonsq G
    rw [Nat.even_iff] at he h2
    rw [Nat.odd_iff]
    omega
  refine ⟨zero, odd, fun h => ?_⟩
  rcases Nat.even_or_odd (Nat.card G) with he | ho
  · have := odd he
    rw [h] at this
    exact absurd this (by decide)
  · have := zero ho
    omega

/-! ### `S₄` and `SL₂(𝔽₃)` -/

abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev S4 := Equiv.Perm (Fin 4)

theorem card_orderOf {G : Type*} [Group G] [Fintype G] [DecidableEq G] (p : ℕ) [Fact p.Prime] :
    Nat.card {g : G // orderOf g = p}
      = (Finset.univ.filter fun g : G => g ^ p = 1 ∧ g ≠ 1).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext g
  simp [orderOf_eq_prime_iff]

theorem card_orderOf_congr {G H : Type*} [Group G] [Group H] (n : ℕ) (e : G ≃* H) :
    Nat.card {g : G // orderOf g = n} = Nat.card {h : H // orderOf h = n} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by simp)

theorem lower : (!![1, 0; 1, 1] : M).det = 1 ∧ orderOf (!![1, 0; 1, 1] : M) = 3 ∧
    ((!![1, 0; 1, 1] : M) - 1) ^ 2 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by rw [Matrix.det_fin_two]; decide, orderOf_eq_prime (by decide) (by decide),
    by decide⟩

theorem charpoly_dec : ∀ g : M,
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∧ g ^ 3 = 1 ∧ g ≠ 1 ↔
      g ≠ 1 ∧ g 0 0 + g 1 1 = 2 ∧ g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by decide

theorem unip_dec : (∀ u : M, u ≠ 0 → u ^ 2 = 0 →
      (1 + u).det = 1 ∧ (1 + u) ^ 3 = 1 ∧ 1 + u ≠ 1) ∧
    (Finset.univ.filter fun u : M => u ≠ 0 ∧ u ^ 2 = 0).card = 8 := by
  simp only [Matrix.det_fin_two]
  decide

theorem unip_upper_dec : ∀ g : M, (g - 1) ^ 2 = 0 → g 1 0 = 0 → g 0 0 = 1 ∧ g 1 1 = 1 := by
  decide

theorem unip_conj_dec : ∀ g : M, (g - 1) ^ 2 = 0 → g 1 0 ≠ 0 →
    g * !![g 0 0 - 1, 1; g 1 0, 0] = !![g 0 0 - 1, 1; g 1 0, 0] * !![1, 1; 0, 1] := by
  decide

/-- A matrix `g` with `g - 1` nilpotent is conjugate to an upper unitriangular matrix. -/
theorem unip_conj (g : M) (h : IsNilpotent (g - 1)) :
    ∃ P T : M, IsUnit P.det ∧ g = P * T * P⁻¹ ∧ T 0 0 = 1 ∧ T 1 1 = 1 ∧ T 1 0 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have sq : (g - 1) ^ 2 = 0 := by
    have c := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
    rw [sub_eq_zero] at c
    have := Matrix.aeval_self_charpoly (g - 1)
    rw [c] at this
    simpa using this
  by_cases h10 : g 1 0 = 0
  · obtain ⟨h0, h1⟩ := unip_upper_dec g sq h10
    exact ⟨1, g, by simp, by simp, h0, h1, h10⟩
  · have hP : IsUnit (!![g 0 0 - 1, 1; g 1 0, 0] : M).det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of, mul_zero, one_mul, zero_sub]
      exact neg_ne_zero.2 h10
    refine ⟨_, !![1, 1; 0, 1], hP, ?_, rfl, rfl, rfl⟩
    rw [← unip_conj_dec g sq h10, Matrix.mul_nonsing_inv_cancel_right _ _ hP]

/-- `x.tech.distinguish-by-an-invariant.07.solution` -/
theorem s4_sl23 :
    (∀ (G H : Type*) [Group G] [Group H] (e : G ≃* H),
      Nat.card {g : G // orderOf g = 3} = Nat.card {h : H // orderOf h = 3}) ∧
    (∀ g : S4, orderOf g = 3 ↔ g.IsThreeCycle) ∧
    Nat.card {g : S4 // orderOf g = 3} = 8 ∧
    (∀ g : M, g ^ 3 = 1 → (g - 1) ^ 3 = 0) ∧
    ((!![1, 0; 1, 1] : M).det = 1 ∧ orderOf (!![1, 0; 1, 1] : M) = 3 ∧
      ((!![1, 0; 1, 1] : M) - 1) ^ 2 = 0 ∧ (!![1, 0; 1, 1] : M) 1 0 ≠ 0) ∧
    Nat.card {g : SL // orderOf g = 3} = 8 ∧
    (∀ g : M, (g.det = 1 ∧ orderOf g = 3) ↔ (g ≠ 1 ∧ g.trace = 2 ∧ g.det = 1)) ∧
    (∀ u : M, u ≠ 0 → u ^ 2 = 0 → ∀ v : Fin 2 → ZMod 3,
      (∃ w, u.mulVec w = v) ↔ u.mulVec v = 0) ∧
    (∀ l : Fin 2 → ZMod 3, l ≠ 0 →
      (Finset.univ.filter fun u : M => u ≠ 0 ∧ u ^ 2 = 0 ∧ u.mulVec l = 0).card = 2) ∧
    (∀ g : SL, g ∈ center SL ↔ g = 1 ∨ g = -1) ∧
    center S4 = ⊥ ∧
    Nat.card {g : S4 // orderOf g = 2} = 9 ∧
    Nat.card {g : SL // orderOf g = 2} = 1 ∧
    IsEmpty (S4 ≃* SL) ∧
    (∀ u : M, u ≠ 0 → u ^ 2 = 0 → (1 + u).det = 1 ∧ orderOf (1 + u) = 3) ∧
    (Finset.univ.filter fun u : M => u ≠ 0 ∧ u ^ 2 = 0).card = 8 ∧
    (∀ g : M, IsNilpotent (g - 1) → ∃ P T : M, IsUnit P.det ∧ g = P * T * P⁻¹ ∧
      T 0 0 = 1 ∧ T 1 1 = 1 ∧ T 1 0 = 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have i9 : Nat.card {g : S4 // orderOf g = 2} = 9 := by rw [card_orderOf]; decide
  have i1 : Nat.card {g : SL // orderOf g = 2} = 1 := by rw [card_orderOf]; decide
  have o3 : ∀ g : M, orderOf g = 3 ↔ g ^ 3 = 1 ∧ g ≠ 1 := fun g => orderOf_eq_prime_iff
  refine ⟨fun G H _ _ e => card_orderOf_congr 3 e, ?_, ?_, by decide, ?_, ?_, ?_, by decide, by decide, ?_,
    center_perm 4 (by norm_num), i9, i1, ⟨fun e => ?_⟩,
    fun u h0 h2 => ⟨(unip_dec.1 u h0 h2).1, (o3 _).mpr (unip_dec.1 u h0 h2).2⟩, unip_dec.2,
    unip_conj⟩
  · intro g
    rw [orderOf_eq_prime_iff, ← card_supportFinset_eq_three_iff]
    revert g
    decide
  · rw [card_orderOf]; decide
  · exact ⟨lower.1, lower.2.1, lower.2.2, by decide⟩
  · rw [card_orderOf]; decide
  · intro g
    rw [o3]
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
    exact charpoly_dec g
  · intro g
    rw [mem_center_iff]
    revert g
    decide
  · have := card_orderOf_congr 2 e
    omega

/-! ### The group `⟨a, b | a², b³, (ab)⁵⟩` -/

def rel8 : Set (FreeGroup (Fin 2)) := {a ^ 2, x ^ 3, (a * x) ^ 5}

/-- `x.tech.distinguish-by-an-invariant.08.solution` -/
theorem not_trivial_235 :
    Subsingleton (Group.Abelianization (PresentedGroup rel8)) ∧
    (∀ (A : Type*) [CommGroup A] (f : PresentedGroup rel8 →* A), f = 1) ∧
    (∃ f : PresentedGroup rel8 →* alternatingGroup (Fin 5),
      ((f (PresentedGroup.of 0) : Equiv.Perm (Fin 5)) = Equiv.swap 0 1 * Equiv.swap 2 3) ∧
      ((f (PresentedGroup.of 1) : Equiv.Perm (Fin 5)) = c[0, 2, 4]) ∧
      f (PresentedGroup.of 0) ≠ 1) ∧
    ((Equiv.swap 0 1 * Equiv.swap 2 3) * c[0, 2, 4] : Equiv.Perm (Fin 5)) = c[0, 3, 2, 4, 1] ∧
    Nontrivial (PresentedGroup rel8) := by
  have triv : ∀ (A : Type _) [CommGroup A] (f : PresentedGroup rel8 →* A), f = 1 := by
    intro A _ f
    set p := f (PresentedGroup.of 0) with hp
    set q := f (PresentedGroup.of 1) with hq
    have rel : ∀ r ∈ rel8, f (PresentedGroup.mk rel8 r) = 1 := fun r hr => by
      rw [PresentedGroup.one_of_mem hr, map_one]
    have h2 : p ^ 2 = 1 := by
      have := rel (a ^ 2) (Or.inl rfl)
      rwa [map_pow, map_pow] at this
    have h3 : q ^ 3 = 1 := by
      have := rel (x ^ 3) (Or.inr (Or.inl rfl))
      rwa [map_pow, map_pow] at this
    have h5 : (p * q) ^ 5 = 1 := by
      have := rel ((a * x) ^ 5) (Or.inr (Or.inr rfl))
      rwa [map_pow, map_pow, map_mul, map_mul] at this
    have e1 : p * q ^ 2 = 1 := by
      rw [mul_pow, pow_eq_pow_mod 5 h2, pow_eq_pow_mod 5 h3] at h5
      simpa using h5
    have e2 : p = q := by
      have : p * q ^ 2 * q = q := by rw [e1, one_mul]
      rwa [mul_assoc, ← pow_succ, h3, mul_one] at this
    have q1 : q = 1 := by
      rw [e2, ← pow_succ', h3] at e1
      rw [e2] at h2
      calc q = q ^ 2 * q := by rw [h2, one_mul]
        _ = 1 := by rw [← pow_succ, h3]
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · change p = 1
      rw [e2, q1]
    · exact q1
  let α : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let β : alternatingGroup (Fin 5) :=
    ⟨c[0, 2, 4], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hr : ∀ r ∈ rel8, FreeGroup.lift ![α, β] r = 1 := by
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [map_mul, map_pow, FreeGroup.lift_apply_of] <;>
      apply Subtype.ext <;> decide
  let f := PresentedGroup.toGroup hr
  have f0 : f (PresentedGroup.of 0) = α := by simp [f, PresentedGroup.toGroup.of]
  have f1 : f (PresentedGroup.of 1) = β := by simp [f, PresentedGroup.toGroup.of]
  have αne : α ≠ 1 := fun h => absurd (congrArg Subtype.val h) (by decide)
  refine ⟨?_, fun A _ g => ?_, ⟨f, by rw [f0], by rw [f1], by rw [f0]; exact αne⟩,
    by decide, ⟨PresentedGroup.of 0, 1, fun h => αne (by rw [← f0, h, map_one])⟩⟩
  · have h := triv (Group.Abelianization (PresentedGroup rel8)) Group.Abelianization.of
    refine subsingleton_of_forall_eq 1 fun y => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    change Group.Abelianization.of g = 1
    rw [h]; rfl
  · apply PresentedGroup.ext
    intro i
    have := triv (Group.Abelianization (PresentedGroup rel8)) Group.Abelianization.of
    have hi : Group.Abelianization.of (PresentedGroup.of (rels := rel8) i) = 1 := by rw [this]; rfl
    have := congrArg (Group.Abelianization.lift g) hi
    simpa using this

end Arche.Lessons.Sol.L8.B69
