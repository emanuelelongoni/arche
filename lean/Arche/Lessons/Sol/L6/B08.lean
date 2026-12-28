import Mathlib

/-!
Certificates for one worked solution on the generalised quaternion groups and for six witnesses of
false claims on nilpotent groups and commutators.
-/

namespace Arche.Lessons.Sol.L6.B08

open Subgroup Group
open scoped commutatorElement Pointwise

/-! ### Conjugacy classes of the generalised quaternion groups -/

section Quaternion

open QuaternionGroup

variable (m : ℕ)

/-- parity of an exponent -/
def par : ZMod (2 * m) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)

theorem par_eq_iff [NeZero m] (c d : ZMod (2 * m)) : par m d = par m c ↔ ∃ k, d = c + 2 * k := by
  constructor
  · intro h
    have h0 : par m (d - c) = 0 := by rw [map_sub, h, sub_self]
    have h1 : (((d - c).val : ℕ) : ZMod 2) = 0 := by
      rw [← map_natCast (par m), ZMod.natCast_zmod_val]; exact h0
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
    refine ⟨(t : ZMod (2 * m)), ?_⟩
    have h2 : d - c = 2 * (t : ZMod (2 * m)) := by
      rw [← ZMod.natCast_zmod_val (d - c), ht]; push_cast; ring
    linear_combination h2
  · rintro ⟨k, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [map_add, map_mul, map_ofNat, h2, zero_mul, add_zero]

theorem xa_inv (b : ZMod (2 * m)) : (xa b : QuaternionGroup m)⁻¹ = xa ((m : ZMod (2 * m)) + b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [xa_mul_xa, one_def]; congr 1
  have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
  push_cast at this
  linear_combination this

theorem a_inv (b : ZMod (2 * m)) : (a b : QuaternionGroup m)⁻¹ = a (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [a_mul_a, one_def, add_neg_cancel]

theorem conj_a_a (b i : ZMod (2 * m)) :
    (a b : QuaternionGroup m) * a i * (a b)⁻¹ = a i := by
  rw [a_inv, a_mul_a, a_mul_a]; congr 1; ring

theorem conj_xa_a (b i : ZMod (2 * m)) :
    (xa b : QuaternionGroup m) * a i * (xa b)⁻¹ = a (-i) := by
  rw [xa_inv, xa_mul_a, xa_mul_xa]; congr 1
  have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
  push_cast at this
  linear_combination this

theorem conj_a_xa (b c : ZMod (2 * m)) :
    (a b : QuaternionGroup m) * xa c * (a b)⁻¹ = xa (c + 2 * (-b)) := by
  rw [a_inv, a_mul_xa, xa_mul_a]; congr 1; ring

theorem conj_xa_xa (b c : ZMod (2 * m)) :
    (xa b : QuaternionGroup m) * xa c * (xa b)⁻¹ = xa (2 * b - c) := by
  rw [xa_inv, xa_mul_xa, a_mul_xa]; congr 1; ring

theorem isConj_a (i : ZMod (2 * m)) (g : QuaternionGroup m) :
    IsConj (a i) g ↔ g = a i ∨ g = a (-i) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    cases c with
    | a b => exact Or.inl (conj_a_a m b i)
    | xa b => exact Or.inr (conj_xa_a m b i)
  · rintro (rfl | rfl)
    · exact ⟨1, by group⟩
    · exact ⟨xa 0, conj_xa_a m 0 i⟩

theorem isConj_xa [NeZero m] (c : ZMod (2 * m)) (g : QuaternionGroup m) :
    IsConj (xa c) g ↔ ∃ d, g = xa d ∧ par m d = par m c := by
  rw [isConj_iff]
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | a b => exact ⟨_, conj_a_xa m b c, (par_eq_iff m _ _).2 ⟨-b, rfl⟩⟩
    | xa b =>
      refine ⟨_, conj_xa_xa m b c, (par_eq_iff m _ _).2 ⟨b - c, by ring⟩⟩
  · rintro ⟨d, rfl, h⟩
    obtain ⟨k, rfl⟩ := (par_eq_iff m _ _).1 h
    refine ⟨a (-k), ?_⟩
    rw [conj_a_xa, neg_neg]

theorem carrier_a (i : ZMod (2 * m)) :
    (ConjClasses.mk (a i : QuaternionGroup m)).carrier = {a i, a (-i)} := by
  ext g
  rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj, isConj_a]
  rfl

theorem carrier_xa [NeZero m] (c : ZMod (2 * m)) :
    (ConjClasses.mk (xa c : QuaternionGroup m)).carrier = {g | ∃ d, g = xa d ∧ par m d = par m c} := by
  ext g
  rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj, isConj_xa]
  rfl

theorem card_xa_class [NeZero m] (c : ZMod (2 * m)) :
    (ConjClasses.mk (xa c : QuaternionGroup m)).carrier.ncard = m := by
  have inj : Function.Injective (fun d => (xa d : QuaternionGroup m)) := fun _ _ h => by
    injection h
  have key : ∀ e : ZMod (2 * m), (ConjClasses.mk (xa e : QuaternionGroup m)).carrier
      = (fun d => (xa d : QuaternionGroup m)) '' {d | par m d = par m e} := by
    intro e
    rw [carrier_xa]; ext g
    constructor
    · rintro ⟨d, rfl, h⟩; exact ⟨d, h, rfl⟩
    · rintro ⟨d, h, rfl⟩; exact ⟨d, rfl, h⟩
  rw [key, Set.ncard_image_of_injective _ inj]
  have shift : (fun d : ZMod (2 * m) => d + 1) '' {d | par m d = par m c}
      = {d | par m d = par m c}ᶜ := by
    have flip : ∀ x y : ZMod 2, x ≠ y ↔ x = y + 1 := by decide
    ext d
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [← ne_eq, flip]
    constructor
    · rintro ⟨e, he, rfl⟩; rw [map_add, map_one, he]
    · intro h
      refine ⟨d - 1, ?_, by ring⟩
      rw [map_sub, map_one, h]; ring
  have h1 := Set.ncard_add_ncard_compl {d : ZMod (2 * m) | par m d = par m c}
  rw [← shift, Set.ncard_image_of_injective _ (add_left_injective 1), Nat.card_zmod] at h1
  omega

/-- representatives of the classes -/
def rep : Fin (m + 1) ⊕ Fin 2 → ConjClasses (QuaternionGroup m)
  | .inl k => ConjClasses.mk (a ((k : ℕ) : ZMod (2 * m)))
  | .inr j => ConjClasses.mk (xa ((j : ℕ) : ZMod (2 * m)))

theorem small_eq [NeZero m] {k l : ℕ} (hk : k ≤ m) (hl : l ≤ m)
    (h : ((l : ZMod (2 * m)) = k) ∨ ((l : ZMod (2 * m)) = -k)) : k = l := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rcases h with h | h
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have h0 : ((l + k : ℕ) : ZMod (2 * m)) = 0 := by push_cast; rw [h]; ring
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
    have ht1 : t ≤ 1 := by
      by_contra hc
      have : 2 * m * 2 ≤ 2 * m * t := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases t <;> omega

theorem rep_bijective [NeZero m] : Function.Bijective (rep m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have p01 : ∀ j j' : Fin 2, par m ((j : ℕ) : ZMod (2 * m)) = par m ((j' : ℕ) : ZMod (2 * m))
      → j = j' := by
    intro j j' h
    rw [map_natCast, map_natCast] at h
    revert h; revert j j'; decide
  have ax : ∀ i c : ZMod (2 * m), ¬ IsConj (a i : QuaternionGroup m) (xa c) := by
    intro i c h
    rcases (isConj_a m _ _).1 h with h | h <;> cases h
  constructor
  · rintro (k | j) (l | j') h <;> simp only [rep, ConjClasses.mk_eq_mk_iff_isConj] at h
    · rw [isConj_a] at h
      have h' : (((l : ℕ) : ZMod (2 * m)) = (k : ℕ)) ∨ (((l : ℕ) : ZMod (2 * m)) = -((k : ℕ))) := by
        rcases h with h | h
        · exact Or.inl (by injection h)
        · exact Or.inr (by injection h)
      have := small_eq m (Nat.lt_succ_iff.1 k.2) (Nat.lt_succ_iff.1 l.2) h'
      rw [Fin.ext this]
    · exact (ax _ _ h).elim
    · exact (ax _ _ h.symm).elim
    · rw [isConj_xa] at h
      obtain ⟨d, hd, hp⟩ := h
      injection hd with hd
      rw [← hd] at hp
      rw [p01 _ _ hp]
  · intro C
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
    cases g with
    | a i =>
      by_cases hi : i.val ≤ m
      · refine ⟨.inl ⟨i.val, by omega⟩, ?_⟩
        simp only [rep, ZMod.natCast_zmod_val]
      · have hlt := ZMod.val_lt i
        refine ⟨.inl ⟨2 * m - i.val, by omega⟩, ?_⟩
        have : (((2 * m - i.val : ℕ)) : ZMod (2 * m)) = -i := by
          rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
        simp only [rep, this, ConjClasses.mk_eq_mk_iff_isConj, isConj_a, neg_neg]
        exact Or.inr trivial
    | xa c =>
      have two : ∀ x : ZMod 2, ∃ j : Fin 2, ((j : ℕ) : ZMod 2) = x := by decide
      obtain ⟨j, hj⟩ := two (par m c)
      refine ⟨.inr j, ?_⟩
      simp only [rep, ConjClasses.mk_eq_mk_iff_isConj, isConj_xa]
      exact ⟨c, rfl, by rw [map_natCast, hj]⟩

/-- the hom to the four group -/
def toFour (hm : Even m) : QuaternionGroup m →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := match g with
    | .a i => Multiplicative.ofAdd (par m i, 0)
    | .xa i => Multiplicative.ofAdd (par m i, 1)
  map_one' := by
    show Multiplicative.ofAdd (par m 0, (0 : ZMod 2)) = 1
    rw [map_zero]; rfl
  map_mul' x y := by
    have hm0 : par m (m : ZMod (2 * m)) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hm.two_dvd
    have sub : ∀ u v : ZMod 2, u - v = v + u := by decide
    have one : (1 : ZMod 2) + 1 = 0 := by decide
    cases x with
    | a i =>
      cases y with
      | a j =>
        rw [a_mul_a]
        show Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd ((_, _) + (_, _))
        simp [map_add]
      | xa j =>
        rw [a_mul_xa]
        show Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd ((_, _) + (_, _))
        simp [map_sub, sub]
    | xa i =>
      cases y with
      | a j =>
        rw [xa_mul_a]
        show Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd ((_, _) + (_, _))
        simp [map_add]
      | xa j =>
        rw [xa_mul_xa]
        show Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd ((_, _) + (_, _))
        simp [map_add, map_sub, hm0, sub, one]

theorem a_two_zpow (k : ZMod (2 * m)) [NeZero m] :
    (a (2 * k) : QuaternionGroup m) ∈ zpowers (a 2) := by
  refine ⟨(k.val : ℤ), ?_⟩
  have h : (a 2 : QuaternionGroup m) = a 1 ^ 2 := by
    rw [a_one_pow]; norm_num
  show (a 2 : QuaternionGroup m) ^ (k.val : ℤ) = a (2 * k)
  rw [zpow_natCast, h, ← pow_mul, a_one_pow]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem commutator_quaternion [NeZero m] : commutator (QuaternionGroup m) = zpowers (a 2) := by
  apply le_antisymm
  · rw [_root_.commutator_def, commutator_le]
    rintro x - y -
    rw [commutatorElement_def]
    cases x with
    | a i =>
      cases y with
      | a j =>
        rw [conj_a_a, mul_inv_cancel]; exact one_mem _
      | xa j =>
        rw [conj_a_xa, xa_inv, xa_mul_xa]
        convert a_two_zpow m i using 2
        have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
        push_cast at this
        linear_combination this
    | xa i =>
      cases y with
      | a j =>
        rw [conj_xa_a, a_inv, a_mul_a]
        convert a_two_zpow m (-j) using 2; ring
      | xa j =>
        rw [conj_xa_xa, xa_inv, xa_mul_xa]
        convert a_two_zpow m (j - i) using 2
        have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
        push_cast at this
        linear_combination this
  · rw [zpowers_le]
    have h : ⁅(a 1 : QuaternionGroup m), (xa 0 : QuaternionGroup m)⁆ = a 2 := by
      rw [commutatorElement_def, conj_a_xa, xa_inv, xa_mul_xa]; congr 1
      have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
      push_cast at this
      linear_combination this
    rw [← h]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

theorem ker_toFour [NeZero m] (hm : Even m) : (toFour m hm).ker = zpowers (a 2) := by
  apply le_antisymm
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    cases g with
    | a i =>
      have h : par m i = 0 := congrArg (fun z => (Multiplicative.toAdd z).1) hg
      obtain ⟨k, hk⟩ := (par_eq_iff m 0 i).1 (by rw [h, map_zero])
      rw [hk, zero_add]; exact a_two_zpow m k
    | xa i =>
      have h : (1 : ZMod 2) = 0 := congrArg (fun z => (Multiplicative.toAdd z).2) hg
      exact absurd h (by decide)
  · rw [zpowers_le, MonoidHom.mem_ker]
    show Multiplicative.ofAdd (par m 2, (0 : ZMod 2)) = 1
    have : par m 2 = 0 := by rw [map_ofNat]; decide
    rw [this]; rfl

theorem toFour_surjective (hm : Even m) : Function.Surjective (toFour m hm) := by
  intro z
  obtain ⟨⟨u, v⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
  have two : ∀ x : ZMod 2, ∃ j : Fin 2, ((j : ℕ) : ZMod 2) = x := by decide
  have cases2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨j, hj⟩ := two u
  have hp : par m ((j : ℕ) : ZMod (2 * m)) = u := by rw [map_natCast, hj]
  rcases cases2 v with rfl | rfl
  · exact ⟨a ((j : ℕ) : ZMod (2 * m)), by rw [← hp]; rfl⟩
  · exact ⟨xa ((j : ℕ) : ZMod (2 * m)), by rw [← hp]; rfl⟩

end Quaternion

open QuaternionGroup in
/-- `x.grp.pgroups.unique-subgroup-of-order-p.17.solution` -/
theorem quaternion_classes (n : ℕ) (hn : 3 ≤ n) (m : ℕ) (hm : m = 2 ^ (n - 2)) :
    Nat.card (ConjClasses (QuaternionGroup m)) = m + 3 ∧
    (∃ f : Fin (m + 1) ⊕ Fin 2 → ConjClasses (QuaternionGroup m), Function.Bijective f ∧
      (∀ k, f (.inl k) = ConjClasses.mk (a ((k : ℕ) : ZMod (2 * m)))) ∧
      (∀ j, f (.inr j) = ConjClasses.mk (xa ((j : ℕ) : ZMod (2 * m))))) ∧
    ((ConjClasses.mk (a 0 : QuaternionGroup m)).carrier = {1} ∧
      (ConjClasses.mk (a (m : ZMod (2 * m)) : QuaternionGroup m)).carrier
        = {a (m : ZMod (2 * m))} ∧
      (a (m : ZMod (2 * m)) : QuaternionGroup m) ≠ 1) ∧
    (∀ k : ℕ, 0 < k → k < m →
      (ConjClasses.mk (a (k : ZMod (2 * m)) : QuaternionGroup m)).carrier
          = {a (k : ZMod (2 * m)), a (-(k : ZMod (2 * m)))} ∧
      (ConjClasses.mk (a (k : ZMod (2 * m)) : QuaternionGroup m)).carrier.ncard = 2) ∧
    (∀ j : ℕ, j < 2 →
      (ConjClasses.mk (xa (j : ZMod (2 * m)) : QuaternionGroup m)).carrier
          = {g | ∃ d : ZMod (2 * m), g = xa d ∧ d.val % 2 = j} ∧
      (ConjClasses.mk (xa (j : ZMod (2 * m)) : QuaternionGroup m)).carrier.ncard = m) ∧
    commutator (QuaternionGroup m) = zpowers (a 2) ∧
    (commutator (QuaternionGroup m)).index = 4 ∧
    Nonempty (Group.Abelianization (QuaternionGroup m) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hm2 : 2 ≤ m := by
    rw [hm]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : NeZero m := ⟨by omega⟩
  have heven : Even m := by
    rw [hm]; exact (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have hself : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
  have hneg : -(m : ZMod (2 * m)) = m := by
    push_cast at hself; linear_combination -hself
  have e : Group.Abelianization (QuaternionGroup m) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq
      (show commutator (QuaternionGroup m) = (toFour m heven).ker by
        rw [commutator_quaternion, ker_toFour])).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (toFour_surjective m heven))
  refine ⟨?_, ⟨rep m, rep_bijective m, fun _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_,
    commutator_quaternion m, ?_, ⟨e⟩⟩
  · rw [← Nat.card_eq_of_bijective _ (rep_bijective m), Nat.card_sum, Nat.card_fin, Nat.card_fin]
  · refine ⟨?_, ?_, ?_⟩
    · rw [carrier_a, neg_zero, Set.pair_eq_singleton, a_zero]
    · rw [carrier_a, hneg, Set.pair_eq_singleton]
    · intro h
      rw [one_def] at h
      injection h with h
      have := small_eq m (k := 0) (l := m) (by omega) le_rfl (Or.inl (by simpa using h))
      omega
  · intro k hk0 hkm
    refine ⟨carrier_a m _, ?_⟩
    rw [carrier_a, Set.ncard_pair]
    intro h
    injection h with h
    have h0 : ((k + k : ℕ) : ZMod (2 * m)) = 0 := by
      push_cast; linear_combination h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    omega
  · intro j hj
    refine ⟨?_, card_xa_class m _⟩
    rw [carrier_xa]
    have hp : ∀ d : ZMod (2 * m), par m d = par m j ↔ d.val % 2 = j := by
      intro d
      have : par m d = (d.val : ZMod 2) := by
        rw [← map_natCast (par m), ZMod.natCast_zmod_val]
      rw [this, map_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj]
    simp only [hp]
  · rw [index_eq_card]
    exact (Nat.card_congr e.toEquiv).trans (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod])

/-! ### Dihedral groups -/

section Dihedral

open DihedralGroup

variable {n : ℕ}

theorem r_mul_mem [NeZero n] (x k : ZMod n) : (r (x * k) : DihedralGroup n) ∈ zpowers (r x) := by
  refine ⟨(k.val : ℤ), ?_⟩
  show (r x : DihedralGroup n) ^ (k.val : ℤ) = r (x * k)
  have h : ∀ t : ℕ, (r x : DihedralGroup n) ^ t = r (x * (t : ZMod n)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ih, r_mul_r]; congr 1; push_cast; ring
  rw [zpow_natCast, h, ZMod.natCast_zmod_val]

theorem comm_r_sr (x j : ZMod n) : ⁅(r x : DihedralGroup n), sr j⁆ = r (2 * x) := by
  rw [commutatorElement_def]
  simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
  congr 1; ring

theorem commutator_dihedral_le [NeZero n] :
    commutator (DihedralGroup n) ≤ zpowers (r 2) := by
  rw [_root_.commutator_def, commutator_le]
  rintro x - y -
  rw [commutatorElement_def]
  cases x with
  | r i =>
    cases y with
    | r j =>
      simp only [inv_r, r_mul_r]
      convert r_mul_mem (n := n) 2 0 using 2; ring
    | sr j =>
      simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
      convert r_mul_mem (n := n) 2 i using 2; ring
  | sr i =>
    cases y with
    | r j =>
      simp only [inv_r, inv_sr, sr_mul_r, sr_mul_sr, r_mul_r]
      convert r_mul_mem (n := n) 2 (-j) using 2; ring
    | sr j =>
      simp only [inv_sr, sr_mul_sr, r_mul_sr]
      convert r_mul_mem (n := n) 2 (j - i) using 2; ring

theorem commutator_dihedral [NeZero n] : commutator (DihedralGroup n) = zpowers (r 2) := by
  refine le_antisymm commutator_dihedral_le ?_
  rw [zpowers_le]
  have h := comm_r_sr (n := n) 1 0
  rw [mul_one] at h
  rw [← h]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

theorem step_dihedral [NeZero n] (x : ZMod n) :
    ⁅zpowers (r x : DihedralGroup n), (⊤ : Subgroup (DihedralGroup n))⁆ ≤ zpowers (r (2 * x)) := by
  rw [commutator_le]
  rintro g ⟨t, rfl⟩ y -
  have hg : (r x : DihedralGroup n) ^ t = r (x * (t : ZMod n)) := by
    rw [r_zpow]
  show ⁅(r x : DihedralGroup n) ^ t, y⁆ ∈ _
  rw [hg]
  cases y with
  | r j =>
    rw [commutatorElement_def]
    simp only [inv_r, r_mul_r]
    convert r_mul_mem (n := n) (2 * x) 0 using 2; ring
  | sr j =>
    rw [comm_r_sr, ← mul_assoc]
    exact r_mul_mem _ _

def six3 : DihedralGroup 6 →* DihedralGroup 3 where
  toFun g := match g with
    | .r i => .r (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) i)
    | .sr i => .sr (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) i)
  map_one' := by decide
  map_mul' := by decide

theorem center_six : center (DihedralGroup 6) = zpowers (r 3) := by
  apply le_antisymm
  · intro g hg
    rw [mem_center_iff] at hg
    have key : ∀ g : DihedralGroup 6, (∀ h, h * g = g * h) → g = 1 ∨ g = r 3 := by decide
    rcases key g hg with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  · rw [zpowers_le, mem_center_iff]; decide

theorem ker_six3 : six3.ker = center (DihedralGroup 6) := by
  ext g
  rw [MonoidHom.mem_ker, mem_center_iff]
  revert g; decide

theorem center_three : center (DihedralGroup 3) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_center_iff] at hg
  have key : ∀ g : DihedralGroup 3, (∀ h, h * g = g * h) → g = 1 := by decide
  exact mem_bot.2 (key g hg)

end Dihedral

open DihedralGroup in
/-- `grp.nilpotent.false-all-dihedral-nilpotent.witness` -/
theorem dihedral_not_nilpotent :
    Nonempty (DihedralGroup 3 ≃* Equiv.Perm (Fin 3)) ∧
    center (DihedralGroup 3) = ⊥ ∧ ¬ IsNilpotent (DihedralGroup 3) ∧
    Nat.card (DihedralGroup 6) = 12 ∧
    center (DihedralGroup 6) = zpowers (r 3) ∧
    Nonempty (DihedralGroup 6 ⧸ center (DihedralGroup 6) ≃* DihedralGroup 3) ∧
    upperCentralSeries (DihedralGroup 6) 1 = zpowers (r 3) ∧
    upperCentralSeries (DihedralGroup 6) 2 = zpowers (r 3) ∧
    (⊤ : Subgroup (DihedralGroup 6)).lowerCentralSeries 1 = zpowers (r 2) ∧
    (⊤ : Subgroup (DihedralGroup 6)).lowerCentralSeries 2 = zpowers (r 2) ∧
    Nat.card (zpowers (r 2 : DihedralGroup 6)) = 3 ∧
    ¬ IsNilpotent (DihedralGroup 6) ∧
    (∀ N a b : ℕ, N = 2 ^ a * b → N ≠ 0 → Odd b → ∀ i : ℕ,
      zpowers (r ((2 ^ a : ℕ) : ZMod N)) ≤ (⊤ : Subgroup (DihedralGroup N)).lowerCentralSeries i) ∧
    ¬ ∀ N : ℕ, 0 < N → IsNilpotent (DihedralGroup N) := by
  have part : ∀ N a b : ℕ, N = 2 ^ a * b → N ≠ 0 → Odd b → ∀ i : ℕ,
      zpowers (r ((2 ^ a : ℕ) : ZMod N)) ≤ (⊤ : Subgroup (DihedralGroup N)).lowerCentralSeries i := by
    intro N a b hN hN0 ⟨t, ht⟩ i
    have : NeZero N := ⟨hN0⟩
    set c : ZMod N := ((2 ^ a : ℕ) : ZMod N) with hc
    have key : ∀ i : ℕ, ∀ k : ZMod N, (r (c * k) : DihedralGroup N) ∈
        (⊤ : Subgroup (DihedralGroup N)).lowerCentralSeries i := by
      intro i
      induction i with
      | zero => intro k; exact mem_top _
      | succ i ih =>
        intro k
        have h0 : c * (b : ZMod N) = 0 := by
          rw [hc, ← Nat.cast_mul, ← hN, ZMod.natCast_self]
        have h1 : c * k = 2 * (c * (k * ((t + 1 : ℕ) : ZMod N))) := by
          have hb : (b : ZMod N) = 2 * (t : ZMod N) + 1 := by rw [ht]; push_cast; ring
          rw [hb] at h0
          push_cast
          linear_combination -k * h0
        rw [h1, ← comm_r_sr _ 0]
        exact commutator_mem_commutator (ih _) (mem_top _)
    rw [zpowers_le]
    have := key i 1
    rwa [mul_one] at this
  have hbot : ∀ (G : Type) [Group G] (S : Subgroup G), S ≠ ⊥ →
      (∀ i, S ≤ (⊤ : Subgroup G).lowerCentralSeries i) → ¬ IsNilpotent G := by
    intro G _ S hS h hn
    obtain ⟨k, hk⟩ := nilpotent_iff_lowerCentralSeries.1 hn
    exact hS (le_bot_iff.1 (hk ▸ h k))
  have h3 : ¬ IsNilpotent (DihedralGroup 3) := by
    refine hbot _ (zpowers (r ((2 ^ 0 : ℕ) : ZMod 3))) ?_ (part 3 0 3 (by norm_num) (by norm_num)
      (by decide))
    rw [Ne, zpowers_eq_bot]; decide
  have h6 : ¬ IsNilpotent (DihedralGroup 6) := by
    refine hbot _ (zpowers (r ((2 ^ 1 : ℕ) : ZMod 6))) ?_ (part 6 1 3 (by norm_num) (by norm_num)
      (by decide))
    rw [Ne, zpowers_eq_bot]; decide
  have l1 : (⊤ : Subgroup (DihedralGroup 6)).lowerCentralSeries 1 = zpowers (r 2) := by
    rw [top_lowerCentralSeries_one]; exact commutator_dihedral
  have l2 : (⊤ : Subgroup (DihedralGroup 6)).lowerCentralSeries 2 = zpowers (r 2) := by
    refine le_antisymm ?_ ?_
    · exact ((⊤ : Subgroup (DihedralGroup 6)).lowerCentralSeries_antitone (by norm_num : 1 ≤ 2)).trans l1.le
    · have := part 6 1 3 (by norm_num) (by norm_num) (by decide) 2
      simpa using this
  have z1 : upperCentralSeries (DihedralGroup 6) 1 = zpowers (r 3) := by
    rw [upperCentralSeries_one, center_six]
  have z2 : upperCentralSeries (DihedralGroup 6) 2 = zpowers (r 3) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [mem_upperCentralSeries_succ_iff] at hx
      simp only [upperCentralSeries_one, mem_center_iff] at hx
      rw [← center_six, mem_center_iff]
      have key : ∀ x : DihedralGroup 6,
          (∀ y g : DihedralGroup 6, g * (x * y * x⁻¹ * y⁻¹) = x * y * x⁻¹ * y⁻¹ * g) →
          ∀ h, h * x = x * h := by decide
      exact key x hx
    · rw [← z1]; exact upperCentralSeries_mono _ (by norm_num)
  have six : Nat.card (DihedralGroup 6) = 12 := by rw [nat_card]
  have q : Nonempty (DihedralGroup 6 ⧸ center (DihedralGroup 6) ≃* DihedralGroup 3) := by
    have hs : Function.Surjective six3 := by
      unfold Function.Surjective; decide
    exact ⟨(QuotientGroup.quotientMulEquivOfEq ker_six3.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hs)⟩
  have card3 : Nat.card (zpowers (r 2 : DihedralGroup 6)) = 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have iso : Nonempty (DihedralGroup 3 ≃* Equiv.Perm (Fin 3)) := by
    let a : Equiv.Perm (Fin 3) := finRotate 3
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let f : DihedralGroup 3 →* Equiv.Perm (Fin 3) :=
      { toFun := fun g => match g with
          | .r i => a ^ (i : Fin 3).val
          | .sr i => b * a ^ (i : Fin 3).val
        map_one' := by decide
        map_mul' := by decide }
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by decide⟩
      unfold Function.Injective; decide
    exact ⟨MulEquiv.ofBijective f hf⟩
  refine ⟨iso, center_three, h3, six, center_six, q, z1, z2, l1, l2, card3, h6, part, ?_⟩
  intro h
  exact h3 (h 3 (by norm_num))

/-! ### Central automorphisms of the group of order three -/

theorem central_composite {G : Type*} [Group G] (a b : MulAut G) (_ha : ∀ g, g⁻¹ * a g ∈ center G)
    (hb : ∀ g, g⁻¹ * b g ∈ center G) (g : G) :
    g⁻¹ * (a * b) g = g⁻¹ * b g * (g⁻¹ * a g) * ((g⁻¹ * b g)⁻¹ * a (g⁻¹ * b g)) := by
  set u := g⁻¹ * b g with hu
  set v := g⁻¹ * a g with hv
  have hbg : b g = g * u := by rw [hu]; group
  have hag : a g = g * v := by rw [hv]; group
  have cu : ∀ x, x * u = u * x := fun x => mem_center_iff.1 (hb g) x
  show g⁻¹ * a (b g) = u * v * (u⁻¹ * a u)
  calc g⁻¹ * a (b g) = g⁻¹ * (g * v * a u) := by rw [hbg, map_mul, hag]
    _ = v * a u := by group
    _ = v * u * (u⁻¹ * a u) := by group
    _ = u * v * (u⁻¹ * a u) := by rw [cu v]

/-- `grp.nilpotent.false-central-automorphisms-homomorphic-to-hom.witness` -/
theorem central_automorphisms_not_hom :
    (∃ a : MulAut (Multiplicative (ZMod 3)),
      (∀ g, a g = g⁻¹) ∧ (∀ g, g⁻¹ * a g ∈ center (Multiplicative (ZMod 3))) ∧ orderOf a = 2 ∧
      (∀ g, g⁻¹ * a g = g) ∧
      orderOf (MonoidHom.id (Multiplicative (ZMod 3))) = 3 ∧
      (∃ z, z⁻¹ * a z ≠ 1)) ∧
    Nonempty ((Multiplicative (ZMod 3) →* Multiplicative (ZMod 3)) ≃* Multiplicative (ZMod 3)) ∧
    (¬ ∃ F : MulAut (Multiplicative (ZMod 3)) →*
        (Multiplicative (ZMod 3) →* Multiplicative (ZMod 3)),
      ∀ a g, F a g = g⁻¹ * a g) ∧
    (∀ (G : Type*) [Group G] (a b : MulAut G), (∀ g, g⁻¹ * a g ∈ center G) →
      (∀ g, g⁻¹ * b g ∈ center G) → ∀ g,
      g⁻¹ * (a * b) g = g⁻¹ * b g * (g⁻¹ * a g) * ((g⁻¹ * b g)⁻¹ * a (g⁻¹ * b g))) ∧
    (∀ (G : Type*) [Group G] (a b : MulAut G), (∀ g, g⁻¹ * a g ∈ center G) →
      (∀ g, g⁻¹ * b g ∈ center G) → (∀ z ∈ center G, a z = z) → ∀ g,
      g⁻¹ * (a * b) g = g⁻¹ * b g * (g⁻¹ * a g)) := by
  have hcenter : ∀ x : Multiplicative (ZMod 3), x ∈ center (Multiplicative (ZMod 3)) := by
    intro x
    rw [mem_center_iff]; intro y; exact mul_comm y x
  let a : MulAut (Multiplicative (ZMod 3)) := MulEquiv.inv _
  have ha : ∀ g, a g = g⁻¹ := fun _ => rfl
  have hf : ∀ g : Multiplicative (ZMod 3), g⁻¹ * g⁻¹ = g := by decide
  have hid : orderOf (MonoidHom.id (Multiplicative (ZMod 3))) = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · refine MonoidHom.ext fun x => ?_
      show x ^ 3 = 1
      revert x; decide
    · intro h
      have := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
      exact absurd this (by decide)
  have ha2 : orderOf a = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · ext x
      show (x⁻¹)⁻¹ = x
      exact inv_inv x
    · intro h
      have := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
      exact absurd this (by decide)
  refine ⟨⟨a, ha, fun g => hcenter _, ha2, fun g => by rw [ha, hf], hid,
    ⟨Multiplicative.ofAdd (1 : ZMod 3), by rw [ha, hf]; decide⟩⟩, ?_, ?_, ?_⟩
  · let ev : (Multiplicative (ZMod 3) →* Multiplicative (ZMod 3)) →* Multiplicative (ZMod 3) :=
      { toFun := fun f => f (Multiplicative.ofAdd 1)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have gen : ∀ x : Multiplicative (ZMod 3), x = Multiplicative.ofAdd 1 ^ x.toAdd.val := by
      decide
    refine ⟨MulEquiv.ofBijective ev ⟨?_, ?_⟩⟩
    · intro f g h
      refine MonoidHom.ext fun x => ?_
      rw [gen x, map_pow, map_pow]
      exact congrArg (fun z => z ^ x.toAdd.val) h
    · intro y
      refine ⟨powMonoidHom y.toAdd.val, ?_⟩
      show Multiplicative.ofAdd (1 : ZMod 3) ^ y.toAdd.val = y
      exact (gen y).symm
  · rintro ⟨F, hF⟩
    have h1 : F a = MonoidHom.id _ := by
      refine MonoidHom.ext fun g => ?_
      rw [hF, ha, hf]; rfl
    have h2 : a ^ 2 = 1 := by rw [← ha2]; exact pow_orderOf_eq_one a
    have h3 : (MonoidHom.id (Multiplicative (ZMod 3))) ^ 2 = 1 := by
      rw [← h1, ← map_pow, h2, map_one]
    have := orderOf_dvd_of_pow_eq_one h3
    rw [hid] at this
    omega
  · exact ⟨fun G _ a b ha hb g => central_composite a b ha hb g, fun G _ a b ha hb hfix g => by
      rw [central_composite a b ha hb g, hfix _ (hb g), inv_mul_cancel, mul_one]⟩

/-! ### The centre is not fully invariant -/

/-- `grp.nilpotent.false-centre-is-fully-invariant.witness` -/
theorem centre_not_fully_invariant :
    let G := Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)
    let z : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    (∃ φ : G →* G,
      (∀ (k : ℕ) (σ : Equiv.Perm (Fin 3)), φ (z ^ k, σ) = (1, t ^ k)) ∧
      center G = (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥ ∧
      (z, 1) ∈ center G ∧ φ (z, 1) = (1, t) ∧ (1, t) ∉ center G ∧
      ¬ (upperCentralSeries G 1).map φ ≤ upperCentralSeries G 1 ∧
      (1, Equiv.swap 0 2) ∉ φ.range ∧
      (1, t) * (1, Equiv.swap 0 2) ≠ (1, Equiv.swap 0 2) * (1, t)) ∧
    ¬ ∀ (H : Type) [Group H] (n : ℕ) (f : H →* H),
      (upperCentralSeries H n).map f ≤ upperCentralSeries H n := by
  intro G z t
  let ψ : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) :=
    { toFun := fun x => t ^ x.toAdd.val
      map_one' := by decide
      map_mul' := by
        show ∀ x y : Multiplicative (ZMod 2), _
        unfold t
        decide }
  let φ : G →* G := (MonoidHom.inr _ _).comp (ψ.comp (MonoidHom.fst _ _))
  have hψ : ∀ k : ℕ, ψ (z ^ k) = t ^ k := by
    intro k
    rw [map_pow]
    have : ψ z = t := by
      show t ^ (1 : ZMod 2).val = t
      rw [ZMod.val_one, pow_one]
    rw [this]
  have c3 : ∀ σ : Equiv.Perm (Fin 3), (∀ τ, τ * σ = σ * τ) → σ = 1 := by decide
  have hc : center G = (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥ := by
    ext ⟨x, σ⟩
    rw [mem_center_iff, mem_prod, mem_bot]
    constructor
    · intro h
      refine ⟨mem_top _, c3 σ fun τ => ?_⟩
      exact congrArg Prod.snd (h (1, τ))
    · rintro ⟨-, h⟩ ⟨y, τ⟩
      change σ = 1 at h
      subst h
      exact Prod.ext (mul_comm y x) (show τ * 1 = 1 * τ by rw [mul_one, one_mul])
  have ht : t ≠ 1 := by unfold t; decide
  have h1 : (z, (1 : Equiv.Perm (Fin 3))) ∈ center G := by
    rw [hc, mem_prod]; exact ⟨mem_top _, one_mem _⟩
  have h2 : φ (z, 1) = (1, t) := by
    have := hψ 1
    rw [pow_one, pow_one] at this
    show ((1 : Multiplicative (ZMod 2)), ψ z) = (1, t)
    rw [this]
  have h3 : ((1 : Multiplicative (ZMod 2)), t) ∉ center G := by
    rw [hc, mem_prod]; rintro ⟨-, h⟩; exact ht (mem_bot.1 h)
  have h4 : ¬ (upperCentralSeries G 1).map φ ≤ upperCentralSeries G 1 := by
    rw [upperCentralSeries_one]
    intro h
    exact h3 (h2 ▸ h (mem_map_of_mem φ h1))
  refine ⟨⟨φ, ?_, hc, h1, h2, h3, h4, ?_, ?_⟩, fun h => h4 (h G 1 φ)⟩
  · intro k σ
    show ((1 : Multiplicative (ZMod 2)), ψ (z ^ k)) = (1, t ^ k)
    rw [hψ]
  · rintro ⟨⟨x, σ⟩, h⟩
    have h' : ψ x = Equiv.swap 0 2 := congrArg Prod.snd h
    have key : ∀ x : Multiplicative (ZMod 2),
        (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ^ x.toAdd.val ≠ Equiv.swap 0 2 := by decide
    exact key x h'
  · intro h
    have h' : t * Equiv.swap 0 2 = Equiv.swap 0 2 * t := congrArg Prod.snd h
    revert h'; unfold t; decide

/-! ### Class and derived length -/

/-- `grp.nilpotent.false-class-equals-derived-length.witness` -/
theorem class_ne_derived_length :
    (Nat.card (DihedralGroup 8) = 16 ∧
      (∃ _ : IsNilpotent (DihedralGroup 8), nilpotencyClass (DihedralGroup 8) = 3) ∧
      commutator (DihedralGroup 8) = zpowers (DihedralGroup.r 2) ∧
      IsMulCommutative (commutator (DihedralGroup 8)) ∧
      Subgroup.derivedSeries (DihedralGroup 8) 1 ≠ ⊥ ∧ Subgroup.derivedSeries (DihedralGroup 8) 2 = ⊥) ∧
    (∀ (G : Type*) [Group G] [IsNilpotent G], nilpotencyClass G ≤ 2 →
      Subgroup.derivedSeries G (nilpotencyClass G) = ⊥ ∧
      ∀ k < nilpotencyClass G, Subgroup.derivedSeries G k ≠ ⊥) := by
  constructor
  · have c : commutator (DihedralGroup 8) = zpowers (DihedralGroup.r 2) := commutator_dihedral
    have l1 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 1 = zpowers (DihedralGroup.r 2) := by
      rw [top_lowerCentralSeries_one, c]
    have l2 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 2 ≤ zpowers (DihedralGroup.r 4) := by
      rw [Subgroup.lowerCentralSeries_succ, l1]
      have := step_dihedral (n := 8) 2
      rwa [show (2 * 2 : ZMod 8) = 4 by decide] at this
    have l3 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ := by
      rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ]
      refine (commutator_mono l2 le_rfl).trans ?_
      have := step_dihedral (n := 8) 4
      rwa [show (2 * 4 : ZMod 8) = 0 by decide, ← DihedralGroup.one_def, zpowers_one_eq_bot] at this
    have nil : IsNilpotent (DihedralGroup 8) := nilpotent_iff_lowerCentralSeries.2 ⟨3, l3⟩
    have n2 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 2 ≠ ⊥ := by
      intro h
      have m : (DihedralGroup.r 4 : DihedralGroup 8) ∈ (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 2 := by
        rw [show (DihedralGroup.r 4 : DihedralGroup 8)
            = ⁅(DihedralGroup.r 2 : DihedralGroup 8), DihedralGroup.sr 0⁆ by
              rw [comm_r_sr]; congr 1]
        refine commutator_mem_commutator ?_ (mem_top _)
        rw [l1]; exact mem_zpowers _
      rw [h, mem_bot] at m
      exact absurd m (by decide)
    have cl : nilpotencyClass (DihedralGroup 8) = 3 := by
      apply le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 l3)
      by_contra h
      exact n2 (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega))
    have comm : ⁅zpowers (DihedralGroup.r 2 : DihedralGroup 8),
        zpowers (DihedralGroup.r 2 : DihedralGroup 8)⁆ = ⊥ := by
      rw [commutator_eq_bot_iff_le_centralizer]
      exact le_centralizer _
    have mc : IsMulCommutative (commutator (DihedralGroup 8)) := by
      rw [c]; infer_instance
    refine ⟨by rw [DihedralGroup.nat_card], ⟨nil, cl⟩, c, mc, ?_, ?_⟩
    · rw [Subgroup.derivedSeries_one, c, Ne, zpowers_eq_bot]; decide
    · rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, c, comm]
  · intro G _ _ h
    have le : ∀ k, (⊤ : Subgroup G).lowerCentralSeries k = ⊥ → nilpotencyClass G ≤ k := fun k hk =>
      lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 hk
    have bot : (⊤ : Subgroup G).lowerCentralSeries (nilpotencyClass G) = ⊥ :=
      lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 le_rfl
    have nz : ∀ k < nilpotencyClass G, Subgroup.derivedSeries G k ≠ ⊥ := by
      intro k hk hd
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · have : (⊤ : Subgroup G).lowerCentralSeries 0 = ⊥ := hd
        have := le 0 this
        omega
      · have : (⊤ : Subgroup G).lowerCentralSeries 1 = ⊥ := by
          rw [top_lowerCentralSeries_one, ← Subgroup.derivedSeries_one]; exact hd
        have := le 1 this
        omega
    refine ⟨?_, nz⟩
    have : nilpotencyClass G = 0 ∨ nilpotencyClass G = 1 ∨ nilpotencyClass G = 2 := by omega
    rcases this with hc | hc | hc <;> rw [hc] at bot ⊢
    · exact bot
    · rw [Subgroup.derivedSeries_one, ← top_lowerCentralSeries_one]; exact bot
    · rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
      rw [Subgroup.lowerCentralSeries_succ, top_lowerCentralSeries_one,
        commutator_eq_bot_iff_le_centralizer] at bot
      rw [commutator_eq_bot_iff_le_centralizer]
      exact bot.trans (centralizer_le (Set.subset_univ _))

/-! ### Commutators of subgroups -/

theorem zp_two {G : Type*} [Group G] {h x : G} (h2 : h * h = 1) (hx : x ∈ zpowers h) :
    x = 1 ∨ x = h := by
  obtain ⟨t, rfl⟩ := hx
  have hz : h ^ (2 : ℤ) = 1 := by rw [zpow_two, h2]
  rcases Int.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · left; show h ^ (s + s) = 1; rw [← two_mul, zpow_mul, hz, one_zpow]
  · right; show h ^ (2 * s + 1) = h; rw [zpow_add, zpow_mul, hz, one_zpow, one_mul, zpow_one]

theorem comm_involutions {G : Type*} [Group G] {h l : G} (h2 : h * h = 1) (l2 : l * l = 1) :
    ⁅zpowers h, zpowers l⁆ = zpowers ⁅h, l⁆ := by
  apply le_antisymm
  · rw [commutator_le]
    intro x hx y hy
    rcases zp_two h2 hx with rfl | rfl
    · rw [commutatorElement_one_left]; exact one_mem _
    rcases zp_two l2 hy with rfl | rfl
    · rw [commutatorElement_one_right]; exact one_mem _
    exact mem_zpowers _
  · rw [zpowers_le]; exact commutator_mem_commutator (mem_zpowers _) (mem_zpowers _)

theorem prime_derived_product {G : Type*} [Group G] (hp : (Nat.card (commutator G)).Prime)
    (H K L M : Subgroup G) (hM : (M : Set G) = (H : Set G) * (K : Set G)) :
    (SetLike.coe ⁅M, L⁆ : Set G) = (SetLike.coe ⁅H, L⁆ : Set G) * (SetLike.coe ⁅K, L⁆ : Set G) := by
  have : Finite (commutator G) := Nat.finite_of_card_ne_zero hp.ne_zero
  have hH : H ≤ M := fun h hh => by
    have : h ∈ (H : Set G) * (K : Set G) := ⟨h, hh, 1, K.one_mem, mul_one h⟩
    rwa [← hM] at this
  have hK : K ≤ M := fun k hk => by
    have : k ∈ (H : Set G) * (K : Set G) := ⟨1, H.one_mem, k, hk, one_mul k⟩
    rwa [← hM] at this
  have leD : ∀ A B : Subgroup G, ⁅A, B⁆ ≤ commutator G := fun A B => by
    rw [_root_.commutator_def]; exact commutator_mono le_top le_top
  have dich : ∀ A : Subgroup G, A ≤ commutator G → A = ⊥ ∨ A = commutator G := by
    intro A hA
    rcases (Nat.dvd_prime hp).1 (card_dvd_of_le hA) with h | h
    · exact Or.inl (eq_bot_of_card_eq A h)
    · exact Or.inr (eq_of_le_of_card_ge hA h.ge)
  apply Set.Subset.antisymm
  · intro x hx
    rcases dich _ (leD H L) with h1 | h1
    · rcases dich _ (leD K L) with h2 | h2
      · have h3 : ⁅M, L⁆ = ⊥ := by
          rw [commutator_eq_bot_iff_le_centralizer] at h1 h2 ⊢
          intro m hm
          have : m ∈ (H : Set G) * (K : Set G) := by rw [← hM]; exact hm
          obtain ⟨h, hh, k, hk, rfl⟩ := this
          exact mul_mem (h1 hh) (h2 hk)
        rw [h3] at hx
        refine ⟨1, one_mem _, x, ?_, one_mul x⟩
        rw [mem_bot.1 hx]; exact one_mem _
      · refine ⟨1, one_mem _, x, ?_, one_mul x⟩
        rw [h2]; exact leD M L hx
    · refine ⟨x, ?_, 1, one_mem _, mul_one x⟩
      rw [h1]; exact leD M L hx
  · rintro x ⟨a, ha, b, hb, rfl⟩
    exact mul_mem (commutator_mono hH le_rfl ha) (commutator_mono hK le_rfl hb)

theorem comm_le_alt (n : ℕ) (A B : Subgroup (Equiv.Perm (Fin n))) :
    ⁅A, B⁆ ≤ alternatingGroup (Fin n) := by
  rw [commutator_le]
  intro x _ y _
  rw [Equiv.Perm.mem_alternatingGroup, commutatorElement_def]
  simp only [map_mul, map_inv]
  rw [mul_comm (Equiv.Perm.sign x), mul_inv_cancel_right, mul_inv_cancel]

theorem alt3_le (S : Subgroup (Equiv.Perm (Fin 3))) (c : Equiv.Perm (Fin 3))
    (hc : Equiv.Perm.sign c = 1) (h1 : c ≠ 1) (hS : c ∈ S) : alternatingGroup (Fin 3) ≤ S := by
  have key : ∀ c x : Equiv.Perm (Fin 3), Equiv.Perm.sign c = 1 → c ≠ 1 → Equiv.Perm.sign x = 1 →
      x = 1 ∨ x = c ∨ x = c * c := by decide
  intro x hx
  rcases key c x hc h1 (Equiv.Perm.mem_alternatingGroup.1 hx) with rfl | rfl | rfl
  · exact one_mem _
  · exact hS
  · exact mul_mem hS hS

theorem comm3_eq (A B : Subgroup (Equiv.Perm (Fin 3))) (x y : Equiv.Perm (Fin 3))
    (hx : x ∈ A) (hy : y ∈ B) (h : ⁅x, y⁆ ≠ 1) : ⁅A, B⁆ = alternatingGroup (Fin 3) := by
  have m := commutator_mem_commutator hx hy
  exact le_antisymm (comm_le_alt 3 A B)
    (alt3_le _ _ (Equiv.Perm.mem_alternatingGroup.1 (comm_le_alt 3 A B m)) h m)

/-- `grp.nilpotent.false-commutator-of-product-without-normality.witness` -/
theorem commutator_of_product_needs_normality :
    let h : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    let k : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    let l : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let H := zpowers h
    let K := zpowers k
    let L := zpowers l
    (∃ M : Subgroup (Equiv.Perm (Fin 4)),
      (M : Set (Equiv.Perm (Fin 4))) = (H : Set _) * (K : Set _) ∧
      (M : Set (Equiv.Perm (Fin 4))) = {1, k, Equiv.swap 1 2, h} ∧
      ⁅H, L⁆ = zpowers (Equiv.swap 0 1 * Equiv.swap 2 3) ∧
      ⁅K, L⁆ = zpowers ⁅k, l⁆ ∧ (⁅k, l⁆ = Equiv.swap 0 1 * Equiv.swap 1 3 ∨
        ⁅k, l⁆ = Equiv.swap 0 3 * Equiv.swap 3 1) ∧
      ((SetLike.coe ⁅H, L⁆ : Set (Equiv.Perm (Fin 4))) * (SetLike.coe ⁅K, L⁆ : Set _)).ncard = 6 ∧
      (¬ ∃ S : Subgroup (Equiv.Perm (Fin 4)),
        (S : Set (Equiv.Perm (Fin 4))) = (SetLike.coe ⁅H, L⁆ : Set _) * (SetLike.coe ⁅K, L⁆ : Set _)) ∧
      ⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆ ∈ ⁅M, L⁆ ∧
      (⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆).IsThreeCycle ∧
      ⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆ ∉
        (SetLike.coe ⁅H, L⁆ : Set (Equiv.Perm (Fin 4))) * (SetLike.coe ⁅K, L⁆ : Set _) ∧
      (⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆)⁻¹ ∉
        (SetLike.coe ⁅H, L⁆ : Set (Equiv.Perm (Fin 4))) * (SetLike.coe ⁅K, L⁆ : Set _) ∧
      ⁅M, L⁆ = alternatingGroup (Fin 4) ∧
      (SetLike.coe ⁅M, L⁆ : Set (Equiv.Perm (Fin 4))) ≠ (SetLike.coe ⁅H, L⁆ : Set _) * (SetLike.coe ⁅K, L⁆ : Set _) ∧
      k * ⁅h, l⁆ * k⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
      k * ⁅h, l⁆ * k⁻¹ ∉ ⁅H, L⁆) ∧
    (∀ A B C M : Subgroup (Equiv.Perm (Fin 3)),
      (M : Set (Equiv.Perm (Fin 3))) = (A : Set _) * (B : Set _) →
      (SetLike.coe ⁅M, C⁆ : Set (Equiv.Perm (Fin 3))) = (SetLike.coe ⁅A, C⁆ : Set _) * (SetLike.coe ⁅B, C⁆ : Set _)) ∧
    (let A := zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))
     let B := zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3))
     ⁅A, B⁆ = alternatingGroup (Fin 3) ∧ ⁅A, B⁆ ⊓ A = ⊥ ∧ ⁅A, B⁆ ⊓ B = ⊥) := by
  intro h k l H K L
  have h2 : h * h = 1 := by unfold h; decide
  have k2 : k * k = 1 := by unfold k; decide
  have l2 : l * l = 1 := by unfold l; decide
  refine ⟨?_, ?_, ?_⟩
  · let M : Subgroup (Equiv.Perm (Fin 4)) :=
      { carrier := {x | x = 1 ∨ x = k ∨ x = Equiv.swap 1 2 ∨ x = h}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq] <;> unfold h k <;> decide
        inv_mem' := by
          rintro a (rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq] <;> unfold h k <;> decide }
    have memM : ∀ x, x ∈ M ↔ x = 1 ∨ x = k ∨ x = Equiv.swap 1 2 ∨ x = h := fun _ => Iff.rfl
    have hu : ⁅h, l⁆ = Equiv.swap 0 1 * Equiv.swap 2 3 := by
      unfold h l; decide
    set u : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hu'
    set v : Equiv.Perm (Fin 4) := ⁅k, l⁆ with hv
    have u2 : u * u = 1 := by unfold u; decide
    have v3 : v ^ 3 = 1 := by unfold v k l; decide
    have HL : ⁅H, L⁆ = zpowers u := by
      rw [← hu]; exact comm_involutions h2 l2
    have KL : ⁅K, L⁆ = zpowers v := comm_involutions k2 l2
    have zv : ∀ x, x ∈ zpowers v ↔ x = 1 ∨ x = v ∨ x = v * v := by
      intro x
      constructor
      · rintro ⟨t, rfl⟩
        have hz : v ^ (3 : ℤ) = 1 := by exact_mod_cast v3
        have : v ^ t = v ^ (t % 3) := by
          conv_lhs => rw [← Int.mul_ediv_add_emod t 3, zpow_add, zpow_mul, hz, one_zpow, one_mul]
        show v ^ t = 1 ∨ v ^ t = v ∨ v ^ t = v * v
        rw [this]
        have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases this with h | h | h <;> rw [h]
        · exact Or.inl (zpow_zero v)
        · exact Or.inr (Or.inl (zpow_one v))
        · exact Or.inr (Or.inr (zpow_two v))
      · rintro (rfl | rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
        · exact mul_mem (mem_zpowers _) (mem_zpowers _)
    have zu : ∀ x, x ∈ zpowers u ↔ x = 1 ∨ x = u := by
      intro x
      refine ⟨zp_two u2, ?_⟩
      rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
    have P : (SetLike.coe ⁅H, L⁆ : Set (Equiv.Perm (Fin 4))) * (SetLike.coe ⁅K, L⁆ : Set _)
        = (({1, u} : Finset (Equiv.Perm (Fin 4))) * {1, v, v * v} : Finset _) := by
      rw [HL, KL, Finset.coe_mul]
      congr 1
      · ext x; simp only [SetLike.mem_coe, zu, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
      · ext x; simp only [SetLike.mem_coe, zv, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
    have six : (({1, u} : Finset (Equiv.Perm (Fin 4))) * {1, v, v * v}).card = 6 := by
      unfold u v k l; decide
    have lM : (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) ∈ M := (memM _).2 (Or.inr (Or.inr (Or.inl rfl)))
    have mem12 : ⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆ ∈ ⁅M, L⁆ :=
      commutator_mem_commutator lM (mem_zpowers _)
    have not12 : ⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆ ∉
        (({1, u} : Finset (Equiv.Perm (Fin 4))) * {1, v, v * v} : Finset _) := by
      unfold u v k l; decide
    have not12' : (⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆)⁻¹ ∉
        (({1, u} : Finset (Equiv.Perm (Fin 4))) * {1, v, v * v} : Finset _) := by
      unfold u v k l; decide
    have um : u ∈ ⁅M, L⁆ := by
      rw [← hu]
      exact commutator_mem_commutator ((memM _).2 (Or.inr (Or.inr (Or.inr rfl)))) (mem_zpowers _)
    have vm : v ∈ ⁅M, L⁆ :=
      commutator_mem_commutator ((memM _).2 (Or.inr (Or.inl rfl))) (mem_zpowers _)
    have alt : ⁅M, L⁆ = alternatingGroup (Fin 4) := by
      refine le_antisymm (comm_le_alt 4 M L) fun x hx => ?_
      have words : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
          ∃ i j : Fin 3, ∃ e : Fin 2, x = v ^ i.val * u ^ e.val * v ^ j.val := by
        unfold u v k l; decide
      obtain ⟨i, j, e, rfl⟩ := words x (Equiv.Perm.mem_alternatingGroup.1 hx)
      exact mul_mem (mul_mem (pow_mem vm _) (pow_mem um _)) (pow_mem vm _)
    have conj : k * ⁅h, l⁆ * k⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 := by
      rw [hu]; unfold u k; decide
    refine ⟨M, ?_, ?_, HL, KL, ?_, ?_, ?_, mem12, ?_, ?_, ?_, alt, ?_, conj, ?_⟩
    · ext x
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨1, one_mem _, 1, one_mem _, mul_one _⟩
        · exact ⟨1, one_mem _, k, mem_zpowers _, one_mul _⟩
        · refine ⟨h, mem_zpowers _, k, mem_zpowers _, ?_⟩
          show h * k = Equiv.swap 1 2
          unfold h k; decide
        · exact ⟨h, mem_zpowers _, 1, one_mem _, mul_one _⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        refine mul_mem (s := M) ?_ ?_
        · rcases zp_two h2 ha with rfl | rfl
          · exact one_mem _
          · exact (memM _).2 (Or.inr (Or.inr (Or.inr rfl)))
        · rcases zp_two k2 hb with rfl | rfl
          · exact one_mem _
          · exact (memM _).2 (Or.inr (Or.inl rfl))
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe, memM]
    · unfold v k l; decide
    · rw [P, Set.ncard_coe_finset, six]
    · rintro ⟨S, hS⟩
      have d := card_subgroup_dvd_card S
      have c : Nat.card S = 6 := by
        rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hS, P, Set.ncard_coe_finset, six]
      have uS : u ∈ S := by
        have : u ∈ (S : Set (Equiv.Perm (Fin 4))) := by
          rw [hS, P, Finset.mem_coe]; unfold u v k l; decide
        exact this
      have vS : v ∈ S := by
        have : v ∈ (S : Set (Equiv.Perm (Fin 4))) := by
          rw [hS, P, Finset.mem_coe]; unfold u v k l; decide
        exact this
      have : v * u ∈ (S : Set (Equiv.Perm (Fin 4))) := mul_mem vS uS
      rw [hS, P, Finset.mem_coe] at this
      revert this; unfold u v k l; decide
    · unfold l
      rw [← _root_.card_supportFinset_eq_three_iff]; decide
    · rw [P, Finset.mem_coe]; exact not12
    · rw [P, Finset.mem_coe]; exact not12'
    · intro e
      have : ⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 4)), l⁆ ∈ (SetLike.coe ⁅M, L⁆ : Set _) := mem12
      rw [e, P, Finset.mem_coe] at this
      exact not12 this
    · rw [conj, HL, zu]; unfold u; decide
  · intro A B C M hM
    have d : commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
      rw [_root_.commutator_def]
      exact comm3_eq ⊤ ⊤ (Equiv.swap 0 1) (Equiv.swap 0 2) (mem_top _) (mem_top _) (by decide)
    refine prime_derived_product ?_ A B C M hM
    rw [d, Nat.card_eq_fintype_card]
    have : Fintype.card (alternatingGroup (Fin 3)) = 3 := by decide
    rw [this]; exact Nat.prime_three
  · intro A B
    have e : ⁅A, B⁆ = alternatingGroup (Fin 3) :=
      comm3_eq A B (Equiv.swap 0 1) (Equiv.swap 0 2) (mem_zpowers _) (mem_zpowers _) (by decide)
    have triv : ∀ s : Equiv.Perm (Fin 3), s * s = 1 → Equiv.Perm.sign s ≠ 1 →
        alternatingGroup (Fin 3) ⊓ zpowers s = ⊥ := by
      intro s s2 ss
      rw [eq_bot_iff]
      rintro x ⟨hx, hs⟩
      rcases zp_two s2 hs with rfl | rfl
      · exact one_mem _
      · exact absurd (Equiv.Perm.mem_alternatingGroup.1 hx) ss
    refine ⟨e, ?_, ?_⟩
    · rw [e]; exact triv _ (by decide) (by decide)
    · rw [e]; exact triv _ (by decide) (by decide)

theorem three_subgroups {G : Type*} [Group G] (X Y Z : Subgroup G) [X.Normal] [Y.Normal]
    [Z.Normal] : ⁅⁅X, Y⁆, Z⁆ ≤ ⁅⁅Y, Z⁆, X⁆ ⊔ ⁅⁅Z, X⁆, Y⁆ := by
  have key : ∀ (N : Subgroup G) [N.Normal], ⁅⁅Y, Z⁆, X⁆ ≤ N → ⁅⁅Z, X⁆, Y⁆ ≤ N →
      ⁅⁅X, Y⁆, Z⁆ ≤ N := by
    intro N _ h1 h2
    have push : ∀ S : Subgroup G, S.map (QuotientGroup.mk' N) = ⊥ ↔ S ≤ N := by
      intro S
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    rw [← push, map_commutator, map_commutator]
    refine commutator_commutator_eq_bot_of_rotate ?_ ?_
    · rw [← map_commutator, ← map_commutator, push]; exact h1
    · rw [← map_commutator, ← map_commutator, push]; exact h2
  exact key _ le_sup_left le_sup_right

/-- `grp.nilpotent.false-commutator-of-subgroups-associative.witness` -/
theorem commutator_not_associative :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let H := zpowers a
    let A := alternatingGroup (Fin 3)
    (⁅H, H⁆ = ⊥ ∧ ⁅⁅H, H⁆, (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ = ⊥ ∧
      ⁅H, (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ = A ∧ ⁅a, b⁆.IsThreeCycle ∧
      commutator (Equiv.Perm (Fin 3)) = A ∧ ⁅H, A⁆ = A ∧
      ⁅H, ⁅H, (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆⁆ = A ∧ A ≠ ⊥) ∧
    (⁅⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆, A⁆ = ⊥ ∧
      ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), A⁆⁆ = A) ∧
    (⁅⁅a, a⁆, b⁆ = 1 ∧ ⁅a, ⁅a, b⁆⁆ ≠ 1) ∧
    (¬ ∀ (G : Type) [Group G] (X Y Z : Subgroup G), ⁅⁅X, Y⁆, Z⁆ = ⁅X, ⁅Y, Z⁆⁆) ∧
    (∀ (G : Type*) [Group G] (X Y Z : Subgroup G) [X.Normal] [Y.Normal] [Z.Normal],
      ⁅⁅X, Y⁆, Z⁆ ≤ ⁅⁅Y, Z⁆, X⁆ ⊔ ⁅⁅Z, X⁆, Y⁆) := by
  intro a b H A
  have aH : a ∈ H := mem_zpowers _
  have HH : ⁅H, H⁆ = ⊥ := by
    rw [commutator_eq_bot_iff_le_centralizer]; exact le_centralizer _
  have HHt : ⁅⁅H, H⁆, (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ = ⊥ := by
    rw [HH, commutator_bot_left]
  have Ht : ⁅H, (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ = A :=
    comm3_eq H ⊤ a b aH (mem_top _) (by unfold a b; decide)
  have tt : ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ = A :=
    comm3_eq ⊤ ⊤ a b (mem_top _) (mem_top _) (by unfold a b; decide)
  have abA : ⁅a, b⁆ ∈ A := by
    unfold A a b; rw [Equiv.Perm.mem_alternatingGroup]; decide
  have HA : ⁅H, A⁆ = A := comm3_eq H A a ⁅a, b⁆ aH abA (by unfold a b; decide)
  have tA : ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), A⁆ = A :=
    comm3_eq ⊤ A a ⁅a, b⁆ (mem_top _) abA (by unfold a b; decide)
  have AA : ⁅A, A⁆ = ⊥ := by
    rw [commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [mem_centralizer_iff]
    intro y hy
    have key : ∀ x y : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 →
        y * x = x * y := by decide
    exact key x y (Equiv.Perm.mem_alternatingGroup.1 hx) (Equiv.Perm.mem_alternatingGroup.1 hy)
  have Ane : A ≠ ⊥ := by
    intro h
    rw [h, mem_bot] at abA
    revert abA; unfold a b; decide
  have HHtop : ⁅H, ⁅H, (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆⁆ = A := by rw [Ht, HA]
  refine ⟨⟨HH, HHt, Ht, ?_, ?_, HA, HHtop, Ane⟩, ⟨by rw [tt, AA], by rw [tA, tA]⟩,
    ⟨by unfold a b; decide, by unfold a b; decide⟩, ?_, ?_⟩
  · unfold a b
    rw [← _root_.card_supportFinset_eq_three_iff]; decide
  · rw [_root_.commutator_def]; exact tt
  · intro h
    have e := h (Equiv.Perm (Fin 3)) H H ⊤
    rw [HHt, HHtop] at e
    exact Ane e.symm
  · intro G _ X Y Z _ _ _
    exact three_subgroups X Y Z

end Arche.Lessons.Sol.L6.B08
