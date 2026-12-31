import Mathlib

namespace Trial

open Equiv Equiv.Perm QuaternionGroup Subgroup

abbrev S3 := Perm (Fin 3)
abbrev Q8 := QuaternionGroup 2
abbrev C2 := Multiplicative (ZMod 2)

def t01 : S3 := Equiv.swap 0 1
def t02 : S3 := Equiv.swap 0 2
def t12 : S3 := Equiv.swap 1 2

lemma ne01 : (0 : Fin 3) ≠ 1 := by decide
lemma ne02 : (0 : Fin 3) ≠ 2 := by decide
lemma ne12 : (1 : Fin 3) ≠ 2 := by decide

lemma order_swap {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    orderOf (Equiv.swap x y) = 2 := by
  apply orderOf_eq_prime
  · exact swap_mul_self x y
  · exact swap_ne_one h

lemma order_t01 : orderOf t01 = 2 := order_swap ne01
lemma order_t02 : orderOf t02 = 2 := order_swap ne02
lemma order_t12 : orderOf t12 = 2 := order_swap ne12

def H01 : Subgroup S3 := zpowers t01
def H02 : Subgroup S3 := zpowers t02
def H12 : Subgroup S3 := zpowers t12

lemma card_H01 : Nat.card H01 = 2 := by rw [Nat.card_zpowers, order_t01]
lemma card_H02 : Nat.card H02 = 2 := by rw [Nat.card_zpowers, order_t02]
lemma card_H12 : Nat.card H12 = 2 := by rw [Nat.card_zpowers, order_t12]

lemma mem_zpowers_order_two {G : Type*} [Group G] {g x : G} (hg : orderOf g = 2) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_orderOf_ne_zero.mpr (by rw [hg]; decide)
  constructor
  · intro hx
    have hx' := (hfin.mem_zpowers_iff_mem_range_orderOf (y := x)).mp hx
    rw [hg] at hx'
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx'
    rw [Finset.mem_range] at hn
    interval_cases n
    · exact Or.inl (pow_zero _)
    · exact Or.inr (pow_one _)
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers g

lemma H01_ne_H02 : H01 ≠ H02 := by
  intro h
  have : t01 ∈ H02 := h ▸ mem_zpowers t01
  rcases (mem_zpowers_order_two order_t02).mp this with h1 | h2
  · exact ne01 (by simpa [t01] using h1)
  · have : Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 2 := h2
    have : (1 : Fin 3) = 2 := by simpa [swap_apply_left] using congrArg (fun f => f 0) this
    cases this

lemma H01_ne_H12 : H01 ≠ H12 := by
  intro h
  have : t01 ∈ H12 := h ▸ mem_zpowers t01
  rcases (mem_zpowers_order_two order_t12).mp this with h1 | h2
  · exact ne01 (by simpa [t01] using h1)
  · have : Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 := h2
    have : (1 : Fin 3) = 2 := by simpa [swap_apply_left] using congrArg (fun f => f 0) this
    cases this

lemma H02_ne_H12 : H02 ≠ H12 := by
  intro h
  have : t02 ∈ H12 := h ▸ mem_zpowers t02
  rcases (mem_zpowers_order_two order_t12).mp this with h1 | h2
  · exact ne02 (by simpa [t02] using h1)
  · have : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 1 2 := h2
    have : (2 : Fin 3) = 1 := by simpa [swap_apply_left] using congrArg (fun f => f 0) this
    cases this

lemma A3_index : (alternatingGroup (Fin 3)).index = 2 :=
  alternatingGroup.index_eq_two

lemma A3_card : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

def cyc : S3 := c[0, 1, 2]
def cycInv : S3 := c[0, 2, 1]

lemma cyc_isThree : cyc.IsThreeCycle := by decide
lemma cycInv_isThree : cycInv.IsThreeCycle := by decide

lemma cyc_mem : cyc ∈ alternatingGroup (Fin 3) :=
  IsThreeCycle.mem_alternatingGroup cyc_isThree

lemma cycInv_mem : cycInv ∈ alternatingGroup (Fin 3) :=
  IsThreeCycle.mem_alternatingGroup cycInv_isThree

lemma order_cyc : orderOf cyc = 3 := IsThreeCycle.orderOf cyc_isThree
lemma order_cycInv : orderOf cycInv = 3 := IsThreeCycle.orderOf cycInv_isThree

lemma cyc_ne_cycInv : cyc ≠ cycInv := by
  intro h
  have : (1 : Fin 3) = 2 := by simpa [cyc, cycInv] using congrArg (fun f : S3 => f 0) h
  cases this

lemma unique_index_two_S3 (H : Subgroup S3) (h : H.index = 2) :
    H = alternatingGroup (Fin 3) :=
  eq_alternatingGroup_of_index_eq_two h

lemma card_index_two_S3 : Nat.card {H : Subgroup S3 // H.index = 2} = 1 := by
  have : Unique {H : Subgroup S3 // H.index = 2} :=
    { default := ⟨alternatingGroup (Fin 3), A3_index⟩
      uniq := fun ⟨H, hH⟩ => Subtype.ext (unique_index_two_S3 H hH) }
  exact Nat.card_unique

lemma card_order_two_S3_ge : 3 ≤ Nat.card {H : Subgroup S3 // Nat.card H = 2} := by
  have hset : ({H01, H02, H12} : Set (Subgroup S3)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · exact H02_ne_H12
    · simp [H01_ne_H02, H01_ne_H12]
  have hsub : ({H01, H02, H12} : Set (Subgroup S3)) ⊆ {H | Nat.card H = 2} := by
    intro H hH
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hH
    rcases hH with rfl | rfl | rfl <;> simp [card_H01, card_H02, card_H12]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have : Nat.card {H : Subgroup S3 // Nat.card H = 2} =
      ({H | Nat.card H = 2} : Set (Subgroup S3)).ncard := by
    rw [Nat.card_coe_set_eq]
    rfl
  omega

-- Q8
lemma card_Q8 : Nat.card Q8 = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma unique_involution {g : Q8} (hg : orderOf g = 2) : g = a 2 := by
  cases g with
  | xa i =>
    have : orderOf (xa i : Q8) = 4 := orderOf_xa i
    omega
  | a i =>
    have hord : 4 / (4 : ℕ).gcd i.val = 2 := by
      have h := orderOf_a (n := 2) i
      rw [hg] at h
      simpa using h.symm
    have hgcd_pos : 0 < (4 : ℕ).gcd i.val := Nat.gcd_pos_of_pos_left _ (by norm_num)
    have hdiv : (4 : ℕ).gcd i.val ∣ 4 := Nat.gcd_dvd_left _ _
    have heq : 4 = 2 * (4 : ℕ).gcd i.val :=
      (Nat.div_eq_iff_eq_mul_left hgcd_pos hdiv).mp hord
    have hgcd : (4 : ℕ).gcd i.val = 2 :=
      Nat.mul_left_cancel (by norm_num : 0 < 2) heq.symm
    have hmid : 2 ∣ i.val := by simpa [hgcd] using Nat.gcd_dvd_right (4 : ℕ) i.val
    obtain ⟨k, hk⟩ := hmid
    have hklt : k < 2 := by
      have hival : i.val < 4 := ZMod.val_lt i
      omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have hi : i = 0 := (ZMod.val_eq_zero i).mp (by simp [hk])
      have : orderOf (a i : Q8) = 1 := by rw [hi, a_zero, orderOf_one]
      omega
    · have : i = (2 : ZMod 4) := by
        rw [← ZMod.natCast_zmod_val i, hk, mul_one]
      rw [this]

def N2 : Subgroup Q8 := zpowers (a 2)

lemma order_a2 : orderOf (a (2 : ZMod 4) : Q8) = 2 := by
  rw [orderOf_a]; decide

lemma card_N2 : Nat.card N2 = 2 := by
  rw [Nat.card_zpowers, order_a2]

lemma unique_order_two_subgroup (H : Subgroup Q8) (hH : Nat.card H = 2) : H = N2 := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; decide)
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH]; decide)
  obtain ⟨y, hy1⟩ : ∃ y : H, y ≠ 1 := exists_ne 1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hyordH : orderOf y = 2 := by
    apply orderOf_eq_prime
    · have := pow_card_eq_one' (x := y)
      rwa [hH] at this
    · exact hy1
  have hyord : orderOf (y : Q8) = 2 := (Subgroup.orderOf_coe y).trans hyordH
  have hyeq : (y : Q8) = a 2 := unique_involution hyord
  have hle : N2 ≤ H := by
    rw [N2, zpowers_le, ← hyeq]
    exact y.property
  exact (eq_of_le_of_card_ge hle (by rw [card_N2, hH])).symm

def Ii : Subgroup Q8 := zpowers (a 1)
def Ij : Subgroup Q8 := zpowers (xa 0)
def Ik : Subgroup Q8 := zpowers (xa 1)

lemma card_Ii : Nat.card Ii = 4 := by rw [Nat.card_zpowers, orderOf_a_one]
lemma card_Ij : Nat.card Ij = 4 := by rw [Nat.card_zpowers, orderOf_xa]
lemma card_Ik : Nat.card Ik = 4 := by rw [Nat.card_zpowers, orderOf_xa]

lemma index_of_card4 {H : Subgroup Q8} (h : Nat.card H = 4) : H.index = 2 := by
  have := H.card_mul_index
  rw [h, card_Q8] at this
  exact Nat.mul_left_cancel (by norm_num : 0 < 4) (this.trans (by norm_num))

lemma index_Ii : Ii.index = 2 := index_of_card4 card_Ii
lemma index_Ij : Ij.index = 2 := index_of_card4 card_Ij
lemma index_Ik : Ik.index = 2 := index_of_card4 card_Ik

lemma a_ne_xa' (i j : ZMod 4) : (a i : Q8) ≠ xa j := by rintro ⟨⟩

lemma xa_pow3 (i : ZMod 4) : (xa i : Q8) ^ 3 = xa (i + 2) := by
  calc
    (xa i : Q8) ^ 3 = xa i * (xa i) ^ 2 := pow_succ' _ _
    _ = xa i * a 2 := by rw [xa_sq]
    _ = xa (i + 2) := by simp

lemma mem_zpowers_order_four {G : Type*} [Group G] {g x : G} (hg : orderOf g = 4) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 ∨ x = g ^ 3 := by
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_orderOf_ne_zero.mpr (by rw [hg]; decide)
  constructor
  · intro hx
    have hx' := (hfin.mem_zpowers_iff_mem_range_orderOf (y := x)).mp hx
    rw [hg] at hx'
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx'
    rw [Finset.mem_range] at hn
    interval_cases n
    · exact Or.inl (pow_zero _)
    · exact Or.inr (Or.inl (pow_one _))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers g
    · exact pow_mem (mem_zpowers g) 2
    · exact pow_mem (mem_zpowers g) 3

lemma Ii_ne_Ij : Ii ≠ Ij := by
  intro h
  have : (a 1 : Q8) ∈ Ij := h ▸ mem_zpowers (a 1)
  rcases (mem_zpowers_order_four (orderOf_xa (0 : ZMod 4))).mp this with h | h | h | h
  · cases (show False from by
      have : (1 : ZMod 4) = 0 := a.inj (h.trans a_zero.symm)
      cases this)
  · exact a_ne_xa' 1 0 h.symm
  · have : (a 1 : Q8) = a 2 := h.trans (xa_sq 0)
    have : (1 : ZMod 4) = 2 := a.inj this
    cases this
  · have : (a 1 : Q8) = xa 2 := h.trans (xa_pow3 0)
    exact a_ne_xa' 1 2 this

lemma Ii_ne_Ik : Ii ≠ Ik := by
  intro h
  have : (a 1 : Q8) ∈ Ik := h ▸ mem_zpowers (a 1)
  rcases (mem_zpowers_order_four (orderOf_xa (1 : ZMod 4))).mp this with h | h | h | h
  · cases (show False from by
      have : (1 : ZMod 4) = 0 := a.inj (h.trans a_zero.symm)
      cases this)
  · exact a_ne_xa' 1 1 h.symm
  · have : (a 1 : Q8) = a 2 := h.trans (xa_sq 1)
    have : (1 : ZMod 4) = 2 := a.inj this
    cases this
  · have : (a 1 : Q8) = xa 3 := h.trans (xa_pow3 1)
    exact a_ne_xa' 1 3 this

lemma Ij_ne_Ik : Ij ≠ Ik := by
  intro h
  have : (xa 0 : Q8) ∈ Ik := h ▸ mem_zpowers (xa 0)
  rcases (mem_zpowers_order_four (orderOf_xa (1 : ZMod 4))).mp this with h | h | h | h
  · cases (show False from (xa_ne_a _ _).elim) -- wait xa 0 = 1 = a 0
    cases h
  · have : (0 : ZMod 4) = 1 := xa.inj h
    cases this
  · exact a_ne_xa' 2 0 (h.trans (xa_sq 1)).symm
  · have : xa 0 = xa 3 := h.trans (xa_pow3 1)
    have : (0 : ZMod 4) = 3 := xa.inj this
    cases this

-- Dual of S3
def unitsToC2 : ℤˣ →* C2 where
  toFun x := if x = 1 then 1 else ofAdd 1
  map_one' := by simp
  map_mul' := by
    intro x y
    rcases Int.units_eq_one_or x with hx | hx
      <;> rcases Int.units_eq_one_or y with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]

def signC2 : S3 →* C2 := unitsToC2.comp Equiv.Perm.sign

lemma ofAdd_one_ne_one : (ofAdd 1 : C2) ≠ 1 := by
  intro h
  have : (1 : ZMod 2) = 0 := by simpa using congrArg toAdd h
  cases this

lemma signC2_ne_one : signC2 ≠ 1 := by
  intro h
  have hs : sign t01 = -1 := sign_swap ne01
  have : signC2 t01 = 1 := by rw [h]; rfl
  simp [signC2, unitsToC2, hs] at this
  exact ofAdd_one_ne_one this

lemma C2_eq (x : C2) : x = 1 ∨ x = ofAdd 1 := by
  have : x.toAdd.val < 2 := ZMod.val_lt _
  have hval : x.toAdd.val = 0 ∨ x.toAdd.val = 1 := by omega
  rcases hval with h | h
  · exact Or.inl (toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
  · refine Or.inr (toAdd.injective ?_)
    rw [← ZMod.natCast_zmod_val x.toAdd, h]
    simp

lemma unitsToC2_eq_one {x : ℤˣ} : unitsToC2 x = 1 ↔ x = 1 := by
  constructor
  · intro h
    rcases Int.units_eq_one_or x with hx | hx
    · exact hx
    · simp [unitsToC2, hx] at h
      exact (ofAdd_one_ne_one h).elim
  · intro hx; simp [unitsToC2, hx]

lemma signC2_ker : signC2.ker = alternatingGroup (Fin 3) := by
  ext g
  simp [signC2, MonoidHom.mem_ker, mem_alternatingGroup, unitsToC2_eq_one]

lemma unique_hom_of_ker {f g : S3 →* C2} (h : f.ker = g.ker) : f = g := by
  ext x
  by_cases hx : x ∈ f.ker
  · have : f x = 1 := MonoidHom.mem_ker.mp hx
    have : g x = 1 := MonoidHom.mem_ker.mp (h ▸ hx)
    simp [‹f x = 1›, this]
  · have hf1 : f x ≠ 1 := mt MonoidHom.mem_ker.mpr hx
    have hg1 : g x ≠ 1 := mt MonoidHom.mem_ker.mpr (h ▸ hx)
    rcases C2_eq (f x) with hf | hf
    · exact (hf1 hf).elim
    · rcases C2_eq (g x) with hg | hg
      · exact (hg1 hg).elim
      · rw [hf, hg]

lemma hom_eq (f : S3 →* C2) : f = 1 ∨ f = signC2 := by
  by_cases hf : f = 1
  · exact Or.inl hf
  · refine Or.inr (unique_hom_of_ker ?_)
    have hG : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have hC2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; decide
    have hr : f.range ≠ ⊥ := by
      intro hbot
      apply hf
      ext x
      have : f x ∈ (⊥ : Subgroup C2) := by rw [← hbot]; exact ⟨x, rfl⟩
      simpa using this
    have hc : Nat.card f.range ∣ 2 := f.range.card_subgroup_dvd_card.trans (by rw [hC2])
    have htop : f.range = ⊤ := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hc with h | h
      · exact (hr (card_eq_one.mp h)).elim
      · exact eq_top_of_card_eq _ (h.trans hC2.symm)
    have hmul := Subgroup.card_ker_mul_card_range f
    have hr2 : Nat.card f.range = 2 := by rw [htop, card_top, hC2]
    have hker_card : Nat.card f.ker = 3 := by
      have : Nat.card f.ker * 2 = 6 := by rw [← hmul, hr2, hG]
      exact Nat.mul_right_cancel (by norm_num : 0 < 2) this
    have hindex : f.ker.index = 2 := by
      have := f.ker.card_mul_index
      rw [hker_card, hG] at this
      exact Nat.mul_left_cancel (by norm_num : 0 < 3) (this.trans (by norm_num))
    rw [eq_alternatingGroup_of_index_eq_two hindex, signC2_ker]

lemma card_homs : Nat.card (S3 →* C2) = 2 := by
  have hset : ({(1 : S3 →* C2), signC2} : Set (S3 →* C2)).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_singleton]
    exact signC2_ne_one.symm
  have heq : (Set.univ : Set (S3 →* C2)) = {1, signC2} := by
    ext f
    simp [Set.mem_univ]
    exact hom_eq f
  have := Nat.card_congr (Equiv.Set.univ (S3 →* C2))
  rw [← this, heq, Nat.card_coe_set_eq, hset]

lemma card_C2_subgroups : Nat.card (Subgroup C2) = 2 := by
  have hC2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have heq : (Set.univ : Set (Subgroup C2)) = {⊥, ⊤} := by
    ext H
    simp [Set.mem_univ]
    have hc : Nat.card H ∣ 2 := H.card_subgroup_dvd_card.trans (by rw [hC2])
    rcases (Nat.dvd_prime Nat.prime_two).mp hc with h | h
    · exact Or.inl (card_eq_one.mp h)
    · exact Or.inr (eq_top_of_card_eq H (h.trans hC2.symm))
  have hset : ({(⊥ : Subgroup C2), ⊤} : Set (Subgroup C2)).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_singleton]
    exact bot_ne_top
  have := Nat.card_congr (Equiv.Set.univ (Subgroup C2))
  rw [← this, heq, Nat.card_coe_set_eq, hset]

lemma card_index_two_Q8_ge : 3 ≤ Nat.card {H : Subgroup Q8 // H.index = 2} := by
  have hset : ({Ii, Ij, Ik} : Set (Subgroup Q8)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · exact Ij_ne_Ik
    · simp [Ii_ne_Ij, Ii_ne_Ik]
  have hsub : ({Ii, Ij, Ik} : Set (Subgroup Q8)) ⊆ {H | H.index = 2} := by
    intro H hH
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hH
    rcases hH with rfl | rfl | rfl <;> simp [index_Ii, index_Ij, index_Ik]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have : Nat.card {H : Subgroup Q8 // H.index = 2} =
      ({H | H.index = 2} : Set (Subgroup Q8)).ncard := by
    rw [Nat.card_coe_set_eq]; rfl
  omega

lemma card_order_two_Q8 : Nat.card {H : Subgroup Q8 // Nat.card H = 2} = 1 := by
  have : Unique {H : Subgroup Q8 // Nat.card H = 2} :=
    { default := ⟨N2, card_N2⟩
      uniq := fun ⟨H, hH⟩ => Subtype.ext (unique_order_two_subgroup H hH) }
  exact Nat.card_unique

def falseClaim : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (d : ℕ),
    Nat.card {H : Subgroup G // Nat.card H = d} =
      Nat.card {H : Subgroup G // H.index = d}

lemma false_claim_fails : ¬ falseClaim := by
  intro h
  have hS := h S3 2
  have : Nat.card {H : Subgroup S3 // Nat.card H = 2} ≠
      Nat.card {H : Subgroup S3 // H.index = 2} := by
    rw [card_index_two_S3]
    have := card_order_two_S3_ge
    omega
  exact this hS

theorem main :
    Nat.card H01 = 2 ∧ Nat.card H02 = 2 ∧ Nat.card H12 = 2 ∧
    H01 ≠ H02 ∧ H01 ≠ H12 ∧ H02 ≠ H12 ∧
    (alternatingGroup (Fin 3)).index = 2 ∧
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧
    orderOf cyc = 3 ∧ orderOf cycInv = 3 ∧ cyc ≠ cycInv ∧
    cyc ∈ alternatingGroup (Fin 3) ∧ cycInv ∈ alternatingGroup (Fin 3) ∧
    (∀ H : Subgroup S3, H.index = 2 → H = alternatingGroup (Fin 3)) ∧
    Nat.card N2 = 2 ∧
    (∀ H : Subgroup Q8, Nat.card H = 2 → H = N2) ∧
    Ii.index = 2 ∧ Ij.index = 2 ∧ Ik.index = 2 ∧
    Ii ≠ Ij ∧ Ii ≠ Ik ∧ Ij ≠ Ik ∧
    Nat.card (S3 →* C2) = 2 ∧
    Nat.card (Subgroup C2) = 2 ∧
    ¬ falseClaim :=
  ⟨card_H01, card_H02, card_H12, H01_ne_H02, H01_ne_H12, H02_ne_H12,
    A3_index, A3_card, order_cyc, order_cycInv, cyc_ne_cycInv, cyc_mem, cycInv_mem,
    unique_index_two_S3, card_N2, unique_order_two_subgroup,
    index_Ii, index_Ij, index_Ik, Ii_ne_Ij, Ii_ne_Ik, Ij_ne_Ik,
    card_homs, card_C2_subgroups, false_claim_fails⟩

end Trial
