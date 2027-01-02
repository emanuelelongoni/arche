import Mathlib

/-! Certificate of `x.grp.sylow.order-pq.08.solution`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

set_option maxRecDepth 2048
set_option maxHeartbeats 800000

namespace Arche.Lessons.EasyPieces.TwoGroupsOfOrder21

open Multiplicative SemidirectProduct Subgroup

/-! Groups of order 21 as semidirect products
`Multiplicative (ZMod 7) ⋊ Multiplicative (ZMod 3)`, acting by multiplication by 2 and by 4. -/

abbrev C7 := Multiplicative (ZMod 7)
abbrev C3 := Multiplicative (ZMod 3)

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

instance {φ : C3 →* MulAut C7} : Fintype (C7 ⋊[φ] C3) :=
  Fintype.ofEquiv (C7 × C3) equivProd.symm

def twoU : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
def fourU : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by decide)

lemma coe_twoU : (twoU : ZMod 7) = 2 := ZMod.coe_unitOfCoprime 2 (by decide)
lemma coe_fourU : (fourU : ZMod 7) = 4 := ZMod.coe_unitOfCoprime 4 (by decide)

/-- Left multiplication on `C7` by a unit of `ZMod 7`. -/
def autMul (u : (ZMod 7)ˣ) : MulAut C7 where
  toFun x := ofAdd ((u : ZMod 7) * x.toAdd)
  invFun x := ofAdd (((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) * x.toAdd)
  left_inv x := by
    change ofAdd (((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) * ((u : ZMod 7) * x.toAdd)) = x
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ofAdd_toAdd]
  right_inv x := by
    change ofAdd ((u : ZMod 7) * (((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) * x.toAdd)) = x
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ofAdd_toAdd]
  map_mul' x y := by
    rw [toAdd_mul, mul_add, ofAdd_add]

lemma autMul_apply (u : (ZMod 7)ˣ) (x : C7) :
    autMul u x = ofAdd ((u : ZMod 7) * x.toAdd) := rfl

lemma autMul_one : autMul (1 : (ZMod 7)ˣ) = 1 := by
  ext x
  rw [autMul_apply, Units.val_one, one_mul, ofAdd_toAdd, MulAut.one_apply]

lemma autMul_mul (u v : (ZMod 7)ˣ) : autMul (u * v) = autMul u * autMul v := by
  ext x
  simp [autMul_apply, MulAut.mul_apply, toAdd_ofAdd, Units.val_mul, mul_assoc]

lemma pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) (k : ℕ) : x ^ (k % n) = x ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, hx, one_pow, mul_one]

lemma twoU_pow_three : twoU ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_twoU]
  decide

lemma fourU_pow_three : fourU ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_fourU]
  decide

lemma fourU_pow_two : fourU ^ 2 = twoU := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_fourU, coe_twoU]
  decide

/-- Action of `C3` on `C7` by successive powers of a unit of order dividing 3. -/
def φ_of (u : (ZMod 7)ˣ) (hu : u ^ 3 = 1) : C3 →* MulAut C7 where
  toFun g := autMul (u ^ g.toAdd.val)
  map_one' := by
    simp [autMul_one]
  map_mul' g h := by
    change autMul (u ^ (g * h).toAdd.val) =
      autMul (u ^ g.toAdd.val) * autMul (u ^ h.toAdd.val)
    rw [← autMul_mul, toAdd_mul, ZMod.val_add, pow_mod_of_pow_eq_one hu, pow_add]

def φ2 : C3 →* MulAut C7 := φ_of twoU twoU_pow_three
def φ4 : C3 →* MulAut C7 := φ_of fourU fourU_pow_three

abbrev G2 := C7 ⋊[φ2] C3
abbrev G4 := C7 ⋊[φ4] C3

def a : G2 := inl (ofAdd 1)
def b : G2 := inr (ofAdd 1)
def c : G4 := inl (ofAdd 1)
def d : G4 := inr (ofAdd 1)

lemma card_C7 : Nat.card C7 = 7 := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Multiplicative.ofAdd : ZMod 7 ≃ C7)).trans (ZMod.card 7)

lemma card_C3 : Nat.card C3 = 3 := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Multiplicative.ofAdd : ZMod 3 ≃ C3)).trans (ZMod.card 3)

lemma card_G2 : Nat.card G2 = 21 := by
  rw [SemidirectProduct.card, card_C7, card_C3]

lemma card_G4 : Nat.card G4 = 21 := by
  rw [SemidirectProduct.card, card_C7, card_C3]

lemma C3_pow_three (x : C3) : x ^ 3 = 1 := by
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul]
  change ofAdd ((3 : ZMod 3) * x.toAdd) = 1
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, ofAdd_zero]

lemma C3_pow_four (x : C3) : (x ^ 2) ^ 2 = x := by
  have hx : x ^ 3 = 1 := C3_pow_three x
  rw [← pow_mul]
  change x ^ 4 = x
  have : 4 = 3 + 1 := rfl
  rw [this, pow_succ, hx, one_mul]

lemma a_pow (i : ℕ) : a ^ i = inl (ofAdd (i : ZMod 7)) := by
  unfold a
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

lemma b_pow (j : ℕ) : b ^ j = inr (ofAdd (j : ZMod 3)) := by
  unfold b
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

lemma c_pow (i : ℕ) : c ^ i = inl (ofAdd (i : ZMod 7)) := by
  unfold c
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

lemma d_pow (j : ℕ) : d ^ j = inr (ofAdd (j : ZMod 3)) := by
  unfold d
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

lemma a_mul_b (i j : ℕ) : a ^ i * b ^ j = ⟨ofAdd (i : ZMod 7), ofAdd (j : ZMod 3)⟩ := by
  rw [a_pow, b_pow, mk_eq_inl_mul_inr]

lemma c_mul_d (i j : ℕ) : c ^ i * d ^ j = ⟨ofAdd (i : ZMod 7), ofAdd (j : ZMod 3)⟩ := by
  rw [c_pow, d_pow, mk_eq_inl_mul_inr]

lemma a_pow_seven : a ^ 7 = 1 := by
  rw [a_pow, ZMod.natCast_self, ofAdd_zero, map_one]

lemma b_pow_three : b ^ 3 = 1 := by
  rw [b_pow, ZMod.natCast_self, ofAdd_zero, map_one]

lemma c_pow_seven : c ^ 7 = 1 := by
  rw [c_pow, ZMod.natCast_self, ofAdd_zero, map_one]

lemma d_pow_three : d ^ 3 = 1 := by
  rw [d_pow, ZMod.natCast_self, ofAdd_zero, map_one]

lemma φ2_apply (g : C3) (x : C7) :
    φ2 g x = ofAdd ((2 : ZMod 7) ^ g.toAdd.val * x.toAdd) := by
  simp [φ2, φ_of, autMul_apply, Units.val_pow_eq_pow_val, coe_twoU]

lemma φ4_apply (g : C3) (x : C7) :
    φ4 g x = ofAdd ((4 : ZMod 7) ^ g.toAdd.val * x.toAdd) := by
  simp [φ4, φ_of, autMul_apply, Units.val_pow_eq_pow_val, coe_fourU]

lemma two_pow_three_ZMod7 : (2 : ZMod 7) ^ 3 = 1 := by decide
lemma four_pow_three_ZMod7 : (4 : ZMod 7) ^ 3 = 1 := by decide
lemma sixteen_eq_two : (16 : ZMod 7) = 2 := by decide
lemma four_pow_two_ZMod7 : (4 : ZMod 7) ^ 2 = 2 := by decide

lemma b_conj_a : b * a * b⁻¹ = a ^ 2 := by
  unfold a b
  rw [← map_inv, ← inl_aut, φ2_apply, ← map_pow, ← ofAdd_nsmul]
  congr 1

lemma d_conj_c : d * c * d⁻¹ = c ^ 4 := by
  unfold c d
  rw [← map_inv, ← inl_aut, φ4_apply, ← map_pow, ← ofAdd_nsmul]
  congr 1

lemma a_ne_one : a ≠ 1 := by
  intro h
  have hL := congrArg SemidirectProduct.left h
  simp [a] at hL

lemma b_ne_one : b ≠ 1 := by
  intro h
  have hR := congrArg SemidirectProduct.right h
  simp [b] at hR

lemma c_ne_one : c ≠ 1 := by
  intro h
  have hL := congrArg SemidirectProduct.left h
  simp [c] at hL

lemma d_ne_one : d ≠ 1 := by
  intro h
  have hR := congrArg SemidirectProduct.right h
  simp [d] at hR

lemma orderOf_a : orderOf a = 7 := orderOf_eq_prime a_pow_seven a_ne_one
lemma orderOf_b : orderOf b = 3 := orderOf_eq_prime b_pow_three b_ne_one
lemma orderOf_c : orderOf c = 7 := orderOf_eq_prime c_pow_seven c_ne_one
lemma orderOf_d : orderOf d = 3 := orderOf_eq_prime d_pow_three d_ne_one

lemma ofAdd_nat_fin_inj {n : ℕ} [NeZero n] (i j : Fin n)
    (h : (ofAdd (i.val : ZMod n) : Multiplicative (ZMod n)) = ofAdd (j.val : ZMod n)) :
    i = j := by
  have hij : (i.val : ZMod n) = (j.val : ZMod n) := Multiplicative.ofAdd.injective h
  exact Fin.ext <| by
    simpa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val hij

lemma unique_nf_G2 (x : G2) : ∃! p : Fin 7 × Fin 3, x = a ^ (p.1 : ℕ) * b ^ (p.2 : ℕ) := by
  refine ⟨⟨⟨x.left.toAdd.val, ZMod.val_lt _⟩, ⟨x.right.toAdd.val, ZMod.val_lt _⟩⟩, ?_, ?_⟩
  · change x = a ^ x.left.toAdd.val * b ^ x.right.toAdd.val
    rw [a_mul_b, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ofAdd_toAdd, ofAdd_toAdd]
  · intro p hp
    have hx : x = ⟨ofAdd (p.1.val : ZMod 7), ofAdd (p.2.val : ZMod 3)⟩ := by
      rwa [a_mul_b] at hp
    apply Prod.ext
    · apply Fin.ext
      have hL := congrArg (fun y : C7 => y.toAdd.val) (congrArg SemidirectProduct.left hx)
      simp [ZMod.val_natCast_of_lt p.1.isLt] at hL
      exact hL.symm
    · apply Fin.ext
      have hR := congrArg (fun y : C3 => y.toAdd.val) (congrArg SemidirectProduct.right hx)
      simp [ZMod.val_natCast_of_lt p.2.isLt] at hR
      exact hR.symm

lemma unique_nf_G4 (x : G4) : ∃! p : Fin 7 × Fin 3, x = c ^ (p.1 : ℕ) * d ^ (p.2 : ℕ) := by
  refine ⟨⟨⟨x.left.toAdd.val, ZMod.val_lt _⟩, ⟨x.right.toAdd.val, ZMod.val_lt _⟩⟩, ?_, ?_⟩
  · change x = c ^ x.left.toAdd.val * d ^ x.right.toAdd.val
    rw [c_mul_d, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ofAdd_toAdd, ofAdd_toAdd]
  · intro p hp
    have hx : x = ⟨ofAdd (p.1.val : ZMod 7), ofAdd (p.2.val : ZMod 3)⟩ := by
      rwa [c_mul_d] at hp
    apply Prod.ext
    · apply Fin.ext
      have hL := congrArg (fun y : C7 => y.toAdd.val) (congrArg SemidirectProduct.left hx)
      simp [ZMod.val_natCast_of_lt p.1.isLt] at hL
      exact hL.symm
    · apply Fin.ext
      have hR := congrArg (fun y : C3 => y.toAdd.val) (congrArg SemidirectProduct.right hx)
      simp [ZMod.val_natCast_of_lt p.2.isLt] at hR
      exact hR.symm

lemma mem_zpowers_a_iff (x : G2) : x ∈ zpowers a ↔ x.right = 1 := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    cases k with
    | ofNat k =>
      simp [a_pow]
    | negSucc k =>
      have : a ^ (Int.negSucc k) = (a ^ (k + 1))⁻¹ := by simp [zpow_negSucc]
      rw [this, a_pow]
      simp
  · intro hx
    refine mem_zpowers_iff.mpr ⟨x.left.toAdd.val, ?_⟩
    have : x = ⟨x.left, 1⟩ := SemidirectProduct.ext rfl hx
    rw [this, zpow_natCast, a_pow, ZMod.natCast_zmod_val]
    simp

lemma mem_zpowers_c_iff (x : G4) : x ∈ zpowers c ↔ x.right = 1 := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    cases k with
    | ofNat k =>
      simp [c_pow]
    | negSucc k =>
      have : c ^ (Int.negSucc k) = (c ^ (k + 1))⁻¹ := by simp [zpow_negSucc]
      rw [this, c_pow]
      simp
  · intro hx
    refine mem_zpowers_iff.mpr ⟨x.left.toAdd.val, ?_⟩
    have : x = ⟨x.left, 1⟩ := SemidirectProduct.ext rfl hx
    rw [this, zpow_natCast, c_pow, ZMod.natCast_zmod_val]
    simp

lemma geom_sum_units {k : ZMod 7} (hk3 : k ^ 3 = 1) (hk1 : k ≠ 1) : 1 + k + k ^ 2 = 0 := by
  have hfac : (k - 1) * (1 + k + k ^ 2) = k ^ 3 - 1 := by ring
  have : (k - 1) * (1 + k + k ^ 2) = 0 := by simp [hfac, hk3]
  cases (mul_eq_zero.mp this) with
  | inl h =>
    exact (hk1 (sub_eq_zero.mp h)).elim
  | inr h =>
    exact h

lemma C3_val_eq_one_or_two {g : C3} (hg : g ≠ 1) :
    g.toAdd.val = 1 ∨ g.toAdd.val = 2 := by
  have hlt : g.toAdd.val < 3 := ZMod.val_lt _
  have hpos : g.toAdd.val ≠ 0 := by
    intro h0
    apply hg
    apply toAdd_eq_zero.mp
    rw [← ZMod.natCast_zmod_val g.toAdd, h0, Nat.cast_zero]
  omega

lemma two_pow_val_ne_one {g : C3} (hg : g ≠ 1) : (2 : ZMod 7) ^ g.toAdd.val ≠ 1 := by
  rcases C3_val_eq_one_or_two hg with h | h
  · rw [h]; decide
  · rw [h]; decide

lemma four_pow_val_ne_one {g : C3} (hg : g ≠ 1) : (4 : ZMod 7) ^ g.toAdd.val ≠ 1 := by
  rcases C3_val_eq_one_or_two hg with h | h
  · rw [h]; decide
  · rw [h]; decide

lemma G2_cube (n : C7) (g : C3) :
    (⟨n, g⟩ : G2) ^ 3 = ⟨n * φ2 g n * φ2 (g ^ 2) n, g ^ 3⟩ := by
  have h2 : (⟨n, g⟩ : G2) ^ 2 = ⟨n * φ2 g n, g * g⟩ := by
    rw [pow_two, mul_def]
  apply SemidirectProduct.ext
  · rw [pow_succ, h2, mul_left]
    simp [mul_assoc, pow_two]
  · rw [pow_succ, h2, mul_right]
    change (g * g) * g = g ^ 3
    rw [← pow_two, ← pow_succ]

lemma G4_cube (n : C7) (g : C3) :
    (⟨n, g⟩ : G4) ^ 3 = ⟨n * φ4 g n * φ4 (g ^ 2) n, g ^ 3⟩ := by
  have h2 : (⟨n, g⟩ : G4) ^ 2 = ⟨n * φ4 g n, g * g⟩ := by
    rw [pow_two, mul_def]
  apply SemidirectProduct.ext
  · rw [pow_succ, h2, mul_left]
    simp [mul_assoc, pow_two]
  · rw [pow_succ, h2, mul_right]
    change (g * g) * g = g ^ 3
    rw [← pow_two, ← pow_succ]

lemma val_sq (g : C3) : (g ^ 2).toAdd.val = (2 * g.toAdd.val) % 3 := by
  rw [toAdd_pow, nsmul_eq_mul]
  change ((2 : ZMod 3) * g.toAdd).val = _
  rw [ZMod.val_mul]
  rfl

lemma G2_left_cube_eq_one (n : C7) (g : C3) (hg : g ≠ 1) :
    n * φ2 g n * φ2 (g ^ 2) n = 1 := by
  set k := (2 : ZMod 7) ^ g.toAdd.val with hk
  have hk3 : k ^ 3 = 1 := by
    rw [hk, ← pow_mul, mul_comm g.toAdd.val, pow_mul, two_pow_three_ZMod7, one_pow]
  have hk1 : k ≠ 1 := two_pow_val_ne_one hg
  have hsum : 1 + k + k ^ 2 = 0 := geom_sum_units hk3 hk1
  have hφg : φ2 g n = ofAdd (k * n.toAdd) := by
    rw [φ2_apply, hk]
  have hφg2 : φ2 (g ^ 2) n = ofAdd (k ^ 2 * n.toAdd) := by
    rw [φ2_apply, val_sq, pow_mod_of_pow_eq_one two_pow_three_ZMod7, pow_mul, pow_right_comm, hk]
  rw [hφg, hφg2, ← ofAdd_toAdd n, ← ofAdd_add, ← ofAdd_add, ofAdd_eq_one]
  simp
  have : n.toAdd + k * n.toAdd + k ^ 2 * n.toAdd = (1 + k + k ^ 2) * n.toAdd := by ring
  rw [this, hsum, zero_mul]

lemma G4_left_cube_eq_one (n : C7) (g : C3) (hg : g ≠ 1) :
    n * φ4 g n * φ4 (g ^ 2) n = 1 := by
  set k := (4 : ZMod 7) ^ g.toAdd.val with hk
  have hk3 : k ^ 3 = 1 := by
    rw [hk, ← pow_mul, mul_comm g.toAdd.val, pow_mul, four_pow_three_ZMod7, one_pow]
  have hk1 : k ≠ 1 := four_pow_val_ne_one hg
  have hsum : 1 + k + k ^ 2 = 0 := geom_sum_units hk3 hk1
  have hφg : φ4 g n = ofAdd (k * n.toAdd) := by
    rw [φ4_apply, hk]
  have hφg2 : φ4 (g ^ 2) n = ofAdd (k ^ 2 * n.toAdd) := by
    rw [φ4_apply, val_sq, pow_mod_of_pow_eq_one four_pow_three_ZMod7, pow_mul, pow_right_comm, hk]
  rw [hφg, hφg2, ← ofAdd_toAdd n, ← ofAdd_add, ← ofAdd_add, ofAdd_eq_one]
  simp
  have : n.toAdd + k * n.toAdd + k ^ 2 * n.toAdd = (1 + k + k ^ 2) * n.toAdd := by ring
  rw [this, hsum, zero_mul]

lemma orderOf_G2_of_right_ne_one {x : G2} (hx : x.right ≠ 1) : orderOf x = 3 := by
  have hcube : x ^ 3 = 1 := by
    cases x with
    | mk n g =>
      have hg : g ≠ 1 := hx
      rw [G2_cube, G2_left_cube_eq_one n g hg, C3_pow_three]
      simp
  have hx1 : x ≠ 1 := by
    intro h
    apply hx
    simp [h]
  exact orderOf_eq_prime hcube hx1

lemma orderOf_G4_of_right_ne_one {x : G4} (hx : x.right ≠ 1) : orderOf x = 3 := by
  have hcube : x ^ 3 = 1 := by
    cases x with
    | mk n g =>
      have hg : g ≠ 1 := hx
      rw [G4_cube, G4_left_cube_eq_one n g hg, C3_pow_three]
      simp
  have hx1 : x ≠ 1 := by
    intro h
    apply hx
    simp [h]
  exact orderOf_eq_prime hcube hx1

lemma card_zpowers_a : Nat.card (zpowers a : Subgroup G2) = 7 := by
  rw [Nat.card_zpowers, orderOf_a]

lemma card_zpowers_c : Nat.card (zpowers c : Subgroup G4) = 7 := by
  rw [Nat.card_zpowers, orderOf_c]

lemma unique_order7_G2 (H : Subgroup G2) : Nat.card H = 7 ↔ H = zpowers a := by
  constructor
  · intro hH
    have hle : H ≤ zpowers a := by
      intro x hx
      by_cases hr : x.right = 1
      · exact (mem_zpowers_a_iff x).mpr hr
      · have hx3 : orderOf x = 3 := orderOf_G2_of_right_ne_one hr
        have hxdiv : orderOf x ∣ Nat.card H := H.orderOf_dvd_natCard hx
        rw [hx3, hH] at hxdiv
        exact absurd hxdiv (by decide)
    exact eq_of_le_of_card_ge hle (by rw [hH, card_zpowers_a])
  · intro h
    rw [h, card_zpowers_a]

lemma unique_order7_G4 (H : Subgroup G4) : Nat.card H = 7 ↔ H = zpowers c := by
  constructor
  · intro hH
    have hle : H ≤ zpowers c := by
      intro x hx
      by_cases hr : x.right = 1
      · exact (mem_zpowers_c_iff x).mpr hr
      · have hx3 : orderOf x = 3 := orderOf_G4_of_right_ne_one hr
        have hxdiv : orderOf x ∣ Nat.card H := H.orderOf_dvd_natCard hx
        rw [hx3, hH] at hxdiv
        exact absurd hxdiv (by decide)
    exact eq_of_le_of_card_ge hle (by rw [hH, card_zpowers_c])
  · intro h
    rw [h, card_zpowers_c]

lemma zpowers_c_orders {x : G4} (hx : x ∈ zpowers c) : orderOf x = 1 ∨ orderOf x = 7 := by
  have hdvd : orderOf x ∣ 7 := by
    have := (zpowers c).orderOf_dvd_natCard hx
    rwa [card_zpowers_c] at this
  exact (Nat.dvd_prime (Fact.out : Nat.Prime 7)).mp hdvd

lemma iso_maps_order7 (f : G2 ≃* G4) :
    map f.toMonoidHom (zpowers a) = zpowers c := by
  have hcard : Nat.card (map f.toMonoidHom (zpowers a)) = 7 := by
    rw [card_map_of_injective f.injective, card_zpowers_a]
  exact (unique_order7_G4 _).mp hcard

lemma iso_a_generator (f : G2 ≃* G4) : ∃ i : ℕ, ¬ 7 ∣ i ∧ f a = c ^ i := by
  have hmem : f a ∈ zpowers c := by
    have himg := iso_maps_order7 f
    have hin : f a ∈ map f.toMonoidHom (zpowers a) := ⟨a, mem_zpowers a, rfl⟩
    rwa [himg] at hin
  obtain ⟨p, hp, _⟩ := unique_nf_G4 (f a)
  have hp2 : (p.2 : ℕ) = 0 := by
    have hr : (f a).right = 1 := (mem_zpowers_c_iff _).mp hmem
    have heq : f a = ⟨ofAdd ((p.1 : ℕ) : ZMod 7), ofAdd ((p.2 : ℕ) : ZMod 3)⟩ := by
      rwa [c_mul_d] at hp
    have hR := congrArg SemidirectProduct.right heq
    simp only [hr] at hR
    have h0 : (p.2.val : ZMod 3) = 0 := ofAdd_eq_one.mp hR.symm
    have hval := congrArg ZMod.val h0
    simpa [ZMod.val_natCast_of_lt p.2.isLt] using hval
  refine ⟨p.1, ?_, ?_⟩
  · intro hdiv
    have hp1 : (p.1 : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdiv p.1.isLt
    have fa1 : f a = 1 := by
      rw [hp, hp2, hp1, pow_zero, pow_zero, mul_one]
    have ha1 : a = 1 := f.injective (by simpa using fa1)
    have : orderOf a = 1 := orderOf_eq_one_iff.mpr ha1
    rw [orderOf_a] at this
    exact Nat.ne_of_beq_eq_false rfl this
  · rw [hp, hp2, pow_zero, mul_one]

lemma iso_b_normal_form (f : G2 ≃* G4) :
    ∃ m j : ℕ, (j = 1 ∨ j = 2) ∧ f b = c ^ m * d ^ j := by
  obtain ⟨p, hp, _⟩ := unique_nf_G4 (f b)
  have hj0 : (p.2 : ℕ) ≠ 0 := by
    intro h0
    have hbmem : f b ∈ zpowers c := by
      rw [hp, h0, pow_zero, mul_one]
      exact npow_mem_zpowers c _
    have hord : orderOf (f b) = 1 ∨ orderOf (f b) = 7 := zpowers_c_orders hbmem
    have : orderOf (f b) = 3 := by
      rw [MulEquiv.orderOf_eq, orderOf_b]
    cases hord with
    | inl h => omega
    | inr h => omega
  have hj : (p.2 : ℕ) = 1 ∨ (p.2 : ℕ) = 2 := by
    have := p.2.isLt
    interval_cases (p.2 : ℕ) <;> simp_all
  exact ⟨p.1, p.2, hj, hp⟩

lemma step3_hom (f : G2 →* G4) {i : ℕ} (hi : f a = c ^ i) :
    f b * c ^ i * (f b)⁻¹ = c ^ (2 * i) := by
  have hrel := congrArg f b_conj_a
  simp [map_mul, map_inv, map_pow, hi] at hrel
  rw [hrel, pow_two, ← pow_add]
  congr 1
  omega

lemma conj_comp (m j : ℕ) (x : G4) :
    (c ^ m * d ^ j) * x * (c ^ m * d ^ j)⁻¹ =
      c ^ m * (d ^ j * x * (d ^ j)⁻¹) * (c ^ m)⁻¹ := by
  simp [mul_assoc, mul_inv_rev]

lemma φ4_ofAdd_pow (j : ℕ) (x : C7) :
    φ4 (ofAdd (j : ZMod 3)) x = ofAdd ((4 : ZMod 7) ^ j * x.toAdd) := by
  rw [φ4_apply]
  simp only [toAdd_ofAdd, ZMod.val_natCast]
  rw [pow_mod_of_pow_eq_one four_pow_three_ZMod7]

lemma conj_d_pow_c_pow (j i : ℕ) :
    d ^ j * c ^ i * (d ^ j)⁻¹ = c ^ (4 ^ j * i) := by
  have h := inl_aut (φ := φ4) (ofAdd (j : ZMod 3)) (ofAdd (i : ZMod 7))
  rw [d_pow, c_pow, ← map_inv, ← h, φ4_ofAdd_pow, toAdd_ofAdd, c_pow]
  congr 1
  norm_cast

lemma conj_c_fixes (m i : ℕ) : c ^ m * c ^ i * (c ^ m)⁻¹ = c ^ i := by
  calc
    c ^ m * c ^ i * (c ^ m)⁻¹
      = c ^ i * c ^ m * (c ^ m)⁻¹ := by rw [pow_mul_comm]
    _ = c ^ i * (c ^ m * (c ^ m)⁻¹) := by simp [mul_assoc]
    _ = c ^ i := by simp

lemma conj_cm_dj (m j i : ℕ) :
    (c ^ m * d ^ j) * c ^ i * (c ^ m * d ^ j)⁻¹ = c ^ (4 ^ j * i) := by
  rw [conj_comp, conj_d_pow_c_pow, conj_c_fixes]

lemma conj_d_c_pow (i : ℕ) : d * c ^ i * d⁻¹ = c ^ (4 * i) := by
  simpa using conj_d_pow_c_pow 1 i

lemma step4_right_j1 (m i : ℕ) :
    (c ^ m * d) * c ^ i * (c ^ m * d)⁻¹ = c ^ (4 * i) := by
  simpa using conj_cm_dj m 1 i

lemma step4_actual_j2 (m i : ℕ) :
    (c ^ m * d ^ 2) * c ^ i * (c ^ m * d ^ 2)⁻¹ = c ^ (16 * i) := by
  simpa using conj_cm_dj m 2 i

lemma c_pow_sixteen_eq_two (i : ℕ) : c ^ (16 * i) = c ^ (2 * i) := by
  have : c ^ 16 = c ^ 2 := by
    rw [pow_eq_pow_iff_modEq, orderOf_c]
    decide
  calc
    c ^ (16 * i) = (c ^ 16) ^ i := by rw [pow_mul]
    _ = (c ^ 2) ^ i := by rw [this]
    _ = c ^ (2 * i) := by rw [pow_mul]

lemma step3_holds_j2 (m i : ℕ) :
    (c ^ m * d ^ 2) * c ^ i * (c ^ m * d ^ 2)⁻¹ = c ^ (2 * i) := by
  rw [step4_actual_j2, c_pow_sixteen_eq_two]

lemma c2_ne_c4 : c ^ 2 ≠ c ^ 4 := by
  intro h
  have hmod : 2 ≡ 4 [MOD orderOf c] := (pow_eq_pow_iff_modEq (x := c)).mp h
  rw [orderOf_c] at hmod
  simp [Nat.ModEq] at hmod

lemma d2_pow_three : (d ^ 2) ^ 3 = 1 := by
  rw [← pow_mul]
  have : 2 * 3 = 6 := rfl
  rw [this, show 6 = 3 * 2 from rfl, pow_mul, d_pow_three, one_pow]

lemma d2_conj_c : d ^ 2 * c * (d ^ 2)⁻¹ = c ^ 16 := by
  simpa using conj_d_pow_c_pow 2 1

lemma c_pow_sixteen : c ^ 16 = c ^ 2 := by
  rw [pow_eq_pow_iff_modEq, orderOf_c]
  decide

lemma d2_sq_eq_d : (d ^ 2) ^ 2 = d := by
  rw [← pow_mul]
  have : 2 * 2 = 4 := rfl
  rw [this, show 4 = 3 + 1 from rfl, pow_succ, d_pow_three, one_mul]

lemma φ2_eq_φ4_sq (g : C3) : φ2 g = φ4 (g ^ 2) := by
  apply MulEquiv.ext
  intro x
  rw [φ2_apply, φ4_apply, val_sq, pow_mod_of_pow_eq_one four_pow_three_ZMod7, pow_mul,
    four_pow_two_ZMod7]

def sqC3 : C3 ≃* C3 where
  toFun x := x ^ 2
  invFun x := x ^ 2
  left_inv := C3_pow_four
  right_inv := C3_pow_four
  map_mul' x y := mul_pow x y 2

lemma φ2_congr_sq (g : C3) :
    (φ2 g).trans (MulEquiv.refl C7) = (MulEquiv.refl C7).trans (φ4 (sqC3 g)) := by
  apply MulEquiv.ext
  intro x
  simp only [MulEquiv.trans_apply, MulEquiv.refl_apply]
  rw [show sqC3 g = g ^ 2 from rfl, φ2_eq_φ4_sq]

def iso : G2 ≃* G4 :=
  SemidirectProduct.congr (MulEquiv.refl C7) sqC3 φ2_congr_sq

lemma iso_a : iso a = c := by
  apply SemidirectProduct.ext
  · rfl
  · simp [iso, a, c, sqC3]

lemma iso_b : iso b = d ^ 2 := by
  rw [d_pow]
  apply SemidirectProduct.ext
  · rfl
  · change (ofAdd 1 : C3) ^ 2 = ofAdd (2 : ZMod 3)
    rw [pow_two, ← ofAdd_add]
    rfl

lemma step5_from_eq {i : ℕ} (h : c ^ (4 * i) = c ^ (2 * i)) : c ^ (2 * i) = 1 := by
  have : 4 * i = 2 * i + 2 * i := by omega
  rw [this, pow_add] at h
  have h' : c ^ (2 * i) * c ^ (2 * i) = c ^ (2 * i) * 1 := by simpa using h
  exact mul_left_cancel h'

lemma step5_order {i : ℕ} (h : c ^ (2 * i) = 1) : 7 ∣ 2 * i := by
  rwa [← orderOf_dvd_iff_pow_eq_one, orderOf_c] at h

lemma coprime_7_2 : Nat.Coprime 7 2 := by decide

lemma step5_cancel {i : ℕ} (h : 7 ∣ 2 * i) : 7 ∣ i :=
  coprime_7_2.dvd_of_dvd_mul_left h

theorem main :
    Nat.card G2 = 21 ∧
    Nat.card G4 = 21 ∧
    a ^ 7 = 1 ∧ b ^ 3 = 1 ∧ b * a * b⁻¹ = a ^ 2 ∧
    c ^ 7 = 1 ∧ d ^ 3 = 1 ∧ d * c * d⁻¹ = c ^ 4 ∧
    (∀ x : G2, ∃! p : Fin 7 × Fin 3, x = a ^ (p.1 : ℕ) * b ^ (p.2 : ℕ)) ∧
    (∀ x : G4, ∃! p : Fin 7 × Fin 3, x = c ^ (p.1 : ℕ) * d ^ (p.2 : ℕ)) ∧
    (∀ H : Subgroup G2, Nat.card H = 7 ↔ H = zpowers a) ∧
    (∀ H : Subgroup G4, Nat.card H = 7 ↔ H = zpowers c) ∧
    (∀ f : G2 ≃* G4,
      map f.toMonoidHom (zpowers a) = zpowers c ∧
        ∃ i : ℕ, ¬ 7 ∣ i ∧ f a = c ^ i) ∧
    (∀ x ∈ zpowers c, orderOf x = 1 ∨ orderOf x = 7) ∧
    (∀ f : G2 ≃* G4, ∃ m j : ℕ, (j = 1 ∨ j = 2) ∧ f b = c ^ m * d ^ j) ∧
    (∀ (f : G2 →* G4) (i : ℕ), f a = c ^ i → f b * c ^ i * (f b)⁻¹ = c ^ (2 * i)) ∧
    (∀ (m j : ℕ) (x : G4),
      (c ^ m * d ^ j) * x * (c ^ m * d ^ j)⁻¹ =
        c ^ m * (d ^ j * x * (d ^ j)⁻¹) * (c ^ m)⁻¹) ∧
    (∀ i j : ℕ, d ^ j * c ^ i * (d ^ j)⁻¹ = c ^ (4 ^ j * i)) ∧
    (∀ m j i : ℕ, (c ^ m * d ^ j) * c ^ i * (c ^ m * d ^ j)⁻¹ = c ^ (4 ^ j * i)) ∧
    (∀ m i : ℕ, c ^ m * c ^ i * (c ^ m)⁻¹ = c ^ i) ∧
    (∀ i : ℕ, d * c ^ i * d⁻¹ = c ^ (4 * i)) ∧
    (∀ m i : ℕ, (c ^ m * d) * c ^ i * (c ^ m * d)⁻¹ = c ^ (4 * i)) ∧
    (∀ m i : ℕ, (c ^ m * d ^ 2) * c ^ i * (c ^ m * d ^ 2)⁻¹ = c ^ (16 * i)) ∧
    (∀ i : ℕ, c ^ (16 * i) = c ^ (2 * i)) ∧
    ((16 : ZMod 7) = 2) ∧
    (c ^ 2 ≠ c ^ 4) ∧
    (∀ m i : ℕ, (c ^ m * d ^ 2) * c ^ i * (c ^ m * d ^ 2)⁻¹ = c ^ (2 * i)) ∧
    (iso a = c ∧ iso b = d ^ 2) ∧
    ((d ^ 2) ^ 3 = 1 ∧ d ^ 2 * c * (d ^ 2)⁻¹ = c ^ 16 ∧ c ^ 16 = c ^ 2) ∧
    ((d ^ 2) ^ 2 = d) ∧
    (orderOf c = 7 ∧ Nat.Coprime 7 2) ∧
    (∀ i : ℕ, c ^ (4 * i) = c ^ (2 * i) → c ^ (2 * i) = 1) ∧
    (∀ i : ℕ, c ^ (2 * i) = 1 → 7 ∣ 2 * i) ∧
    (∀ i : ℕ, 7 ∣ 2 * i → 7 ∣ i) := by
  refine ⟨card_G2, card_G4, a_pow_seven, b_pow_three, b_conj_a,
    c_pow_seven, d_pow_three, d_conj_c,
    unique_nf_G2, unique_nf_G4, unique_order7_G2, unique_order7_G4, ?iso1,
    fun x hx => zpowers_c_orders hx, iso_b_normal_form, ?step3,
    conj_comp, fun i j => conj_d_pow_c_pow j i, conj_cm_dj, conj_c_fixes, conj_d_c_pow,
    step4_right_j1, step4_actual_j2, c_pow_sixteen_eq_two, sixteen_eq_two, c2_ne_c4,
    step3_holds_j2, ⟨iso_a, iso_b⟩, ⟨d2_pow_three, d2_conj_c, c_pow_sixteen⟩, d2_sq_eq_d,
    ⟨orderOf_c, coprime_7_2⟩, fun i h => step5_from_eq h, fun i h => step5_order h,
    fun i h => step5_cancel h⟩
  · intro f
    exact ⟨iso_maps_order7 f, iso_a_generator f⟩
  · intro f i hi
    exact step3_hom f hi

end Arche.Lessons.EasyPieces.TwoGroupsOfOrder21
