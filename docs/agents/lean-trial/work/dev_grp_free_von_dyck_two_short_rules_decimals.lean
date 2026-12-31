import Mathlib

namespace Trial

/-!
Formalisation of the drill `dev.grp.free.von-dyck.two-short-rules/decimals`.
-/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The decimals of `x` repeat after `n` places from the start. -/
def DecimalsRepeatAfter (x : ℚ) (n : ℕ) : Prop :=
  ∃ z : ℤ, (10 : ℚ) ^ n * x - x = z

variable {G : Type*} [Group G]

lemma conj_pow_ten {a b : G} (h : b * a * b⁻¹ = a ^ 10) :
    ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ = a ^ (10 ^ k)
  | 0 => by simp
  | k + 1 => by
    have hassoc : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ =
        b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
      rw [pow_succ', pow_succ', mul_inv_rev]
      simp [mul_assoc]
    have hp := map_pow (MulAut.conj b) a (10 ^ k)
    rw [MulAut.conj_apply, MulAut.conj_apply] at hp
    rw [hassoc, conj_pow_ten h k, hp, h, ← pow_mul, ← pow_succ']

lemma pow_mul_comm_ten {a b : G} (h : b * a * b⁻¹ = a ^ 10) (k : ℕ) :
    b ^ k * a = a ^ (10 ^ k) * b ^ k := by
  calc
    b ^ k * a = b ^ k * a * (b ^ k)⁻¹ * b ^ k := by simp [mul_assoc]
    _ = a ^ (10 ^ k) * b ^ k := by rw [conj_pow_ten h]

lemma pow_mul_pow_ten {a b : G} (h : b * a * b⁻¹ = a ^ 10) (k i : ℕ) :
    b ^ k * a ^ i = a ^ (i * 10 ^ k) * b ^ k := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      b ^ k * a ^ (i + 1) = b ^ k * a ^ i * a := by rw [pow_succ, mul_assoc]
      _ = a ^ (i * 10 ^ k) * b ^ k * a := by rw [ih]
      _ = a ^ (i * 10 ^ k) * (b ^ k * a) := by rw [mul_assoc]
      _ = a ^ (i * 10 ^ k) * (a ^ (10 ^ k) * b ^ k) := by rw [pow_mul_comm_ten h]
      _ = a ^ (i * 10 ^ k) * a ^ (10 ^ k) * b ^ k := by simp [mul_assoc]
      _ = a ^ (i * 10 ^ k + 10 ^ k) * b ^ k := by rw [pow_add]
      _ = a ^ ((i + 1) * 10 ^ k) * b ^ k := by ring_nf

lemma pow_ten_n_sub_one {a b : G} {n : ℕ} (hb : b ^ n = 1)
    (h : b * a * b⁻¹ = a ^ 10) : a ^ (10 ^ n - 1) = 1 := by
  have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by norm_num)
  have heq : a ^ (10 ^ n) = a := by
    calc
      a ^ (10 ^ n) = b ^ n * a * (b ^ n)⁻¹ := (conj_pow_ten h n).symm
      _ = a := by simp [hb]
  have : a ^ (10 ^ n) * a⁻¹ = 1 := by simp [heq]
  have hrewrite : a ^ (10 ^ n) = a ^ (10 ^ n - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel hpow]
  rw [hrewrite, mul_assoc, mul_inv_cancel, mul_one] at this
  exact this

lemma orderOf_dvd_gcd {a b : G} {n : ℕ} (ha : a ^ 7 = 1) (hb : b ^ n = 1)
    (h : b * a * b⁻¹ = a ^ 10) : orderOf a ∣ Nat.gcd 7 (10 ^ n - 1) := by
  rw [Nat.dvd_gcd_iff]
  exact ⟨orderOf_dvd_of_pow_eq_one ha, orderOf_dvd_of_pow_eq_one (pow_ten_n_sub_one hb h)⟩

lemma orderOf_ten_zmod : orderOf (10 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

lemma ten_pow_eq_one_iff {n : ℕ} : (10 : ZMod 7) ^ n = 1 ↔ 6 ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_ten_zmod]

lemma seven_dvd_ten_pow_sub_one_iff {n : ℕ} : 7 ∣ 10 ^ n - 1 ↔ 6 ∣ n := by
  have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by norm_num)
  constructor
  · intro h
    have : ((10 ^ n - 1 : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    have : (10 : ZMod 7) ^ n - 1 = 0 := by
      simpa [Nat.cast_sub hpow, Nat.cast_pow] using this
    exact ten_pow_eq_one_iff.1 (sub_eq_zero.mp this)
  · intro h
    have : (10 : ZMod 7) ^ n - 1 = 0 := sub_eq_zero.mpr (ten_pow_eq_one_iff.2 h)
    have : ((10 ^ n - 1 : ℕ) : ZMod 7) = 0 := by
      simpa [Nat.cast_sub hpow, Nat.cast_pow] using this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this

lemma decimals_repeat_iff (n : ℕ) :
    DecimalsRepeatAfter (1 / 7) n ↔ 7 ∣ 10 ^ n - 1 := by
  have h7 : (7 : ℚ) ≠ 0 := by norm_num
  have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by norm_num)
  have hsplit : (10 : ℚ) ^ n * (1 / 7) - 1 / 7 = ((10 : ℚ) ^ n - 1) / 7 := by
    field_simp
  constructor
  · rintro ⟨z, hz⟩
    rw [hsplit] at hz
    have : (10 : ℚ) ^ n - 1 = 7 * (z : ℚ) := (eq_mul_of_div_eq_right h7 hz)
    have hZ : ((10 ^ n - 1 : ℕ) : ℤ) = 7 * z := by
      rw [Nat.cast_sub hpow, Nat.cast_pow] at this
      exact_mod_cast this
    exact Int.ofNat_dvd.mpr ⟨z, hZ.symm⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    rw [hsplit, hk]
    simp [Nat.cast_mul]

lemma inv_eq_pow {a : G} {n : ℕ} (ha : a ^ n = 1) (hn : 1 ≤ n) : a⁻¹ = a ^ (n - 1) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ, Nat.sub_add_cancel hn, ha]

/-- Every element of `⟨a, b⟩` is some `a^i * b^j`. -/
lemma mem_closure_pair_pow {a b : G} {n : ℕ} (ha : a ^ 7 = 1) (hb : b ^ n = 1)
    (h : b * a * b⁻¹ = a ^ 10) (hn : 1 ≤ n)
    {x : G} (hx : x ∈ Subgroup.closure ({a, b} : Set G)) :
    ∃ i j : ℕ, x = a ^ i * b ^ j := by
  induction hx using Subgroup.closure_induction'' with
  | mem y hy =>
    rcases hy with (rfl | rfl | _)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | inv_mem y hy =>
    rcases hy with (rfl | rfl | _)
    · exact ⟨6, 0, by simp [inv_eq_pow ha (by norm_num)]⟩
    · exact ⟨0, n - 1, by simp [inv_eq_pow hb hn]⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul y z _ _ hy hz =>
    obtain ⟨i, j, rfl⟩ := hy
    obtain ⟨i', j', rfl⟩ := hz
    refine ⟨i + i' * 10 ^ j, j + j', ?_⟩
    calc
      a ^ i * b ^ j * (a ^ i' * b ^ j') = a ^ i * (b ^ j * a ^ i') * b ^ j' := by
        simp [mul_assoc]
      _ = a ^ i * (a ^ (i' * 10 ^ j) * b ^ j) * b ^ j' := by rw [pow_mul_pow_ten h]
      _ = a ^ i * a ^ (i' * 10 ^ j) * (b ^ j * b ^ j') := by simp [mul_assoc]
      _ = a ^ (i + i' * 10 ^ j) * b ^ (j + j') := by rw [pow_add, pow_add]

lemma card_closure_le {a b : G} {n : ℕ} (ha : a ^ 7 = 1) (hb : b ^ n = 1)
    (h : b * a * b⁻¹ = a ^ 10) (hn : 1 ≤ n) {d : ℕ} (hd : a ^ d = 1) (hdpos : 1 ≤ d) :
    Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ d * n := by
  let f : Fin d × Fin n → Subgroup.closure ({a, b} : Set G) := fun p =>
    ⟨a ^ p.1.val * b ^ p.2.val, by
      apply mul_mem <;> exact pow_mem (Subgroup.subset_closure (by aesop)) _⟩
  have hf : Function.Surjective f := by
    intro ⟨x, hx⟩
    obtain ⟨i, j, rfl⟩ := mem_closure_pair_pow ha hb h hn hx
    refine ⟨(⟨i % d, Nat.mod_lt _ (by omega)⟩, ⟨j % n, Nat.mod_lt _ (by omega)⟩), ?_⟩
    ext
    simp [f, pow_eq_pow_mod i hd, pow_eq_pow_mod j hb]
  have : Finite (Subgroup.closure ({a, b} : Set G)) :=
    Finite.of_surjective f hf
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_surjective f hf

-- Affine model on remainders modulo 7: x ↦ x + 1 and x ↦ 10x.
def shift : Equiv.Perm (ZMod 7) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by simp
  right_inv x := by simp

def scale : Equiv.Perm (ZMod 7) := Equiv.mulLeft₀ 10 (by decide)

lemma shift_apply (x : ZMod 7) : shift x = x + 1 := rfl

lemma scale_apply (x : ZMod 7) : scale x = 10 * x := rfl

lemma shift_pow (k : ℕ) (x : ZMod 7) : (shift ^ k) x = x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, shift_apply, ih]
    ring

lemma scale_pow (k : ℕ) (x : ZMod 7) : (scale ^ k) x = (10 : ZMod 7) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, scale_apply, ih]
    ring

lemma shift_pow_seven : shift ^ 7 = 1 := by
  ext x
  simp [shift_pow]

lemma scale_pow_six : scale ^ 6 = 1 := by
  ext x
  have : (10 : ZMod 7) ^ 6 = 1 := by decide
  simp [scale_pow, this]

lemma scale_inv_apply (x : ZMod 7) : scale⁻¹ x = (10 : ZMod 7)⁻¹ * x := by
  apply mul_left_cancel₀ (show (10 : ZMod 7) ≠ 0 by decide)
  calc
    10 * scale⁻¹ x = scale (scale⁻¹ x) := (scale_apply _).symm
    _ = x := Equiv.apply_symm_apply _ _
    _ = 10 * ((10 : ZMod 7)⁻¹ * x) := by rw [← mul_assoc, mul_inv_cancel₀ (by decide), one_mul]

lemma conj_scale_shift : scale * shift * scale⁻¹ = shift ^ 10 := by
  ext x
  calc
    (scale * shift * scale⁻¹) x = scale (shift (scale⁻¹ x)) := by
      simp [Equiv.Perm.mul_apply]
    _ = 10 * ((10 : ZMod 7)⁻¹ * x + 1) := by
      simp [scale_apply, shift_apply, scale_inv_apply]
    _ = x + 10 := by ring
    _ = (shift ^ 10) x := by simp [shift_pow]

lemma orderOf_shift : orderOf shift = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨shift_pow_seven, ?_⟩
  intro m hm hm0 h
  have : (shift ^ m) 0 = (1 : Equiv.Perm (ZMod 7)) 0 := by simp [h]
  simp [shift_pow] at this
  have : 7 ∣ m := (ZMod.natCast_eq_zero_iff m 7).1 this
  exact Nat.not_dvd_of_pos_of_lt hm0 hm this

lemma affine_inj {i i' : ZMod 7} {j j' : ℕ} (hj : j < 6) (hj' : j' < 6)
    (heq : shift ^ i.val * scale ^ j = shift ^ i'.val * scale ^ j') :
    i = i' ∧ j = j' := by
  have h0 := congr_fun (congr_arg DFunLike.coe heq) 0
  simp [shift_pow, scale_pow] at h0
  have hi : i = i' := by
    simpa [ZMod.natCast_val] using h0
  have h1 := congr_fun (congr_arg DFunLike.coe heq) 1
  simp [shift_pow, scale_pow, hi] at h1
  have h10 : (10 : ZMod 7) ^ j = (10 : ZMod 7) ^ j' := by
    simpa using h1
  have hfin : IsOfFinOrder (10 : ZMod 7) :=
    isOfFinOrder_iff_orderOf_pos.2 (by rw [orderOf_ten_zmod]; norm_num)
  have : j ≡ j' [MOD 6] := by
    rw [← orderOf_ten_zmod]
    exact hfin.pow_eq_pow_iff_modEq.1 h10
  have : j % 6 = j' % 6 := this
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
  exact ⟨hi, this⟩

lemma gcd_seven_9999 : Nat.gcd 7 (10 ^ 4 - 1) = 1 := by
  norm_num

lemma gcd_seven_999999 : Nat.gcd 7 (10 ^ 6 - 1) = 7 := by
  norm_num

lemma not_seven_dvd_9999 : ¬ 7 ∣ 9999 := by
  norm_num

lemma a_eq_one_of_n_four {a b : G} (ha : a ^ 7 = 1) (hb : b ^ 4 = 1)
    (h : b * a * b⁻¹ = a ^ 10) : a = 1 := by
  have : orderOf a ∣ Nat.gcd 7 (10 ^ 4 - 1) := orderOf_dvd_gcd ha hb h
  rw [gcd_seven_9999, Nat.dvd_one] at this
  exact orderOf_eq_one_iff.mp this

lemma least_n {a b : G} {n : ℕ} (hn : 1 ≤ n) (ha : a ^ 7 = 1) (hb : b ^ n = 1)
    (h : b * a * b⁻¹ = a ^ 10) (hord : orderOf a = 7) : 6 ≤ n := by
  have hdvd := orderOf_dvd_gcd ha hb h
  rw [hord] at hdvd
  have : 7 ∣ 10 ^ n - 1 := Nat.dvd_trans (Nat.gcd_dvd_right 7 _) hdvd
  have : 6 ∣ n := seven_dvd_ten_pow_sub_one_iff.1 this
  exact Nat.le_of_dvd hn this

theorem main :
    ((1 : ℚ) / 7 = (142857 : ℚ) / 999999) ∧
    (List.map (fun k => (10 ^ k / 7) % 10) (List.range' 1 6) = [1, 4, 2, 8, 5, 7]) ∧
    (∀ k : ℕ, 1 ≤ k → k < 6 → ¬ DecimalsRepeatAfter (1 / 7) k) ∧
    DecimalsRepeatAfter (1 / 7) 6 ∧
    (∀ n : ℕ, DecimalsRepeatAfter (1 / 7) n ↔ 7 ∣ 10 ^ n - 1) ∧
    (∀ n : ℕ, 7 ∣ 10 ^ n - 1 ↔ 6 ∣ n) ∧
    (∀ {G : Type*} [Group G] (a b : G) (n : ℕ),
      1 ≤ n → a ^ 7 = 1 → b ^ n = 1 → b * a * b⁻¹ = a ^ 10 → orderOf a = 7 → 6 ≤ n) ∧
    (∃ (G : Type*) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 6 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧ orderOf a = 7) ∧
    (∀ {G : Type*} [Group G] (a b : G),
      a ^ 7 = 1 → b ^ 6 = 1 → b * a * b⁻¹ = a ^ 10 →
      Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ 42) ∧
    (∃ (G : Type*) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 6 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧
      Subgroup.closure ({a, b} : Set G) = ⊤ ∧ Nat.card G = 42) ∧
    (¬ 7 ∣ 9999) ∧
    (∀ {G : Type*} [Group G] (a b : G),
      a ^ 7 = 1 → b ^ 4 = 1 → b * a * b⁻¹ = a ^ 10 → a = 1) ∧
    (∀ {G : Type*} [Group G] (a b : G),
      a ^ 7 = 1 → b ^ 4 = 1 → b * a * b⁻¹ = a ^ 10 →
      Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ 4) ∧
    (∃ (G : Type*) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 4 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧
      Subgroup.closure ({a, b} : Set G) = ⊤ ∧ Nat.card G = 4) := by
  sorry

end Trial
