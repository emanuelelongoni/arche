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
      calc
        b ^ (k + 1) * a * (b ^ (k + 1))⁻¹
            = (b * b ^ k) * a * (b * b ^ k)⁻¹ := by rw [pow_succ']
        _ = (b * b ^ k) * a * ((b ^ k)⁻¹ * b⁻¹) := by rw [mul_inv_rev]
        _ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by simp [mul_assoc]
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
  have hcast : ((10 ^ n - 1 : ℕ) : ℚ) = (10 : ℚ) ^ n - 1 := by
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hsplit : (10 : ℚ) ^ n * (1 / 7) - 1 / 7 = ((10 ^ n - 1 : ℕ) : ℚ) / 7 := by
    rw [hcast]
    field_simp
  constructor
  · rintro ⟨z, hz⟩
    rw [hsplit] at hz
    have hQ : ((10 ^ n - 1 : ℕ) : ℚ) = z * 7 := (div_eq_iff h7).mp hz
    have hZ : ((10 ^ n - 1 : ℕ) : ℤ) = z * 7 := by exact_mod_cast hQ
    exact Int.natCast_dvd_natCast.mp ⟨z, by rw [hZ, mul_comm]; norm_cast⟩
  · intro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hsplit, hk]
    push_cast
    field_simp

lemma inv_eq_pow {a : G} {n : ℕ} (ha : a ^ n = 1) (hn : 1 ≤ n) : a⁻¹ = a ^ (n - 1) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', Nat.sub_add_cancel hn, ha]

lemma mem_closure_pair_pow {a b : G} {n : ℕ} (ha : a ^ 7 = 1) (hb : b ^ n = 1)
    (h : b * a * b⁻¹ = a ^ 10) (hn : 1 ≤ n)
    {x : G} (hx : x ∈ Subgroup.closure ({a, b} : Set G)) :
    ∃ i j : ℕ, x = a ^ i * b ^ j := by
  induction hx using Subgroup.closure_induction'' with
  | mem y hy =>
    rcases (Set.mem_insert_iff.mp hy) with (rfl | hy)
    · exact ⟨1, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨0, 1, by simp⟩
  | inv_mem y hy =>
    rcases (Set.mem_insert_iff.mp hy) with (rfl | hy)
    · exact ⟨6, 0, by simp [inv_eq_pow ha (by norm_num)]⟩
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨0, n - 1, by simp [inv_eq_pow hb hn]⟩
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

lemma mem_closure_generators {a b : G} :
    a ∈ Subgroup.closure ({a, b} : Set G) ∧ b ∈ Subgroup.closure ({a, b} : Set G) := by
  constructor
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma card_closure_le {a b : G} {n : ℕ} (ha : a ^ 7 = 1) (hb : b ^ n = 1)
    (h : b * a * b⁻¹ = a ^ 10) (hn : 1 ≤ n) {d : ℕ} (hd : a ^ d = 1) (hdpos : 1 ≤ d) :
    Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ d * n := by
  let f : Fin d × Fin n → Subgroup.closure ({a, b} : Set G) := fun p =>
    ⟨a ^ p.1.val * b ^ p.2.val, mul_mem
      (pow_mem mem_closure_generators.1 _) (pow_mem mem_closure_generators.2 _)⟩
  have hf : Function.Surjective f := by
    intro ⟨x, hx⟩
    obtain ⟨i, j, rfl⟩ := mem_closure_pair_pow ha hb h hn hx
    refine ⟨(⟨i % d, Nat.mod_lt _ (by omega)⟩, ⟨j % n, Nat.mod_lt _ (by omega)⟩), ?_⟩
    ext
    simp [f, pow_eq_pow_mod i hd, pow_eq_pow_mod j hb]
  have : Finite (Subgroup.closure ({a, b} : Set G)) := Finite.of_surjective f hf
  have hcard := Nat.card_le_card_of_surjective f hf
  simpa [Nat.card_prod, Nat.card_fin] using hcard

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
    rw [pow_succ', Equiv.Perm.mul_apply, shift_apply, ih, Nat.cast_succ]
    abel

lemma scale_pow (k : ℕ) (x : ZMod 7) : (scale ^ k) x = (10 : ZMod 7) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, scale_apply, ih]
    ring

lemma shift_pow_seven : shift ^ 7 = 1 := by
  ext x
  rw [shift_pow, ZMod.natCast_self, add_zero]
  rfl

lemma scale_pow_six : scale ^ 6 = 1 := by
  ext x
  have : (10 : ZMod 7) ^ 6 = 1 := by decide
  simp [scale_pow, this]

lemma scale_inv_apply (x : ZMod 7) : scale⁻¹ x = (10 : ZMod 7)⁻¹ * x := by
  apply mul_left_cancel₀ (show (10 : ZMod 7) ≠ 0 by decide)
  calc
    10 * scale⁻¹ x = scale (scale⁻¹ x) := (scale_apply _).symm
    _ = x := Equiv.apply_symm_apply _ _
    _ = 10 * ((10 : ZMod 7)⁻¹ * x) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by decide), one_mul]

lemma conj_scale_shift : scale * shift * scale⁻¹ = shift ^ 10 := by
  ext x
  calc
    (scale * shift * scale⁻¹) x = scale (shift (scale⁻¹ x)) := by
      simp [Equiv.Perm.mul_apply]
    _ = 10 * ((10 : ZMod 7)⁻¹ * x + 1) := by
      simp [scale_apply, shift_apply, scale_inv_apply]
    _ = 10 * ((10 : ZMod 7)⁻¹ * x) + 10 := by simp [mul_add]
    _ = x + 10 := by
      rw [← mul_assoc, mul_inv_cancel₀ (by decide), one_mul]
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
    orderOf_pos_iff.1 (by rw [orderOf_ten_zmod]; norm_num)
  have : j ≡ j' [MOD 6] := by
    rw [← orderOf_ten_zmod]
    exact hfin.pow_eq_pow_iff_modEq.1 h10
  have : j % 6 = j' % 6 := this
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
  exact ⟨hi, this⟩

lemma gcd_seven_9999 : Nat.gcd 7 (10 ^ 4 - 1) = 1 := by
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
  have : 7 ∣ 10 ^ n - 1 := Nat.dvd_trans hdvd (Nat.gcd_dvd_right 7 _)
  have : 6 ∣ n := seven_dvd_ten_pow_sub_one_iff.1 this
  exact Nat.le_of_dvd hn this

lemma ofAdd_pow_val {n : ℕ} [NeZero n] (x : Multiplicative (ZMod n)) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val = x := by
  apply Equiv.injective (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n)
  simp [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, ZMod.natCast_val]

lemma zpowers_ofAdd_one_eq_top (n : ℕ) [NeZero n] :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  rw [zpow_natCast, ofAdd_pow_val]

abbrev Aff : Type := ↥(Subgroup.closure ({shift, scale} : Set (Equiv.Perm (ZMod 7))))

lemma shift_mem_closure : shift ∈ Subgroup.closure ({shift, scale} : Set (Equiv.Perm (ZMod 7))) :=
  mem_closure_generators.1

lemma scale_mem_closure : scale ∈ Subgroup.closure ({shift, scale} : Set (Equiv.Perm (ZMod 7))) :=
  mem_closure_generators.2

lemma affine_to_closure_inj :
    Function.Injective fun p : Fin 7 × Fin 6 =>
      (⟨shift ^ p.1.val * scale ^ p.2.val,
        mul_mem (pow_mem shift_mem_closure _) (pow_mem scale_mem_closure _)⟩ : Aff) := by
  intro p q h
  have heq : shift ^ p.1.val * scale ^ p.2.val = shift ^ q.1.val * scale ^ q.2.val :=
    Subtype.ext_iff.mp h
  have hij := affine_inj (i := (p.1 : ZMod 7)) (i' := (q.1 : ZMod 7)) p.2.isLt q.2.isLt heq
  exact Prod.ext hij.1 (Fin.ext hij.2)

lemma affine_to_closure_surj :
    Function.Surjective fun p : Fin 7 × Fin 6 =>
      (⟨shift ^ p.1.val * scale ^ p.2.val,
        mul_mem (pow_mem shift_mem_closure _) (pow_mem scale_mem_closure _)⟩ : Aff) := by
  intro ⟨x, hx⟩
  obtain ⟨i, j, rfl⟩ := mem_closure_pair_pow shift_pow_seven scale_pow_six conj_scale_shift
    (by norm_num) hx
  refine ⟨(⟨i % 7, Nat.mod_lt _ (by omega)⟩, ⟨j % 6, Nat.mod_lt _ (by omega)⟩), ?_⟩
  ext
  simp [pow_eq_pow_mod i shift_pow_seven, pow_eq_pow_mod j scale_pow_six]

lemma card_aff : Nat.card Aff = 42 := by
  let f : Fin 7 × Fin 6 → Aff := fun p =>
    ⟨shift ^ p.1.val * scale ^ p.2.val,
      mul_mem (pow_mem shift_mem_closure _) (pow_mem scale_mem_closure _)⟩
  have hcard : Nat.card (Fin 7 × Fin 6) = Nat.card Aff :=
    Nat.card_congr (Equiv.ofBijective f ⟨affine_to_closure_inj, affine_to_closure_surj⟩)
  have : Nat.card (Fin 7 × Fin 6) = 42 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

lemma aff_generated :
    Subgroup.closure ({(⟨shift, shift_mem_closure⟩ : Aff),
      ⟨scale, scale_mem_closure⟩} : Set Aff) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, j, hij⟩ := mem_closure_pair_pow shift_pow_seven scale_pow_six conj_scale_shift
    (by norm_num) x.property
  have : x = (⟨shift, shift_mem_closure⟩ : Aff) ^ i *
      (⟨scale, scale_mem_closure⟩ : Aff) ^ j := by
    ext
    simp [hij]
  rw [this]
  exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)

lemma exists_n_six :
    ∃ (G : Type) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 6 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧ orderOf a = 7 :=
  ⟨Equiv.Perm (ZMod 7), inferInstance, shift, scale,
    shift_pow_seven, scale_pow_six, conj_scale_shift, orderOf_shift⟩

lemma exists_group_42 :
    ∃ (G : Type) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 6 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧
      Subgroup.closure ({a, b} : Set G) = ⊤ ∧ Nat.card G = 42 := by
  refine ⟨Aff, inferInstance, ⟨shift, shift_mem_closure⟩, ⟨scale, scale_mem_closure⟩, ?_⟩
  refine ⟨?pow7, ?pow6, ?conj, aff_generated, card_aff⟩
  · apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_mk, shift_pow_seven, Subgroup.coe_one]
  · apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_mk, scale_pow_six, Subgroup.coe_one]
  · apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow,
      Subgroup.coe_mk, Subgroup.coe_mk]
    exact conj_scale_shift

lemma exists_group_4 :
    ∃ (G : Type) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 4 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧
      Subgroup.closure ({a, b} : Set G) = ⊤ ∧ Nat.card G = 4 := by
  let b : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  refine ⟨Multiplicative (ZMod 4), inferInstance, 1, b, ?_⟩
  have hb : b ^ 4 = 1 := by
    dsimp [b]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  have htop : Subgroup.closure ({(1 : Multiplicative (ZMod 4)), b} : Set _) = ⊤ := by
    rw [Subgroup.closure_insert_one, ← Subgroup.zpowers_eq_closure]
    exact zpowers_ofAdd_one_eq_top 4
  refine ⟨by simp, hb, by simp, htop, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma one_div_seven_eq : (1 : ℚ) / 7 = (142857 : ℚ) / 999999 := by
  norm_num

lemma digits_one_seventh :
    (List.range' 1 6).map (fun k => (10 ^ k / 7) % 10) = [1, 4, 2, 8, 5, 7] := by
  decide

lemma decimals_not_repeat_before {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 6) :
    ¬ DecimalsRepeatAfter (1 / 7) k := by
  intro h
  have : 7 ∣ 10 ^ k - 1 := (decimals_repeat_iff k).1 h
  have : 6 ∣ k := seven_dvd_ten_pow_sub_one_iff.1 this
  have : 6 ≤ k := Nat.le_of_dvd hk1 this
  omega

lemma decimals_repeat_six : DecimalsRepeatAfter (1 / 7) 6 :=
  (decimals_repeat_iff 6).2 (seven_dvd_ten_pow_sub_one_iff.2 (by decide))

theorem main :
    ((1 : ℚ) / 7 = (142857 : ℚ) / 999999) ∧
    (List.map (fun k => (10 ^ k / 7) % 10) (List.range' 1 6) = [1, 4, 2, 8, 5, 7]) ∧
    (∀ k : ℕ, 1 ≤ k → k < 6 → ¬ DecimalsRepeatAfter (1 / 7) k) ∧
    DecimalsRepeatAfter (1 / 7) 6 ∧
    (∀ n : ℕ, DecimalsRepeatAfter (1 / 7) n ↔ 7 ∣ 10 ^ n - 1) ∧
    (∀ n : ℕ, 7 ∣ 10 ^ n - 1 ↔ 6 ∣ n) ∧
    (∀ {G : Type*} [Group G] (a b : G) (n : ℕ),
      1 ≤ n → a ^ 7 = 1 → b ^ n = 1 → b * a * b⁻¹ = a ^ 10 → orderOf a = 7 → 6 ≤ n) ∧
    (∃ (G : Type) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 6 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧ orderOf a = 7) ∧
    (∀ {G : Type*} [Group G] (a b : G),
      a ^ 7 = 1 → b ^ 6 = 1 → b * a * b⁻¹ = a ^ 10 →
      Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ 42) ∧
    (∃ (G : Type) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 6 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧
      Subgroup.closure ({a, b} : Set G) = ⊤ ∧ Nat.card G = 42) ∧
    (¬ 7 ∣ 9999) ∧
    (∀ {G : Type*} [Group G] (a b : G),
      a ^ 7 = 1 → b ^ 4 = 1 → b * a * b⁻¹ = a ^ 10 → a = 1) ∧
    (∀ {G : Type*} [Group G] (a b : G),
      a ^ 7 = 1 → b ^ 4 = 1 → b * a * b⁻¹ = a ^ 10 →
      Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ 4) ∧
    (∃ (G : Type) (_ : Group G) (a b : G),
      a ^ 7 = 1 ∧ b ^ 4 = 1 ∧ b * a * b⁻¹ = a ^ 10 ∧
      Subgroup.closure ({a, b} : Set G) = ⊤ ∧ Nat.card G = 4) := by
  refine ⟨one_div_seven_eq, digits_one_seventh, ?_, decimals_repeat_six,
    decimals_repeat_iff, fun n => seven_dvd_ten_pow_sub_one_iff,
    ?least, exists_n_six, ?le42, exists_group_42, not_seven_dvd_9999,
    ?aone, ?le4, exists_group_4⟩
  · intro k hk1 hk2; exact decimals_not_repeat_before hk1 hk2
  · intro G _ a b n hn ha hb h hord; exact least_n hn ha hb h hord
  · intro G _ a b ha hb h
    simpa using card_closure_le ha hb h (by norm_num) ha (by norm_num)
  · intro G _ a b ha hb h; exact a_eq_one_of_n_four ha hb h
  · intro G _ a b ha hb h
    have : a = 1 := a_eq_one_of_n_four ha hb h
    have hd : a ^ 1 = 1 := by simp [this]
    simpa using card_closure_le ha hb h (by norm_num) hd (by norm_num)

end Trial
