import Mathlib

/-!
# Witnesses of false claims (foundations)
-/

namespace Arche.Lessons.Sol.L1.B09

open Equiv

/-! ## Torsion elements need not form a subgroup -/

/-- The reflection of the line in the point `0`. -/
def sRefl : Perm ℝ := Equiv.neg ℝ

/-- The reflection of the line in the point `1/2`. -/
def rRefl : Perm ℝ := Equiv.subLeft 1

theorem sr_apply (x : ℝ) : (sRefl * rRefl) x = x - 1 := by
  simp [sRefl, rRefl, Perm.mul_apply]

theorem rs_apply (x : ℝ) : (rRefl * sRefl) x = 1 + x := by
  simp [sRefl, rRefl, Perm.mul_apply]

theorem sr_pow (k : ℕ) (x : ℝ) : ((sRefl * rRefl) ^ k) x = x - k := by
  induction k generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, sr_apply, ih]; push_cast; ring

theorem sr_zpow (k : ℤ) (x : ℝ) : ((sRefl * rRefl) ^ k) x = x - k := by
  cases k with
  | ofNat n => simpa using sr_pow n x
  | negSucc n =>
    rw [zpow_negSucc, Perm.inv_eq_iff_eq, sr_pow]
    push_cast; ring

theorem orderOf_sRefl : orderOf sRefl = 2 := by
  apply orderOf_eq_prime
  · ext x; simp [sRefl, pow_two, Perm.mul_apply]
  · intro h
    have := congrArg (fun f : Perm ℝ => f 1) h
    norm_num [sRefl] at this

theorem orderOf_rRefl : orderOf rRefl = 2 := by
  apply orderOf_eq_prime
  · ext x; simp [rRefl, pow_two, Perm.mul_apply]
  · intro h
    have := congrArg (fun f : Perm ℝ => f 0) h
    norm_num [rRefl] at this

def zint : ZMod 0 ≃+* ℤ := RingEquiv.refl ℤ

/-- The reflection `x ↦ a - x`, `a` an integer, and the translation `x ↦ x + a`. -/
def dihedralMap : DihedralGroup 0 → Perm ℝ
  | .r i => Equiv.addRight ((zint i : ℤ) : ℝ)
  | .sr i => Equiv.subLeft (-((zint i : ℤ) : ℝ))

def dihedralHom : DihedralGroup 0 →* Perm ℝ :=
  MonoidHom.mk' dihedralMap (by
    rintro (i | i) (j | j) <;> ext x <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, dihedralMap, Perm.mul_apply] <;>
      simp only [Equiv.coe_addRight, Equiv.subLeft_apply, map_add, map_sub, Int.cast_add,
        Int.cast_sub] <;> ring)

theorem dihedralHom_injective : Function.Injective dihedralHom := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · have := congrArg (fun f : Perm ℝ => f 0) h
    change ((0 : ℝ) + ((zint i : ℤ) : ℝ)) = 0 at this
    have hr : ((zint i : ℤ) : ℝ) = 0 := by linarith
    have hi : zint i = 0 := by exact_mod_cast hr
    change DihedralGroup.r i = DihedralGroup.r 0
    exact congrArg _ (zint.injective (by rw [hi, map_zero]))
  · have h0 := congrArg (fun f : Perm ℝ => f 0) h
    have h1 := congrArg (fun f : Perm ℝ => f 1) h
    change (-((zint i : ℤ) : ℝ) - 0) = 0 at h0
    change (-((zint i : ℤ) : ℝ) - 1) = 1 at h1
    exfalso; linarith

theorem dihedralHom_range : dihedralHom.range = Subgroup.closure {sRefl, rRefl} := by
  have hs : sRefl ∈ Subgroup.closure ({sRefl, rRefl} : Set (Perm ℝ)) :=
    Subgroup.subset_closure (by simp)
  have hr : rRefl ∈ Subgroup.closure ({sRefl, rRefl} : Set (Perm ℝ)) :=
    Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have ht : ∀ k : ℤ, Equiv.addRight (k : ℝ) ∈ Subgroup.closure ({sRefl, rRefl} : Set (Perm ℝ)) := by
      intro k
      have : Equiv.addRight (k : ℝ) = (sRefl * rRefl) ^ (-k) := by
        ext x; rw [sr_zpow]; simp
      rw [this]; exact zpow_mem (mul_mem hs hr) _
    cases g with
    | r i => exact ht _
    | sr i =>
      have : dihedralHom (.sr i) = sRefl * Equiv.addRight ((zint i : ℤ) : ℝ) := by
        ext x
        change (-((zint i : ℤ) : ℝ) - x) = -(x + ((zint i : ℤ) : ℝ))
        ring
      rw [this]; exact mul_mem hs (ht _)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · refine ⟨.sr (zint.symm 0), ?_⟩
      ext x
      change (-((zint (zint.symm 0) : ℤ) : ℝ) - x) = -x
      simp
    · refine ⟨.sr (zint.symm (-1)), ?_⟩
      ext x
      change (-((zint (zint.symm (-1)) : ℤ) : ℝ) - x) = 1 - x
      rw [zint.apply_symm_apply]
      simp

/-- Atom `grp.foundations.false-torsion-elements-form-subgroup.witness`. -/
theorem torsion_not_subgroup :
    orderOf sRefl = 2 ∧ orderOf rRefl = 2 ∧
    (∀ x, sRefl x = -x) ∧ (∀ x, rRefl x = 1 - x) ∧
    (∀ x, (sRefl * rRefl) x = x - 1) ∧
    (∀ (k : ℕ) x, ((sRefl * rRefl) ^ k) x = x - k) ∧
    (∀ k : ℕ, (sRefl * rRefl) ^ k = 1 ↔ k = 0) ∧
    IsOfFinOrder sRefl ∧ IsOfFinOrder rRefl ∧ ¬ IsOfFinOrder (sRefl * rRefl) ∧
    (∀ x, (rRefl * sRefl) x = 1 + x) ∧ sRefl * rRefl ≠ rRefl * sRefl ∧
    Nonempty (Subgroup.closure ({sRefl, rRefl} : Set (Perm ℝ)) ≃* DihedralGroup 0) ∧
    (¬ ∀ (G : Type) [Group G], ∃ H : Subgroup G, ∀ x, x ∈ H ↔ IsOfFinOrder x) := by
  have hk : ∀ k : ℕ, (sRefl * rRefl) ^ k = 1 ↔ k = 0 := by
    intro k
    constructor
    · intro h
      have := congrArg (fun f : Perm ℝ => f 0) h
      simpa [sr_pow] using this
    · rintro rfl; simp
  have hs : IsOfFinOrder sRefl := orderOf_pos_iff.mp (by rw [orderOf_sRefl]; norm_num)
  have hr : IsOfFinOrder rRefl := orderOf_pos_iff.mp (by rw [orderOf_rRefl]; norm_num)
  have hsr : ¬ IsOfFinOrder (sRefl * rRefl) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    rw [hk] at h; omega
  refine ⟨orderOf_sRefl, orderOf_rRefl, fun x => rfl, fun x => rfl, sr_apply, sr_pow, hk, hs, hr,
    hsr, rs_apply, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f : Perm ℝ => f 0) h
    simp only [sr_apply, rs_apply] at this
    norm_num at this
  · exact ⟨((MonoidHom.ofInjective dihedralHom_injective).trans
      (MulEquiv.subgroupCongr dihedralHom_range)).symm⟩
  · intro h
    obtain ⟨H, hH⟩ := h (Perm ℝ)
    exact hsr ((hH _).1 (mul_mem ((hH _).2 hs) ((hH _).2 hr)))

/-! ## A torsion group need not have finite exponent -/

/-- The additive map `q ↦ exp (2 π i q)`. -/
noncomputable def expQ : ℚ →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun q => Additive.ofMul
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * q)) (Complex.exp_ne_zero _))) (by
    intro a b
    apply Additive.toMul.injective
    ext
    simp [mul_add, Complex.exp_add])

theorem expQ_coe (q : ℚ) :
    ((Additive.toMul (expQ q) : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * q) := rfl

theorem expQ_eq_zero (q : ℚ) : expQ q = 0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro h
    have : Complex.exp (2 * Real.pi * Complex.I * q) = 1 := by
      rw [← expQ_coe, h]; rfl
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
    refine ⟨n, ?_⟩
    have : (q : ℂ) = n := by
      apply mul_left_cancel₀ h2
      rw [hn]; ring
    have : q = n := by exact_mod_cast this
    simp [this]
  · rintro ⟨n, rfl⟩
    apply Additive.toMul.injective
    ext
    rw [expQ_coe]
    change _ = (1 : ℂ)
    rw [Complex.exp_eq_one_iff]
    refine ⟨n, ?_⟩
    simp; ring

theorem expQ_range (z : ℂˣ) : IsOfFinOrder z ↔ Additive.ofMul z ∈ expQ.range := by
  constructor
  · intro h
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    haveI : NeZero n := ⟨hn.ne'⟩
    have h1 : (z : ℂ) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    obtain ⟨i, _, hi⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one h1
    refine ⟨(i : ℚ) / n, ?_⟩
    apply Additive.toMul.injective
    ext
    rw [expQ_coe]
    change _ = (z : ℂ)
    rw [← hi, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  · rintro ⟨q, hq⟩
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨q.den, q.den_pos, ?_⟩
    have : q.den • expQ q = 0 := by
      rw [← map_nsmul, expQ_eq_zero, AddSubgroup.mem_zmultiples_iff]
      refine ⟨q.num, ?_⟩
      rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]; simp
    rw [hq] at this
    exact congrArg Additive.toMul this

theorem addCircle_equiv_roots :
    Nonempty (Multiplicative (AddCircle (1 : ℚ)) ≃* CommGroup.torsion ℂˣ) := by
  let f : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) expQ
      (fun q hq => (expQ_eq_zero q).2 hq)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      exact (QuotientAddGroup.eq_zero_iff q).2 ((expQ_eq_zero q).1 hx)
  let g : Multiplicative (AddCircle (1 : ℚ)) →* ℂˣ := AddMonoidHom.toMultiplicativeLeft f
  have hg : Function.Injective g := fun a b h =>
    Multiplicative.toAdd.injective (hf (Additive.toMul.injective h))
  have hr : g.range = CommGroup.torsion ℂˣ := by
    ext z
    change _ ↔ IsOfFinOrder z
    rw [expQ_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
      refine ⟨q, ?_⟩
      change expQ q = f (Multiplicative.toAdd x)
      rw [← hq]; rfl
    · rintro ⟨q, hq⟩
      refine ⟨Multiplicative.ofAdd (q : AddCircle (1 : ℚ)), ?_⟩
      apply Additive.ofMul.injective
      exact hq
  exact ⟨(MonoidHom.ofInjective hg).trans (MulEquiv.subgroupCongr hr)⟩

/-- Atom `grp.foundations.false-torsion-group-finite-exponent.witness`. -/
theorem torsion_unbounded_exponent :
    Monoid.IsTorsion (CommGroup.torsion ℂˣ) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z : CommGroup.torsion ℂˣ,
      ((z : ℂˣ) : ℂ) = Real.cos (2 * Real.pi / n) + Complex.I * Real.sin (2 * Real.pi / n) ∧
      orderOf z = n) ∧
    ¬ Monoid.ExponentExists (CommGroup.torsion ℂˣ) ∧
    (∀ x : AddCircle (1 : ℚ), IsOfFinAddOrder x) ∧
    (∀ n : ℕ, 1 ≤ n → addOrderOf ((1 / n : ℚ) : AddCircle (1 : ℚ)) = n) ∧
    ¬ AddMonoid.ExponentExists (AddCircle (1 : ℚ)) ∧
    Nonempty (Multiplicative (AddCircle (1 : ℚ)) ≃* CommGroup.torsion ℂˣ) ∧
    (¬ ∀ (G : Type) [Group G], Monoid.IsTorsion G → Monoid.ExponentExists G) := by
  have h1 : Monoid.IsTorsion (CommGroup.torsion ℂˣ) := by
    intro z
    rw [← Submonoid.isOfFinOrder_coe]
    exact z.2
  have h2 : ∀ n : ℕ, 1 ≤ n → ∃ z : CommGroup.torsion ℂˣ,
      ((z : ℂˣ) : ℂ) = Real.cos (2 * Real.pi / n) + Complex.I * Real.sin (2 * Real.pi / n) ∧
      orderOf z = n := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hp := Complex.isPrimitiveRoot_exp n hn0
    have hu := hp.isUnit_unit hn0
    have ht : (hp.isUnit hn0).unit ∈ CommGroup.torsion ℂˣ := by
      change IsOfFinOrder _
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, by omega, hu.pow_eq_one⟩
    refine ⟨⟨_, ht⟩, ?_, ?_⟩
    · change Complex.exp (2 * Real.pi * Complex.I / n) = _
      rw [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I, ← Complex.exp_mul_I]
      congr 1; push_cast; ring
    · rw [Subgroup.orderOf_mk]
      exact hu.eq_orderOf.symm
  have h3 : ¬ Monoid.ExponentExists (CommGroup.torsion ℂˣ) := by
    rintro ⟨N, hN, h⟩
    obtain ⟨z, _, hz⟩ := h2 (N + 1) (by omega)
    have := orderOf_le_of_pow_eq_one hN (h z)
    omega
  have h5 : ∀ n : ℕ, 1 ≤ n → addOrderOf ((1 / n : ℚ) : AddCircle (1 : ℚ)) = n := by
    intro n hn
    exact AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (by omega)
  refine ⟨h1, h2, h3, ?_, h5, ?_, addCircle_equiv_roots, ?_⟩
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨q.den, q.den_pos, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff]
      refine ⟨q.num, ?_⟩
      rw [nsmul_eq_mul, mul_comm (q.den : ℚ), Rat.mul_den_eq_num]; simp
  · rintro ⟨N, hN, h⟩
    have := addOrderOf_le_of_nsmul_eq_zero hN (h ((1 / (N + 1 : ℕ) : ℚ) : AddCircle (1 : ℚ)))
    rw [h5 (N + 1) (by omega)] at this
    omega
  · intro h
    exact h3 (h _ h1)

/-! ## A torsion group need not be finite -/

/-- Atom `grp.foundations.false-torsion-group-is-finite.witness`. -/
theorem torsion_infinite :
    Infinite (ℕ → ZMod 2) ∧
    (∀ x : ℕ → ZMod 2, addOrderOf x = 1 ∨ addOrderOf x = 2) ∧
    (∀ x : ℕ → ZMod 2, (AddSubgroup.zmultiples x : Set (ℕ → ZMod 2)).Finite) ∧
    (¬ ∀ (G : Type) [Group G], Monoid.IsTorsion G → Finite G) := by
  have h2 : ∀ x : ℕ → ZMod 2, 2 • x = 0 := by
    intro x
    ext i
    have : ∀ a : ZMod 2, 2 • a = 0 := by decide
    exact this (x i)
  have hfin : ∀ x : ℕ → ZMod 2, IsOfFinAddOrder x := fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, by norm_num, h2 x⟩
  have hinf : Infinite (ℕ → ZMod 2) := inferInstance
  refine ⟨hinf, ?_, fun x => (hfin x).finite_zmultiples, ?_⟩
  · intro x
    have h := addOrderOf_dvd_of_nsmul_eq_zero (h2 x)
    exact (Nat.dvd_prime Nat.prime_two).1 h
  · intro h
    have ht : Monoid.IsTorsion (Multiplicative (ℕ → ZMod 2)) := by
      intro x
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num,
        Multiplicative.toAdd.injective (h2 (Multiplicative.toAdd x))⟩
    have := h _ ht
    exact not_finite (Multiplicative (ℕ → ZMod 2))

/-! ## Neither torsion nor torsion-free -/

/-- Atom `grp.foundations.false-torsion-or-torsion-free.witness`. -/
theorem neither_torsion_nor_torsion_free :
    orderOf (-1 : ℝˣ) = 2 ∧
    (∃ t : ℝˣ, (t : ℝ) = 2 ∧ ¬ IsOfFinOrder t) ∧
    ¬ Monoid.IsTorsion ℝˣ ∧
    ¬ (∀ x : ℝˣ, IsOfFinOrder x → x = 1) ∧
    (∀ (G : Type) [Group G] [Subsingleton G],
      Monoid.IsTorsion G ∧ ∀ x : G, IsOfFinOrder x → x = 1) ∧
    (¬ ∀ (G : Type) [Group G], Monoid.IsTorsion G ∨ ∀ x : G, IsOfFinOrder x → x = 1) := by
  have hne : (-1 : ℝˣ) ≠ 1 := by
    intro h
    have := congrArg Units.val h
    norm_num at this
  have h1 : orderOf (-1 : ℝˣ) = 2 := orderOf_eq_prime (by simp) hne
  have h2 : ¬ IsOfFinOrder (Units.mk0 (2 : ℝ) (by norm_num)) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    have := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
    exact absurd this (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hn.ne').ne'
  have h3 : ¬ Monoid.IsTorsion ℝˣ := fun h => h2 (h _)
  have h4 : ¬ (∀ x : ℝˣ, IsOfFinOrder x → x = 1) := fun h =>
    hne (h _ (orderOf_pos_iff.mp (by rw [h1]; norm_num)))
  refine ⟨h1, ⟨_, rfl, h2⟩, h3, h4, ?_, ?_⟩
  · intro G _ _
    refine ⟨fun x => ?_, fun x _ => Subsingleton.elim _ _⟩
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, Subsingleton.elim _ _⟩
  · intro h
    rcases h ℝˣ with h | h
    · exact h3 h
    · exact h4 h

/-! ## The totient function -/

/-- Atom `grp.foundations.false-totient-injective.witness`. -/
theorem totient_not_injective :
    Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧
    Nat.totient 3 = 2 ∧ Nat.totient 4 = 2 ∧ Nat.totient 6 = 2 ∧
    (∀ n : ℕ, Odd n → Nat.gcd 2 n = 1 ∧ Nat.totient (2 * n) = Nat.totient 2 * Nat.totient n ∧
      Nat.totient (2 * n) = Nat.totient n) ∧
    (¬ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.totient m = Nat.totient n → m = n) ∧
    (∀ m n : ℕ, 1 ≤ m → m < n → Nat.totient m = Nat.totient n → 2 ≤ n) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, fun m n hm hmn _ => by omega⟩
  · intro n hn
    have h : Nat.Coprime 2 n := Nat.coprime_two_left.2 hn
    have h2 : Nat.totient 2 = 1 := by decide
    refine ⟨h, Nat.totient_mul h, ?_⟩
    rw [Nat.totient_mul h, h2, one_mul]
  · intro h
    have := h 1 2 (by norm_num) (by norm_num) (by decide)
    omega

/-- Atom `grp.foundations.false-totient-multiplicative-always.witness`. -/
theorem totient_not_multiplicative :
    Nat.totient 4 = 2 ∧ Nat.totient 2 * Nat.totient 2 = 1 ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.totient (m * n) ≠ Nat.totient m * Nat.totient n →
      2 ≤ m ∧ 2 ≤ n ∧ 4 ≤ m * n) ∧
    Nat.totient 36 = 12 ∧ Nat.totient 6 * Nat.totient 6 = 4 ∧
    (¬ Function.Injective (fun x : Fin 4 => (x.val % 2, x.val % 2))) ∧
    ((0 % 2, 0 % 2) = ((2 % 2, 2 % 2) : ℕ × ℕ)) ∧
    (∀ (m n : ℕ) (z : ℤ), (m : ℤ) ∣ z → (n : ℤ) ∣ z → (Nat.lcm m n : ℤ) ∣ z) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (Nat.lcm m n = m * n ↔ Nat.gcd m n = 1)) ∧
    ((2 ∣ 2) ∧ (Nat.totient 4 : ℚ) = 4 * (1 - 1 / 2) ∧
      (Nat.totient 2 : ℚ) * Nat.totient 2 = 4 * (1 - 1 / 2) ^ 2) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 1 < Nat.gcd m n →
      Nat.totient (m * n) ≠ Nat.totient m * Nat.totient n) ∧
    (¬ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.totient (m * n) = Nat.totient m * Nat.totient n) := by
  have t2 : Nat.totient 2 = 1 := by decide
  have t4 : Nat.totient 4 = 2 := by decide
  refine ⟨t4, by rw [t2], ?_, by decide, by decide, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n hm hn h
    have hm2 : m ≠ 1 := by
      rintro rfl; simp at h
    have hn2 : n ≠ 1 := by
      rintro rfl; simp at h
    have a : 2 ≤ m := by omega
    have b : 2 ≤ n := by omega
    exact ⟨a, b, Nat.mul_le_mul a b⟩
  · intro h
    have := @h 0 2 rfl
    exact absurd this (by decide)
  · intro m n z h1 h2
    rw [Int.natCast_dvd] at h1 h2 ⊢
    exact Nat.lcm_dvd h1 h2
  · intro m n hm hn
    have h := Nat.gcd_mul_lcm m n
    have hpos : 0 < m * n := Nat.mul_pos hm hn
    constructor
    · intro hl
      rw [hl] at h
      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h, one_mul])
    · intro hg
      rwa [hg, one_mul] at h
  · refine ⟨dvd_refl _, ?_, ?_⟩
    · rw [t4]; norm_num
    · rw [t2]; norm_num
  · intro m n hm _ hd h
    have key := Nat.totient_gcd_mul_totient_mul m n
    rw [h] at key
    have hg : 0 < Nat.gcd m n := by omega
    have hlt := Nat.totient_lt _ hd
    have hpos : 0 < Nat.totient m * Nat.totient n :=
      Nat.mul_pos (Nat.totient_pos.2 hm) (Nat.totient_pos.2 (by omega))
    rw [mul_comm (Nat.totient (Nat.gcd m n))] at key
    exact hlt.ne (Nat.eq_of_mul_eq_mul_left hpos key)
  · intro h
    have := h 2 2 (by norm_num) (by norm_num)
    rw [show 2 * 2 = 4 from rfl, t4, t2] at this
    omega

/-! ## Two consecutive power laws -/

/-- The Heisenberg group over `F_3`: the unitriangular `3 × 3` matrices. -/
def heisenberg : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  carrier := {M | (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 0 = 1 ∧ M.val 1 1 = 1 ∧ M.val 2 2 = 1 ∧
    M.val 1 0 = 0 ∧ M.val 2 0 = 0 ∧ M.val 2 1 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro M N ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, *]
  inv_mem' := by
    intro M hM
    have key : ∀ M : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ,
        (M.val 0 0 = 1 ∧ M.val 1 1 = 1 ∧ M.val 2 2 = 1 ∧
          M.val 1 0 = 0 ∧ M.val 2 0 = 0 ∧ M.val 2 1 = 0) → M ^ 3 = 1 := by
      rintro M ⟨a1, a2, a3, a4, a5, a6⟩
      have hM : M.val = !![1, M.val 0 1, M.val 0 2; 0, 1, M.val 1 2; 0, 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [*]
      have h3 : ∀ a b c : ZMod 3,
          (!![1, a, b; 0, 1, c; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 3)) ^ 3 = 1 := by decide
      ext1
      rw [Units.val_pow_eq_pow_val, Units.val_one, hM]
      exact h3 _ _ _
    have h3 := key M hM
    have : M⁻¹ = M * M := by
      apply inv_eq_of_mul_eq_one_right
      rw [← h3, pow_succ, pow_two, mul_assoc]
    rw [this]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hM
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, *]

theorem heisenberg_cube (x : heisenberg) : x ^ 3 = 1 := by
  obtain ⟨M, a1, a2, a3, a4, a5, a6⟩ := x
  have hM : M.val = !![1, M.val 0 1, M.val 0 2; 0, 1, M.val 1 2; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [*]
  have h3 : ∀ a b c : ZMod 3,
      (!![1, a, b; 0, 1, c; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 3)) ^ 3 = 1 := by decide
  apply Subtype.ext
  ext1
  rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one]
  change M.val ^ 3 = 1
  rw [hM]; exact h3 _ _ _

def heisenbergOf (a b c : ZMod 3) : heisenberg :=
  ⟨⟨!![1, a, b; 0, 1, c; 0, 0, 1], !![1, -a, a * c - b; 0, 1, -c; 0, 0, 1],
    by revert a b c; decide, by revert a b c; decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem heisenberg_not_comm : ¬ ∀ a b : heisenberg, a * b = b * a := by
  intro h
  have := congrArg (fun x : heisenberg => (x.1.val) 0 2) (h (heisenbergOf 1 0 0) (heisenbergOf 0 0 1))
  revert this
  change ¬ ((!![1, 1, 0; 0, 1, 0; 0, 0, 1] * !![1, 0, 0; 0, 1, 1; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 2 =
    (!![1, 0, 0; 0, 1, 1; 0, 0, 1] * !![1, 1, 0; 0, 1, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 2)
  decide

/-- Atom `grp.foundations.false-two-consecutive-powers.witness`. -/
theorem two_consecutive_powers_not_abelian :
    (∀ (G : Type) [Group G] (a b : G), (a * b) ^ (0 : ℤ) = a ^ (0 : ℤ) * b ^ (0 : ℤ) ∧
      (a * b) ^ (1 : ℤ) = a ^ (1 : ℤ) * b ^ (1 : ℤ)) ∧
    ((∀ a b : Perm (Fin 3), (a * b) ^ 6 = a ^ 6 * b ^ 6 ∧ (a * b) ^ 7 = a ^ 7 * b ^ 7) ∧
      (∀ a : Perm (Fin 3), a ^ 6 = 1) ∧ ¬ ∀ a b : Perm (Fin 3), a * b = b * a) ∧
    ((∀ x : heisenberg, x ^ 3 = 1) ∧
      (∀ a b : heisenberg, (a * b) ^ 3 = a ^ 3 * b ^ 3 ∧ (a * b) ^ 4 = a ^ 4 * b ^ 4) ∧
      ¬ ∀ a b : heisenberg, a * b = b * a) ∧
    (∀ (G : Type) [Group G] (n : ℤ), (∀ a b : G, (a * b) ^ n = a ^ n * b ^ n) →
      (∀ a b : G, (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1)) →
      ∀ a b : G, b ^ n * a = a * b ^ n) ∧
    (¬ ∀ (G : Type) [Group G] (n : ℤ), (∀ a b : G, (a * b) ^ n = a ^ n * b ^ n) →
      (∀ a b : G, (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1)) →
      ∀ a b : G, a * b = b * a) := by
  have s6 : ∀ a : Perm (Fin 3), a ^ 6 = 1 := by decide
  have snc : ¬ ∀ a b : Perm (Fin 3), a * b = b * a := by decide
  refine ⟨fun G _ a b => by simp, ⟨?_, s6, snc⟩, ⟨heisenberg_cube, ?_, heisenberg_not_comm⟩,
    ?_, ?_⟩
  · intro a b
    refine ⟨by rw [s6, s6, s6, one_mul], ?_⟩
    rw [pow_succ, pow_succ a, pow_succ b, s6, s6, s6, one_mul, one_mul, one_mul]
  · intro a b
    refine ⟨by rw [heisenberg_cube, heisenberg_cube, heisenberg_cube, one_mul], ?_⟩
    rw [pow_succ, pow_succ a, pow_succ b, heisenberg_cube, heisenberg_cube, heisenberg_cube,
      one_mul, one_mul, one_mul]
  · intro G _ n h1 h2 a b
    have e := h2 a b
    rw [zpow_add_one, h1, zpow_add_one, zpow_add_one] at e
    have e' : a ^ n * (b ^ n * a) * b = a ^ n * (a * b ^ n) * b := by
      simpa only [mul_assoc] using e
    exact mul_left_cancel (mul_right_cancel e')
  · intro h
    apply snc
    apply h (Perm (Fin 3)) 0
    · intro a b; simp
    · intro a b; simp

/-! ## An irredundant generating pair in a cyclic group -/

theorem zmod_closure_one (n : ℕ) (a : ZMod n) :
    AddSubgroup.closure {a} = ⊤ ↔ ∀ x : ZMod n, ∃ k : ZMod n, k * a = x := by
  rw [AddSubgroup.eq_top_iff']
  refine forall_congr' fun x => ?_
  rw [AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
    exact ⟨m, by simpa [zsmul_eq_mul] using hk⟩

theorem zmod_closure_two (n : ℕ) (a b : ZMod n) :
    AddSubgroup.closure {a, b} = ⊤ ↔ ∀ x : ZMod n, ∃ k l : ZMod n, k * a + l * b = x := by
  rw [AddSubgroup.eq_top_iff']
  refine forall_congr' fun x => ?_
  rw [AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨k, l, h⟩
    exact ⟨k, l, by simpa [zsmul_eq_mul] using h⟩
  · rintro ⟨k, l, h⟩
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
    obtain ⟨m', rfl⟩ := ZMod.intCast_surjective l
    exact ⟨m, m', by simpa [zsmul_eq_mul] using h⟩

theorem small_zmod (n : ℕ) (hn : 1 ≤ n) (h5 : n ≤ 5) (a b : ZMod n)
    (h : AddSubgroup.closure {a, b} = ⊤) :
    AddSubgroup.closure {a} = ⊤ ∨ AddSubgroup.closure {b} = ⊤ := by
  rw [zmod_closure_two] at h
  rw [zmod_closure_one, zmod_closure_one]
  revert a b
  interval_cases n <;> decide

theorem small_cyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] (h5 : Nat.card G ≤ 5) (a b : G)
    (h : Subgroup.closure {a, b} = ⊤) :
    Subgroup.closure {a} = ⊤ ∨ Subgroup.closure {b} = ⊤ := by
  let e := (zmodCyclicMulEquiv (G := G) inferInstance).symm
  have tr : ∀ s : Set G, Subgroup.closure s = ⊤ ↔
      AddSubgroup.closure ((fun x => Multiplicative.toAdd (e x)) '' s) = ⊤ := by
    intro s
    have h1 : Subgroup.closure s = ⊤ ↔ Subgroup.closure (e '' s) = ⊤ := by
      have h2 := MonoidHom.map_closure e.toMonoidHom s
      change (Subgroup.closure s).map e.toMonoidHom = Subgroup.closure (e '' s) at h2
      rw [← h2]
      constructor
      · intro hs
        rw [hs]
        exact Subgroup.map_top_of_surjective _ e.surjective
      · intro hs
        rw [eq_top_iff]
        intro x _
        have : e x ∈ (Subgroup.closure s).map e.toMonoidHom := by rw [hs]; trivial
        obtain ⟨y, hy, hxy⟩ := this
        rwa [e.injective hxy] at hy
    rw [h1, ← Set.image_image Multiplicative.toAdd e s]
    set t := e '' s
    have h3 : Multiplicative.toAdd '' t = Multiplicative.ofAdd ⁻¹' t := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨_, hx, rfl⟩
    rw [h3, ← Subgroup.toAddSubgroup'_closure]
    exact (map_eq_top_iff Subgroup.toAddSubgroup').symm
  rw [tr] at h ⊢
  rw [tr {b}]
  rw [Set.image_pair] at h
  rw [Set.image_singleton, Set.image_singleton]
  exact small_zmod _ Nat.card_pos h5 _ _ h

/-- Atom `grp.foundations.false-two-generators-not-cyclic.witness`. -/
theorem irredundant_pair_cyclic :
    (AddSubgroup.closure ({2, 3} : Set (ZMod 6)) = ⊤ ∧ (3 : ZMod 6) - 2 = 1 ∧
      (AddSubgroup.closure ({2} : Set (ZMod 6)) : Set (ZMod 6)) = {0, 2, 4} ∧
      (AddSubgroup.closure ({3} : Set (ZMod 6)) : Set (ZMod 6)) = {0, 3} ∧
      AddSubgroup.closure ({2} : Set (ZMod 6)) ≠ ⊤ ∧
      AddSubgroup.closure ({3} : Set (ZMod 6)) ≠ ⊤ ∧
      AddSubgroup.closure ({1} : Set (ZMod 6)) = ⊤ ∧ IsAddCyclic (ZMod 6)) ∧
    (∀ (G : Type) [Group G] [Finite G] [IsCyclic G], Nat.card G ≤ 5 → ∀ a b : G,
      Subgroup.closure {a, b} = ⊤ → Subgroup.closure {a} = ⊤ ∨ Subgroup.closure {b} = ⊤) ∧
    (∀ (G : Type) [Group G] [IsCyclic G] [Nontrivial G] [Group.FG G], Group.rank G = 1) ∧
    (¬ ∀ (G : Type) [Group G] (a b : G), Subgroup.closure {a, b} = ⊤ →
      Subgroup.closure {a} ≠ ⊤ → Subgroup.closure {b} ≠ ⊤ → ¬ IsCyclic G) := by
  have hg : AddSubgroup.closure ({2, 3} : Set (ZMod 6)) = ⊤ := by
    rw [zmod_closure_two]; decide
  have h2 : (AddSubgroup.closure ({2} : Set (ZMod 6)) : Set (ZMod 6)) = {0, 2, 4} := by
    ext x
    have key : ∀ x : ZMod 6, (∃ k : ZMod 6, k * 2 = x) ↔ x = 0 ∨ x = 2 ∨ x = 4 := by decide
    rw [SetLike.mem_coe, AddSubgroup.mem_closure_singleton, Set.mem_insert_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, ← key]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
      exact ⟨m, by simpa [zsmul_eq_mul] using hk⟩
  have h3 : (AddSubgroup.closure ({3} : Set (ZMod 6)) : Set (ZMod 6)) = {0, 3} := by
    ext x
    have key : ∀ x : ZMod 6, (∃ k : ZMod 6, k * 3 = x) ↔ x = 0 ∨ x = 3 := by decide
    rw [SetLike.mem_coe, AddSubgroup.mem_closure_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, ← key]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
      exact ⟨m, by simpa [zsmul_eq_mul] using hk⟩
  have n2 : AddSubgroup.closure ({2} : Set (ZMod 6)) ≠ ⊤ := by
    rw [Ne, zmod_closure_one]; decide
  have n3 : AddSubgroup.closure ({3} : Set (ZMod 6)) ≠ ⊤ := by
    rw [Ne, zmod_closure_one]; decide
  have h1 : AddSubgroup.closure ({1} : Set (ZMod 6)) = ⊤ := by
    rw [zmod_closure_one]; decide
  refine ⟨⟨hg, by decide, h2, h3, n2, n3, h1, inferInstance⟩,
    fun G _ _ _ h a b => small_cyclic G h a b, ?_, ?_⟩
  · intro G _ _ _ _
    obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := G)
    apply le_antisymm
    · have : Subgroup.closure (({g} : Finset G) : Set G) = ⊤ := by
        rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
        exact hgen
      exact (Group.rank_le this).trans (by simp)
    · rw [Nat.one_le_iff_ne_zero, Ne, Group.rank_eq_zero_iff]
      exact not_subsingleton G
  · intro h
    have tr : ∀ s : Set (ZMod 6), Subgroup.closure (Multiplicative.toAdd ⁻¹' s) = ⊤ ↔
        AddSubgroup.closure s = ⊤ := by
      intro s
      rw [← AddSubgroup.toSubgroup_closure]
      exact map_eq_top_iff AddSubgroup.toSubgroup
    have hp : (Multiplicative.toAdd ⁻¹' {2, 3} : Set (Multiplicative (ZMod 6))) =
        {Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} := rfl
    have hs : ∀ a : ZMod 6, (Multiplicative.toAdd ⁻¹' {a} : Set (Multiplicative (ZMod 6))) =
        {Multiplicative.ofAdd a} := fun a => rfl
    refine h (Multiplicative (ZMod 6)) (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 3)
      ?_ ?_ ?_ inferInstance
    · rw [← hp, tr]; exact hg
    · rw [← hs, Ne, tr]; exact n2
    · rw [← hs, Ne, tr]; exact n3

/-! ## The union of two subgroups -/

theorem union_of_comparable {G : Type*} [Group G] (H K : Subgroup G) (h : H ≤ K ∨ K ≤ H) :
    ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ K := by
  rcases h with h | h
  · exact ⟨K, (Set.union_eq_self_of_subset_left h).symm⟩
  · exact ⟨H, (Set.union_eq_self_of_subset_right h).symm⟩

theorem no_union_of_two {G : Type*} [Group G] (H K : Subgroup G) (a b : G) (ha : a ∈ H) (hb : b ∈ K)
    (h1 : a * b ∉ H) (h2 : a * b ∉ K) : ¬ ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ K := by
  rintro ⟨L, hL⟩
  have haL : a ∈ L := by
    rw [← SetLike.mem_coe, hL]; exact Or.inl ha
  have hbL : b ∈ L := by
    rw [← SetLike.mem_coe, hL]; exact Or.inr hb
  have := mul_mem haL hbL
  rw [← SetLike.mem_coe, hL] at this
  rcases this with h | h
  exacts [h1 h, h2 h]

/-- Atom `grp.foundations.false-union-of-subgroups.witness`. -/
theorem union_not_subgroup :
    (∃ a b : Multiplicative (ZMod 2 × ZMod 2), a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧
      (Subgroup.zpowers a : Set (Multiplicative (ZMod 2 × ZMod 2))) = {1, a} ∧
      (Subgroup.zpowers b : Set (Multiplicative (ZMod 2 × ZMod 2))) = {1, b} ∧
      a * b ∉ (Subgroup.zpowers a : Set (Multiplicative (ZMod 2 × ZMod 2))) ∪ (Subgroup.zpowers b : Set (Multiplicative (ZMod 2 × ZMod 2))) ∧
      ¬ ∃ L : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
        (L : Set (Multiplicative (ZMod 2 × ZMod 2))) = (Subgroup.zpowers a : Set (Multiplicative (ZMod 2 × ZMod 2))) ∪ (Subgroup.zpowers b : Set (Multiplicative (ZMod 2 × ZMod 2)))) ∧
    ((swap (0 : Fin 3) 1 * swap 0 2) = swap (0 : Fin 3) 2 * swap 2 1 ∧
      (swap (0 : Fin 3) 1 * swap 0 2) ∉
        (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) ∪ (Subgroup.zpowers (swap (0 : Fin 3) 2) : Set (Perm (Fin 3))) ∧
      ¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) =
        (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) ∪
          (Subgroup.zpowers (swap (0 : Fin 3) 2) : Set (Perm (Fin 3)))) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ H K : Subgroup G,
      ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ K) ∧
    Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
    (IsCyclic (Multiplicative (ZMod 4)) ∧ Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      (∀ H : Subgroup (Multiplicative (ZMod 4)),
        H = ⊥ ∨ H = Subgroup.zpowers (Multiplicative.ofAdd 2) ∨ H = ⊤) ∧
      ∀ H K : Subgroup (Multiplicative (ZMod 4)),
        ∃ L : Subgroup (Multiplicative (ZMod 4)), (L : Set (Multiplicative (ZMod 4))) =
          (H : Set (Multiplicative (ZMod 4))) ∪ (K : Set (Multiplicative (ZMod 4)))) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G),
      ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ K) := by
  have zp : ∀ {G : Type} [Group G] (a : G), a ^ 2 = 1 → (Subgroup.zpowers a : Set G) = {1, a} := by
    intro G _ a ha
    ext x
    rw [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        change a ^ (m + m) = 1
        rw [← two_mul, zpow_mul, h2, one_zpow]
      · right
        change a ^ (2 * m + 1) = a
        rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have hV : ∃ a b : Multiplicative (ZMod 2 × ZMod 2), a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧
      (Subgroup.zpowers a : Set (Multiplicative (ZMod 2 × ZMod 2))) = {1, a} ∧
      (Subgroup.zpowers b : Set (Multiplicative (ZMod 2 × ZMod 2))) = {1, b} ∧
      a * b ∉ (Subgroup.zpowers a : Set (Multiplicative (ZMod 2 × ZMod 2))) ∪ (Subgroup.zpowers b : Set (Multiplicative (ZMod 2 × ZMod 2))) ∧
      ¬ ∃ L : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
        (L : Set (Multiplicative (ZMod 2 × ZMod 2))) = (Subgroup.zpowers a : Set (Multiplicative (ZMod 2 × ZMod 2))) ∪ (Subgroup.zpowers b : Set (Multiplicative (ZMod 2 × ZMod 2))) := by
    let a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    have ha := zp a (by decide)
    have hb := zp b (by decide)
    have m1 : a * b ∉ Subgroup.zpowers a := by
      rw [← SetLike.mem_coe, ha]
      change ¬ (a * b = 1 ∨ a * b = a)
      decide
    have m2 : a * b ∉ Subgroup.zpowers b := by
      rw [← SetLike.mem_coe, hb]
      change ¬ (a * b = 1 ∨ a * b = b)
      decide
    refine ⟨a, b, by decide, by decide, by decide, ha, hb, ?_,
      no_union_of_two _ _ a b (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _) m1 m2⟩
    rintro (h | h)
    exacts [m1 h, m2 h]
  have hS1 : (swap (0 : Fin 3) 1 * swap 0 2) ∉ Subgroup.zpowers (swap (0 : Fin 3) 1) := by
    rw [← SetLike.mem_coe, zp _ (by decide)]
    change ¬ (_ = _ ∨ _ = _)
    decide
  have hS2 : (swap (0 : Fin 3) 1 * swap 0 2) ∉ Subgroup.zpowers (swap (0 : Fin 3) 2) := by
    rw [← SetLike.mem_coe, zp _ (by decide)]
    change ¬ (_ = _ ∨ _ = _)
    decide
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ H K : Subgroup G,
      ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ K := by
    intro G _ _ h H K
    apply union_of_comparable
    have hpos : 0 < Nat.card G := Nat.card_pos
    have : Nat.card G = 1 ∨ (Nat.card G).Prime := by
      have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
      rcases this with h | h | h
      · exact Or.inl h
      · right; rw [h]; exact Nat.prime_two
      · right; rw [h]; exact Nat.prime_three
    rcases this with h1 | hp
    · haveI : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
      exact Or.inl (le_of_eq (Subsingleton.elim H K))
    · haveI : Fact (Nat.card G).Prime := ⟨hp⟩
      rcases H.eq_bot_or_eq_top_of_prime_card with rfl | rfl
      · exact Or.inl bot_le
      · exact Or.inr le_top
  have c4 : ∀ H : Subgroup (Multiplicative (ZMod 4)),
      H = ⊥ ∨ H = Subgroup.zpowers (Multiplicative.ofAdd 2) ∨ H = ⊤ := by
    intro H
    have gen : ∀ g : Multiplicative (ZMod 4), g = 1 ∨ g = Multiplicative.ofAdd 2 ∨
        ∀ x : Multiplicative (ZMod 4), x = 1 ∨ x = g ∨ x = g * g ∨ x = g * g * g := by decide
    by_cases h1 : H = ⊥
    · exact Or.inl h1
    by_cases h2 : ∀ g ∈ H, g = 1 ∨ g = Multiplicative.ofAdd 2
    · right; left
      apply le_antisymm
      · intro g hg
        rcases h2 g hg with rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
      · rw [Subgroup.zpowers_le]
        obtain ⟨g, hg, hg1⟩ := (Subgroup.bot_or_exists_ne_one H).resolve_left h1
        rcases h2 g hg with h | h
        · exact absurd h hg1
        · rwa [h] at hg
    · right; right
      push Not at h2
      obtain ⟨g, hg, hg1, hg2⟩ := h2
      rw [Subgroup.eq_top_iff']
      intro x
      rcases gen g with h | h | h
      · exact absurd h hg1
      · exact absurd h hg2
      · rcases h x with rfl | rfl | rfl | rfl
        exacts [one_mem _, hg, mul_mem hg hg, mul_mem (mul_mem hg hg) hg]
  refine ⟨hV, ⟨by decide, ?_, no_union_of_two _ _ _ _ (Subgroup.mem_zpowers _)
      (Subgroup.mem_zpowers _) hS1 hS2⟩, small,
    by rw [Nat.card_eq_fintype_card]; decide,
    ⟨inferInstance, by rw [Nat.card_eq_fintype_card]; decide, c4, ?_⟩, ?_⟩
  · rintro (h | h)
    exacts [hS1 h, hS2 h]
  · intro H K
    apply union_of_comparable
    have le : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤ ⊤ := le_top
    rcases c4 H with rfl | rfl | rfl
    · exact Or.inl bot_le
    · rcases c4 K with rfl | rfl | rfl
      · exact Or.inr bot_le
      · exact Or.inl le_rfl
      · exact Or.inl le_top
    · exact Or.inr le_top
  · intro h
    obtain ⟨a, b, _, _, _, _, _, _, hn⟩ := hV
    exact hn (h _ _ _)

/-! ## Exactly one maximal subgroup, but not cyclic -/

/-- Atom `grp.foundations.false-unique-maximal-subgroup-without-finiteness.witness`. -/
theorem unique_maximal_not_cyclic :
    let K : AddSubgroup (ℚ × ZMod 2) := (⊥ : AddSubgroup (ZMod 2)).comap (AddMonoidHom.snd ℚ (ZMod 2))
    (∀ x : ℚ × ZMod 2, x ∈ K ↔ x.2 = 0) ∧
    IsCoatom K ∧
    (∀ M : AddSubgroup (ℚ × ZMod 2), IsCoatom M → M = K) ∧
    (¬ ∃ g : ℚ × ZMod 2, AddSubgroup.zmultiples g = ⊤) ∧
    ((AddSubgroup.zmultiples ((0, 1) : ℚ × ZMod 2) : Set (ℚ × ZMod 2)) = {(0, 0), (0, 1)}) ∧
    AddSubgroup.zmultiples ((0, 1) : ℚ × ZMod 2) ≠ ⊤ ∧
    (¬ ∃ M : AddSubgroup (ℚ × ZMod 2), IsCoatom M ∧ AddSubgroup.zmultiples (0, 1) ≤ M) ∧
    (¬ ∀ (G : Type) [Group G], (∃! M : Subgroup G, IsCoatom M) →
      ∃ g : G, Subgroup.zpowers g = ⊤) := by
  intro K
  have hK : ∀ x : ℚ × ZMod 2, x ∈ K ↔ x.2 = 0 := fun x => Iff.rfl
  have z2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hKtop : K ≠ ⊤ := by
    intro h
    have : ((0, 1) : ℚ × ZMod 2) ∈ K := h ▸ AddSubgroup.mem_top _
    rw [hK] at this
    exact one_ne_zero this
  have hco : IsCoatom K := by
    refine ⟨hKtop, fun L hL => ?_⟩
    obtain ⟨x, hxL, hxK⟩ := SetLike.exists_of_lt hL
    have hx2 : x.2 = 1 := (z2 x.2).resolve_left (fun h => hxK ((hK x).2 h))
    have h01 : ((0, 1) : ℚ × ZMod 2) ∈ L := by
      have h := sub_mem hxL (hL.le ((hK (x.1, 0)).2 rfl))
      have e : x - (x.1, 0) = (0, 1) := by
        ext <;> simp [hx2]
      rwa [e] at h
    rw [AddSubgroup.eq_top_iff']
    intro y
    have hy0 : ((y.1, 0) : ℚ × ZMod 2) ∈ L := hL.le ((hK _).2 rfl)
    rcases z2 y.2 with h | h
    · have e : y = (y.1, 0) := by ext <;> simp [h]
      rw [e]; exact hy0
    · have e : y = (y.1, 0) + (0, 1) := by ext <;> simp [h]
      rw [e]; exact add_mem hy0 h01
  have huniq : ∀ M : AddSubgroup (ℚ × ZMod 2), IsCoatom M → M = K := by
    intro M hM
    have hle : K ≤ M := by
      let Q := (ℚ × ZMod 2) ⧸ M
      haveI : IsSimpleOrder (Set.Ici M) := Set.isSimpleOrder_Ici_iff_isCoatom.2 hM
      haveI : IsSimpleOrder (AddSubgroup Q) :=
        (QuotientAddGroup.comapMk'OrderIso M).isSimpleOrder
      haveI : Nontrivial Q := by
        have h := hM.1
        rw [Ne, AddSubgroup.eq_top_iff', not_forall] at h
        obtain ⟨x, hx⟩ := h
        exact ⟨⟨(x : Q), 0, fun h => hx ((QuotientAddGroup.eq_zero_iff x).1 h)⟩⟩
      haveI : IsSimpleAddGroup Q :=
        ⟨fun H _ => IsSimpleOrder.eq_bot_or_eq_top H⟩
      have hp : (Nat.card Q).Prime := IsSimpleAddGroup.prime_card
      intro x hx
      rw [hK] at hx
      have hx' : x = (Nat.card Q) • ((x.1 / (Nat.card Q : ℚ), 0) : ℚ × ZMod 2) := by
        have hne : (Nat.card Q : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        ext
        · rw [Prod.smul_fst, nsmul_eq_mul]
          field_simp
        · rw [Prod.smul_snd, smul_zero, hx]
      rw [hx', ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      exact card_nsmul_eq_zero'
    rcases hco.le_iff.1 hle with h | h
    · exact absurd h hM.1
    · exact h
  have hnc : ¬ ∃ g : ℚ × ZMod 2, AddSubgroup.zmultiples g = ⊤ := by
    rintro ⟨g, hg⟩
    have h : ∀ a : ℚ, ∃ n : ℤ, (n : ℚ) * g.1 = a := by
      intro a
      have : ((a, 0) : ℚ × ZMod 2) ∈ AddSubgroup.zmultiples g := hg ▸ AddSubgroup.mem_top _
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 this
      refine ⟨n, ?_⟩
      have := congrArg Prod.fst hn
      simpa [zsmul_eq_mul] using this
    have hg0 : g.1 ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := h 1
      rw [h0, mul_zero] at hn
      exact zero_ne_one hn
    obtain ⟨n, hn⟩ := h (g.1 / 2)
    have : (n : ℚ) = 1 / 2 := by
      apply mul_right_cancel₀ hg0
      rw [hn]; ring
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 : ℚ) * n = 1 := by rw [this]; norm_num
      exact_mod_cast this
    omega
  have hz : (AddSubgroup.zmultiples ((0, 1) : ℚ × ZMod 2) : Set (ℚ × ZMod 2)) = {(0, 0), (0, 1)} := by
    ext x
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rcases z2 (n • (1 : ZMod 2)) with h | h
      · left; ext <;> simp [zsmul_eq_mul] at h ⊢; exact h
      · right; ext <;> simp [zsmul_eq_mul] at h ⊢; exact h
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
  refine ⟨hK, hco, huniq, hnc, hz, fun h => hnc ⟨_, h⟩, ?_, ?_⟩
  · rintro ⟨M, hM, hle⟩
    rw [huniq M hM] at hle
    have := (hK _).1 (hle (AddSubgroup.mem_zmultiples _))
    exact one_ne_zero this
  · intro h
    let e : AddSubgroup (ℚ × ZMod 2) ≃o Subgroup (Multiplicative (ℚ × ZMod 2)) :=
      AddSubgroup.toSubgroup
    have hu : ∃! M : Subgroup (Multiplicative (ℚ × ZMod 2)), IsCoatom M := by
      refine ⟨e K, (e.isCoatom_iff K).2 hco, fun M hM => ?_⟩
      have : IsCoatom (e.symm M) := (e.symm.isCoatom_iff M).2 hM
      rw [← huniq _ this, e.apply_symm_apply]
    obtain ⟨g, hg⟩ := h (Multiplicative (ℚ × ZMod 2)) hu
    refine hnc ⟨Multiplicative.toAdd g, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : Multiplicative.ofAdd x ∈ Subgroup.zpowers g := hg ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, congrArg Multiplicative.toAdd hk⟩

/-! ## Unit groups modulo n -/

/-- Atom `grp.foundations.false-units-mod-n-cyclic.witness`. -/
theorem units_mod_n_not_cyclic :
    (Fintype.card (ZMod 8)ˣ = 4 ∧
      (∀ x : (ZMod 8)ˣ, (x : ZMod 8) = 1 ∨ (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 5 ∨ (x : ZMod 8) = 7) ∧
      (∀ x : (ZMod 8)ˣ, x ^ 2 = 1) ∧ (∀ x : (ZMod 8)ˣ, orderOf x ≠ 4) ∧ ¬ IsCyclic (ZMod 8)ˣ) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 7 → IsCyclic (ZMod n)ˣ) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 40 → (¬ IsCyclic (ZMod n)ˣ ↔
      n ∈ ({8, 12, 15, 16, 20, 21, 24, 28, 30, 32, 33, 35, 36, 39, 40} : Finset ℕ))) ∧
    ((8 : ℤ) = 2 * 4 ∧ (3 ^ 2 - 1 : ℤ) - (1 ^ 2 - 1) = (3 - 1) * (3 + 1) ∧
      (8 : ℤ) ∣ 2 * 4 ∧ ¬ (8 : ℤ) ∣ 2 ∧ ¬ (8 : ℤ) ∣ 4) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ n.Prime → ∃ a b : ZMod n, a * b = 0 ∧ a ≠ 0 ∧ b ≠ 0) ∧
    (IsCyclic (ZMod 4)ˣ ∧ IsCyclic (ZMod 6)ˣ ∧ IsCyclic (ZMod 9)ˣ ∧ IsCyclic (ZMod 10)ˣ) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → IsCyclic (ZMod n)ˣ) := by
  have sq : ∀ x : (ZMod 8)ˣ, x ^ 2 = 1 := by decide
  have no4 : ∀ x : (ZMod 8)ˣ, orderOf x ≠ 4 := by
    intro x h
    have := orderOf_le_of_pow_eq_one (by norm_num : 0 < 2) (sq x)
    omega
  have c8 : Fintype.card (ZMod 8)ˣ = 4 := by decide
  have nc : ¬ IsCyclic (ZMod 8)ˣ := by
    intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod 8)ˣ)
    rw [Nat.card_eq_fintype_card, c8] at hg
    exact no4 g hg
  have wit : ∀ (n g : ℕ) [NeZero n] (u : (ZMod n)ˣ),
      (∀ x : (ZMod n)ˣ, ∃ k ∈ Finset.range g, u ^ k = x) → IsCyclic (ZMod n)ˣ := by
    intro n g _ u h
    refine ⟨u, fun x => ?_⟩
    obtain ⟨k, _, hk⟩ := h x
    exact ⟨k, by simpa using hk⟩
  have c1 : IsCyclic (ZMod 1)ˣ := inferInstance
  have c2 : IsCyclic (ZMod 2)ˣ := wit 2 1 1 (by decide)
  have c3 : IsCyclic (ZMod 3)ˣ := wit 3 2 (ZMod.unitOfCoprime 2 (by decide)) (by decide)
  have c4 : IsCyclic (ZMod 4)ˣ := wit 4 2 (ZMod.unitOfCoprime 3 (by decide)) (by decide)
  have c5 : IsCyclic (ZMod 5)ˣ := wit 5 4 (ZMod.unitOfCoprime 2 (by decide)) (by decide)
  have c6 : IsCyclic (ZMod 6)ˣ := wit 6 2 (ZMod.unitOfCoprime 5 (by decide)) (by decide)
  have c7 : IsCyclic (ZMod 7)ˣ := wit 7 6 (ZMod.unitOfCoprime 3 (by decide)) (by decide)
  have c9 : IsCyclic (ZMod 9)ˣ := wit 9 6 (ZMod.unitOfCoprime 2 (by decide)) (by decide)
  have c10 : IsCyclic (ZMod 10)ˣ := wit 10 4 (ZMod.unitOfCoprime 3 (by decide)) (by decide)
  have small : ∀ n : ℕ, 1 ≤ n → n ≤ 7 → IsCyclic (ZMod n)ˣ := by
    intro n h1 h7
    interval_cases n
    exacts [c1, c2, c3, c4, c5, c6, c7]
  refine ⟨⟨c8, by decide, sq, no4, nc⟩, small, ?_, ?_, ?_, ⟨c4, c6, c9, c10⟩, ?_⟩
  · intro n h1 h40
    have key : IsCyclic (ZMod n)ˣ ↔
        n ∉ ({8, 12, 15, 16, 20, 21, 24, 28, 30, 32, 33, 35, 36, 39, 40} : Finset ℕ) := by
      rw [ZMod.isCyclic_units_iff]
      have good : ∀ p m : ℕ, p.Prime → Odd p → 1 ≤ m → ∀ n : ℕ, (n = p ^ m ∨ n = 2 * p ^ m) →
          (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨
            ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m)) :=
        fun p m hp ho hm n h => Or.inr (Or.inr (Or.inr (Or.inr ⟨p, m, hp, ho, hm, h⟩)))
      constructor
      · intro h hmem
        have : ¬ IsCyclic (ZMod n)ˣ := by
          intro hc
          have h8 : ∀ d : ℕ, d ∣ n → IsCyclic (ZMod d)ˣ := by
            intro d hd
            haveI : NeZero n := ⟨by omega⟩
            exact isCyclic_of_surjective (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd)
          have bad : ∀ d : ℕ, [NeZero d] → (∀ x : (ZMod d)ˣ, x ^ 2 = 1) →
              2 < Fintype.card (ZMod d)ˣ → ¬ IsCyclic (ZMod d)ˣ := by
            intro d _ hs hc2 hcy
            obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod d)ˣ)
            have := orderOf_le_of_pow_eq_one (by norm_num : 0 < 2) (hs g)
            rw [Nat.card_eq_fintype_card] at hg
            omega
          have b8 : ¬ IsCyclic (ZMod 8)ˣ := nc
          have b12 : ¬ IsCyclic (ZMod 12)ˣ := bad 12 (by decide) (by decide)
          have b15 : ¬ IsCyclic (ZMod 15)ˣ := by
            intro hcy
            obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod 15)ˣ)
            have h4 : ∀ x : (ZMod 15)ˣ, x ^ 4 = 1 := by decide
            have := orderOf_le_of_pow_eq_one (by norm_num : 0 < 4) (h4 g)
            have c : Fintype.card (ZMod 15)ˣ = 8 := by decide
            rw [Nat.card_eq_fintype_card, c] at hg
            omega
          have big : ∀ (d k : ℕ) [NeZero d], 0 < k → (∀ x : (ZMod d)ˣ, x ^ k = 1) →
              k < Fintype.card (ZMod d)ˣ → ¬ IsCyclic (ZMod d)ˣ := by
            intro d k _ hk hs hc2 hcy
            obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod d)ˣ)
            have := orderOf_le_of_pow_eq_one hk (hs g)
            rw [Nat.card_eq_fintype_card] at hg
            omega
          have b16 : ¬ IsCyclic (ZMod 16)ˣ := big 16 4 (by norm_num) (by decide) (by decide)
          have b20 : ¬ IsCyclic (ZMod 20)ˣ := big 20 4 (by norm_num) (by decide) (by decide)
          have b21 : ¬ IsCyclic (ZMod 21)ˣ := big 21 6 (by norm_num) (by decide) (by decide)
          have b28 : ¬ IsCyclic (ZMod 28)ˣ := big 28 6 (by norm_num) (by decide) (by decide)
          have b33 : ¬ IsCyclic (ZMod 33)ˣ := big 33 10 (by norm_num) (by decide) (by decide)
          have b35 : ¬ IsCyclic (ZMod 35)ˣ := big 35 12 (by norm_num) (by decide) (by decide)
          have b39 : ¬ IsCyclic (ZMod 39)ˣ := big 39 12 (by norm_num) (by decide) (by decide)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl
          exacts [b8 hc, b12 hc, b15 hc, b16 hc, b20 hc, b21 hc, b8 (h8 8 (by norm_num)), b28 hc,
            b15 (h8 15 (by norm_num)), b16 (h8 16 (by norm_num)), b33 hc, b35 hc,
            b12 (h8 12 (by norm_num)), b39 hc, b8 (h8 8 (by norm_num))]
        exact this ((ZMod.isCyclic_units_iff n).2 h)
      · intro h
        have pp : ∀ p m : ℕ, p.Prime → Odd p → 1 ≤ m → (n = p ^ m ∨ n = 2 * p ^ m) → _ :=
          fun p m a b c d => good p m a b c n d
        interval_cases n
        all_goals first
          | exact absurd (by decide) h
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | exact pp 3 1 (by norm_num) ⟨1, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 3 1 (by norm_num) ⟨1, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 3 2 (by norm_num) ⟨1, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 3 2 (by norm_num) ⟨1, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 3 3 (by norm_num) ⟨1, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 3 3 (by norm_num) ⟨1, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 5 1 (by norm_num) ⟨2, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 5 1 (by norm_num) ⟨2, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 5 2 (by norm_num) ⟨2, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 5 2 (by norm_num) ⟨2, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 7 1 (by norm_num) ⟨3, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 7 1 (by norm_num) ⟨3, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 11 1 (by norm_num) ⟨5, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 11 1 (by norm_num) ⟨5, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 13 1 (by norm_num) ⟨6, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 13 1 (by norm_num) ⟨6, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 17 1 (by norm_num) ⟨8, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 17 1 (by norm_num) ⟨8, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 19 1 (by norm_num) ⟨9, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 19 1 (by norm_num) ⟨9, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 23 1 (by norm_num) ⟨11, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 23 1 (by norm_num) ⟨11, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 29 1 (by norm_num) ⟨14, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 29 1 (by norm_num) ⟨14, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 31 1 (by norm_num) ⟨15, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 31 1 (by norm_num) ⟨15, rfl⟩ (by norm_num) (Or.inr rfl)
          | exact pp 37 1 (by norm_num) ⟨18, rfl⟩ (by norm_num) (Or.inl rfl)
          | exact pp 37 1 (by norm_num) ⟨18, rfl⟩ (by norm_num) (Or.inr rfl)
    rw [key, not_not]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro n hn hp
    obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    obtain ⟨e, he⟩ := hd
    have he1 : 1 < e := by
      rcases e with _ | _ | e
      · omega
      · omega
      · omega
    have hen : e < n := by
      rw [he]; exact lt_mul_left (by omega) (by omega)
    have nz : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := by
      intro k hk hkn h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hk h) (by omega)
    refine ⟨d, e, ?_, nz d (by omega) hdn, nz e (by omega) hen⟩
    rw [← Nat.cast_mul, ← he, ZMod.natCast_self]
  · intro h
    exact nc (h 8 (by norm_num))

/-! ## Units without associativity -/

/-- The table with elements `e = 0`, `a = 1`, `b = 2`, `z = 3`. -/
def tbl (x y : Fin 4) : Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 3], ![2, 3, 0, 3], ![3, 3, 3, 3]] x y

/-- Atom `grp.foundations.false-units-of-a-structure-without-associativity.witness`. -/
theorem units_without_associativity :
    (∀ x, tbl 0 x = x ∧ tbl x 0 = x) ∧
    (tbl 0 0 = 0 ∧ tbl 1 1 = 0 ∧ tbl 2 2 = 0) ∧
    (∀ x, tbl 3 x = 3 ∧ tbl x 3 = 3) ∧
    (∀ x, (∃ y, tbl x y = 0 ∧ tbl y x = 0) ↔ x ≠ 3) ∧
    tbl 1 2 = 3 ∧
    (tbl (tbl 1 1) 2 = 2 ∧ tbl 0 2 = 2 ∧ tbl 1 (tbl 1 2) = 3 ∧ tbl 1 3 = 3) ∧
    (tbl (tbl 1 2) (tbl 2 1) = 3 ∧ tbl 3 3 = 3 ∧ tbl (tbl 1 (tbl 2 2)) 1 = 0 ∧
      tbl (tbl 1 0) 1 = 0 ∧ tbl 1 1 = 0) ∧
    (¬ ∀ x y, (∃ x', tbl x x' = 0 ∧ tbl x' x = 0) → (∃ y', tbl y y' = 0 ∧ tbl y' y = 0) →
      ∃ w, tbl (tbl x y) w = 0 ∧ tbl w (tbl x y) = 0) ∧
    (¬ ∀ (S : Type) (op : S → S → S) (e : S), (∀ x, op e x = x ∧ op x e = x) →
      ∀ x y, (∃ x', op x x' = e ∧ op x' x = e) → (∃ y', op y y' = e ∧ op y' y = e) →
        ∃ w, op (op x y) w = e ∧ op w (op x y) = e) := by
  have h1 : ∀ x, tbl 0 x = x ∧ tbl x 0 = x := by decide
  have h8 : ¬ ∀ x y, (∃ x', tbl x x' = 0 ∧ tbl x' x = 0) → (∃ y', tbl y y' = 0 ∧ tbl y' y = 0) →
      ∃ w, tbl (tbl x y) w = 0 ∧ tbl w (tbl x y) = 0 := by decide
  refine ⟨h1, by decide, by decide, by decide,
    by decide, by decide, by decide, h8, ?_⟩
  intro h
  exact h8 (h (Fin 4) tbl 0 h1)

/-! ## Wilson's congruence for composite moduli -/

/-- Atom `grp.foundations.false-wilson-for-composite.witness`. -/
theorem wilson_composite :
    (Nat.factorial 3 = 6 ∧ (6 : ZMod 4) = 2 ∧ (-1 : ZMod 4) = 3 ∧
      (Nat.factorial 3 : ZMod 4) ≠ -1) ∧
    (Nat.factorial 5 = 120 ∧ (120 : ZMod 6) = 0 ∧ (Nat.factorial 5 : ZMod 6) ≠ -1) ∧
    (∀ n d : ℕ, d ∣ n → 1 < d → d < n →
      d ∈ Finset.Icc 1 (n - 1) ∧ (¬ ∃ x : ZMod n, (d : ZMod n) * x = 1) ∧
      d ∣ Nat.factorial (n - 1)) ∧
    (∀ n : ℕ, 2 ≤ n → ((Nat.factorial (n - 1) : ZMod n) = -1 ↔ n.Prime)) ∧
    (∀ n : ℕ, 4 < n → ¬ n.Prime → (Nat.factorial (n - 1) : ZMod n) = 0) ∧
    (¬ ∀ n : ℕ, 2 ≤ n → (Nat.factorial (n - 1) : ZMod n) = -1) := by
  have w4 : (Nat.factorial 3 : ZMod 4) ≠ -1 := by decide
  refine ⟨⟨rfl, by decide, by decide, w4⟩, ⟨rfl, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro n d hd h1 hn
    refine ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, Nat.dvd_factorial (by omega) (by omega)⟩
    rintro ⟨x, hx⟩
    have hc := congrArg (ZMod.castHom hd (ZMod d)) hx
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_one] at hc
    have : Fact (1 < d) := ⟨h1⟩
    exact zero_ne_one hc
  · intro n hn
    exact (Nat.prime_iff_fac_equiv_neg_one (by omega)).symm
  · intro n h4 hp
    rw [ZMod.natCast_eq_zero_iff]
    have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨e, he⟩ := Nat.minFac_dvd n
    set d := n.minFac
    have hd2 := hmf.two_le
    have he2 : 2 ≤ e := by
      rcases e with _ | _ | e
      · omega
      · have hnd : n = d := by simpa using he
        exact absurd (hnd ▸ hmf) hp
      · omega
    have hdn : d < n := by rw [he]; exact lt_mul_right (by omega) (by omega)
    have hen : e < n := by rw [he]; exact lt_mul_left (by omega) (by omega)
    have two : ∀ a b : ℕ, 0 < a → a < b → b ≤ n - 1 → a * b ∣ Nat.factorial (n - 1) := by
      intro a b ha hab hb
      have h1 : a ∣ Nat.factorial (b - 1) := Nat.dvd_factorial ha (by omega)
      have h2 : b * Nat.factorial (b - 1) = Nat.factorial b := Nat.mul_factorial_pred (by omega)
      have h3 : a * b ∣ Nat.factorial b := by
        rw [← h2, mul_comm a]
        exact mul_dvd_mul_left b h1
      exact h3.trans (Nat.factorial_dvd_factorial hb)
    rcases lt_trichotomy d e with h | h | h
    · have := two d e (by omega) h (by omega)
      rwa [← he] at this
    · have hd3 : 3 ≤ d := by
        by_contra hc
        have : d = 2 := by omega
        rw [this] at he h
        omega
      have h2d : 2 * d < n := by
        rw [he, ← h]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h5 := two d (2 * d) (by omega) (by omega) (by omega)
      refine dvd_trans ?_ h5
      rw [he, ← h]
      exact mul_dvd_mul_left d (dvd_mul_left d 2)
    · have := two e d (by omega) h (by omega)
      rwa [mul_comm, ← he] at this
  · intro h
    exact w4 (h 4 (by norm_num))

end Arche.Lessons.Sol.L1.B09
