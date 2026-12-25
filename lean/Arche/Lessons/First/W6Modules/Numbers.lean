import Arche.Lessons.First.W6Modules.Action
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Which abelian groups carry an action of given numbers

Certificates for `mod.first.numbers.proof` and `x.mod.first.quarter-turn.solution`.
Module structures are treated as ring homomorphisms into `AddMonoid.End A`, by the
correspondence `Action.toHom`, `Action.ofHom` of `mod.first.action`.
In every statement `n • a` with `n : ℤ` is the usual multiple in an abelian group.
-/

namespace Arche.Lessons.First.W6Modules.Numbers

open Action

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-! ### Integers -/

/-- Step 1: the usual multiples satisfy the four laws. -/
@[reducible] def usual (A : Type*) [AddCommGroup A] : Module ℤ A :=
  ofLaws (fun n a => n • a) (fun n a b => zsmul_add a b n) (fun m n a => add_zsmul a m n)
    (fun m n a => mul_zsmul a m n) one_zsmul

/-- The maps `ν_n : a ↦ na`, together a ring homomorphism `ℤ → End(A)`. -/
def nu (A : Type*) [AddCommGroup A] : ℤ →+* AddMonoid.End A := toHom (usual A)

theorem nu_apply (n : ℤ) (a : A) : nu A n a = n • a := rfl

/-- Step 1: a ring homomorphism from `ℤ` is `n ↦ nρ(1) = ν_n`. -/
theorem hom_int (ρ : ℤ →+* AddMonoid.End A) (n : ℤ) (a : A) : ρ n a = n • a := by
  have h : ρ n = n • ρ 1 := by
    have := map_zsmul ρ n 1
    rwa [zsmul_one, Int.cast_id] at this
  rw [h, ρ.map_one]
  rfl

theorem act_int (m : Module ℤ A) (n : ℤ) (a : A) : act m n a = n • a := hom_int (toHom m) n a

/-- Integers inside any ring `R` act by the usual multiples: compose with `ℤ → R`. -/
theorem act_intCast {R : Type*} [Ring R] (m : Module R A) (n : ℤ) (a : A) :
    act m (n : R) a = n • a :=
  hom_int ((toHom m).comp (Int.castRingHom R)) n a

/-- An additive map takes multiples to multiples. -/
theorem linear_int (mA : Module ℤ A) (mB : Module ℤ B) (f : A →+ B) (n : ℤ) (a : A) :
    f (act mA n a) = act mB n (f a) := by
  rw [act_int, act_int, map_zsmul]

/-- The submodules of `A` for the structure `m`, as subsets: subgroups closed under the action. -/
def IsSub {R : Type*} [Ring R] (m : Module R A) (S : Set A) : Prop :=
  letI := m
  ∃ N : Submodule R A, (N : Set A) = S

theorem isSub_iff {R : Type*} [Ring R] (m : Module R A) (H : AddSubgroup A) :
    IsSub m (H : Set A) ↔ ∀ r, ∀ a ∈ H, act m r a ∈ H := by
  let := m
  constructor
  · rintro ⟨N, hN⟩ r a ha
    have ha' : a ∈ (N : Set A) := by rw [hN]; exact ha
    have : r • a ∈ (N : Set A) := N.smul_mem r ha'
    rw [hN] at this
    exact this
  · intro h
    exact ⟨{ H.toAddSubmonoid with smul_mem' := fun r a ha => h r a ha }, rfl⟩

theorem isSub_int (m : Module ℤ A) (S : Set A) :
    IsSub m S ↔ ∃ H : AddSubgroup A, (H : Set A) = S := by
  constructor
  · rintro ⟨N, hN⟩
    let := m
    exact ⟨N.toAddSubgroup, hN⟩
  · rintro ⟨H, rfl⟩
    rw [isSub_iff]
    intro n a ha
    rw [act_int]
    exact H.zsmul_mem ha n

/-! ### Residues -/

theorem act_zmod {n : ℕ} (m : Module (ZMod n) A) (k : ℤ) (a : A) :
    act m (k : ZMod n) a = k • a := act_intCast m k a

/-- In a `ℤ/n`-module `na = [n]a = [0]a = 0`. -/
theorem killed {n : ℕ} (m : Module (ZMod n) A) (a : A) : (n : ℤ) • a = 0 := by
  have h0 : ((n : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) := by simp
  rw [← act_zmod m, h0, act_zmod, zero_zsmul]

/-- If `na = 0` for all `a` and `[k] = [l]`, then `ka = la`. -/
theorem residue_wd {n : ℕ} (h : ∀ a : A, (n : ℤ) • a = 0) {k l : ℤ}
    (hkl : (k : ZMod n) = (l : ZMod n)) (a : A) : k • a = l • a := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k l n).1 hkl
  have : l = k + c * n := by rw [mul_comm c, ← hc]; ring
  rw [this, add_zsmul, mul_zsmul, h, zsmul_zero, add_zero]

/-- The product `[k]a = ka`, taken with the representative `ZMod.cast`. -/
def residueMul {n : ℕ} (x : ZMod n) (a : A) : A := (x.cast : ℤ) • a

theorem residueMul_coe {n : ℕ} (h : ∀ a : A, (n : ℤ) • a = 0) (k : ℤ) (a : A) :
    residueMul (k : ZMod n) a = k • a :=
  residue_wd h (ZMod.intCast_zmod_cast _) a

/-- The laws are inherited from the action of `ℤ`. -/
@[reducible] def residueModule {n : ℕ} (h : ∀ a : A, (n : ℤ) • a = 0) : Module (ZMod n) A :=
  ofLaws residueMul (fun _ a b => zsmul_add a b _)
    (fun x y a => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨l, rfl⟩ := ZMod.intCast_surjective y
      rw [← Int.cast_add]
      simp only [residueMul_coe h, add_zsmul])
    (fun x y a => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨l, rfl⟩ := ZMod.intCast_surjective y
      rw [← Int.cast_mul]
      simp only [residueMul_coe h, mul_zsmul])
    (fun a => by
      rw [← Int.cast_one, residueMul_coe h, one_zsmul])

theorem zmod_unique {n : ℕ} (m m' : Module (ZMod n) A) : m = m' :=
  module_ext fun x a => by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [act_zmod, act_zmod]

/-! ### Fractions -/

/-- Step 3: the action of `1/q` is inverse to `ν_q`. -/
theorem nu_bijective (m : Module ℚ A) {q : ℤ} (hq : 1 ≤ q) :
    Function.Bijective fun a : A => q • a := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine Function.bijective_iff_has_inverse.2 ⟨act m (1 / q : ℚ), fun a => ?_, fun a => ?_⟩
  · change act m (1 / q : ℚ) (q • a) = a
    rw [← act_intCast m q, ← mul_act, one_div_mul_cancel hq0, one_act]
  · change q • act m (1 / q : ℚ) a = a
    rw [← act_intCast m q, ← mul_act, mul_one_div_cancel hq0, one_act]

/-- Step 3: `(p/q)a` is the only `b` with `qb = pa`. -/
theorem fraction_iff (m : Module ℚ A) (p : ℤ) {q : ℤ} (hq : 1 ≤ q) (a b : A) :
    act m (p / q : ℚ) a = b ↔ q • b = p • a := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have key : q • act m (p / q : ℚ) a = p • a := by
    rw [← act_intCast m q, ← mul_act, mul_div_cancel₀ _ hq0, act_intCast]
  constructor
  · rintro rfl
    exact key
  · intro h
    exact (nu_bijective m hq).1 (key.trans h.symm)

theorem frac_eq (r : ℚ) : ∃ p q : ℤ, 1 ≤ q ∧ r = p / q :=
  ⟨r.num, r.den, by exact_mod_cast r.pos, by exact_mod_cast (Rat.num_div_den r).symm⟩

theorem rat_unique (m m' : Module ℚ A) : m = m' :=
  module_ext fun r a => by
    obtain ⟨p, q, hq, rfl⟩ := frac_eq r
    exact (fraction_iff m p hq a _).2 ((fraction_iff m' p hq a _).1 rfl)

section Divide

variable (h : ∀ q : ℤ, 1 ≤ q → Function.Bijective fun a : A => q • a)
include h

/-- Step 4: the inverse of the additive bijection `ν_q` is additive. -/
theorem exists_inv (q : ℤ) (hq : 1 ≤ q) :
    ∃ j : AddMonoid.End A, j * nu A q = 1 ∧ nu A q * j = 1 := by
  let e : A ≃+ A := AddEquiv.ofBijective (nu A q : A →+ A) (h q hq)
  exact ⟨(e.symm : A →+ A), AddMonoidHom.ext fun a => e.symm_apply_apply a,
    AddMonoidHom.ext fun a => e.apply_symm_apply a⟩

/-- `ν_q⁻¹` for `q ≥ 1` (and `0` for other `q`, which is never used). -/
noncomputable def inv (q : ℤ) : AddMonoid.End A :=
  if hq : 1 ≤ q then (exists_inv h q hq).choose else 0

theorem inv_mul {q : ℤ} (hq : 1 ≤ q) : inv h q * nu A q = 1 := by
  rw [inv, dite_eq_left hq]; exact (exists_inv h q hq).choose_spec.1

theorem mul_inv {q : ℤ} (hq : 1 ≤ q) : nu A q * inv h q = 1 := by
  rw [inv, dite_eq_left hq]; exact (exists_inv h q hq).choose_spec.2

omit h in
/-- All `ν_n` commute, because `ν_m ν_n = ν_{mn}`. -/
theorem nu_comm (m n : ℤ) : nu A m * nu A n = nu A n * nu A m := by
  rw [← map_mul, ← map_mul, mul_comm]

/-- So they commute with all `ν_q⁻¹`. -/
theorem nu_inv_comm (p : ℤ) {q : ℤ} (hq : 1 ≤ q) : nu A p * inv h q = inv h q * nu A p := by
  calc nu A p * inv h q = inv h q * nu A q * (nu A p * inv h q) := by rw [inv_mul h hq, one_mul]
    _ = inv h q * (nu A q * nu A p) * inv h q := by simp only [mul_assoc]
    _ = inv h q * nu A p * (nu A q * inv h q) := by rw [nu_comm q p]; simp only [mul_assoc]
    _ = inv h q * nu A p := by rw [mul_inv h hq, mul_one]

/-- The product of two inverses is the inverse for the product. -/
theorem inv_mul_inv {q q' : ℤ} (hq : 1 ≤ q) (hq' : 1 ≤ q') :
    inv h q * inv h q' = inv h (q * q') := by
  have hqq : 1 ≤ q * q' := one_le_mul_of_one_le_of_one_le hq hq'
  calc inv h q * inv h q'
      = inv h q * inv h q' * (nu A (q' * q) * inv h (q * q')) := by
        rw [mul_comm q' q, mul_inv h hqq, mul_one]
    _ = inv h q * (inv h q' * nu A q') * nu A q * inv h (q * q') := by
        rw [map_mul]; simp only [mul_assoc]
    _ = inv h (q * q') := by rw [inv_mul h hq', mul_one, inv_mul h hq, one_mul]

/-- The value `ν_q⁻¹ ν_p` depends only on `p/q`. -/
theorem frac_wd {p q p' q' : ℤ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (e : (p / q : ℚ) = p' / q') :
    inv h q * nu A p = inv h q' * nu A p' := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq0' : (q' : ℚ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
  have e1 : p * q' = p' * q := by exact_mod_cast (div_eq_div_iff hq0 hq0').1 e
  have e2 : nu A q' * nu A p = nu A q * nu A p' := by
    rw [← map_mul, ← map_mul, mul_comm q' p, e1, mul_comm p' q]
  calc inv h q * nu A p = inv h q * (inv h q' * nu A q') * nu A p := by
        rw [inv_mul h hq', mul_one]
    _ = inv h (q * q') * (nu A q' * nu A p) := by
        rw [← inv_mul_inv h hq hq']; simp only [mul_assoc]
    _ = inv h q' * (inv h q * nu A q) * nu A p' := by
        rw [e2, mul_comm q q', ← inv_mul_inv h hq' hq]; simp only [mul_assoc]
    _ = inv h q' * nu A p' := by rw [inv_mul h hq, mul_one]

/-- The map `p/q ↦ ν_q⁻¹ ν_p`. -/
noncomputable def divFun (r : ℚ) : AddMonoid.End A := inv h r.den * nu A r.num

theorem divFun_eq (p : ℤ) {q : ℤ} (hq : 1 ≤ q) : divFun h (p / q) = inv h q * nu A p :=
  frac_wd h (by exact_mod_cast (p / q : ℚ).pos) hq (by exact_mod_cast Rat.num_div_den _)

/-- The formula for products. -/
theorem divFun_mul (r s : ℚ) : divFun h (r * s) = divFun h r * divFun h s := by
  obtain ⟨p, q, hq, rfl⟩ := frac_eq r
  obtain ⟨p', q', hq', rfl⟩ := frac_eq s
  have e : (p / q * (p' / q') : ℚ) = ((p * p' : ℤ) : ℚ) / ((q * q' : ℤ) : ℚ) := by
    push_cast; exact div_mul_div_comm _ _ _ _
  rw [e, divFun_eq h _ (one_le_mul_of_one_le_of_one_le hq hq'), divFun_eq h _ hq,
    divFun_eq h _ hq']
  calc inv h (q * q') * nu A (p * p') = inv h q * (inv h q' * nu A p) * nu A p' := by
        rw [← inv_mul_inv h hq hq', map_mul]; simp only [mul_assoc]
    _ = inv h q * nu A p * (inv h q' * nu A p') := by
        rw [← nu_inv_comm h p hq']; simp only [mul_assoc]

/-- The formula for sums, over the common denominator `qq'`. -/
theorem divFun_add (r s : ℚ) : divFun h (r + s) = divFun h r + divFun h s := by
  obtain ⟨p, q, hq, rfl⟩ := frac_eq r
  obtain ⟨p', q', hq', rfl⟩ := frac_eq s
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq0' : (q' : ℚ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
  have hqq := one_le_mul_of_one_le_of_one_le hq hq'
  have e1 : (p / q : ℚ) = ((p * q' : ℤ) : ℚ) / ((q * q' : ℤ) : ℚ) := by push_cast; field_simp
  have e2 : (p' / q' : ℚ) = ((p' * q : ℤ) : ℚ) / ((q * q' : ℤ) : ℚ) := by push_cast; field_simp
  have e3 : (p / q + p' / q' : ℚ) = ((p * q' + p' * q : ℤ) : ℚ) / ((q * q' : ℤ) : ℚ) := by
    push_cast; field_simp
  rw [e3, e1, e2, divFun_eq h _ hqq, divFun_eq h _ hqq, divFun_eq h _ hqq, map_add, mul_add]

/-- Step 4: the ring homomorphism `ℚ → End(A)`. -/
noncomputable def divHom : ℚ →+* AddMonoid.End A :=
  RingHom.mk'
    { toFun := divFun h
      map_one' := by
        have := divFun_eq h 1 (le_refl 1)
        rw [inv_mul h (le_refl 1)] at this
        simpa using this
      map_mul' := divFun_mul h }
    (divFun_add h)

end Divide

/-- Certifies `mod.first.numbers.proof`: parts (a), (b), (c) of `mod.first.numbers`. -/
theorem numbers (A : Type*) [AddCommGroup A] :
    -- (a)
    ((∃! m : Module ℤ A, ∀ n a, act m n a = n • a) ∧ (∀ m m' : Module ℤ A, m = m') ∧
      (∀ (B : Type*) [AddCommGroup B] (mA : Module ℤ A) (mB : Module ℤ B) (f : A →+ B) (n : ℤ)
        (a : A), f (act mA n a) = act mB n (f a)) ∧
      ∀ (m : Module ℤ A) (S : Set A), IsSub m S ↔ ∃ H : AddSubgroup A, (H : Set A) = S) ∧
    -- (b)
    (∀ n : ℕ, 1 ≤ n →
      (Nonempty (Module (ZMod n) A) ↔ ∀ a : A, (n : ℤ) • a = 0) ∧
      (∀ m m' : Module (ZMod n) A, m = m') ∧
      ∀ (m : Module (ZMod n) A) (k : ℤ) (a : A), act m (k : ZMod n) a = k • a) ∧
    -- (c)
    ((Nonempty (Module ℚ A) ↔ ∀ q : ℤ, 1 ≤ q → Function.Bijective fun a : A => q • a) ∧
      (∀ m m' : Module ℚ A, m = m') ∧
      ∀ (m : Module ℚ A) (p q : ℤ), 1 ≤ q → ∀ a b : A,
        act m (p / q : ℚ) a = b ↔ q • b = p • a) := by
  have hu : ∀ m m' : Module ℤ A, m = m' := fun m m' =>
    module_ext fun n a => by rw [act_int, act_int]
  exact ⟨⟨⟨usual A, fun _ _ => rfl, fun m _ => hu m _⟩, hu,
      fun B _ mA mB f n a => linear_int mA mB f n a, isSub_int⟩,
    fun n _ => ⟨⟨fun ⟨m⟩ => killed m, fun h => ⟨residueModule h⟩⟩, zmod_unique, act_zmod⟩,
    ⟨fun ⟨m⟩ _ hq => nu_bijective m hq, fun h => ⟨ofHom (divHom h)⟩⟩, rat_unique,
    fun m p _ hq a b => fraction_iff m p hq a b⟩

/-! ### The Gaussian integers -/

section Gauss

/-- The additive maps `J : A → A` with `J(J(a)) = -a`. -/
abbrev Turn (A : Type*) [AddCommGroup A] := {J : AddMonoid.End A // ∀ a, J (J a) = -a}

/-- The Gaussian integer `i`. -/
def im : GaussianInt := ⟨0, 1⟩

theorem im_mul_im : im * im = ((-1 : ℤ) : GaussianInt) := by decide

theorem gauss_eq (z : GaussianInt) : z = (z.re : GaussianInt) + (z.im : GaussianInt) * im := by
  ext <;> simp [im]

/-- Step 1: the action of `i` is an additive square root of `-1`. -/
def turnOf (m : Module GaussianInt A) : Turn A :=
  ⟨lam m im, fun a => by
    rw [lam_apply, lam_apply, ← mul_act, im_mul_im, act_intCast, neg_one_zsmul]⟩

/-- Step 1: `(m+ni)a = ma + nJ(a)`. -/
theorem act_gauss (m : Module GaussianInt A) (z : GaussianInt) (a : A) :
    act m z a = z.re • a + z.im • act m im a := by
  conv_lhs => rw [gauss_eq z]
  rw [add_act, mul_act, act_intCast, act_intCast]

/-- Step 2: `ρ(m+ni) = m id + nJ` is a ring homomorphism. -/
def turnHom (J : Turn A) : GaussianInt →+* AddMonoid.End A :=
  RingHom.mk'
    { toFun := fun z => z.re • (1 : AddMonoid.End A) + z.im • J.1
      map_one' := by simp
      map_mul' := fun z w => AddMonoidHom.ext fun a => by
        change (z * w).re • a + (z * w).im • J.1 a =
          z.re • (w.re • a + w.im • J.1 a) + z.im • J.1 (w.re • a + w.im • J.1 a)
        rw [map_add, map_zsmul, map_zsmul, J.2 a, Zsqrtd.re_mul, Zsqrtd.im_mul]
        module }
    fun z w => by
      change (z + w).re • (1 : AddMonoid.End A) + (z + w).im • J.1 = _
      rw [Zsqrtd.re_add, Zsqrtd.im_add, add_zsmul, add_zsmul]
      exact add_add_add_comm _ _ _ _

theorem turnHom_apply (J : Turn A) (z : GaussianInt) (a : A) :
    turnHom J z a = z.re • a + z.im • J.1 a := rfl

/-- Part (a): the correspondence. -/
def gaussEquiv (A : Type*) [AddCommGroup A] : Module GaussianInt A ≃ Turn A where
  toFun := turnOf
  invFun J := ofHom (turnHom J)
  left_inv m := module_ext fun z a => by
    rw [act_ofHom, turnHom_apply, act_gauss m z a]; rfl
  right_inv J := Subtype.ext <| AddMonoidHom.ext fun a => by
    change turnHom J im a = J.1 a
    rw [turnHom_apply]; simp [im]

/-- Step 3: an additive map of a group generated by the class of `1` is the multiplication by its
value `c` at `1`.  Here `R` is a ring whose elements are all multiples of `1`. -/
theorem eq_mul_at_one {R : Type*} [CommRing R] (hR : Function.Surjective (Int.cast : ℤ → R))
    (J : AddMonoid.End R) (x : R) : J x = J 1 * x := by
  obtain ⟨k, rfl⟩ := hR x
  rw [← zsmul_one k, map_zsmul, mul_smul_comm, mul_one]

/-- Step 3: the maps `J` correspond to the `c` with `c² = -1`. -/
def turnEquiv {R : Type*} [CommRing R] (hR : Function.Surjective (Int.cast : ℤ → R)) :
    Turn R ≃ {c : R // c * c = -1} where
  toFun J := ⟨J.1 1, by rw [← eq_mul_at_one hR, J.2]⟩
  invFun c := ⟨AddMonoidHom.mulLeft c.1, fun a => by
    change c.1 * (c.1 * a) = -a
    rw [← mul_assoc, c.2, neg_one_mul]⟩
  left_inv J := Subtype.ext <| AddMonoidHom.ext fun x => (eq_mul_at_one hR J.1 x).symm
  right_inv c := Subtype.ext (mul_one c.1)

/-- Step 4: `J(x,y) = (-y,x)` on pairs. -/
def pairTurn : Turn (ZMod 3 × ZMod 3) :=
  ⟨AddMonoidHom.mk' (fun v => (-v.2, v.1)) fun v w => Prod.ext (neg_add v.2 w.2) rfl,
    fun _ => rfl⟩

/-- Certifies `x.mod.first.quarter-turn.solution`: parts (a), (b), (c). -/
theorem quarterTurn :
    -- (a)
    (∀ (A : Type*) [AddCommGroup A], ∃ e : Module GaussianInt A ≃ Turn A,
      (∀ m a, (e m).1 a = act m ⟨0, 1⟩ a) ∧
      (∀ m (k n : ℤ) a, act m ⟨k, n⟩ a = k • a + n • (e m).1 a) ∧
      ∀ J (k n : ℤ) a, act (e.symm J) ⟨k, n⟩ a = k • a + n • J.1 a) ∧
    -- (b)
    (IsEmpty (Module GaussianInt ℤ) ∧ IsEmpty (Module GaussianInt (ZMod 3)) ∧
      Nat.card (Module GaussianInt (ZMod 5)) = 2 ∧
      (∃ m : Module GaussianInt (ZMod 5), ∀ a, act m ⟨0, 1⟩ a = 2 * a) ∧
      (∃ m : Module GaussianInt (ZMod 5), ∀ a, act m ⟨0, 1⟩ a = 3 * a) ∧
      ∀ m : Module GaussianInt (ZMod 5),
        (∀ a, act m ⟨0, 1⟩ a = 2 * a) ∨ ∀ a, act m ⟨0, 1⟩ a = 3 * a) ∧
    -- (c)
    ∃ m : Module GaussianInt (ZMod 3 × ZMod 3), ∀ x y, act m ⟨0, 1⟩ (x, y) = (-y, x) := by
  have im_act : ∀ {A : Type _} [AddCommGroup A] (J : Turn A) (a : A),
      act ((gaussEquiv A).symm J) ⟨0, 1⟩ a = J.1 a := fun {A} _ J a =>
    congrArg (fun K : Turn A => K.1 a) ((gaussEquiv A).apply_symm_apply J)
  have h5 : Function.Surjective (Int.cast : ℤ → ZMod 5) := ZMod.intCast_surjective
  have two : ∀ c : ZMod 5, c * c = -1 ↔ c = 2 ∨ c = 3 := by decide
  refine ⟨fun A _ => ⟨gaussEquiv A, fun _ _ => rfl, fun m k n a => act_gauss m ⟨k, n⟩ a,
    fun _ _ _ _ => rfl⟩, ⟨⟨fun m => ?_⟩, ⟨fun m => ?_⟩, ?_, ?_, ?_, fun m => ?_⟩,
    ⟨(gaussEquiv _).symm pairTurn, fun x y => im_act pairTurn (x, y)⟩⟩
  · obtain ⟨c, hc⟩ := turnEquiv (R := ℤ) (fun k => ⟨k, rfl⟩) (gaussEquiv ℤ m)
    nlinarith [mul_self_nonneg c]
  · obtain ⟨c, hc⟩ := turnEquiv (R := ZMod 3) ZMod.intCast_surjective (gaussEquiv _ m)
    revert c
    decide
  · rw [Nat.card_congr ((gaussEquiv (ZMod 5)).trans (turnEquiv h5)), Nat.card_eq_fintype_card]
    decide
  · exact ⟨(gaussEquiv _).symm ((turnEquiv h5).symm ⟨2, by decide⟩), im_act _⟩
  · exact ⟨(gaussEquiv _).symm ((turnEquiv h5).symm ⟨3, by decide⟩), im_act _⟩
  · have key : ∀ a, act m ⟨0, 1⟩ a = (gaussEquiv _ m).1 1 * a :=
      eq_mul_at_one h5 (gaussEquiv _ m).1
    rcases (two _).1 (turnEquiv h5 (gaussEquiv _ m)).2 with h | h
    · exact .inl fun a => (key a).trans (congrArg (· * a) h)
    · exact .inr fun a => (key a).trans (congrArg (· * a) h)

end Gauss

end Arche.Lessons.First.W6Modules.Numbers
