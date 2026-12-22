import Mathlib

namespace Arche.FiniteDichotomy

variable {R : Type*} [CommRing R]

def Divisor (r : R) : Prop := r ≠ 0 ∧ ∃ x : R, x ≠ 0 ∧ r * x = 0

lemma exclusive {r : R} (u : IsUnit r) (d : Divisor r) : False := by
  obtain ⟨_, x, hx, h⟩ := d
  exact hx (u.mul_right_inj.mp (h.trans (mul_zero r).symm))

theorem dichotomy [Finite R] [Nontrivial R] (r : R) (hr : r ≠ 0) :
    (IsUnit r ↔ ¬ Divisor r) ∧ ¬ IsUnit (0 : R) := by
  refine ⟨⟨fun h => exclusive h, fun h => ?_⟩, not_isUnit_zero⟩
  have inj : Function.Injective (fun x => r * x) := by
    intro x y he
    by_contra hxy
    exact h ⟨hr, x-y, sub_ne_zero.mpr hxy, (mul_sub r x y).trans (sub_eq_zero.mpr he)⟩
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj 1
  exact ⟨⟨r, x, hx, (mul_comm x r).trans hx⟩, rfl⟩

theorem two : (2 : ℤ) ≠ 0 ∧ ¬ IsUnit (2 : ℤ) ∧ ¬ Divisor (2 : ℤ) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := h.exists_right_inv
    omega
  · rintro ⟨_, x, hx, he⟩
    have hpos : 0 < |(2 : ℤ) * x| := by
      rw [abs_mul]
      exact mul_pos (by decide) (abs_pos.mpr hx)
    simp [he] at hpos

theorem representatives (n : ℕ) [NeZero n] :
    (∀ x : ZMod n, ∃! k : ℕ, k < n ∧ (k : ZMod n) = x) ∧
    (∀ x y : ZMod n, (x + y).val = (x.val + y.val) % n ∧
      (x * y).val = (x.val * y.val) % n) ∧
    (1 : ZMod n).val = 1 % n := by
  refine ⟨fun x => ⟨x.val, ⟨x.val_lt, ZMod.natCast_zmod_val x⟩, ?_⟩, ?_, ?_⟩
  · rintro k ⟨hk, rfl⟩
    exact (ZMod.val_natCast_of_lt hk).symm
  · intro x y
    rw [← ZMod.val_natCast, ← ZMod.val_natCast n (x.val * y.val),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact ⟨rfl,rfl⟩
  · simpa using ZMod.val_natCast n 1

theorem residues (n : ℕ) [NeZero n] :
    (∀ a b : ℤ, (a : ZMod n) + b = ((a+b : ℤ) : ZMod n)) ∧
    (∀ a b : ℤ, (a : ZMod n) * b = ((a*b : ℤ) : ZMod n)) ∧
    ((1 : ℤ) : ZMod n) = 1 ∧
    (∀ x y z : ZMod n, x * (y+z) = x*y + x*z) ∧
    (∀ x : ZMod n, ∃! k : ℕ, k < n ∧ (k : ZMod n) = x) ∧
    (∀ x y : ZMod n, (x + y).val = (x.val + y.val) % n ∧
      (x * y).val = (x.val * y.val) % n) ∧
    (1 : ZMod n).val = 1 % n ∧
    (n = 1 → (0 : ZMod n) = 1 ∧ IsUnit (0 : ZMod n)) := by
  have add (a b : ℤ) : (a : ZMod n) + b = ((a+b : ℤ) : ZMod n) :=
    (Int.cast_add a b).symm
  have mul (a b : ℤ) : (a : ZMod n) * b = ((a*b : ℤ) : ZMod n) :=
    (Int.cast_mul a b).symm
  obtain ⟨unique,ops,one⟩ := representatives n
  refine ⟨add, mul, Int.cast_one, ?_, unique, ops, one, fun h => ?_⟩
  · intro x y z
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective z
    rw [add b c, mul a (b+c), mul a b, mul a c, add, mul_add]
  · subst n
    have e : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
    exact ⟨e, e.symm ▸ isUnit_one⟩

theorem finiteDomain [Finite R] [IsDomain R] : IsField R := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro r hr
  apply IsUnit.exists_right_inv
  apply (dichotomy r hr).1.mpr
  rintro ⟨_, x, hx, h⟩
  exact hx ((mul_eq_zero.mp h).resolve_left hr)

lemma annihilator (n a : ℕ) (hn : 2 ≤ n) (ha : 0 < a)
    (h : ¬ Nat.Coprime a n) :
    ((n/a.gcd n : ℕ) : ZMod n) ≠ 0 ∧ (a : ZMod n) * ((n/a.gcd n : ℕ) : ZMod n) = 0 := by
  let d := a.gcd n
  have dn : d ∣ n := Nat.gcd_dvd_right a n
  have da : d ∣ a := Nat.gcd_dvd_left a n
  have hd : 1 < d := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left n ha) (Ne.symm h)
  have bd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) dn) (by omega)
  have bl := Nat.div_lt_self (by omega : 0 < n) hd
  refine ⟨fun h0 => bl.not_ge (Nat.le_of_dvd bd
      ((ZMod.natCast_eq_zero_iff _ _).mp h0)), ?_⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨c, hc⟩ := da
  exact ⟨c, calc
    a * (n/d) = c * (d * (n/d)) := by
      conv_lhs => lhs; rw [hc]
      ring
    _ = n * c := by rw [Nat.mul_div_cancel' dn, mul_comm]⟩

theorem residueDivisor (n a : ℕ) (hn : 2 ≤ n) (ha : 0 < a) (hlt : a < n) :
    (Divisor (a : ZMod n) ↔ ¬ Nat.Coprime a n) ∧
    (¬ Nat.Coprime a n → ((n/a.gcd n : ℕ) : ZMod n) ≠ 0 ∧
      (a : ZMod n) * ((n/a.gcd n : ℕ) : ZMod n) = 0) := by
  refine ⟨⟨?_, ?_⟩, annihilator n a hn ha⟩
  · intro d h
    exact exclusive ((ZMod.isUnit_iff_coprime a n).mpr h) d
  intro h
  exact ⟨fun h0 => hlt.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a n).mp h0)),
    _, annihilator n a hn ha h⟩

theorem fieldTest (n : ℕ) (hn : 2 ≤ n) :
    IsField (ZMod n) ↔ ∀ r : ZMod n, ¬ Divisor r := by
  have : Fact (1 < n) := ⟨hn⟩
  constructor
  · intro f r d
    obtain ⟨y, hy⟩ := f.mul_inv_cancel d.1
    exact exclusive ⟨⟨_, y, hy, (mul_comm y _).trans hy⟩, rfl⟩ d
  · intro h
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    exact ((dichotomy a ha).1.mpr (h a)).exists_right_inv

theorem residueField (n : ℕ) (hn : 1 ≤ n) : IsField (ZMod n) ↔ n.Prime := by
  by_cases e : n = 1
  · subst n
    constructor
    · rintro ⟨⟨x,y,h⟩, _⟩
      exact False.elim (h (Subsingleton.elim _ _))
    · exact fun h => False.elim (Nat.not_prime_one h)
  have h2 : 2 ≤ n := by omega
  have : Fact (1 < n) := ⟨h2⟩
  rw [fieldTest n h2]
  constructor
  · intro f
    refine Nat.prime_def_lt.mpr ⟨h2, ?_⟩
    intro m hm hd
    have mp := Nat.pos_of_dvd_of_pos hd hn
    by_contra h
    exact f _ ((residueDivisor n m h2 mp hm).1.mpr
      (fun cop => h ((Nat.gcd_eq_left hd).symm.trans cop)))
  · intro hp a d
    have pos := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr d.1)
    have cop : a.val.Coprime n := Nat.coprime_comm.mpr
      (hp.coprime_iff_not_dvd.mpr fun h => (a.val_lt).not_ge (Nat.le_of_dvd pos h))
    exact (residueDivisor n a.val h2 pos a.val_lt).1.mp (by simpa using d) cop

abbrev G := GaussianInt
def weight (z : G) := z.re ^ 2 + z.im ^ 2

theorem gaussian : (∀ a b c d : ℤ, (⟨a,b⟩ : G) * ⟨c,d⟩ = ⟨a*c-b*d,a*d+b*c⟩) ∧
    Function.Injective GaussianInt.toComplex ∧
    (∀ z : G, (weight z : ℝ) = ‖(z : ℂ)‖ ^ 2) ∧
    ∀ z w : G, weight (z*w) = weight z * weight w := by
  refine ⟨?_, fun _ _ h => GaussianInt.toComplex_inj.mp h, ?_, ?_⟩
  · intro a b c d
    apply Zsqrtd.ext
    · change a*c + -1*b*d = a*c-b*d
      ring
    · rfl
  · intro z
    rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
    congr 1
    unfold weight Zsqrtd.norm
    ring
  rintro ⟨a,b⟩ ⟨c,d⟩
  change (a*c + -1*b*d)^2 + (a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2)
  ring

theorem gaussianUnits (z : G) :
    IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = ⟨0,1⟩ ∨ z = ⟨0,-1⟩ := by
  constructor
  · intro u
    obtain ⟨w, hw⟩ := u.exists_right_inv
    have h := gaussian.2.2.2 z w
    rw [hw] at h
    change 1 = weight z * weight w at h
    have p : 0 ≤ weight z := by unfold weight; positivity
    have q : 0 ≤ weight w := by unfold weight; positivity
    have hz : weight z = 1 := by
      have hw' : 1 ≤ weight w := by
        by_contra! h'
        rw [show weight w = 0 by omega, mul_zero] at h
        contradiction
      nlinarith
    obtain ⟨a,b⟩ := z
    change a^2+b^2=1 at hz
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    obtain ⟨ha1,ha2⟩ := ha
    obtain ⟨hb1,hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> norm_num at hz <;> first | left; rfl | right; left; rfl | right; right; left; rfl | right; right; right; rfl
  · rintro (rfl|rfl|rfl|rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact ⟨⟨_, ⟨0,-1⟩, by decide, by decide⟩, rfl⟩
    · exact ⟨⟨_, ⟨0,1⟩, by decide, by decide⟩, rfl⟩

end Arche.FiniteDichotomy
