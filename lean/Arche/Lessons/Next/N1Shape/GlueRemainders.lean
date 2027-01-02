import Arche.Lessons.Next.N1Shape.Glue
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Three gluings

Certificate for `x.ring.spec.glue-remainders.solution`.  Part (b) and the uniqueness in part (c) are
deduced from the gluing theorem in `Glue.lean`, not from a Chinese remainder theorem.
-/

open PrimeSpectrum Polynomial

namespace Arche.Lessons.Next.N1Shape.GlueRemainders

/-! ### Part (a) -/

/-- Step 1: the terms of `(X + (1 - X)) ^ 9` with `X ^ 5`, divided by `X ^ 5`. -/
noncomputable def u (K : Type*) [Field K] : K[X] :=
  ∑ k ∈ Finset.Icc 5 9, ((9).choose k : K[X]) * X ^ (k - 5) * (1 - X) ^ (9 - k)

/-- Step 1: the other terms, divided by `(1 - X) ^ 5`. -/
noncomputable def v (K : Type*) [Field K] : K[X] :=
  ∑ k ∈ Finset.Icc 0 4, ((9).choose k : K[X]) * X ^ k * (1 - X) ^ (4 - k)

/-- Step 1: the two halves of the expansion of `1 = (X + (1 - X)) ^ 9`. -/
theorem combination (K : Type*) [Field K] : 1 = u K * X ^ 5 + v K * (1 - X) ^ 5 := by
  have hu : u K * X ^ 5 =
      ∑ k ∈ Finset.Ico 5 10, X ^ k * (1 - X) ^ (9 - k) * ((9).choose k : K[X]) := by
    rw [u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h : X ^ k = (X : K[X]) ^ (k - 5) * X ^ 5 := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.1 hk).1]
    rw [h]
    ring
  have hv : v K * (1 - X) ^ 5 =
      ∑ k ∈ Finset.range 5, X ^ k * (1 - X) ^ (9 - k) * ((9).choose k : K[X]) := by
    rw [v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h : (1 - X) ^ (9 - k) = (1 - X : K[X]) ^ (4 - k) * (1 - X) ^ 5 := by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hk
      omega
    rw [h]
    ring
  rw [hu, hv, add_comm, Finset.sum_range_add_sum_Ico _ (by norm_num), ← add_pow]
  simp

/-- Step 1: `r = u · X⁵r + v · (1 - X)⁵r`. -/
theorem polynomial {K : Type*} [Field K] (r : RatFunc K) (p q : K[X])
    (hp : algebraMap K[X] (RatFunc K) p = algebraMap K[X] (RatFunc K) X ^ 5 * r)
    (hq : algebraMap K[X] (RatFunc K) q = (1 - algebraMap K[X] (RatFunc K) X) ^ 5 * r) :
    r = algebraMap K[X] (RatFunc K) (u K * p + v K * q) := by
  have h := congrArg (algebraMap K[X] (RatFunc K)) (combination K)
  simp only [map_add, map_mul, map_pow, map_sub, map_one] at h ⊢
  rw [hp, hq]
  linear_combination r * h

/-! ### Part (b) -/

/-- Step 2, for both rings.  Let `f, g` be elements of `ℤ/6` with `f g = 0`, let `f` be invertible in
`ℤ/d`, and let every element that is `0` in `ℤ/d` be a multiple of `g`.  Then in the ring of fractions
of `f` the element `g` is `0`, and the ring is `ℤ/d`. -/
theorem fractions_are (d : ℕ) (hd : d ∣ 6) (f g : ZMod 6) (hfg : f * g = 0)
    (hu : IsUnit (ZMod.castHom hd (ZMod d) f))
    (hk : ∀ a : ZMod 6, ZMod.castHom hd (ZMod d) a = 0 → ∃ b, a = g * b) :
    algebraMap (ZMod 6) (Localization.Away f) g = 0 ∧
    ∃ e : Localization.Away f ≃+* ZMod d,
      ∀ a, e (algebraMap (ZMod 6) _ a) = ZMod.castHom hd (ZMod d) a := by
  have hg : algebraMap (ZMod 6) (Localization.Away f) g = 0 := by
    refine (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).mul_right_eq_zero.1 ?_
    rw [← map_mul, hfg, map_zero]
  refine ⟨hg, ?_⟩
  -- the map to `ℤ/d` extends to the fractions
  let ψ : Localization.Away f →+* ZMod d := IsLocalization.Away.lift f hu
  have hψ : ∀ a, ψ (algebraMap (ZMod 6) _ a) = ZMod.castHom hd (ZMod d) a :=
    IsLocalization.Away.lift_eq f hu
  refine ⟨RingEquiv.ofBijective ψ ⟨(injective_iff_map_eq_zero ψ).2 fun x hx => ?_, fun y => ?_⟩, hψ⟩
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) x
    have h : ψ (algebraMap (ZMod 6) _ a) = 0 := by
      rw [← IsLocalization.mk'_spec (Localization.Away f) a s, map_mul, hx, zero_mul]
    obtain ⟨b, rfl⟩ := hk a (by rw [← hψ, h])
    rw [IsLocalization.mk'_eq_iff_eq_mul, zero_mul, map_mul, hg, zero_mul]
  · obtain ⟨a, rfl⟩ := ZMod.castHom_surjective hd y
    exact ⟨_, hψ a⟩

theorem at_two : algebraMap (ZMod 6) (Localization.Away (2 : ZMod 6)) 3 = 0 ∧
    ∃ e : Localization.Away (2 : ZMod 6) ≃+* ZMod 3,
      ∀ a, e (algebraMap (ZMod 6) _ a) = ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) a :=
  fractions_are 3 (by norm_num) 2 3 rfl (IsUnit.of_mul_eq_one 2 rfl) (by decide)

theorem at_three : algebraMap (ZMod 6) (Localization.Away (3 : ZMod 6)) 2 = 0 ∧
    ∃ e : Localization.Away (3 : ZMod 6) ≃+* ZMod 2,
      ∀ a, e (algebraMap (ZMod 6) _ a) = ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) a :=
  fractions_are 2 (by norm_num) 3 2 rfl (IsUnit.of_mul_eq_one 1 rfl) (by decide)

/-- Step 2: where `6 = 0` is invertible, the ring is zero. -/
theorem overlap_zero (x : ZMod 6) (hx : x = 0) : Subsingleton (Localization.Away x) :=
  IsLocalization.subsingleton (M := Submonoid.powers x) ⟨1, by simp [hx]⟩

/-- Step 2: every prime ideal of `ℤ/6` misses `2` or `3`. -/
theorem covered (P : PrimeSpectrum (ZMod 6)) : (2 : ZMod 6) ∉ P.asIdeal ∨ (3 : ZMod 6) ∉ P.asIdeal := by
  by_contra h
  push Not at h
  refine P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [show (1 : ZMod 6) = 3 - 2 by decide]
  exact P.asIdeal.sub_mem h.2 h.1

/-- On `R_{f f}` the two maps from `R_f` agree. -/
theorem same_self {R : Type*} [CommRing R] (f : R) (x : Localization.Away f) :
    IsLocalization.Away.awayToAwayRight (P := Localization.Away (f * f)) f f x =
      IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f * f)) f f x := by
  refine congrFun (congrArg DFunLike.coe
    (IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a => ?_))) x
  simp only [RingHom.comp_apply]
  rw [IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]

/-- Step 2: the gluing theorem for `2` and `3` in `ℤ/6` is the Chinese remainder theorem. -/
theorem remainders (a : ZMod 3) (b : ZMod 2) : ∃! x : ZMod 6,
    ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) x = a ∧
    ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) x = b := by
  obtain ⟨-, e₂, h₂⟩ := at_two
  obtain ⟨-, e₃, h₃⟩ := at_three
  let f : Fin 2 → ZMod 6 := ![2, 3]
  let s : ∀ i, Localization.Away (f i) := fun i => match i with
    | 0 => e₂.symm a
    | 1 => e₃.symm b
  have hf : ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum (ZMod 6))) = Set.univ := by
    refine Set.eq_univ_of_forall fun P => Set.mem_iUnion.2 ?_
    exact (covered P).elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  have hs : ∀ i j, IsLocalization.Away.awayToAwayRight
        (P := Localization.Away (f i * f j)) (f i) (f j) (s i) =
      IsLocalization.Away.awayToAwayLeft
        (P := Localization.Away (f i * f j)) (f j) (f i) (s j) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact same_self _ _
    · have h0 : ∀ i j : Fin 2, i ≠ j → f i * f j = 0 := by decide
      exact (overlap_zero _ (h0 i j hij)).elim _ _
  have key : ∀ x : ZMod 6, (∀ i, algebraMap (ZMod 6) (Localization.Away (f i)) x = s i) ↔
      ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) x = a ∧
      ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) x = b := by
    intro x
    rw [Fin.forall_fin_two, ← h₂, ← h₃]
    exact and_congr e₂.toEquiv.eq_symm_apply e₃.toEquiv.eq_symm_apply
  obtain ⟨x, hx, hu⟩ := Glue.glue.1 (ZMod 6) 2 f hf s hs
  exact ⟨x, (key x).1 hx, fun y hy => hu y ((key y).2 hy)⟩

/-! ### Part (c) -/

section Fractions

variable {A : Type*} [CommRing A]

/-- The fraction `a / f ^ n` in the ring `A_f`. -/
noncomputable def frac (a f : A) (n : ℕ) : Localization.Away f :=
  IsLocalization.mk' _ a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)

theorem frac_mul (a f : A) (n : ℕ) : frac a f n * algebraMap A _ (f ^ n) = algebraMap A _ a :=
  IsLocalization.mk'_spec _ a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)

theorem frac_eq_iff (a f : A) (n : ℕ) (y : Localization.Away f) :
    y = frac a f n ↔ y * algebraMap A _ (f ^ n) = algebraMap A _ a :=
  IsLocalization.eq_mk'_iff_mul_eq

/-- The fractions `s` on `D(f)` and `t` on `D(g)` have the same image in the ring of fractions of `f g`. -/
def Agree (f g : A) (s : Localization.Away f) (t : Localization.Away g) : Prop :=
  IsLocalization.Away.awayToAwayRight (P := Localization.Away (f * g)) f g s =
    IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f * g)) g f t

/-- Step 3: if `6x = 0`, then `3 · x - 2 · 0 = 3x` is killed by `6`, so `x/2` and `0/3` are equal in
the ring of fractions of `6`. -/
theorem agree (x : A) (six_x : 6 * x = 0) : Agree (2 : A) 3 (frac x 2 1) (frac 0 3 1) := by
  unfold Agree
  have h2 := congrArg (IsLocalization.Away.awayToAwayRight (P := Localization.Away (2 * 3 : A)) (2 : A) 3)
    (frac_mul x 2 1)
  have h3 := congrArg (IsLocalization.Away.awayToAwayLeft (P := Localization.Away (2 * 3 : A)) (3 : A) 2)
    (frac_mul 0 (3 : A) 1)
  rw [map_mul, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayRight_eq,
    pow_one] at h2
  rw [map_mul, IsLocalization.Away.awayToAwayLeft_eq, IsLocalization.Away.awayToAwayLeft_eq,
    pow_one] at h3
  have key : algebraMap A (Localization.Away (2 * 3 : A)) (3 * x) = algebraMap A _ (2 * 0) := by
    refine (IsLocalization.eq_iff_exists (Submonoid.powers (2 * 3 : A)) _).2 ⟨⟨_, 1, rfl⟩, ?_⟩
    show (2 * 3 : A) ^ 1 * (3 * x) = (2 * 3) ^ 1 * (2 * 0)
    linear_combination 3 * six_x
  have unit : IsUnit (algebraMap A (Localization.Away (2 * 3 : A)) (2 * 3)) :=
    IsLocalization.Away.algebraMap_isUnit _
  refine unit.mul_right_cancel ?_
  rw [map_mul] at key ⊢
  rw [map_mul] at key
  linear_combination algebraMap A (Localization.Away (2 * 3 : A)) 3 * h2 -
    algebraMap A (Localization.Away (2 * 3 : A)) 2 * h3 + key

end Fractions

/-- The ring `R = ℤ[X]/(6X)`. -/
abbrev R : Type := ℤ[X] ⧸ Ideal.span {(C 6 * X : ℤ[X])}

/-- The class of `X`. -/
noncomputable abbrev x : R := Ideal.Quotient.mk _ X

theorem six_x : 6 * x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- Step 4: no `3 ^ k X` is a multiple of `6X` in `ℤ[X]`, since `3 ^ k` is odd. -/
theorem wrong : algebraMap R (Localization.Away (3 : R)) (-x) ≠ frac 0 3 1 := by
  intro h
  rw [frac_eq_iff, ← map_mul] at h
  obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (3 : R)) _).1 h
  have h0 : (Ideal.Quotient.mk (Ideal.span {(C 6 * X : ℤ[X])})) (C (3 ^ (n + 1)) * X) = 0 := by
    have h : (3 : R) ^ n * (-x * 3 ^ 1) = 3 ^ n * 0 := h
    have e : (Ideal.Quotient.mk (Ideal.span {(C 6 * X : ℤ[X])})) (C (3 ^ (n + 1)) * X) =
        3 ^ (n + 1) * x := by
      rw [map_mul, C_pow, map_pow]
      rfl
    rw [e]
    linear_combination -h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have h1 := congrArg (fun f : ℤ[X] => f.coeff 1) hg
  simp only [mul_assoc, coeff_C_mul, coeff_X_one, mul_one, coeff_X_mul] at h1
  have odd : Odd ((3 : ℤ) ^ (n + 1)) := Odd.pow (by decide)
  rw [h1, Int.odd_mul] at odd
  exact absurd odd.1 (by decide)

/-- Step 5: the fractions with the new denominators `4` and `9`. -/
theorem rewritten : frac x 2 1 = frac (2 * x) 2 2 ∧ frac 0 (3 : R) 1 = frac 0 3 2 := by
  constructor
  · rw [frac_eq_iff, pow_succ, pow_one, map_mul, ← mul_assoc]
    have h := frac_mul x 2 1
    rw [pow_one] at h
    rw [h, ← map_mul, mul_comm x 2]
  · rw [frac_eq_iff, pow_succ, pow_one, map_mul, ← mul_assoc]
    have h := frac_mul 0 (3 : R) 1
    rw [pow_one] at h
    rw [h, ← map_mul, zero_mul]

/-- Step 5: now the products are equal in `R`, and the sum with `1 = (-2) · 4 + 1 · 9` is `2X`. -/
theorem sum : (9 : R) * (2 * x) - 4 * 0 = 0 ∧ (1 : R) = -2 * 4 + 1 * 9 ∧
    -2 * (2 * x) + 1 * 0 = 2 * x :=
  ⟨by linear_combination 3 * six_x, by norm_num, by linear_combination -six_x⟩

/-- Step 5: `2X` belongs to `0/3`, since `3 · 2X = 6X = 0`. -/
theorem at_three_right : algebraMap R (Localization.Away (3 : R)) (2 * x) = frac 0 3 1 := by
  rw [frac_eq_iff, ← map_mul]
  congr 1
  linear_combination six_x

/-- Step 5: `2X` belongs to `X/2`, since `2 (2 · 2X - X) = 6X = 0`. -/
theorem at_two_right : algebraMap R (Localization.Away (2 : R)) (2 * x) = frac x 2 1 := by
  rw [frac_eq_iff, ← map_mul]
  refine (IsLocalization.eq_iff_exists (Submonoid.powers (2 : R)) _).2 ⟨⟨_, 1, rfl⟩, ?_⟩
  show (2 : R) ^ 1 * (2 * x * 2 ^ 1) = 2 ^ 1 * x
  linear_combination six_x

/-- Step 5: by the uniqueness in the gluing theorem there is no other such element. -/
theorem only (y : R) (h2 : algebraMap R (Localization.Away (2 : R)) y = frac x 2 1)
    (h3 : algebraMap R (Localization.Away (3 : R)) y = frac 0 3 1) : y = 2 * x := by
  refine Glue.glued_unique (![2, 3] : Fin 2 → R) (Set.eq_univ_of_forall fun P => ?_) y (2 * x)
    (Fin.forall_fin_two.2 ⟨h2.trans at_two_right.symm, h3.trans at_three_right.symm⟩)
  by_contra h
  have h' : ∀ i, (![2, 3] : Fin 2 → R) i ∈ P.asIdeal := fun i =>
    not_not.1 fun hi => h (Set.mem_iUnion.2 ⟨i, hi⟩)
  refine P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := P.asIdeal.sub_mem (h' 1) (h' 0)
  rwa [show (![2, 3] : Fin 2 → R) 1 - (![2, 3] : Fin 2 → R) 0 = 1 by
    show (3 : R) - 2 = 1; norm_num] at this

/-- `x.ring.spec.glue-remainders.solution`.  Parts (a), (b), (c). -/
theorem glue_remainders :
    -- (a)
    (∀ (K : Type*) [Field K], 1 = u K * X ^ 5 + v K * (1 - X) ^ 5 ∧
      ∀ (r : RatFunc K) (p q : K[X]),
        algebraMap K[X] (RatFunc K) p = algebraMap K[X] (RatFunc K) X ^ 5 * r →
        algebraMap K[X] (RatFunc K) q = (1 - algebraMap K[X] (RatFunc K) X) ^ 5 * r →
        r = algebraMap K[X] (RatFunc K) (u K * p + v K * q)) ∧
    -- (b): the two rings, the overlap, the covering, and what the theorem says
    ((∃ e : Localization.Away (2 : ZMod 6) ≃+* ZMod 3,
        ∀ a, e (algebraMap (ZMod 6) _ a) = ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) a) ∧
      (∃ e : Localization.Away (3 : ZMod 6) ≃+* ZMod 2,
        ∀ a, e (algebraMap (ZMod 6) _ a) = ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) a) ∧
      Subsingleton (Localization.Away (2 * 3 : ZMod 6)) ∧
      (∀ P : PrimeSpectrum (ZMod 6), (2 : ZMod 6) ∉ P.asIdeal ∨ (3 : ZMod 6) ∉ P.asIdeal) ∧
      ∀ (a : ZMod 3) (b : ZMod 2), ∃! x : ZMod 6,
        ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) x = a ∧
        ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) x = b) ∧
    -- (c): `X/2` and `0/3` agree on `D(6)`, `-X` does not belong to `0/3`, and `2X` is the solution
    (Agree (2 : R) 3 (frac x 2 1) (frac 0 3 1) ∧
      algebraMap R (Localization.Away (3 : R)) (-x) ≠ frac 0 3 1 ∧
      (frac x 2 1 = frac (2 * x) 2 2 ∧ frac 0 (3 : R) 1 = frac 0 3 2) ∧
      -2 * (2 * x) + 1 * 0 = 2 * x ∧
      ∀ y : R, (algebraMap R (Localization.Away (2 : R)) y = frac x 2 1 ∧
        algebraMap R (Localization.Away (3 : R)) y = frac 0 3 1) ↔ y = 2 * x) := by
  refine ⟨fun K _ => ⟨combination K, polynomial⟩,
    ⟨at_two.2, at_three.2, overlap_zero _ (by decide), covered, remainders⟩,
    agree x six_x, wrong, rewritten, sum.2.2, fun y => ⟨fun h => only y h.1 h.2, ?_⟩⟩
  rintro rfl
  exact ⟨at_two_right, at_three_right⟩

end Arche.Lessons.Next.N1Shape.GlueRemainders
