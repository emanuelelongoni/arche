import Arche.Lessons.Next.N1Shape.Glue
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Two gluings

Certificate for `x.ring.spec.glue-remainders.solution`.  Part (b) is deduced from the gluing theorem in
`Glue.lean`, not from a Chinese remainder theorem.
-/

open PrimeSpectrum

namespace Arche.Lessons.Next.N1Shape.GlueRemainders

/-- The rational number `q` is an integer. -/
def IsInt (q : ℚ) : Prop := ∃ n : ℤ, q = n

/-- Step 1: no prime divides all three numbers, so `1` is a combination of them. -/
theorem combination : ∃ u v w : ℤ, u * 6 ^ 10 + v * 10 ^ 10 + w * 15 ^ 10 = 1 := by
  have h : Ideal.span {(6 : ℤ) ^ 10, 10 ^ 10, 15 ^ 10} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have h6 : (6 : ℤ) ∈ P := hP.isPrime.mem_of_pow_mem 10 (hle (Ideal.subset_span (by simp)))
    have h10 : (10 : ℤ) ∈ P := hP.isPrime.mem_of_pow_mem 10 (hle (Ideal.subset_span (by simp)))
    have h15 : (15 : ℤ) ∈ P := hP.isPrime.mem_of_pow_mem 10 (hle (Ideal.subset_span (by simp)))
    refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    simpa using P.sub_mem (P.add_mem h6 h10) h15
  have h1 := (Ideal.eq_top_iff_one _).1 h
  obtain ⟨u, z, hz, h1⟩ := Ideal.mem_span_insert.1 h1
  obtain ⟨v, w, rfl⟩ := Ideal.mem_span_pair.1 hz
  exact ⟨u, v, w, by rw [h1]; ring⟩

/-- Step 1. -/
theorem integer_of_three (r : ℚ) (h6 : IsInt (6 ^ 10 * r)) (h10 : IsInt (10 ^ 10 * r))
    (h15 : IsInt (15 ^ 10 * r)) : IsInt r := by
  obtain ⟨u, v, w, h⟩ := combination
  obtain ⟨a, ha⟩ := h6
  obtain ⟨b, hb⟩ := h10
  obtain ⟨c, hc⟩ := h15
  refine ⟨u * a + v * b + w * c, ?_⟩
  have h' : (u : ℚ) * 6 ^ 10 + v * 10 ^ 10 + w * 15 ^ 10 = 1 := by exact_mod_cast h
  push_cast
  rw [← ha, ← hb, ← hc]
  linear_combination -r * h'

/-- Step 2: a fraction `a / d` with `d` not dividing `a` is not an integer. -/
theorem not_isInt {q : ℚ} (a d : ℤ) (hd : d ≠ 0) (h : ¬d ∣ a) (hq : q = a / d) : ¬IsInt q := by
  rintro ⟨n, rfl⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [eq_div_iff hd'] at hq
  exact h ⟨n, by rw [mul_comm]; exact_mod_cast hq.symm⟩

/-- Step 2: no condition is superfluous. -/
theorem none_superfluous :
    (IsInt (6 ^ 10 * (1 / 2)) ∧ IsInt (10 ^ 10 * (1 / 2)) ∧ ¬IsInt (1 / 2)) ∧
    (IsInt (6 ^ 10 * (1 / 3)) ∧ IsInt (15 ^ 10 * (1 / 3)) ∧ ¬IsInt (1 / 3)) ∧
    (IsInt (10 ^ 10 * (1 / 5)) ∧ IsInt (15 ^ 10 * (1 / 5)) ∧ ¬IsInt (1 / 5)) := by
  refine ⟨⟨⟨3 * 6 ^ 9, by norm_num⟩, ⟨5 * 10 ^ 9, by norm_num⟩, ?_⟩,
    ⟨⟨2 * 6 ^ 9, by norm_num⟩, ⟨5 * 15 ^ 9, by norm_num⟩, ?_⟩,
    ⟨⟨2 * 10 ^ 9, by norm_num⟩, ⟨3 * 15 ^ 9, by norm_num⟩, ?_⟩⟩
  · exact not_isInt 1 2 (by norm_num) (by norm_num) (by norm_num)
  · exact not_isInt 1 3 (by norm_num) (by norm_num) (by norm_num)
  · exact not_isInt 1 5 (by norm_num) (by norm_num) (by norm_num)

/-! ### Part (b) -/

/-- Step 3: the powers of `2` in `ℤ/6`. -/
theorem powers_two : (Submonoid.powers (2 : ZMod 6) : Set (ZMod 6)) = {1, 2, 4} := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    show (2 : ZMod 6) ^ n ∈ ({1, 2, 4} : Set (ZMod 6))
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h | h <;> rw [h]
      · right; left; rfl
      · right; right; rfl
      · right; left; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Step 3, for both rings.  Let `f, g` be elements of `ℤ/6` with `f g = 0`, let `f` be invertible in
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

/-- Step 3: where `6 = 0` is invertible, the ring is zero. -/
theorem overlap_zero (x : ZMod 6) (hx : x = 0) : Subsingleton (Localization.Away x) :=
  IsLocalization.subsingleton (M := Submonoid.powers x) ⟨1, by simp [hx]⟩

/-- Step 3: every prime ideal of `ℤ/6` misses `2` or `3`. -/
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

/-- Step 3: the gluing theorem for `2` and `3` in `ℤ/6` is the Chinese remainder theorem. -/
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

/-- Step 4: an integer that is `1` at all odd primes is `1`. -/
theorem eq_one (n : ℤ) (h : ∀ p : ℕ, p.Prime → p ≠ 2 → (n : ZMod p) = 1) : n = 1 := by
  by_contra hn
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes ((n - 1).natAbs + 3)
  have hd : (p : ℤ) ∣ n - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h p hp (by omega), sub_self]
  have := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 hn)) (Int.natCast_dvd.1 hd)
  omega

/-- Step 4: at finitely many primes the values can be prescribed. -/
theorem prescribe (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) (a : ∀ p : ℕ, ZMod p) :
    ∃ n : ℤ, ∀ p ∈ t, (n : ZMod p) = a p := by
  let k := Nat.chineseRemainderOfFinset (fun p => (a p).val) id t (fun p hp => (ht p hp).ne_zero)
    (fun p hp q hq h => (Nat.coprime_primes (ht p hp) (ht q hq)).2 h)
  refine ⟨(k : ℕ), fun p hp => ?_⟩
  have : NeZero p := ⟨(ht p hp).ne_zero⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (k.2 p hp)
  rw [ZMod.natCast_zmod_val] at h
  exact_mod_cast h

/-- `x.ring.spec.glue-remainders.solution`.  Parts (a), (b), (c). -/
theorem glue_remainders :
    -- (a)
    ((∀ r : ℚ, IsInt (6 ^ 10 * r) → IsInt (10 ^ 10 * r) → IsInt (15 ^ 10 * r) → IsInt r) ∧
      (IsInt (6 ^ 10 * (1 / 2)) ∧ IsInt (10 ^ 10 * (1 / 2)) ∧ ¬IsInt (1 / 2)) ∧
      (IsInt (6 ^ 10 * (1 / 3)) ∧ IsInt (15 ^ 10 * (1 / 3)) ∧ ¬IsInt (1 / 3)) ∧
      (IsInt (10 ^ 10 * (1 / 5)) ∧ IsInt (15 ^ 10 * (1 / 5)) ∧ ¬IsInt (1 / 5))) ∧
    -- (b): the two rings, the overlap, the covering, and what the theorem says
    ((Submonoid.powers (2 : ZMod 6) : Set (ZMod 6)) = {1, 2, 4} ∧
      (∃ e : Localization.Away (2 : ZMod 6) ≃+* ZMod 3,
        ∀ a, e (algebraMap (ZMod 6) _ a) = ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) a) ∧
      (∃ e : Localization.Away (3 : ZMod 6) ≃+* ZMod 2,
        ∀ a, e (algebraMap (ZMod 6) _ a) = ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) a) ∧
      Subsingleton (Localization.Away (2 * 3 : ZMod 6)) ∧
      (∀ P : PrimeSpectrum (ZMod 6), (2 : ZMod 6) ∉ P.asIdeal ∨ (3 : ZMod 6) ∉ P.asIdeal) ∧
      ∀ (a : ZMod 3) (b : ZMod 2), ∃! x : ZMod 6,
        ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) x = a ∧
        ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) x = b) ∧
    -- (c)
    (∀ n : ℤ, (∀ p : ℕ, p.Prime → p ≠ 2 → (n : ZMod p) = 1) → n = 1 ∧ (n : ZMod 2) ≠ 0) ∧
    ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → ∀ a : ∀ p : ℕ, ZMod p,
      ∃ n : ℤ, ∀ p ∈ t, (n : ZMod p) = a p := by
  refine ⟨⟨integer_of_three, none_superfluous⟩,
    ⟨powers_two, at_two.2, at_three.2, overlap_zero _ (by decide), covered, remainders⟩,
    fun n h => ?_, prescribe⟩
  obtain rfl := eq_one n h
  exact ⟨rfl, by decide⟩

end Arche.Lessons.Next.N1Shape.GlueRemainders
