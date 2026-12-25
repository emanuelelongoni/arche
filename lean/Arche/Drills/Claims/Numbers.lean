import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/numbers.yaml` assert. -/

namespace Arche.Drills.Claims.Numbers

open Function

/-! ### Where can one take powers? -/

section Loop

variable {W : Type*} {e : W} {s : W → W}

/-- A world for counting with first element `e` and next element `s x`: induction holds. -/
def Counts (e : W) (s : W → W) : Prop :=
  ∀ A : Set W, e ∈ A → (∀ x ∈ A, s x ∈ A) → ∀ x, x ∈ A

/-- Two numbers of steps lead to the same element exactly if they are equal, or if both are at least `t`
and they differ by a multiple of `c`: a tail of `t` elements, and then a loop of `c`. -/
def TailLoop (e : W) (s : W → W) (t c : ℕ) : Prop :=
  0 < c ∧ ∀ m n, s^[m] e = s^[n] e ↔ m = n ∨ (t ≤ m ∧ t ≤ n ∧ m ≡ n [MOD c])

/-- The lines for the sum. -/
def IsSum (e : W) (s : W → W) (a : W → W → W) : Prop :=
  (∀ x, a x e = s x) ∧ ∀ x y, a x (s y) = s (a x y)

/-- The lines for the product, with the sum `a`. -/
def IsProd (e : W) (s : W → W) (a p : W → W → W) : Prop :=
  (∀ x, p x e = x) ∧ ∀ x y, p x (s y) = a (p x y) x

/-- The lines for the powers, with the product `p`; `q x y` is `x` to the power `y`. -/
def IsPow (e : W) (s : W → W) (p q : W → W → W) : Prop :=
  (∀ x, q x e = x) ∧ ∀ x y, q x (s y) = p (q x y) x

/-- By induction every element is reached from the first one by steps. -/
theorem Counts.reach (h : Counts e s) (x : W) : ∃ n, s^[n] e = x :=
  h {x | ∃ n, s^[n] e = x} ⟨0, rfl⟩
    (fun _ ⟨n, hn⟩ => ⟨n + 1, by rw [iterate_succ_apply', hn]⟩) x

/-- Assignment `powers-on-a-loop`, part 1: every finite world is a loop with a tail, where the tail may
be missing (`t = 0`). -/
theorem finite_world [Finite W] (h : Counts e s) :
    ∃ t c, TailLoop e s t c ∧ Nat.card W = t + c := by
  classical
  have ex : ∃ t, s^[t] e ∈ periodicPts s := by
    obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => s^[n] e
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm he.symm (by omega)
    refine ⟨m, n - m, by omega, ?_⟩
    change s^[n - m] (s^[m] e) = s^[m] e
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  let t := Nat.find ex
  have ht : s^[t] e ∈ periodicPts s := Nat.find_spec ex
  let c := minimalPeriod s (s^[t] e)
  have hc : 0 < c := minimalPeriod_pos_of_mem_periodicPts ht
  have key : ∀ m d, t ≤ m → (s^[m + d] e = s^[m] e ↔ c ∣ d) := by
    intro m d hm
    have e1 : minimalPeriod s (s^[m] e) = c := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm, iterate_add_apply]
      exact minimalPeriod_apply_iterate ht j
    rw [← e1, ← isPeriodicPt_iff_minimalPeriod_dvd, Nat.add_comm, iterate_add_apply]
    rfl
  have main : ∀ m n, m ≤ n → (s^[m] e = s^[n] e ↔ m = n ∨ (t ≤ m ∧ t ≤ n ∧ m ≡ n [MOD c])) := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    constructor
    · intro he
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Or.inl rfl
      · have hm : t ≤ m := Nat.find_min' ex ⟨d, hd, by
          change s^[d] (s^[m] e) = s^[m] e
          rw [← iterate_add_apply, Nat.add_comm]
          exact he.symm⟩
        refine Or.inr ⟨hm, by omega, (Nat.modEq_iff_dvd' hmn).2 ?_⟩
        rw [Nat.add_sub_cancel_left]
        exact (key m d hm).1 he.symm
    · rintro (h1 | ⟨h1, -, h2⟩)
      · rw [← h1]
      · refine ((key m d h1).2 ?_).symm
        simpa using (Nat.modEq_iff_dvd' hmn).1 h2
  have full : ∀ m n, s^[m] e = s^[n] e ↔ m = n ∨ (t ≤ m ∧ t ≤ n ∧ m ≡ n [MOD c]) := by
    intro m n
    rcases le_total m n with hmn | hmn
    · exact main m n hmn
    · rw [eq_comm, main n m hmn]
      exact or_congr eq_comm ⟨fun ⟨a, b, d⟩ => ⟨b, a, d.symm⟩, fun ⟨a, b, d⟩ => ⟨b, a, d.symm⟩⟩
  refine ⟨t, c, ⟨hc, full⟩, ?_⟩
  have bij : Bijective fun i : Fin (t + c) => s^[(i : ℕ)] e := by
    constructor
    · intro i j hij
      rcases (full i j).1 hij with h1 | ⟨h1, h2, h3⟩
      · exact Fin.ext h1
      · have h4 : (i : ℕ) - t ≡ j - t [MOD c] := by
          apply Nat.ModEq.add_right_cancel' t
          rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
        have h5 := Nat.ModEq.eq_of_lt_of_lt h4 (by omega) (by omega)
        exact Fin.ext (by omega)
    · intro x
      obtain ⟨n, rfl⟩ := h.reach x
      by_cases hn : n < t + c
      · exact ⟨⟨n, hn⟩, rfl⟩
      · have := Nat.mod_lt (n - t) hc
        refine ⟨⟨t + (n - t) % c, by omega⟩, (full _ _).2 (Or.inr ⟨by simp, by omega, ?_⟩)⟩
        have h1 := (Nat.mod_modEq (n - t) c).add_left t
        rwa [Nat.add_sub_cancel' (by omega : t ≤ n)] at h1
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Assignment `powers-on-a-loop`, part 1: each length of the tail and each length `c ≥ 1` of the loop
occurs. -/
theorem world_exists (t c : ℕ) (hc : 0 < c) :
    ∃ (W : Type) (e : W) (s : W → W), Counts e s ∧ TailLoop e s t c := by
  let r : Setoid ℕ :=
    { r := fun m n => m = n ∨ (t ≤ m ∧ t ≤ n ∧ m ≡ n [MOD c])
      iseqv := ⟨fun _ => Or.inl rfl, by
        rintro m n (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨h2, h1, h3.symm⟩, by
        rintro m n k (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨k1, k2, k3⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨k1, k2, k3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, k2, h3.trans k3⟩⟩ }
  let s : Quotient r → Quotient r := Quotient.map (· + 1) (by
    rintro m n (h | ⟨h1, h2, h3⟩)
    · exact Or.inl (congrArg (· + 1) h)
    · exact Or.inr ⟨Nat.le_succ_of_le h1, Nat.le_succ_of_le h2, h3.add_right 1⟩)
  have hs : ∀ n, s^[n] (Quotient.mk r 0) = Quotient.mk r n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih]; rfl
  refine ⟨Quotient r, Quotient.mk r 0, s, fun A h0 h1 x => ?_, hc, fun m n => ?_⟩
  · induction x using Quotient.inductionOn with
    | h n =>
      induction n with
      | zero => exact h0
      | succ n ih => exact h1 _ ih
  · rw [hs, hs]
    exact Quotient.eq (r := r)

/-- What the sum does to elements that are reached by `m` and by `n` steps. -/
theorem IsSum.steps {a : W → W → W} (ha : IsSum e s a) (m n : ℕ) :
    a (s^[m] e) (s^[n] e) = s^[m + n + 1] e := by
  induction n with
  | zero => rw [iterate_zero_apply, ha.1, Nat.add_zero, iterate_succ_apply']
  | succ n ih =>
    rw [iterate_succ_apply', ha.2, ih, ← iterate_succ_apply' s]
    rfl

/-- What the product does to elements that are reached by `m` and by `n` steps. -/
theorem IsProd.steps {a p : W → W → W} (ha : IsSum e s a) (hp : IsProd e s a p) (m n : ℕ) :
    p (s^[m] e) (s^[n] e) = s^[m * n + m + n] e := by
  induction n with
  | zero => rw [iterate_zero_apply, hp.1]; simp
  | succ n ih =>
    rw [iterate_succ_apply', hp.2, ih, ha.steps]
    exact congrArg (fun k => s^[k] e) (by ring)

/-- The same for the product, counted from `1`. -/
theorem IsProd.steps' {a p : W → W → W} (ha : IsSum e s a) (hp : IsProd e s a p) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) : p (s^[m - 1] e) (s^[n - 1] e) = s^[m * n - 1] e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, Nat.succ_sub_one, hp.steps ha]
  refine congrArg (fun k => s^[k] e) (Nat.eq_sub_of_add_eq ?_)
  simp only [Nat.succ_eq_add_one]
  ring

/-- Assignment `powers-on-a-loop`, part 2: wherever induction holds, exactly one sum satisfies the
lines. -/
theorem sum_exists (h : Counts e s) : ∃! a, IsSum e s a := by
  choose r hr using h.reach
  have wd : ∀ {m n : ℕ}, s^[m] e = s^[n] e → ∀ x, s^[m] x = s^[n] x := by
    intro m n hmn x
    rw [← hr x, ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm m, Nat.add_comm n,
      iterate_add_apply, hmn, ← iterate_add_apply]
  refine ⟨fun x y => s (s^[r y] x), ⟨fun x => ?_, fun x y => ?_⟩, fun b hb => ?_⟩
  · exact congrArg s (wd (n := 0) (hr e) x)
  · refine congrArg s ((wd (n := r y + 1) ?_ x).trans (iterate_succ_apply' s _ x))
    rw [hr, iterate_succ_apply', hr]
  · funext x y
    have := hb.steps (r x) (r y)
    rw [hr, hr] at this
    rw [this, iterate_succ_apply', Nat.add_comm, iterate_add_apply, hr]

/-- Assignment `powers-on-a-loop`, part 2: with the sum, exactly one product satisfies the lines. -/
theorem prod_exists (h : Counts e s) {a : W → W → W} (ha : IsSum e s a) :
    ∃! p, IsProd e s a p := by
  choose r hr using h.reach
  have wd : ∀ {m n : ℕ}, s^[m] e = s^[n] e → ∀ k,
      s^[k * m + k + m] e = s^[k * n + k + n] e := by
    intro m n hmn k
    induction k with
    | zero => simpa using hmn
    | succ k ih =>
      have e1 : ∀ m, (k + 1) * m + (k + 1) + m = (k * m + k + m) + m + 1 := fun m => by ring
      rw [e1, e1, ← ha.steps, ← ha.steps, ih, hmn]
  refine ⟨fun x y => s^[r x * r y + r x + r y] e, ⟨fun x => ?_, fun x y => ?_⟩, fun b hb => ?_⟩
  · refine (wd (n := 0) (hr e) (r x)).trans ?_
    simpa using hr x
  · refine (wd (n := r y + 1) ?_ (r x)).trans ?_
    · rw [hr, iterate_succ_apply', hr]
    · have := ha.steps (r x * r y + r x + r y) (r x)
      rw [hr x] at this
      rw [this]
      exact congrArg (fun k => s^[k] e) (by ring)
  · funext x y
    have := hb.steps ha (r x) (r y)
    rwa [hr, hr] at this

/-- Assignment `powers-on-a-loop`, part 4, with or without a tail: on a tail of `t` elements and a loop
of `c` something satisfies the lines for powers exactly if `k ^ (t + 1 + c)` and `k ^ (t + 1)` leave the
same remainder on division by `c`, for all `k`. -/
theorem pow_exists_iff (h : Counts e s) {t c : ℕ} (hw : TailLoop e s t c) {a p : W → W → W}
    (ha : IsSum e s a) (hp : IsProd e s a p) :
    (∃ q, IsPow e s p q) ↔ ∀ k : ℕ, k ^ (t + 1 + c) ≡ k ^ (t + 1) [MOD c] := by
  obtain ⟨hc, hw⟩ := hw
  constructor
  · rintro ⟨q, hq⟩ k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_pow (by omega), zero_pow (by omega)]
    have st : ∀ n, q (s^[k - 1] e) (s^[n] e) = s^[k ^ (n + 1) - 1] e := by
      intro n
      induction n with
      | zero => rw [iterate_zero_apply, hq.1, zero_add, pow_one]
      | succ n ih =>
        rw [iterate_succ_apply', hq.2, ih, hp.steps' ha (pow_pos hk _) hk, ← pow_succ]
    have e1 : s^[t + c] e = s^[t] e :=
      (hw _ _).2 (Or.inr ⟨by omega, le_rfl, by simp [Nat.ModEq]⟩)
    have e2 := (st (t + c)).symm.trans ((congrArg _ e1).trans (st t))
    have p1 : 0 < k ^ (t + c + 1) := pow_pos hk _
    have p2 : 0 < k ^ (t + 1) := pow_pos hk _
    have e3 : k ^ (t + c + 1) - 1 ≡ k ^ (t + 1) - 1 [MOD c] := by
      rcases (hw _ _).1 e2 with h1 | ⟨-, -, h1⟩
      · rw [h1]
      · exact h1
    have e4 := e3.add_right 1
    rw [Nat.sub_add_cancel p1, Nat.sub_add_cancel p2] at e4
    rwa [show t + 1 + c = t + c + 1 by omega]
  · intro H
    choose r hr using h.reach
    have per : ∀ k n j, t ≤ n → k ^ (n + 1 + c * j) ≡ k ^ (n + 1) [MOD c] := by
      intro k n j hn
      induction j with
      | zero => rfl
      | succ j ih =>
        refine Nat.ModEq.trans ?_ ih
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
        have := (H k).mul_right (k ^ (i + c * j))
        rw [← pow_add, ← pow_add] at this
        convert this using 2 <;> ring
    have big : ∀ k n, 2 ≤ k → t ≤ n → t ≤ k ^ (n + 1) - 1 := by
      intro k n hk hn
      have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (n + 1) ≤ k ^ (n + 1) := Nat.pow_le_pow_left hk _
      omega
    have wd1 : ∀ {m n : ℕ}, m ≤ n → s^[m] e = s^[n] e → ∀ k, 0 < k →
        s^[k ^ (m + 1) - 1] e = s^[k ^ (n + 1) - 1] e := by
      intro m n hle hmn k hk
      rcases (hw _ _).1 hmn with rfl | ⟨h1, h2, h3⟩
      · rfl
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · simp
      refine (hw _ _).2 (Or.inr ⟨big k m hk2 h1, big k n hk2 h2, ?_⟩)
      obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 h3
      have h4 := per k m j h1
      rw [show m + 1 + c * j = n + 1 by omega] at h4
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel (pow_pos hk _), Nat.sub_add_cancel (pow_pos hk _)]
      exact h4.symm
    have wd : ∀ {m n : ℕ}, s^[m] e = s^[n] e → ∀ k, 0 < k →
        s^[k ^ (m + 1) - 1] e = s^[k ^ (n + 1) - 1] e := by
      intro m n hmn k hk
      rcases le_total m n with hle | hle
      · exact wd1 hle hmn k hk
      · exact (wd1 hle hmn.symm k hk).symm
    refine ⟨fun x y => s^[(r x + 1) ^ (r y + 1) - 1] e, fun x => ?_, fun x y => ?_⟩
    · refine (wd (n := 0) (hr e) _ (Nat.succ_pos _)).trans ?_
      simpa using hr x
    · refine (wd (n := r y + 1) ?_ _ (Nat.succ_pos _)).trans ?_
      · rw [hr, iterate_succ_apply', hr]
      · have := hp.steps' ha (pow_pos (Nat.succ_pos (r x)) (r y + 1)) (Nat.succ_pos (r x))
        rw [Nat.succ_sub_one, hr x] at this
        exact (this.trans (by rw [← pow_succ])).symm

/-- The property of the length: `k ^ (c + 1)` and `k` always leave the same remainder exactly if no
square divides `c` and `p - 1` divides `c` for each prime `p` that divides `c`. -/
theorem loop_iff_primes {c : ℕ} (hc : 0 < c) : (∀ k : ℕ, k ^ (c + 1) ≡ k [MOD c]) ↔
    Squarefree c ∧ ∀ p, p.Prime → p ∣ c → p - 1 ∣ c := by
  constructor
  · refine fun H => ⟨fun d hd => ?_, fun p hp hpc => ?_⟩
    · have h1 : d * d ∣ d ^ (c + 1) := by
        rw [← pow_two]
        exact pow_dvd_pow d (by omega)
      have h2 : d * d ∣ d := ((H d).dvd_iff hd).1 h1
      have h3 : 0 < d := Nat.pos_of_ne_zero fun h => by
        subst h
        simp at hd
        omega
      have := Nat.le_of_dvd h3 h2
      exact Nat.isUnit_iff.2 (by nlinarith)
    · have := Fact.mk hp
      have h1 := (FiniteField.forall_pow_eq_one_iff (ZMod p) c).1 fun x => by
        have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((H (x : ZMod p).val).of_dvd hpc)
        rw [Nat.cast_pow, ZMod.natCast_zmod_val, pow_succ] at h2
        exact Units.ext (by simpa using h2)
      rwa [ZMod.card] at h1
  · rintro ⟨h1, h2⟩ k
    refine ((Nat.modEq_iff_dvd' (Nat.le_self_pow (by omega) k)).2 ?_).symm
    refine (Nat.prod_primeFactors_of_squarefree h1).symm.dvd.trans ?_
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have := Fact.mk pp
    refine (Nat.modEq_iff_dvd' (Nat.le_self_pow (by omega) k)).1
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)
    obtain ⟨j, hj⟩ := h2 p pp (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.cast_pow, pow_succ]
    by_cases hk : (k : ZMod p) = 0
    · simp [hk]
    · rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one hk, one_pow, one_mul]

/-- The lengths with this property are `1`, `2`, `6`, `42` and `1806`, and there are no others at all. -/
theorem primes_iff_list {c : ℕ} (hc : 0 < c) :
    (Squarefree c ∧ ∀ p, p.Prime → p ∣ c → p - 1 ∣ c) ↔ c ∈ ({1, 2, 6, 42, 1806} : Finset ℕ) := by
  have divs : (1806 : ℕ).divisors =
      {1, 2, 3, 6, 7, 14, 21, 42, 43, 86, 129, 258, 301, 602, 903, 1806} := by decide +kernel
  have p43 : Nat.Prime 43 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have fac : (1806 : ℕ).primeFactors = {2, 3, 7, 43} := by
    rw [show 1806 = 2 * (3 * (7 * 43)) by norm_num, Nat.primeFactors_mul (by simp) (by simp),
      Nat.primeFactors_mul (by simp) (by simp), Nat.primeFactors_mul (by simp) (by simp),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, p7.primeFactors, p43.primeFactors]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    have small : ∀ d, Squarefree d → (∀ p, p.Prime → p ∣ d → p ∣ 1806) → d ∣ 1806 := by
      intro d hd H
      rw [← Nat.prod_primeFactors_of_squarefree hd]
      exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
        fun p hp => H p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have all : ∀ p, p.Prime → p ∣ c → p ∣ 1806 := by
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        intro pp hpc
        have h3 := h2 p pp hpc
        have h4 : p - 1 ∣ 1806 := small _ (h1.squarefree_of_dvd h3) fun q hq hqp =>
          ih q (by have := Nat.le_of_dvd (by have := pp.two_le; omega) hqp
                   have := pp.two_le
                   omega) hq (hqp.trans h3)
        have h5 : p - 1 ∈ (1806 : ℕ).divisors := Nat.mem_divisors.2 ⟨h4, by norm_num⟩
        rw [divs] at h5
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := pp.two_le; omega⟩
        rw [Nat.add_sub_cancel] at h5
        clear ih h1 h2 h3 h4 hpc
        simp only [Finset.mem_insert, Finset.mem_singleton] at h5
        rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> first | decide | (exfalso; revert pp; norm_num)
    have h6 : c ∈ (1806 : ℕ).divisors := Nat.mem_divisors.2 ⟨small c h1 all, by norm_num⟩
    rw [divs] at h6
    have h7 := h2 3 Nat.prime_three
    have h8 := h2 7 p7
    have h9 := h2 43 p43
    clear h1 h2 all small
    simp only [Finset.mem_insert, Finset.mem_singleton] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> revert h7 h8 h9 <;> decide
  · intro h
    have h0 : c ∣ 1806 := by
      clear hc
      revert c
      decide
    refine ⟨Squarefree.squarefree_of_dvd h0 ?_, fun p pp hpc => ?_⟩
    · rw [show 1806 = 2 * 3 * 7 * 43 by norm_num]
      refine (Nat.squarefree_mul (by norm_num)).2 ⟨(Nat.squarefree_mul (by norm_num)).2
        ⟨(Nat.squarefree_mul (by norm_num)).2 ⟨Nat.prime_two.prime.squarefree,
          Nat.prime_three.prime.squarefree⟩, p7.prime.squarefree⟩, p43.prime.squarefree⟩
    · have hp : p ∈ (1806 : ℕ).primeFactors := Nat.mem_primeFactors.2 ⟨pp, hpc.trans h0, by norm_num⟩
      rw [fac] at hp
      clear pp h0 hc
      revert hpc
      revert p
      revert c
      decide

/-- Assignment `powers-on-a-loop`, parts 3 and 4, and the note: on a loop with `c` elements and no tail
something satisfies the lines for powers exactly if `c` is `1`, `2`, `6`, `42` or `1806`; and exactly if
no square divides `c` and `p - 1` divides `c` for each prime `p` that divides `c`. -/
theorem loop_powers (h : Counts e s) {c : ℕ} (hw : TailLoop e s 0 c) {a p : W → W → W}
    (ha : IsSum e s a) (hp : IsProd e s a p) :
    ((∃ q, IsPow e s p q) ↔ Squarefree c ∧ ∀ p, p.Prime → p ∣ c → p - 1 ∣ c) ∧
    ((∃ q, IsPow e s p q) ↔ c = 1 ∨ c = 2 ∨ c = 6 ∨ c = 42 ∨ c = 1806) := by
  have h1 : (∃ q, IsPow e s p q) ↔ Squarefree c ∧ ∀ p, p.Prime → p ∣ c → p - 1 ∣ c := by
    rw [pow_exists_iff h hw ha hp, ← loop_iff_primes hw.1]
    refine forall_congr' fun k => ?_
    rw [Nat.zero_add, pow_one, Nat.add_comm]
  exact ⟨h1, h1.trans ((primes_iff_list hw.1).trans (by simp))⟩

/-- The same for the remainders on division by `c ≥ 1`, which are a loop without a tail and with the
usual sum and product: powers with exponents that are remainders exist exactly if `x ^ (c + 1) = x` for
every `x`, that is, for `c = 1, 2, 6, 42, 1806`. In particular they do not exist for `c = 3`, and there
is no further `c` up to `100`. -/
theorem zmod_powers {c : ℕ} (hc : 0 < c) :
    Counts (1 : ZMod c) (· + 1) ∧ TailLoop (1 : ZMod c) (· + 1) 0 c ∧
    IsSum (1 : ZMod c) (· + 1) (· + ·) ∧ IsProd (1 : ZMod c) (· + 1) (· + ·) (· * ·) ∧
    ((∃ q : ZMod c → ZMod c → ZMod c, (∀ x, q x 1 = x) ∧ ∀ x y, q x (y + 1) = q x y * x) ↔
      ∀ x : ZMod c, x ^ (c + 1) = x) ∧
    ((∀ x : ZMod c, x ^ (c + 1) = x) ↔ c = 1 ∨ c = 2 ∨ c = 6 ∨ c = 42 ∨ c = 1806) := by
  have : NeZero c := ⟨hc.ne'⟩
  have st : ∀ n : ℕ, (· + 1)^[n] (1 : ZMod c) = ((n + 1 : ℕ) : ZMod c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih]; push_cast; ring
  have h1 : Counts (1 : ZMod c) (· + 1) := by
    intro A h0 hs x
    have h2 : ∀ n : ℕ, ((n + 1 : ℕ) : ZMod c) ∈ A := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih => simpa using hs _ ih
    have h3 := h2 (x - 1).val
    rwa [Nat.cast_succ, ZMod.natCast_zmod_val, sub_add_cancel] at h3
  have h2 : TailLoop (1 : ZMod c) (· + 1) 0 c := by
    refine ⟨hc, fun m n => ?_⟩
    rw [st, st, ZMod.natCast_eq_natCast_iff]
    constructor
    · exact fun h => Or.inr ⟨Nat.zero_le _, Nat.zero_le _, Nat.ModEq.add_right_cancel' 1 h⟩
    · rintro (rfl | ⟨-, -, h⟩)
      · rfl
      · exact h.add_right 1
  have h3 : IsSum (1 : ZMod c) (· + 1) (· + ·) := ⟨fun _ => rfl, fun x y => (add_assoc x y 1).symm⟩
  have h4 : IsProd (1 : ZMod c) (· + 1) (· + ·) (· * ·) := ⟨mul_one, fun x y => mul_add_one x y⟩
  have h5 : (∀ x : ZMod c, x ^ (c + 1) = x) ↔ ∀ k : ℕ, k ^ (c + 1) ≡ k [MOD c] := by
    constructor
    · intro H k
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [Nat.cast_pow, H])
    · intro H x
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (H x.val)
      rwa [Nat.cast_pow, ZMod.natCast_zmod_val] at this
  have h6 := loop_powers h1 h2 h3 h4
  have h7 := h5.trans (loop_iff_primes hc)
  exact ⟨h1, h2, h3, h4, h6.1.trans h7.symm, h7.trans (h6.1.symm.trans h6.2)⟩

/-- Assignment `powers-on-a-loop`, end of part 4: a tail changes the answer. On a loop with `4` elements
there are no powers, but with a tail of one element before it there are. A tail does not always help:
with a loop of `3` elements there are no powers, whatever the tail. -/
theorem tail_powers (h : Counts e s) {t c : ℕ} (hw : TailLoop e s t c) {a p : W → W → W}
    (ha : IsSum e s a) (hp : IsProd e s a p) :
    (t = 0 → c = 4 → ¬ ∃ q, IsPow e s p q) ∧ (t = 1 → c = 4 → ∃ q, IsPow e s p q) ∧
    (c = 3 → ¬ ∃ q, IsPow e s p q) := by
  rw [pow_exists_iff h hw ha hp]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl H
    exact absurd (H 2) (by decide)
  · rintro rfl rfl k
    have h1 : ∀ x : ZMod 4, x ^ (1 + 1 + 4) = x ^ (1 + 1) := by decide
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [Nat.cast_pow, Nat.cast_pow, h1])
  · rintro rfl H
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (H 2)
    have h2 : ((2 : ℕ) : ZMod 3) = -1 := by decide
    rw [Nat.cast_pow, Nat.cast_pow, h2, pow_add] at h1
    rcases neg_one_pow_eq_or (ZMod 3) (t + 1) with h3 | h3 <;> rw [h3] at h1 <;>
      exact absurd h1 (by decide)

end Loop

/-! ### Can one write all integers without a minus sign? -/

section NoMinus

/-- The sum of the powers of `-2` with exponents in `s`; the empty sum is `0`. -/
def value (s : Finset ℕ) : ℤ := ∑ i ∈ s, (-2) ^ i

/-- If all exponents are moved up by one, the sum is multiplied by `-2`. -/
theorem value_shift (s : Finset ℕ) : value (s.map (addRightEmbedding 1)) = -2 * value s := by
  simp only [value, Finset.sum_map, addRightEmbedding_apply, pow_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- After the move the exponent `0` is free. -/
theorem zero_notMem_shift (s : Finset ℕ) : 0 ∉ s.map (addRightEmbedding 1) := by simp

/-- What makes the proof end: `n` is `0` or `1` more than `-2 m`, and `|3 m - 1| < |3 n - 1|` unless
`n = 0`. The size `|n|` itself would not do, since `-1` leads to `1`. -/
theorem step_down (n : ℤ) (hn : n ≠ 0) : ∃ m : ℤ, (n = -2 * m ∨ n = -2 * m + 1) ∧
    (3 * m - 1).natAbs < (3 * n - 1).natAbs := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ⟨-k, Or.inl (by ring), by omega⟩
  · exact ⟨-k, Or.inr (by ring), by omega⟩

/-- For `n = -1` the next number is `1`, and this is not nearer to `0`. -/
theorem size_does_not_fall (m : ℤ) (h : (-1 : ℤ) = -2 * m ∨ (-1 : ℤ) = -2 * m + 1) :
    m = 1 ∧ m.natAbs = (-1 : ℤ).natAbs := by omega

/-- Every integer has a name. -/
theorem value_exists (n : ℤ) : ∃ s, value s = n := by
  induction h : (3 * n - 1).natAbs using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    subst h
    by_cases hn : n = 0
    · exact ⟨∅, by simp [value, hn]⟩
    · obtain ⟨m, h1, h2⟩ := step_down n hn
      obtain ⟨s, rfl⟩ := ih _ h2 m rfl
      rcases h1 with h1 | h1
      · exact ⟨_, (value_shift s).trans h1.symm⟩
      · refine ⟨insert 0 (s.map (addRightEmbedding 1)), ?_⟩
        rw [value, Finset.sum_insert (zero_notMem_shift s), pow_zero, h1, ← value_shift, value,
          add_comm]

/-- The powers of `2` below `2 ^ m` are together smaller than `2 ^ m`. -/
theorem sum_two_pow (m : ℕ) : ∑ i ∈ Finset.range m, (2 : ℤ) ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Assignment `no-minus-sign`, part 2, which of two numbers is larger: look at the largest exponent `m`
that occurs in one of the names and not in the other. If `(-2) ^ m` is positive, the number whose name
has it is larger, and if it is negative, the other one. -/
theorem compare {s t : Finset ℕ} {m : ℕ} (hs : m ∈ s) (ht : m ∉ t)
    (h : ∀ i, m < i → (i ∈ s ↔ i ∈ t)) : (value t < value s ↔ 0 < (-2 : ℤ) ^ m) ∧
      (value s < value t ↔ (-2 : ℤ) ^ m < 0) := by
  have split : ∀ u : Finset ℕ, value u =
      value (u.filter (· < m)) + value (u.filter (¬ · < m)) := fun u =>
    (Finset.sum_filter_add_sum_filter_not u _ _).symm
  have top : s.filter (¬ · < m) = insert m (t.filter (¬ · < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    rcases lt_trichotomy i m with hi | rfl | hi
    · simp [hi, hi.ne]
    · simp [hs]
    · simp [h i hi, hi.ne', hi.le]
  have e1 : value (s.filter (¬ · < m)) = (-2) ^ m + value (t.filter (¬ · < m)) := by
    rw [top, value, Finset.sum_insert (by simp [ht])]
    rfl
  -- the parts below `m`, without the exponents that both have
  have cancel : value (s.filter (· < m)) - value (t.filter (· < m)) =
      value ((s \ t).filter (· < m)) - value ((t \ s).filter (· < m)) := by
    have aux : ∀ u v : Finset ℕ, value (u.filter (· < m)) =
        value ((u \ v).filter (· < m)) + value ((u ∩ v).filter (· < m)) := by
      intro u v
      simp only [value, Finset.sum_filter]
      rw [add_comm, Finset.sum_inter_add_sum_sdiff]
    rw [aux s t, aux t s, Finset.inter_comm t s]
    ring
  have small : |value ((s \ t).filter (· < m)) - value ((t \ s).filter (· < m))| < 2 ^ m := by
    have h1 : |value ((s \ t).filter (· < m)) - value ((t \ s).filter (· < m))| ≤
        ∑ i ∈ (s \ t ∪ t \ s).filter (· < m), (2 : ℤ) ^ i := by
      rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
        (Finset.disjoint_left.2 fun i hi hj => (Finset.mem_sdiff.1 hj).2 (Finset.mem_sdiff.1 hi).1))]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun i _ => by simp [abs_pow])
    have h2 : ∑ i ∈ (s \ t ∪ t \ s).filter (· < m), (2 : ℤ) ^ i ≤
        ∑ i ∈ Finset.range m, (2 : ℤ) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) fun _ _ _ => by positivity
    have h3 := sum_two_pow m
    omega
  have key : value s - value t = (-2) ^ m +
      (value ((s \ t).filter (· < m)) - value ((t \ s).filter (· < m))) := by
    rw [← cancel, split s, split t, e1]
    ring
  rw [abs_lt] at small
  rcases Nat.even_or_odd m with hm | hm
  · have hp : (-2 : ℤ) ^ m = 2 ^ m := hm.neg_pow 2
    have : (0 : ℤ) < 2 ^ m := by positivity
    rw [hp] at key ⊢
    constructor <;> constructor <;> intro <;> omega
  · have hp : (-2 : ℤ) ^ m = -2 ^ m := hm.neg_pow 2
    have : (0 : ℤ) < 2 ^ m := by positivity
    rw [hp] at key ⊢
    constructor <;> constructor <;> intro <;> omega

/-- Two sets of exponents with the same sum are equal: at the largest exponent where they differ one sum
is larger. -/
theorem value_injective : Injective value := by
  intro s t h
  by_contra hne
  have hd : (symmDiff s t).Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 =>
    hne (symmDiff_eq_bot.1 h0)
  obtain ⟨m, hm, hmax⟩ := (symmDiff s t).exists_max_image id hd
  have same : ∀ i, m < i → (i ∈ s ↔ i ∈ t) := by
    intro i hi
    by_contra hn
    have : i ∈ symmDiff s t := by rw [Finset.mem_symmDiff]; tauto
    exact absurd (hmax i this) (not_le.2 hi)
  have pos : (-2 : ℤ) ^ m < 0 ∨ 0 < (-2 : ℤ) ^ m := lt_or_gt_of_ne (pow_ne_zero m (by norm_num))
  rcases Finset.mem_symmDiff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := compare h1 h2 same
    omega
  · have := compare h1 h2 fun i hi => (same i hi).symm
    omega

/-- Assignment `no-minus-sign`, part 1: every integer is a sum of different powers of `-2` in exactly one
way. For `0` this is the empty sum. -/
theorem no_minus_sign (n : ℤ) : ∃! s : Finset ℕ, ∑ i ∈ s, (-2 : ℤ) ^ i = n := by
  obtain ⟨s, hs⟩ := value_exists n
  exact ⟨s, hs, fun t ht => value_injective (ht.trans hs.symm)⟩

/-- Assignment `no-minus-sign`, the rule of the note: a number that is not `0` is positive exactly if the
power with the largest exponent that is used is positive, that is, if this exponent is even. -/
theorem positive_iff (s : Finset ℕ) (hs : s.Nonempty) :
    (0 < ∑ i ∈ s, (-2 : ℤ) ^ i ↔ 0 < (-2 : ℤ) ^ s.max' hs) ∧
      (0 < (-2 : ℤ) ^ s.max' hs ↔ Even (s.max' hs)) := by
  refine ⟨?_, ?_⟩
  · have := (compare (t := ∅) (s.max'_mem hs) (Finset.notMem_empty _) fun i hi =>
      iff_of_false (fun h => absurd (s.le_max' i h) (not_le.2 hi)) (Finset.notMem_empty _)).1
    simpa [value] using this
  · rcases Nat.even_or_odd (s.max' hs) with h | h
    · exact iff_of_true (h.pow_pos (by norm_num)) h
    · exact iff_of_false (not_lt.2 (h.pow_neg (by norm_num)).le) (Nat.not_even_iff_odd.2 h)

/-- Assignment `no-minus-sign`, the note. The two examples, with the exponents. The last two lines show
that "largest power" must mean the largest exponent: `-1 = -2 + 1` is negative, and the largest of the
two numbers `-2` and `1` is positive. -/
theorem examples :
    (-10 : ℤ) = -8 - 2 ∧ ∑ i ∈ ({1, 3} : Finset ℕ), (-2 : ℤ) ^ i = -10 ∧
    (10 : ℤ) = 16 - 8 + 4 - 2 ∧ ∑ i ∈ ({1, 2, 3, 4} : Finset ℕ), (-2 : ℤ) ^ i = 10 ∧
    ∑ i ∈ ({0, 1} : Finset ℕ), (-2 : ℤ) ^ i = -1 ∧ (-2 : ℤ) ^ 1 < (-2) ^ 0 ∧ 0 < (-2 : ℤ) ^ 0 := by
  decide

end NoMinus

/-! ### A page for the second book

The fractions may be the elements of any ordered field `K`; the book has `K = ℚ`. -/

section Cuts

open scoped Pointwise

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A real number of the second book. -/
structure IsCut (L : Set K) : Prop where
  nonempty : L.Nonempty
  notAll : ∃ r, r ∉ L
  down : ∀ r ∈ L, ∀ s, s < r → s ∈ L
  noMax : ∀ r ∈ L, ∃ s ∈ L, r < s

omit [Field K] [IsStrictOrderedRing K] in
/-- What lies in `L` is smaller than what does not. -/
theorem IsCut.lt {L : Set K} (h : IsCut L) {r u : K} (hr : r ∈ L) (hu : u ∉ L) : r < u := by
  rcases lt_trichotomy r u with h1 | rfl | h1
  · exact h1
  · exact absurd hr hu
  · exact absurd (h.down r hr u h1) hu

/-- All fractions below `q` form a real number; `Set.Iio q` is the set of all `r < q`. -/
theorem isCut_below (q : K) : IsCut (Set.Iio q) :=
  ⟨⟨q - 1, sub_one_lt q⟩, ⟨q, lt_irrefl q⟩, fun _ hr _ hs => lt_trans hs hr,
    fun _ hr => (exists_between hr).imp fun _ h => ⟨h.2, h.1⟩⟩

/-- Assignment `second-book`, part 1: `L + M`, the set of all `r + s` with `r` in `L` and `s` in `M`, is
a real number of the book. -/
theorem IsCut.add {L M : Set K} (hL : IsCut L) (hM : IsCut M) : IsCut (L + M) := by
  obtain ⟨u, hu⟩ := hL.notAll
  obtain ⟨v, hv⟩ := hM.notAll
  refine ⟨hL.nonempty.add hM.nonempty, ⟨u + v, ?_⟩, ?_, ?_⟩
  · rintro ⟨r, hr, s, hs, h⟩
    exact absurd h (add_lt_add (hL.lt hr hu) (hM.lt hs hv)).ne
  · rintro _ ⟨r, hr, s, hs, rfl⟩ x hx
    have hx : x < r + s := hx
    exact ⟨r, hr, x - r, hM.down s hs _ (by linarith), by simp⟩
  · rintro _ ⟨r, hr, s, hs, rfl⟩
    obtain ⟨r', h1, h2⟩ := hL.noMax r hr
    exact ⟨r' + s, ⟨r', h1, s, hs, rfl⟩, add_lt_add_left h2 s⟩

/-- Assignment `second-book`, part 1: the laws for sums. The number `0` is the set of all negative
fractions. -/
theorem add_laws {L M N : Set K} (hL : IsCut L) :
    L + M = M + L ∧ L + M + N = L + (M + N) ∧ L + Set.Iio 0 = L := by
  refine ⟨add_comm L M, add_assoc L M N, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨r, hr, s, hs, rfl⟩
    have hs : s < 0 := hs
    exact hL.down r hr _ (add_lt_of_neg_right r hs)
  · obtain ⟨y, hy, h⟩ := hL.noMax x hx
    exact ⟨y, hy, x - y, sub_neg.2 h, by simp⟩

/-- The first attempt at `-L`: all `-r` with `r` not in `L`. -/
def attempt (L : Set K) : Set K := {x | ∃ r, r ∉ L ∧ x = -r}

/-- The mended `-L`: all `-r` for which something smaller than `r` is not in `L` either. -/
def minus (L : Set K) : Set K := {x | ∃ r, (∃ s, s < r ∧ s ∉ L) ∧ x = -r}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `x` is in the first attempt exactly if `-x` is not in `L`. -/
theorem mem_attempt {L : Set K} {x : K} : x ∈ attempt L ↔ -x ∉ L :=
  ⟨fun ⟨r, h, e⟩ => by rwa [e, neg_neg], fun h => ⟨-x, h, (neg_neg x).symm⟩⟩

omit [IsStrictOrderedRing K] in
/-- `x` is in the mended `-L` exactly if something smaller than `-x` is not in `L`. -/
theorem mem_minus {L : Set K} {x : K} : x ∈ minus L ↔ ∃ s, s < -x ∧ s ∉ L :=
  ⟨fun ⟨r, h, e⟩ => by rwa [e, neg_neg], fun h => ⟨-x, h, (neg_neg x).symm⟩⟩

/-- Assignment `second-book`, part 2: `minus L` is a real number of the book. -/
theorem IsCut.minus {L : Set K} (h : IsCut L) : IsCut (minus L) := by
  obtain ⟨u, hu⟩ := h.notAll
  obtain ⟨l, hl⟩ := h.nonempty
  refine ⟨⟨-(u + 1), mem_minus.2 ⟨u, by simp, hu⟩⟩, ⟨-l, fun hx => ?_⟩, fun x hx y hy => ?_,
    fun x hx => ?_⟩
  · obtain ⟨s, h1, h2⟩ := mem_minus.1 hx
    rw [neg_neg] at h1
    exact h2 (h.down l hl s h1)
  · obtain ⟨s, h1, h2⟩ := mem_minus.1 hx
    exact mem_minus.2 ⟨s, h1.trans (neg_lt_neg hy), h2⟩
  · obtain ⟨s, h1, h2⟩ := mem_minus.1 hx
    obtain ⟨z, h3, h4⟩ := exists_between h1
    exact ⟨-z, mem_minus.2 ⟨s, by rwa [neg_neg], h2⟩, lt_neg_of_lt_neg h4⟩

/-- Assignment `second-book`, part 2 and the note: the first attempt has a largest member exactly if `L`
consists of all fractions below some fraction. This is the only way in which it fails: it is a real number
of the book exactly for the other `L`. The mended `-L` is the first attempt without its largest member, if
it has one. -/
theorem attempt_fails_iff {L : Set K} (h : IsCut L) :
    ((∃ m, IsGreatest (attempt L) m) ↔ ∃ q, L = Set.Iio q) ∧
    (IsCut (attempt L) ↔ ¬ ∃ q, L = Set.Iio q) ∧
    minus L = {x ∈ attempt L | ¬ IsGreatest (attempt L) x} := by
  have h1 : (∃ m, IsGreatest (attempt L) m) ↔ ∃ q, L = Set.Iio q := by
    constructor
    · rintro ⟨m, hm, hmax⟩
      refine ⟨-m, Set.ext fun x => ⟨fun hx => h.lt hx (mem_attempt.1 hm), fun hx => ?_⟩⟩
      by_contra hn
      have h2 : -x ≤ m := hmax (mem_attempt.2 (by rwa [neg_neg]))
      have hx : x < -m := hx
      linarith
    · rintro ⟨q, rfl⟩
      refine ⟨-q, mem_attempt.2 (by simp), fun x hx => ?_⟩
      have := mem_attempt.1 hx
      simp only [Set.mem_Iio, not_lt] at this
      linarith
  have h2 : minus L = {x ∈ attempt L | ¬ IsGreatest (attempt L) x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, h3, h4⟩ := mem_minus.1 hx
      refine ⟨mem_attempt.2 fun h5 => h4 (h.down _ h5 s h3), fun h5 => ?_⟩
      have : -s ≤ x := h5.2 (mem_attempt.2 (by rwa [neg_neg]))
      linarith
    · rintro ⟨h3, h4⟩
      have h5 : ∃ z ∈ attempt L, x < z := by
        by_contra hn
        push Not at hn
        exact h4 ⟨h3, hn⟩
      obtain ⟨z, hz, h6⟩ := h5
      exact mem_minus.2 ⟨-z, neg_lt_neg h6, mem_attempt.1 hz⟩
  refine ⟨h1, ?_, h2⟩
  rw [← h1]
  constructor
  · rintro h3 ⟨m, hm, hmax⟩
    obtain ⟨z, hz, h4⟩ := h3.noMax m hm
    exact absurd (hmax hz) (not_le.2 h4)
  · intro hn
    have h3 : minus L = attempt L := by
      rw [h2]
      exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, fun h4 => hn ⟨x, h4⟩⟩⟩
    exact h3 ▸ h.minus

/-- Assignment `second-book`, part 2: if no fraction is above all natural numbers, then
`L + (-L) = 0`. -/
theorem add_minus [Archimedean K] {L : Set K} (h : IsCut L) : L + minus L = Set.Iio 0 := by
  classical
  ext y
  constructor
  · rintro ⟨r, hr, x, hx, rfl⟩
    obtain ⟨s, h1, h2⟩ := mem_minus.1 hx
    have := h.lt hr h2
    change r + x < 0
    linarith
  · intro hy
    have hy : y < 0 := hy
    obtain ⟨l, hl⟩ := h.nonempty
    obtain ⟨u, hu⟩ := h.notAll
    have hd : 0 < -y / 2 := by linarith
    -- steps of length `-y / 2` from `l` leave `L`; take the first one that does
    have ex : ∃ n : ℕ, l + n * (-y / 2) ∉ L := by
      obtain ⟨n, hn⟩ := Archimedean.arch (u - l) hd
      rw [nsmul_eq_mul] at hn
      exact ⟨n, fun h1 => by have := h.lt h1 hu; linarith⟩
    obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have := Nat.find_spec ex
      rw [h0] at this
      simp [hl] at this
    have h1 : l + n * (-y / 2) ∈ L := not_not.1 (Nat.find_min ex (by omega))
    have h2 := Nat.find_spec ex
    rw [hn, Nat.cast_succ] at h2
    exact ⟨_, h1, y - (l + n * (-y / 2)), mem_minus.2 ⟨_, by linarith, h2⟩, by simp⟩

/-- Assignment `second-book`, part 2, for the book itself: each `L` has a `-L`, and only one. -/
theorem second_book {L : Set ℚ} (h : IsCut L) :
    IsCut (minus L) ∧ L + minus L = Set.Iio 0 ∧ ∀ M, IsCut M → L + M = Set.Iio 0 → M = minus L := by
  refine ⟨h.minus, add_minus h, fun M hM e => ?_⟩
  calc M = M + Set.Iio 0 := ((add_laws (M := M) (N := M) hM).2.2).symm
    _ = M + L + minus L := by rw [add_assoc, add_minus h]
    _ = minus L + Set.Iio 0 := by rw [add_comm M L, e, add_comm]
    _ = minus L := (add_laws (M := M) (N := M) h.minus).2.2

/-- Assignment `second-book`, part 2, "you will need a property of the fractions": each `L` has some `M`
with `L + M = 0` exactly if no element of the ordered field is above all natural numbers. -/
theorem minus_needs_archimedean :
    (∀ L : Set K, IsCut L → ∃ M, IsCut M ∧ L + M = Set.Iio 0) ↔ ∀ x : K, ∃ n : ℕ, x < n := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    obtain ⟨w, hw⟩ := hn
    have hL : IsCut {x : K | ∃ n : ℕ, x < n} :=
      ⟨⟨0, 1, by simp⟩, ⟨w, fun ⟨n, h⟩ => absurd (hw n) (not_le.2 h)⟩,
        fun r ⟨n, h⟩ s hs => ⟨n, hs.trans h⟩,
        fun r ⟨n, h⟩ => ⟨r + 1, ⟨n + 1, by push_cast; linarith⟩, lt_add_one r⟩⟩
    obtain ⟨M, -, e⟩ := H _ hL
    have h1 : (-1 : K) ∈ Set.Iio (0 : K) := by simp
    rw [← e] at h1
    obtain ⟨l, ⟨n, hl⟩, m, hm, h2⟩ := h1
    have h2 : l + m = -1 := h2
    have h3 : l + 1 + m ∈ {x : K | ∃ n : ℕ, x < n} + M :=
      ⟨l + 1, ⟨n + 1, by push_cast; linarith⟩, m, hm, rfl⟩
    rw [e] at h3
    have h3 : l + 1 + m < 0 := h3
    linarith
  · intro H L hL
    have : Archimedean K := archimedean_iff_nat_lt.2 H
    exact ⟨minus L, hL.minus, add_minus hL⟩

end Cuts

end Arche.Drills.Claims.Numbers
