import Arche.Lessons.Next.N1Shape.Minimal
import Arche.Lessons.Next.N1Shape.CurvesMeet

/-! # Two copies of the primes, joined at `5` -/

namespace Arche.Lessons.Next.N1Shape.TwoLines
open Polynomial

/-- The ring of the pairs `(a, b)` of integers with `a ≡ b` modulo `5`. -/
def R : Subring (ℤ × ℤ) where
  carrier := {x | (5 : ℤ) ∣ x.1 - x.2}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    have := dvd_add hx hy
    simpa [add_sub_add_comm] using this
  neg_mem' := by
    intro x hx
    have := (dvd_neg (α := ℤ)).mpr hx
    simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using this
  mul_mem' := by
    intro x y hx hy
    have := dvd_add (Dvd.dvd.mul_right hx y.1) (Dvd.dvd.mul_left hy x.2)
    have e : (x * y).1 - (x * y).2 = (x.1 - x.2) * y.1 + x.2 * (y.1 - y.2) := by
      simp only [Prod.fst_mul, Prod.snd_mul]; ring
    change (5 : ℤ) ∣ _
    rwa [e]

/-- The two projections onto `ℤ`. -/
def fst : R →+* ℤ := (RingHom.fst ℤ ℤ).comp R.subtype
def snd : R →+* ℤ := (RingHom.snd ℤ ℤ).comp R.subtype

/-- The pair `(a, b)` as an element of `R`. -/
def pair (a b : ℤ) (h : (5 : ℤ) ∣ a - b) : R := ⟨(a, b), h⟩

@[simp] theorem fst_pair (a b : ℤ) (h) : fst (pair a b h) = a := rfl
@[simp] theorem snd_pair (a b : ℤ) (h) : snd (pair a b h) = b := rfl

theorem ext {x y : R} (h1 : fst x = fst y) (h2 : snd x = snd y) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem congr (x : R) : (5 : ℤ) ∣ fst x - snd x := x.2

/-- `P_p = {(a, b) : p ∣ a}` and `Q_p = {(a, b) : p ∣ b}`. -/
def P (p : ℕ) : Ideal R := (Ideal.span {(p : ℤ)}).comap fst
def Q (p : ℕ) : Ideal R := (Ideal.span {(p : ℤ)}).comap snd

theorem mem_P (p : ℕ) (x : R) : x ∈ P p ↔ (p : ℤ) ∣ fst x := by
  rw [P, Ideal.mem_comap, Ideal.mem_span_singleton]

theorem mem_Q (p : ℕ) (x : R) : x ∈ Q p ↔ (p : ℤ) ∣ snd x := by
  rw [Q, Ideal.mem_comap, Ideal.mem_span_singleton]

/-- `(5, 0)` and `(0, 5)`. -/
def u : R := pair 5 0 (by norm_num)
def v : R := pair 0 5 (by norm_num)

theorem u_mul_v : u * v = 0 := ext (by simp [u, v]) (by simp [u, v])

/-- A prime ideal that contains the kernel of a map onto `ℤ` is an inverse image. -/
theorem inverse_image (π : R →+* ℤ) (hπ : Function.Surjective π) (I : Ideal R) (hI : I.IsPrime)
    (hk : RingHom.ker π ≤ I) :
    ∃ p : ℕ, (p = 0 ∨ p.Prime) ∧ I = (Ideal.span {(p : ℤ)}).comap π := by
  have hJ : (I.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ hk
  have e : (I.map π).comap π = I := by
    rw [Ideal.comap_map_of_surjective π hπ, sup_eq_left]; exact hk
  rcases CurvesMeet.primes_int _ hJ with h | ⟨p, hp, h⟩
  · exact ⟨0, Or.inl rfl, by rw [← e, h]; simp⟩
  · exact ⟨p, Or.inr hp, by rw [← h, e]⟩

/-- Step 1. The kernel of the first projection consists of the `(0, 5k) = (0, 5)(k, k)`. -/
theorem ker_fst {I : Ideal R} (h : v ∈ I) : RingHom.ker fst ≤ I := by
  intro x hx
  have hx : fst x = 0 := hx
  obtain ⟨k, hk⟩ := congr x
  have : x = pair (-k) (-k) (by simp) * v :=
    ext (by simp [v, hx]) (by simp only [map_mul, snd_pair, v]; linarith)
  rw [this]
  exact I.mul_mem_left _ h

theorem ker_snd {I : Ideal R} (h : u ∈ I) : RingHom.ker snd ≤ I := by
  intro x hx
  have hx : snd x = 0 := hx
  obtain ⟨k, hk⟩ := congr x
  have : x = pair k k (by simp) * u :=
    ext (by simp only [map_mul, fst_pair, u]; linarith) (by simp [u, hx])
  rw [this]
  exact I.mul_mem_left _ h

theorem prime_span {p : ℕ} (hp : p = 0 ∨ p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime := by
  rcases hp with rfl | hp
  · simpa using Ideal.isPrime_bot (α := ℤ)
  · exact (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)

theorem P_prime {p : ℕ} (hp : p = 0 ∨ p.Prime) : (P p).IsPrime := (prime_span hp).comap _
theorem Q_prime {p : ℕ} (hp : p = 0 ∨ p.Prime) : (Q p).IsPrime := (prime_span hp).comap _

/-- Step 1. These are all prime ideals. -/
theorem all_primes (I : Ideal R) :
    I.IsPrime ↔ ∃ p : ℕ, (p = 0 ∨ p.Prime) ∧ (I = P p ∨ I = Q p) := by
  constructor
  · intro hI
    rcases hI.mem_or_mem (u_mul_v ▸ I.zero_mem : u * v ∈ I) with h | h
    · obtain ⟨p, hp, e⟩ := inverse_image snd (fun n => ⟨pair n n (by simp), rfl⟩) I hI (ker_snd h)
      exact ⟨p, hp, Or.inr e⟩
    · obtain ⟨p, hp, e⟩ := inverse_image fst (fun n => ⟨pair n n (by simp), rfl⟩) I hI (ker_fst h)
      exact ⟨p, hp, Or.inl e⟩
  · rintro ⟨p, hp, rfl | rfl⟩
    exacts [P_prime hp, Q_prime hp]

/-- Step 2. -/
theorem five : P 5 = Q 5 := by
  ext x
  rw [mem_P, mem_Q]
  exact (dvd_iff_dvd_of_dvd_sub (congr x))

theorem dvd_five {p : ℕ} (hp : p = 0 ∨ p.Prime) (h : (p : ℤ) ∣ 5) : p = 5 := by
  have h : p ∣ 5 := by exact_mod_cast h
  rcases hp with rfl | hp
  · simp at h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h

/-- `(0, 5)` lies in `P_p` and in `Q_q` only for `q = 5`, and `(5, 0)` the other way round. -/
theorem P_ne_Q {p q : ℕ} (hp : p = 0 ∨ p.Prime) (hq : q = 0 ∨ q.Prime) (h : P p = Q q) :
    p = 5 ∧ q = 5 := by
  have h1 : u ∈ Q q := (mem_Q q u).mpr (by simp [u])
  have h2 : v ∈ P p := (mem_P p v).mpr (by simp [v])
  rw [← h, mem_P] at h1
  rw [h, mem_Q] at h2
  exact ⟨dvd_five hp h1, dvd_five hq h2⟩

/-- Different `p` give different `P_p`, by the element `(p, p)`. -/
theorem P_injective {p q : ℕ} (h : P p = P q) : p = q := by
  have h1 : pair p p (by simp) ∈ P p := (mem_P _ _).mpr (by simp)
  have h2 : pair q q (by simp) ∈ P q := (mem_P _ _).mpr (by simp)
  rw [h, mem_P, fst_pair] at h1
  rw [← h, mem_P, fst_pair] at h2
  exact Nat.dvd_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)

theorem Q_injective {p q : ℕ} (h : Q p = Q q) : p = q := by
  have h1 : pair p p (by simp) ∈ Q p := (mem_Q _ _).mpr (by simp)
  have h2 : pair q q (by simp) ∈ Q q := (mem_Q _ _).mpr (by simp)
  rw [h, mem_Q, snd_pair] at h1
  rw [← h, mem_Q, snd_pair] at h2
  exact Nat.dvd_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)

theorem mem_P0 (x : R) : x ∈ P 0 ↔ fst x = 0 := by rw [mem_P]; simp
theorem mem_Q0 (x : R) : x ∈ Q 0 ↔ snd x = 0 := by rw [mem_Q]; simp

theorem P0_le (p : ℕ) : P 0 ≤ P p := fun x hx => by
  rw [mem_P, (mem_P0 x).mp hx]; exact dvd_zero _
theorem Q0_le (p : ℕ) : Q 0 ≤ Q p := fun x hx => by
  rw [mem_Q, (mem_Q0 x).mp hx]; exact dvd_zero _

theorem not_P0_le : ¬ P 0 ≤ Q 0 := fun h => by
  have := (mem_Q0 v).mp (h ((mem_P0 v).mpr rfl))
  simp [v] at this
theorem not_Q0_le : ¬ Q 0 ≤ P 0 := fun h => by
  have := (mem_P0 u).mp (h ((mem_Q0 u).mpr rfl))
  simp [u] at this

/-- Step 3. -/
theorem minimal_primes (I : Ideal R) : Minimal.IsMinimalPrime I ↔ I = P 0 ∨ I = Q 0 := by
  constructor
  · rintro ⟨hI, hmin⟩
    obtain ⟨p, -, rfl | rfl⟩ := (all_primes I).mp hI
    · exact Or.inl (hmin _ (P_prime (Or.inl rfl)) (P0_le p)).symm
    · exact Or.inr (hmin _ (Q_prime (Or.inl rfl)) (Q0_le p)).symm
  · rintro (rfl | rfl)
    · refine ⟨P_prime (Or.inl rfl), fun J hJ hle => le_antisymm hle ?_⟩
      obtain ⟨p, -, rfl | rfl⟩ := (all_primes J).mp hJ
      · exact P0_le p
      · exact (not_Q0_le ((Q0_le p).trans hle)).elim
    · refine ⟨Q_prime (Or.inl rfl), fun J hJ hle => le_antisymm hle ?_⟩
      obtain ⟨p, -, rfl | rfl⟩ := (all_primes J).mp hJ
      · exact (not_P0_le ((P0_le p).trans hle)).elim
      · exact Q0_le p

theorem reduced (x : R) (h : IsNilpotent x) : x = 0 :=
  ext ((h.map fst).eq_zero.trans (map_zero fst).symm) ((h.map snd).eq_zero.trans (map_zero snd).symm)

theorem zero_divisors (x : R) : (∃ y : R, y ≠ 0 ∧ x * y = 0) ↔ fst x = 0 ∨ snd x = 0 := by
  rw [(Minimal.minimal.1 R).2.2 reduced x]
  simp only [minimal_primes]
  constructor
  · rintro ⟨_, rfl | rfl, h⟩
    exacts [Or.inl ((mem_P0 x).mp h), Or.inr ((mem_Q0 x).mp h)]
  · rintro (h | h)
    exacts [⟨_, Or.inl rfl, (mem_P0 x).mpr h⟩, ⟨_, Or.inr rfl, (mem_Q0 x).mpr h⟩]

/-- Step 4. -/
theorem idempotents (e : R) (h : e * e = e) : e = 0 ∨ e = 1 := by
  have h1 : fst e = 0 ∨ fst e = 1 := by
    have := congrArg fst h
    rw [map_mul] at this
    exact IsIdempotentElem.iff_eq_zero_or_one.mp this
  have h2 : snd e = 0 ∨ snd e = 1 := by
    have := congrArg snd h
    rw [map_mul] at this
    exact IsIdempotentElem.iff_eq_zero_or_one.mp this
  have h5 := congr e
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h5
  · exact Or.inl (ext h1 h2)
  · norm_num at h5
  · norm_num at h5
  · exact Or.inr (ext h1 h2)

theorem not_product (A B : Type*) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    IsEmpty (R ≃+* A × B) := by
  refine ⟨fun e => ?_⟩
  rcases idempotents (e.symm (1, 0)) (by rw [← map_mul]; simp) with h | h
  · have := e.symm.map_eq_zero_iff.mp h
    exact one_ne_zero (congrArg Prod.fst this)
  · have := e.symm.map_eq_one_iff.mp h
    exact zero_ne_one (congrArg Prod.snd this)

/-- Step 5. The map `f ↦ (f(0), f(5))`. -/
noncomputable def values : ℤ[X] →+* R :=
  ((evalRingHom 0).prod (evalRingHom 5)).codRestrict R fun f => by
    have := sub_dvd_eval_sub 5 0 f
    change (5 : ℤ) ∣ f.eval 0 - f.eval 5
    rw [← dvd_neg, neg_sub]
    simpa using this

theorem fst_values (f : ℤ[X]) : fst (values f) = f.eval 0 := rfl
theorem snd_values (f : ℤ[X]) : snd (values f) = f.eval 5 := rfl

theorem values_surjective : Function.Surjective values := by
  intro x
  obtain ⟨k, hk⟩ := congr x
  refine ⟨C (fst x) + C (-k) * X, ext ?_ ?_⟩
  · rw [fst_values]; simp
  · rw [snd_values]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    linarith

theorem ker_values : RingHom.ker values = Ideal.span {X ^ 2 - 5 * X} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have h0 : f.eval 0 = 0 := by rw [← fst_values, h, map_zero]
    have h5 : f.eval 5 = 0 := by rw [← snd_values, h, map_zero]
    obtain ⟨g, rfl⟩ := X_dvd_iff.mpr (show f.coeff 0 = 0 by rwa [coeff_zero_eq_eval_zero])
    have hg : g.eval 5 = 0 := by simpa using h5
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hg
    exact ⟨q, by rw [show (C 5 : ℤ[X]) = 5 from rfl]; ring⟩
  · rintro ⟨q, rfl⟩
    refine ext ?_ ?_
    · rw [fst_values]; simp
    · rw [snd_values]; simp

/-- `x.ring.spec.two-lines.solution`: all four parts. -/
theorem two_lines :
    ((∀ I : Ideal R, I.IsPrime ↔ ∃ p : ℕ, (p = 0 ∨ p.Prime) ∧ (I = P p ∨ I = Q p)) ∧
      P 5 = Q 5 ∧
      ∀ p q : ℕ, (p = 0 ∨ p.Prime) → (q = 0 ∨ q.Prime) →
        (P p = P q → p = q) ∧ (Q p = Q q → p = q) ∧ (P p = Q q → p = 5 ∧ q = 5)) ∧
    ((∀ I : Ideal R, Minimal.IsMinimalPrime I ↔ I = P 0 ∨ I = Q 0) ∧ P 0 ≠ Q 0 ∧
      ∀ x : R, (∃ y : R, y ≠ 0 ∧ x * y = 0) ↔ fst x = 0 ∨ snd x = 0) ∧
    (u * v = 0 ∧ (∀ e : R, e * e = e → e = 0 ∨ e = 1) ∧
      ∀ (A B : Type*) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
        IsEmpty (R ≃+* A × B)) ∧
    Nonempty (R ≃+* ℤ[X] ⧸ (Ideal.span {X ^ 2 - 5 * X} : Ideal ℤ[X])) :=
  ⟨⟨all_primes, five, fun _ _ hp hq => ⟨P_injective, Q_injective, P_ne_Q hp hq⟩⟩,
    ⟨minimal_primes, fun h => not_P0_le h.le, zero_divisors⟩,
    ⟨u_mul_v, idempotents, fun A B => not_product A B⟩,
    ⟨((Ideal.quotEquivOfEq ker_values.symm).trans
      (RingHom.quotientKerEquivOfSurjective values_surjective)).symm⟩⟩

end Arche.Lessons.Next.N1Shape.TwoLines
