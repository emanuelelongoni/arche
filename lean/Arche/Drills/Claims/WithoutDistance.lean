import Arche.Lessons.First.W4Topology.Neighbourhoods
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/without-distance.yaml` assert. -/

namespace Arche.Drills.Claims.WithoutDistance

open Set Topology

/-! ### What remainders can see -/

/-- A set of integers is open if with each of its elements `a` it contains all `a + k d`, for some
`d ≥ 1`. -/
@[instance_reducible]
def progressions : TopologicalSpace ℤ where
  IsOpen U := ∀ a ∈ U, ∃ d : ℤ, 1 ≤ d ∧ ∀ k : ℤ, a + k * d ∈ U
  isOpen_univ := fun _ _ => ⟨1, le_rfl, fun _ => trivial⟩
  isOpen_inter := by
    rintro U V hU hV a ⟨haU, haV⟩
    obtain ⟨d, hd, h⟩ := hU a haU
    obtain ⟨e, he, h'⟩ := hV a haV
    refine ⟨d * e, one_le_mul_of_one_le_of_one_le hd he, fun k => ⟨?_, ?_⟩⟩
    · have := h (k * e)
      rwa [show a + k * e * d = a + k * (d * e) by ring] at this
    · have := h' (k * d)
      rwa [show a + k * d * e = a + k * (d * e) by ring] at this
  isOpen_sUnion := by
    rintro S hS a ⟨U, hU, ha⟩
    obtain ⟨d, hd, h⟩ := hS U hU a ha
    exact ⟨d, hd, fun k => ⟨U, hU, h k⟩⟩

/-- `a` touches `S`: every open set that contains `a` contains an element of `S`. -/
def Touches (a : ℤ) (S : Set ℤ) : Prop := ∀ U, IsOpen[progressions] U → a ∈ U → ∃ s ∈ S, s ∈ U

/-- The integers that touch `S` and do not belong to it. -/
def outside (S : Set ℤ) : Set ℤ := {a | Touches a S ∧ a ∉ S}

/-- Assignment `remainders`, question and note: to touch a set is to lie in its closure. In words:
whatever `d ≥ 1` one chooses, some element of `S` leaves the same remainder as `a` when divided by
`d`. -/
theorem touches_iff (a : ℤ) (S : Set ℤ) :
    (Touches a S ↔ a ∈ @closure ℤ progressions S) ∧
      (Touches a S ↔ ∀ d : ℤ, 1 ≤ d → ∃ s ∈ S, s % d = a % d) := by
  constructor
  · rw [@mem_closure_iff ℤ progressions]
    exact ⟨fun h U hU ha => (h U hU ha).imp fun s hs => ⟨hs.2, hs.1⟩,
      fun h U hU ha => (h U hU ha).imp fun s hs => ⟨hs.2, hs.1⟩⟩
  · constructor
    · intro h d hd
      refine h {s | s % d = a % d} (fun b hb => ⟨d, hd, fun k => ?_⟩) rfl
      exact (Int.add_mul_emod_self_right b k d).trans hb
    · intro h U hU ha
      obtain ⟨d, hd, hk⟩ := hU a ha
      obtain ⟨s, hs, hsa⟩ := h d hd
      obtain ⟨k, hk'⟩ := Int.ModEq.dvd (show a ≡ s [ZMOD d] from hsa.symm)
      exact ⟨s, hs, by rw [show s = a + k * d by linarith [mul_comm d k]]; exact hk k⟩

/-- One `d` for which no element of `S` leaves the remainder of `a` shows that `a` does not touch
`S`. -/
theorem not_touches {a : ℤ} {S : Set ℤ} (d : ℤ) (hd : 1 ≤ d) (h : ∀ s ∈ S, ¬ d ∣ s - a) :
    ¬ Touches a S := fun ht => by
  obtain ⟨s, hs, hsa⟩ := (touches_iff a S).2.1 ht d hd
  exact h s hs (Int.ModEq.dvd (show a ≡ s [ZMOD d] from hsa.symm))

/-- Assignment `remainders`, note, first half: if the exponent `e` of the prime `p` in `a` is odd,
then no square leaves the same remainder as `a` when divided by `p ^ (e + 1)`. -/
theorem odd_exponent {a : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd (a.natAbs.factorization p)) (m : ℤ) :
    ¬ (p : ℤ) ^ (a.natAbs.factorization p + 1) ∣ m ^ 2 - a := by
  intro h
  set e := a.natAbs.factorization p with he
  have ha : a.natAbs ≠ 0 := by
    rintro h0
    rw [he, h0] at ho
    simp at ho
  have key : ∀ k ≤ e + 1, (p ^ k ∣ (m.natAbs) ^ 2 ↔ p ^ k ∣ a.natAbs) := by
    intro k hk
    have h1 : (p : ℤ) ^ k ∣ m ^ 2 - a := (pow_dvd_pow _ hk).trans h
    have h2 := dvd_iff_dvd_of_dvd_sub h1
    rw [← Int.natAbs_pow, ← Int.natCast_dvd, ← Int.natCast_dvd]
    push_cast
    exact h2
  have h1 := (key e e.le_succ).2 (Nat.ordProj_dvd _ _)
  have h2 : ¬ p ^ (e + 1) ∣ m.natAbs ^ 2 := fun h => Nat.pow_succ_factorization_not_dvd ha hp ((key (e + 1) le_rfl).1 h)
  have hm : m.natAbs ^ 2 ≠ 0 := fun h0 => h2 (h0 ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization hm, Nat.factorization_pow] at h1 h2
  simp only [smul_apply, smul_eq_mul] at h1 h2
  obtain ⟨t, ht⟩ := ho
  omega

/-- Assignment `remainders`, note, second half (the sign): if `m = 2 ^ s * u` with `u` odd, then no
square leaves the same remainder as `-m²` when divided by `4 ^ (s + 1)`. -/
theorem minus_square (s : ℕ) {u : ℤ} (hu : Odd u) (x : ℤ) :
    ¬ (4 : ℤ) ^ (s + 1) ∣ x ^ 2 - -(2 ^ s * u) ^ 2 := by
  intro h
  have h4 : (4 : ℤ) ^ s = (2 ^ s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : ((2 : ℤ) ^ s) ^ 2 ∣ x ^ 2 := by
    have := (pow_dvd_pow (4 : ℤ) s.le_succ).trans h
    rw [h4, sub_neg_eq_add] at this
    exact (dvd_add_left ⟨u ^ 2, by ring⟩).1 this
  obtain ⟨y, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 h1
  rw [pow_succ, h4, show (2 ^ s * y) ^ 2 - -(2 ^ s * u) ^ 2 = ((2 : ℤ) ^ s) ^ 2 * (y ^ 2 + u ^ 2) by
    ring] at h
  have h2 : (4 : ℤ) ∣ y ^ 2 + u ^ 2 := (mul_dvd_mul_iff_left (by positivity)).1 h
  obtain ⟨v, rfl⟩ := hu
  obtain ⟨w, rfl | rfl⟩ := Int.even_or_odd' y <;> ring_nf at h2 <;> omega

/-- Assignment `remainders`, note: if an integer is not a square, there is a `d ≥ 1` such that no
square leaves the same remainder when divided by `d`. -/
theorem not_a_square {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ d : ℤ, 1 ≤ d ∧ ∀ m : ℤ, ¬ m ^ 2 % d = a % d := by
  suffices ∃ d : ℤ, 1 ≤ d ∧ ∀ m : ℤ, ¬ d ∣ m ^ 2 - a by
    obtain ⟨d, hd, h⟩ := this
    exact ⟨d, hd, fun m hm => h m (Int.ModEq.dvd (show a ≡ m ^ 2 [ZMOD d] from hm.symm))⟩
  by_cases h : ∀ p : ℕ, p.Prime → Even (a.natAbs.factorization p)
  · obtain ⟨m, hm⟩ := Nat.isSquare_iff_even_factorization.2 h
    have hneg : a = -(m : ℤ) ^ 2 := by
      rcases Int.natAbs_eq a with h' | h' <;> rw [hm] at h'
      · exact absurd ⟨(m : ℤ), by rw [h']; push_cast; ring⟩ ha
      · rw [h']; push_cast; ring
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact ha ⟨0, by simp [hneg]⟩
    obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    refine ⟨4 ^ (s + 1), one_le_pow₀ (by norm_num), fun x => ?_⟩
    rw [hneg]
    push_cast
    exact minus_square s (by exact_mod_cast hu) x
  · push Not at h
    obtain ⟨p, hp, ho⟩ := h
    exact ⟨_, one_le_pow₀ (by exact_mod_cast hp.one_lt.le),
      odd_exponent hp ho⟩

/-- Assignment `remainders`, part 1: no integer outside touches the powers of two. -/
theorem outside_powers : outside {x | ∃ n : ℕ, x = 2 ^ n} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun a ⟨ht, hn⟩ => ?_
  rcases eq_or_ne a 0 with rfl | ha
  · refine not_touches 3 (by norm_num) ?_ ht
    rintro _ ⟨n, rfl⟩ h
    rw [sub_zero] at h
    exact absurd (Int.prime_three.dvd_of_dvd_pow h) (by norm_num)
  · obtain ⟨s, u, hu, hsu⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 ha)
    have hs : (2 : ℤ) ^ s ∣ a := by
      rw [Int.dvd_natAbs.symm, hsu]; push_cast; exact dvd_mul_right _ _
    have hs' : ¬ (2 : ℤ) ^ (s + 1) ∣ a := by
      rw [Int.dvd_natAbs.symm, hsu, pow_succ]
      push_cast
      rw [mul_dvd_mul_iff_left (by positivity)]
      have : Odd (u : ℤ) := by exact_mod_cast hu
      exact fun h => Int.not_even_iff_odd.2 this (even_iff_two_dvd.2 h)
    have hpos : (0 : ℤ) < 2 ^ s := by positivity
    have hle : (2 : ℤ) ^ s ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 hs)
    refine not_touches (2 ^ (s + 1) * (|a| + 1))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [abs_nonneg a])) ?_ ht
    rintro _ ⟨n, rfl⟩ h
    have h1 : (2 : ℤ) ^ (s + 1) ∣ 2 ^ n - a := (dvd_mul_right _ _).trans h
    have hns : n = s := by
      apply le_antisymm
      · by_contra hlt
        exact hs' ((dvd_sub_right (pow_dvd_pow 2 (by omega))).1 h1)
      · have := (dvd_sub_left hs).1 ((pow_dvd_pow (2 : ℤ) s.le_succ).trans h1)
        exact (Nat.pow_dvd_pow_iff_le_right (x := 2) (by norm_num)).1 (by exact_mod_cast this)
    subst hns
    have h0 : (2 : ℤ) ^ n - a = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h ?_
      calc |(2 : ℤ) ^ n - a| ≤ |2 ^ n| + |a| := abs_sub _ _
        _ = 2 ^ n + |a| := by rw [abs_of_pos hpos]
        _ < 2 ^ (n + 1) * (|a| + 1) := by rw [pow_succ]; nlinarith [abs_nonneg a]
    exact hn ⟨n, by linarith⟩

/-- Assignment `remainders`, part 1: no integer outside touches the squares. -/
theorem outside_squares : outside {x | ∃ m : ℤ, x = m ^ 2} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun a ⟨ht, hn⟩ => ?_
  obtain ⟨d, hd, h⟩ := not_a_square (a := a) fun ⟨m, hm⟩ => hn ⟨m, by rw [hm, sq]⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (touches_iff _ _).2.1 ht d hd
  exact h m hm

/-- Assignment `remainders`, part 1: exactly `0` touches the numbers `1!, 2!, 3!, …` from outside. -/
theorem outside_factorials : outside {x | ∃ n : ℕ, 1 ≤ n ∧ x = (n.factorial : ℤ)} = {0} := by
  ext a
  constructor
  · rintro ⟨ht, hn⟩
    by_contra ha
    rw [mem_singleton_iff] at ha
    set K := a.natAbs + 2 with hK
    have hfac : (K.factorial : ℤ) = K * (K - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    have h1 : (1 : ℤ) ≤ (K - 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hKa : (K : ℤ) = |a| + 2 := by rw [hK]; push_cast; rfl
    have hbig : ((K - 1).factorial : ℤ) + |a| < K.factorial := by
      rw [hfac, hKa]; nlinarith [abs_nonneg a]
    refine not_touches (K.factorial : ℤ) (by exact_mod_cast Nat.factorial_pos _) ?_ ht
    rintro _ ⟨n, h1n, rfl⟩ h
    rcases le_or_gt K n with hle | hlt
    · have h2 : (K.factorial : ℤ) ∣ n.factorial := by exact_mod_cast Nat.factorial_dvd_factorial hle
      have h3 := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 ((dvd_sub_right h2).1 h))
      linarith
    · have h2 : (n.factorial : ℤ) ≤ (K - 1).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have h0 := Int.eq_zero_of_abs_lt_dvd h (by
        calc |(n.factorial : ℤ) - a| ≤ |(n.factorial : ℤ)| + |a| := abs_sub _ _
          _ = n.factorial + |a| := by rw [Nat.abs_cast]
          _ < K.factorial := by linarith)
      exact hn ⟨n, h1n, by linarith⟩
  · rintro rfl
    refine ⟨(touches_iff _ _).2.2 fun d hd => ?_, ?_⟩
    · refine ⟨_, ⟨d.toNat, by omega, rfl⟩, ?_⟩
      have : (d.toNat : ℤ) ∣ d.toNat.factorial := by
        exact_mod_cast Nat.dvd_factorial (by omega) le_rfl
      rw [Int.toNat_of_nonneg (by omega)] at this
      rw [Int.zero_emod, Int.emod_eq_zero_of_dvd this]
    · rintro ⟨n, -, h⟩
      exact n.factorial_ne_zero (by exact_mod_cast h.symm)

/-- Assignment `remainders`, part 1: exactly `0` and all negative integers touch the positive
integers from outside. -/
theorem outside_positive : outside {x | 0 < x} = {a | a = 0 ∨ a < 0} := by
  ext a
  constructor
  · rintro ⟨-, hn⟩
    exact (not_lt.1 hn).eq_or_lt
  · intro ha
    refine ⟨(touches_iff _ _).2.2 fun d hd => ⟨a + (|a| + 1) * d, ?_,
      Int.add_mul_emod_self_right _ _ _⟩, fun h => ?_⟩
    · rw [mem_ofPred_eq]
      nlinarith [neg_abs_le a, abs_nonneg a]
    · rw [mem_ofPred_eq] at h ha
      omega

/-- Assignment `remainders`, part 1: exactly `1` and `-1` touch the prime numbers from outside. That
they do is the theorem of Dirichlet on primes in progressions. -/
theorem outside_primes : outside {x | ∃ p : ℕ, p.Prime ∧ x = p} = {1, -1} := by
  ext a
  constructor
  · rintro ⟨ht, hn⟩
    by_contra ha
    have h1 : a.natAbs ≠ 1 := fun h => ha (Int.natAbs_eq_iff.1 h)
    obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd h1
    have hqa' : (q : ℤ) ∣ a := Int.natCast_dvd.2 hqa
    have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.one_lt
    refine not_touches ((q : ℤ) * (|a| + q)) (by nlinarith [abs_nonneg a]) ?_ ht
    rintro _ ⟨p, hp, rfl⟩ h
    have h2 : (q : ℤ) ∣ p := (dvd_sub_left hqa').1 ((dvd_mul_right _ _).trans h)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 (Int.natCast_dvd_natCast.1 h2)
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by
      calc |(q : ℤ) - a| ≤ |(q : ℤ)| + |a| := abs_sub _ _
        _ = q + |a| := by rw [Nat.abs_cast]
        _ < q * (|a| + q) := by nlinarith [abs_nonneg a])
    exact hn ⟨q, hq, by linarith⟩
  · intro ha
    have hco : ∀ d : ℤ, IsCoprime a d := by
      intro d
      rcases ha with rfl | rfl
      · exact isCoprime_one_left
      · exact isCoprime_one_left.neg_left
    refine ⟨(touches_iff _ _).2.2 fun d hd => ?_, ?_⟩
    · obtain ⟨p, -, hp, h⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (q := d.toNat) (a := a)
        (by omega) (hco _)
      rw [Int.toNat_of_nonneg (by omega)] at h
      exact ⟨p, ⟨p, hp, rfl⟩, h⟩
    · rintro ⟨p, hp, h⟩
      have := hp.one_lt
      rcases ha with rfl | h'
      · omega
      · rw [mem_singleton_iff] at h'
        omega

/-! ### A town and its roads -/

open Relation (ReflTransGen)
open Arche.Lessons.First.W4Topology.Neighbourhoods

section Roads

variable {X : Type*}

/-- `R x y` says that one can go from `x` to `y` in one step. These are the sets that contain `x` and
all places that can be reached from `x` in one step. -/
def oneStep (R : X → X → Prop) (x : X) : Set (Set X) := {N | x ∈ N ∧ ∀ y, R x y → y ∈ N}

/-- The sets that contain `x` and all places that can be reached from `x` in any number of steps. -/
def anySteps (R : X → X → Prop) (x : X) : Set (Set X) :=
  {N | x ∈ N ∧ ∀ y, ReflTransGen R x y → y ∈ N}

theorem threeRules_oneStep (R : X → X → Prop) : ThreeRules (oneStep R) where
  nonempty _ := ⟨univ, trivial, fun _ _ => trivial⟩
  mem _ _ hN := hN.1
  larger _ _ hN _ h := ⟨h hN.1, fun y hy => h (hN.2 y hy)⟩
  inter _ _ hN _ hN' := ⟨⟨hN.1, hN'.1⟩, fun y hy => ⟨hN.2 y hy, hN'.2 y hy⟩⟩

/-- Three places in a row: one can go from `0` to `1` and from `1` to `2`, and nowhere else. -/
def row (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

/-- Assignment `roads`, part 1: with any number of steps all four rules for neighbourhoods hold. With
one step the first three hold in every network, and the fourth can fail: it fails for three places in
a row. -/
theorem rules :
    (∀ R : X → X → Prop, ThreeRules (anySteps R) ∧ FourthRule (anySteps R)) ∧
    (∀ R : X → X → Prop, ThreeRules (oneStep R)) ∧ ¬ FourthRule (oneStep row) := by
  refine ⟨fun R => ⟨?_, ?_⟩, threeRules_oneStep, fun h => ?_⟩
  · exact threeRules_oneStep (ReflTransGen R)
  · intro x N hN
    exact ⟨{y | ReflTransGen R x y}, ⟨.refl, fun _ h => h⟩,
      fun y hy => ⟨hN.2 y hy, fun z hz => hN.2 z (hy.trans hz)⟩⟩
  · obtain ⟨M, hM, h'⟩ := h 0 {0, 1} ⟨by simp, fun y hy => by simp [row] at hy; simp [hy]⟩
    have := (h' 1 (hM.2 1 (.inl ⟨rfl, rfl⟩))).2 2 (.inr ⟨rfl, rfl⟩)
    simp at this

/-- The open sets of a network, by the first description: the sets that lie around each of their
places. -/
@[instance_reducible]
def roadTop (R : X → X → Prop) : TopologicalSpace X := ofRules (oneStep R) (threeRules_oneStep R)

/-- Assignment `roads`, part 1: the open sets are the same for both descriptions. They are the sets
that no arrow leaves. -/
theorem open_sets (R : X → X → Prop) (U : Set X) :
    (IsOpen[roadTop R] U ↔ ∀ x ∈ U, ∀ y, R x y → y ∈ U) ∧
    (IsOpen[ofRules (anySteps R) (rules.1 R).1] U ↔ ∀ x ∈ U, ∀ y, R x y → y ∈ U) := by
  refine ⟨⟨fun h x hx => (h x hx).2, fun h x hx => ⟨hx, h x hx⟩⟩,
    ⟨fun h x hx y hy => (h x hx).2 y (.single hy), fun h x hx => ⟨hx, fun y hy => ?_⟩⟩⟩
  induction hy with
  | refl => exact hx
  | tail _ hbc ih => exact h _ ih _ hbc

theorem isOpen_reach (R : X → X → Prop) (x : X) : IsOpen[roadTop R] {y | ReflTransGen R x y} :=
  (open_sets R _).1.2 fun _ hy _ hz => hy.tail hz

/-- `y` can be reached from `x` exactly if every open set that contains `x` contains `y`. -/
theorem reach_iff (R : X → X → Prop) (x y : X) :
    ReflTransGen R x y ↔ ∀ U, IsOpen[roadTop R] U → x ∈ U → y ∈ U := by
  refine ⟨fun h U hU hx => ?_, fun h => h _ (isOpen_reach R x) .refl⟩
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact (open_sets R U).1.1 hU _ ih _ hbc

/-- Assignment `roads`, part 2: two networks on the same places give the same open sets exactly if
they give the same reachability. -/
theorem same_open_sets (R S : X → X → Prop) :
    (∀ U, IsOpen[roadTop R] U ↔ IsOpen[roadTop S] U) ↔
      ∀ x y, ReflTransGen R x y ↔ ReflTransGen S x y := by
  constructor
  · intro h x y
    simp only [reach_iff, h]
  · have key : ∀ R S : X → X → Prop, (∀ x y, ReflTransGen R x y ↔ ReflTransGen S x y) → ∀ U,
        IsOpen[roadTop R] U → IsOpen[roadTop S] U := fun R S h U hU =>
      (open_sets S U).1.2 fun x hx y hy => (reach_iff R x y).1 ((h x y).2 (.single hy)) U hU hx
    exact fun h U => ⟨key R S h U, key S R (fun x y => (h x y).symm) U⟩

/-- Assignment `roads`, part 2: two different networks can give the same open sets. For three places
in a row a direct road from the first to the last changes nothing. -/
theorem different_networks :
    ∃ R S : Fin 3 → Fin 3 → Prop, R ≠ S ∧ ∀ U, IsOpen[roadTop R] U ↔ IsOpen[roadTop S] U := by
  refine ⟨row, fun x y => row x y ∨ (x = 0 ∧ y = 2), fun h => ?_, fun U => ?_⟩
  · have := congrFun (congrFun h 0) 2
    simp [row] at this
  · rw [(open_sets _ U).1, (open_sets _ U).1]
    constructor
    · rintro h x hx y (hy | ⟨rfl, rfl⟩)
      · exact h x hx y hy
      · exact h 1 (h 0 hx 1 (.inl ⟨rfl, rfl⟩)) 2 (.inr ⟨rfl, rfl⟩)
    · exact fun h x hx y hy => h x hx y (.inl hy)

/-- Assignment `roads`, note: it can happen that one place can be reached from another and not the
other way round, and the open sets still see this. In every network it holds for `x` and `y` exactly
if each open set around `x` contains `y`, and some open set around `y` does not contain `x`. -/
theorem one_way :
    (∃ (R : Fin 2 → Fin 2 → Prop) (x y : Fin 2), ReflTransGen R x y ∧ ¬ ReflTransGen R y x) ∧
    ∀ (R : X → X → Prop) (x y : X), (ReflTransGen R x y ∧ ¬ ReflTransGen R y x) ↔
      (∀ U, IsOpen[roadTop R] U → x ∈ U → y ∈ U) ∧ ∃ U, IsOpen[roadTop R] U ∧ y ∈ U ∧ x ∉ U := by
  constructor
  · refine ⟨fun x y => x = 0 ∧ y = 1, 0, 1, .single ⟨rfl, rfl⟩, fun h => ?_⟩
    rcases h.cases_head with h | ⟨_, h, -⟩
    · exact absurd h (by decide)
    · exact absurd h.1 (by decide)
  · intro R x y
    rw [reach_iff R x y, reach_iff R y x]
    push Not
    rfl

end Roads

end Arche.Drills.Claims.WithoutDistance
