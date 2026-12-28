import Mathlib
import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Sieve
import Arche.Lessons.Catalogue.Sylow.ForcedOrders
import Arche.Lessons.Catalogue.Sylow.DihedralGroups
import Arche.Lessons.Catalogue.Sylow.SelfNormalisingSylow
import Arche.Lessons.Catalogue.Sylow.QuotientInheritance
import Arche.Lessons.Catalogue.Sylow.ProductOfTwoGroups

/-!
Certificates for worked solutions in the Sylow cluster: exercises 17 and 18 of "no simple groups
below 60", and exercises 1 to 5 and 8 to 10 of "normalisers and inheritance".
-/

namespace Arche.Lessons.Sol.L5.C8

open Subgroup Equiv
open Arche.Lessons.Catalogue.Sylow

/-! ## Exercise 17: the sieve below 200 -/

/-- (i) `n` is a prime power. -/
def T1 (n : ℕ) : Prop := ∃ p a : ℕ, p.Prime ∧ n = p ^ a
/-- (ii) `n` is forced at some prime. -/
def T2 (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ ForcedOrders.ForcedAt p n
/-- (iii) `n` is twice an odd number. -/
def T3 (n : ℕ) : Prop := ∃ k, Odd k ∧ n = 2 * k
/-- (iv) at some prime every allowed value `k > 1` of `n_p` has `n ∤ k!/2`. -/
def T4 (n : ℕ) : Prop := ∃ p a m : ℕ, p.Prime ∧ p ∣ n ∧ n = p ^ a * m ∧ ¬ p ∣ m ∧
  ∀ k, k ∣ m → k % p = 1 → 1 < k → ¬ n ∣ k.factorial / 2
/-- (v) at some prime `n = p^a m` with `m > 1` and `p^a ∤ (m-1)!`. -/
def T5 (n : ℕ) : Prop := ∃ p a m : ℕ, p.Prime ∧ 1 ≤ a ∧ n = p ^ a * m ∧ ¬ p ∣ m ∧ 1 < m ∧
  ¬ p ^ a ∣ (m - 1).factorial

def Survives (n : ℕ) : Prop :=
  2 ≤ n ∧ n < 200 ∧ ¬ n.Prime ∧ ¬ T1 n ∧ ¬ T2 n ∧ ¬ T3 n ∧ ¬ T4 n ∧ ¬ T5 n

def primesOf (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun p =>
    decide (2 ≤ p ∧ p ∣ n) && (List.range p).all fun d => decide (2 ≤ d → p % d ≠ 0)

lemma mem_primesOf {n p : ℕ} (hn : 0 < n) : p ∈ primesOf n ↔ p.Prime ∧ p ∣ n := by
  simp only [primesOf, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨-, ⟨h2, hd⟩, h⟩
    refine ⟨Nat.prime_def_lt'.2 ⟨h2, fun d d2 dp dv => ?_⟩, hd⟩
    exact h d dp d2 (Nat.mod_eq_zero_of_dvd dv)
  · rintro ⟨hp, hd⟩
    refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), ⟨hp.two_le, hd⟩, fun d dp d2 h => ?_⟩
    exact (Nat.prime_def_lt'.1 hp).2 d d2 dp (Nat.dvd_of_mod_eq_zero h)

abbrev pa (n p : ℕ) := Nat.gcd n (p ^ 8)
abbrev co (n p : ℕ) := n / pa n p

def c1 (n : ℕ) : Bool := (primesOf n).any fun p => decide (pa n p = n)
def c2 (n : ℕ) : Bool := (primesOf n).any fun p =>
  (List.range (co n p + 1)).all fun d => decide (d ∣ co n p → d % p = 1 → d = 1)
def c4 (n : ℕ) : Bool := (primesOf n).any fun p =>
  (List.range (co n p + 1)).all fun d =>
    decide (d ∣ co n p → d % p = 1 → 1 < d → ¬ n ∣ d.factorial / 2)
def c5 (n : ℕ) : Bool := (primesOf n).any fun p =>
  decide (1 < co n p ∧ ¬ pa n p ∣ (co n p - 1).factorial)

def survivors : List ℕ := [56, 60, 105, 120, 132, 144, 168, 180]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table : ∀ n ∈ List.range 200, 2 ≤ n →
    ((n ∉ primesOf n ∧ c1 n = false ∧ c2 n = false ∧ n % 4 ≠ 2 ∧ c4 n = false ∧ c5 n = false) ↔
      n ∈ survivors) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma five_into_four : ∀ n ∈ List.range 200, c5 n = true → c4 n = true := by
  decide +kernel

lemma split {n p a m : ℕ} (hn : 0 < n) (h2 : n < 200) (hp : p.Prime) (h : n = p ^ a * m)
    (hm : ¬ p ∣ m) : pa n p = p ^ a ∧ co n p = m := by
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero p)
  have a8 : a < 8 := by
    by_contra! c
    have h1 : 2 ^ 8 ≤ p ^ a :=
      (Nat.pow_le_pow_left hp.two_le 8).trans (Nat.pow_le_pow_right hp.pos c)
    have h3 : p ^ a ≤ n := h ▸ Nat.le_mul_of_pos_right _ m0
    omega
  have e : pa n p = p ^ a := by
    have e8 : p ^ 8 = p ^ a * p ^ (8 - a) := by rw [← pow_add]; congr 1; omega
    have cop : Nat.Coprime m (p ^ (8 - a)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
    unfold pa
    rw [e8, h, Nat.gcd_mul_left, cop.gcd_eq_one, mul_one]
  refine ⟨e, ?_⟩
  unfold co
  rw [e, h, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]

lemma data {n p : ℕ} (hn : 0 < n) (h2 : n < 200) (hp : p.Prime) :
    ∃ a, n = p ^ a * co n p ∧ ¬ p ∣ co n p ∧ pa n p = p ^ a := by
  obtain ⟨a, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨e1, e2⟩ := split hn h2 hp h hm
  exact ⟨a, e2.symm ▸ h, e2.symm ▸ hm, e1⟩

section
variable {n : ℕ} (h1 : 2 ≤ n) (h2 : n < 200)
include h1 h2

lemma t1 : T1 n ↔ c1 n = true := by
  have hn : 0 < n := by omega
  simp only [c1, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, a, hp, h⟩
    have a0 : a ≠ 0 := by rintro rfl; simp at h; omega
    refine ⟨p, (mem_primesOf hn).2 ⟨hp, h ▸ dvd_pow_self p a0⟩, ?_⟩
    rw [(split hn h2 hp (m := 1) (by rw [mul_one]; exact h) hp.not_dvd_one).1, ← h]
  · rintro ⟨p, mem, e⟩
    have hp := ((mem_primesOf hn).1 mem).1
    obtain ⟨a, -, -, c⟩ := data hn h2 hp
    exact ⟨p, a, hp, e.symm.trans c⟩

lemma t2 : T2 n ↔ c2 n = true := by
  have hn : 0 < n := by omega
  simp only [c2, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨p, hp, -, hd, f⟩
    obtain ⟨a, e, nd, -⟩ := data hn h2 hp
    refine ⟨p, (mem_primesOf hn).2 ⟨hp, hd⟩, fun d _ dv md => f a _ e nd d dv ?_⟩
    change d % p = 1 % p
    rw [md, Nat.mod_eq_of_lt hp.one_lt]
  · rintro ⟨p, mem, f⟩
    obtain ⟨hp, hd⟩ := (mem_primesOf hn).1 mem
    refine ⟨p, hp, hn, hd, fun a m h hm d dv md => ?_⟩
    obtain ⟨-, e⟩ := split hn h2 hp h hm
    have m0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero p)
    rw [e] at f
    refine f d (Nat.lt_succ_of_le (Nat.le_of_dvd m0 dv)) dv ?_
    have : d % p = 1 % p := md
    rwa [Nat.mod_eq_of_lt hp.one_lt] at this

omit h1 h2 in
lemma t3 : T3 n ↔ n % 4 = 2 := by
  constructor
  · rintro ⟨k, ⟨j, rfl⟩, rfl⟩; omega
  · intro h; exact ⟨n / 2, Nat.odd_iff.2 (by omega), by omega⟩

lemma t4 : T4 n ↔ c4 n = true := by
  have hn : 0 < n := by omega
  simp only [c4, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨p, a, m, hp, hd, h, hm, f⟩
    obtain ⟨-, e⟩ := split hn h2 hp h hm
    refine ⟨p, (mem_primesOf hn).2 ⟨hp, hd⟩, fun d _ dv => f d (e ▸ dv)⟩
  · rintro ⟨p, mem, f⟩
    obtain ⟨hp, hd⟩ := (mem_primesOf hn).1 mem
    obtain ⟨a, e, nd, -⟩ := data hn h2 hp
    have m0 : 0 < co n p := Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero p)
    exact ⟨p, a, _, hp, hd, e, nd, fun k dv => f k (Nat.lt_succ_of_le (Nat.le_of_dvd m0 dv)) dv⟩

lemma t5 : T5 n ↔ c5 n = true := by
  have hn : 0 < n := by omega
  simp only [c5, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, a, m, hp, a1, h, hm, m1, f⟩
    obtain ⟨e1, e⟩ := split hn h2 hp h hm
    have hd : p ∣ n := h ▸ (dvd_pow_self p (by omega)).mul_right m
    exact ⟨p, (mem_primesOf hn).2 ⟨hp, hd⟩, by rw [e1, e]; exact ⟨m1, f⟩⟩
  · rintro ⟨p, mem, m1, f⟩
    obtain ⟨hp, hd⟩ := (mem_primesOf hn).1 mem
    obtain ⟨a, e, nd, c⟩ := data hn h2 hp
    have a1 : 1 ≤ a := by
      by_contra! a0
      obtain rfl : a = 0 := by omega
      rw [pow_zero, one_mul] at e
      exact nd (e ▸ hd)
    exact ⟨p, a, _, hp, a1, e, nd, m1, c ▸ f⟩

end

theorem survives_iff (n : ℕ) : Survives n ↔ n ∈ survivors := by
  constructor
  · rintro ⟨h1, h2, np, n1, n2, n3, n4, n5⟩
    refine (table n (List.mem_range.2 h2) h1).1 ⟨fun c => np ((mem_primesOf (by omega)).1 c).1, ?_, ?_, ?_, ?_, ?_⟩
    · exact Bool.eq_false_iff.2 fun c => n1 ((t1 h1 h2).2 c)
    · exact Bool.eq_false_iff.2 fun c => n2 ((t2 h1 h2).2 c)
    · exact fun c => n3 (t3.2 c)
    · exact Bool.eq_false_iff.2 fun c => n4 ((t4 h1 h2).2 c)
    · exact Bool.eq_false_iff.2 fun c => n5 ((t5 h1 h2).2 c)
  · intro h
    have bounds : 2 ≤ n ∧ n < 200 ∧ ¬ n.Prime := by
      simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨h1, h2, np⟩ := bounds
    obtain ⟨-, e1, e2, e3, e4, e5⟩ := (table n (List.mem_range.2 h2) h1).2 h
    exact ⟨h1, h2, np, fun c => by simp [(t1 h1 h2).1 c] at e1,
      fun c => by simp [(t2 h1 h2).1 c] at e2, fun c => e3 (t3.1 c),
      fun c => by simp [(t4 h1 h2).1 c] at e4, fun c => by simp [(t5 h1 h2).1 c] at e5⟩

universe u

lemma order_part (G : Type u) [Group G] [IsSimpleGroup G] [Finite G]
    (na : ∃ a b : G, a * b ≠ b * a) (h : Nat.card G < 200) : Nat.card G = 60 ∨ Nat.card G = 168 :=
  Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Sieve.certificate.{u}.1 G na (by omega)

lemma none_of (G : Type u) [Group G] [IsSimpleGroup G] (n : ℕ) (h : Nat.card G = n)
    (np : ¬ n.Prime) (n0 : n ≠ 0) (lt : n < 200) (ne : n ≠ 60 ∧ n ≠ 168) : False := by
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ n0)
  by_cases na : ∃ a b : G, a * b ≠ b * a
  · rcases order_part G na (h ▸ lt) with c | c <;> omega
  · simp only [not_exists, not_not] at na
    let : CommGroup G := { (inferInstance : Group G) with mul_comm := na }
    exact np (h ▸ IsSimpleGroup.prime_card)

lemma simple_sixty : IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  refine ⟨alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]), ?_⟩
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

lemma simple_one_six_eight : IsSimpleGroup (GL (Fin 3) (ZMod 2)) ∧
    Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  obtain ⟨-, ⟨c, s, -⟩, -⟩ :=
    Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Examples.examples.{0}
  have := s
  obtain ⟨-, ⟨e⟩, -⟩ :=
    Arche.Lessons.SmallSimple.OneSixtyEight.one_sixty_eight
      Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Examples.L c
  exact ⟨e.symm.isSimpleGroup, Arche.Lessons.SmallSimple.OneSixtyEight.card_GL3⟩

/-- `x.grp.sylow.no-simple-below-60.17.solution`. -/
theorem ex17 :
    -- (a)
    (∀ n, Survives n ↔ n ∈ [56, 60, 105, 120, 132, 144, 168, 180]) ∧
    -- (b)
    (∀ (G : Type u) [Group G] [IsSimpleGroup G],
      Nat.card G ∉ [56, 105, 120, 132, 144, 180]) ∧
    (IsSimpleGroup (alternatingGroup (Fin 5)) ∧ Nat.card (alternatingGroup (Fin 5)) = 60) ∧
    (IsSimpleGroup (GL (Fin 3) (ZMod 2)) ∧ Nat.card (GL (Fin 3) (ZMod 2)) = 168) ∧
    -- (c)
    (∀ (G : Type u) [Group G] [IsSimpleGroup G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
      Nat.card G < 200 → Nat.card G = 60 ∨ Nat.card G = 168) ∧
    -- remarks
    (∀ n, Survives n → Odd n → n = 105) ∧
    (∀ n, 2 ≤ n → n < 200 → T5 n → T4 n) := by
  refine ⟨survives_iff, ?_, simple_sixty, simple_one_six_eight, ?_, ?_, ?_⟩
  · intro G _ _ mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h | h | h <;>
      exact none_of G _ h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro G _ _ _ na h
    exact order_part G na h
  · intro n s o
    have m := (survives_iff n).1 s
    simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at m
    rw [Nat.odd_iff] at o
    omega
  · intro n h1 h2 h
    exact (t4 h1 h2).2 (five_into_four n (List.mem_range.2 h2) ((t5 h1 h2).1 h))

/-! ## Exercise 18 -/

/-- `x.grp.sylow.no-simple-below-60.18.solution`. -/
theorem ex18 (G : Type u) [Group G] [IsSimpleGroup G] (na : ∃ a b : G, a * b ≠ b * a)
    (H : Subgroup G) (hn : 1 < H.index) :
    5 ≤ H.index ∧ (H.index = 5 → Nonempty (G ≃* alternatingGroup (Fin 5))) := by
  obtain ⟨-, ⟨e⟩, all, dvd⟩ := (SimpleInAlternating.signOfTheAction na).1 H hn
  obtain ⟨f, finj, -⟩ := all e
  have : Finite G := Finite.of_injective f finj
  have big : 60 ≤ Nat.card G := by
    by_contra! c
    obtain ⟨x, y, h⟩ := na
    exact h ((NoSimpleGroupBelowSixty.by_families c).2.2 x y)
  have pos : 0 < Nat.card G := Nat.card_pos
  have five : 5 ≤ H.index := by
    by_contra! c
    have le : H.index.factorial / 2 ≤ 12 ∧ 0 < H.index.factorial / 2 := by
      have : H.index = 2 ∨ H.index = 3 ∨ H.index = 4 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have := Nat.le_of_dvd le.2 dvd
    omega
  refine ⟨five, fun h => ?_⟩
  rw [h] at dvd
  have c60 : Nat.card G = 60 := by
    have := Nat.le_of_dvd (by decide) dvd
    have h60 : Nat.factorial 5 / 2 = 60 := by decide
    omega
  have key : ∀ n, n = 5 → ∀ f : G →* alternatingGroup (Fin n), Function.Injective f →
      Nonempty (G ≃* alternatingGroup (Fin 5)) := by
    rintro n rfl f finj
    exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2
      ⟨finj, by rw [c60, simple_sixty.2]⟩)⟩
  exact key _ h f finj

/-! ## Normalisers and inheritance -/

/-- A finite commutative group has one Sylow `p`-subgroup. -/
lemma card_sylow_comm (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (comm : ∀ a b : G, a * b = b * a) : Nat.card (Sylow p G) = 1 := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have n : (P : Subgroup G).Normal := ⟨fun x hx g => by rwa [comm g x, mul_inv_cancel_right]⟩
  have := Sylow.unique_of_normal P n
  exact Nat.card_unique

lemma card_sylow_group {G : Type*} [Group G] [Finite G] {p k m : ℕ} [hp : Fact p.Prime]
    (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) (S : Sylow p G) : Nat.card S = p ^ k := by
  have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have h := S.card_eq_multiplicity
  rw [hG, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) m0] at h
  simpa [hp.out.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm] using h

/-! ### Exercise 1 -/

open DihedralGroup in
def Z : Subgroup (DihedralGroup 6) where
  carrier := {x | x = 1 ∨ x = r 3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

instance : DecidablePred (· ∈ Z) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = DihedralGroup.r 3))

instance Z_normal : Z.Normal := ⟨by
  have h : ∀ x g : DihedralGroup 6, x = 1 ∨ x = DihedralGroup.r 3 →
      g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = DihedralGroup.r 3 := by decide
  exact fun x hx g => h x g hx⟩

open DihedralGroup in
def P2 : Subgroup (DihedralGroup 6) where
  carrier := {x | x = 1 ∨ x = r 3 ∨ x = sr 0 ∨ x = sr 3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

instance : DecidablePred (· ∈ P2) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = DihedralGroup.r 3 ∨ x = DihedralGroup.sr 0 ∨
    x = DihedralGroup.sr 3))

lemma cZ : Nat.card Z = 2 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma cP2 : Nat.card P2 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma Z_le : Z ≤ P2 := by
  rintro x (rfl | rfl)
  · exact one_mem _
  · exact Or.inr (Or.inl rfl)

lemma cD6 : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]

lemma cQ : Nat.card (DihedralGroup 6 ⧸ Z) = 6 := by
  have h := Z.card_mul_index
  rw [cZ, cD6] at h
  rw [← index_eq_card]
  omega

/-- `x.grp.sylow.normalisers-and-inheritance.01.solution`. -/
theorem ni01 :
    Z.Normal ∧ (∀ x, x ∈ Z ↔ x = 1 ∨ x = DihedralGroup.r 3) ∧
    -- p = 2
    (∃ P : Sylow 2 (DihedralGroup 6),
      (∀ x, x ∈ P ↔ x = 1 ∨ x = DihedralGroup.r 3 ∨ x = DihedralGroup.sr 0 ∨
        x = DihedralGroup.r 3 * DihedralGroup.sr 0) ∧
      (P : Subgroup _) ⊓ Z = Z ∧ Nat.card ((P : Subgroup _) ⊓ Z : Subgroup _) = 2 ∧
      Nat.card ((P : Subgroup _).map (QuotientGroup.mk' Z)) = 2) ∧
    Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧ Nat.card (Sylow 2 Z) = 1 ∧
    Nat.card (Sylow 2 (DihedralGroup 6 ⧸ Z)) = 3 ∧
    -- p = 3
    (∃ P : Sylow 3 (DihedralGroup 6),
      (P : Subgroup (DihedralGroup 6)) = zpowers (DihedralGroup.r 1 ^ 2) ∧
      (P : Subgroup (DihedralGroup 6)) ⊓ Z = ⊥ ∧
      Nat.card ((P : Subgroup (DihedralGroup 6)).map (QuotientGroup.mk' Z)) = 3) ∧
    Nat.card (Sylow 3 (DihedralGroup 6)) = 1 ∧ Nat.card (Sylow 3 Z) = 1 ∧
    Nat.card (Sylow 3 (DihedralGroup 6 ⧸ Z)) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨d3, d2, -⟩ := DihedralGroups.sylow_of_dihedral (n := 6) (k := 3) (a := 1) rfl (by decide)
  obtain ⟨n3, s3, -, c3, -⟩ := d3 3 1 Nat.prime_three (by decide) (by decide) (by decide)
  have n2 : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 := d2.2.2.1
  have zcomm : ∀ a b : Z, a * b = b * a := by
    have h : ∀ a b : Z, a * b = b * a := by decide
    exact h
  have bar2 (P : Sylow 2 (DihedralGroup 6)) :
      Nat.card ((P : Subgroup _).map (QuotientGroup.mk' Z)) = 2 := by
    obtain ⟨S, hS⟩ := (QuotientInheritance.certificate Z Nat.prime_two P).image
    rw [← QuotientInheritance.bar_eq, ← hS]
    exact card_sylow_group (k := 1) (m := 3) (cQ.trans (by norm_num)) (by norm_num) S
  let P : Sylow 2 (DihedralGroup 6) := Sylow.ofCard P2 (by
    rw [cP2, cD6]
    have : Nat.factorization 12 2 = 2 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [this]; rfl)
  have PP : (P : Subgroup _) = P2 := rfl
  obtain ⟨Q⟩ : Nonempty (Sylow 3 (DihedralGroup 6)) := inferInstance
  have QQ : (Q : Subgroup (DihedralGroup 6)) = zpowers (DihedralGroup.r 1 ^ 2) := by
    have h := s3 Q
    norm_num at h ⊢
    exact h
  have cQ3 : Nat.card (Q : Subgroup (DihedralGroup 6)) = 3 := by rw [s3 Q]; exact c3
  have QZ : (Q : Subgroup _) ⊓ Z = ⊥ := by
    apply (disjoint_of_coprime_natCard ?_).eq_bot
    rw [cQ3, cZ]; decide
  refine ⟨Z_normal, fun x => Iff.rfl, ⟨P, fun x => ?_, ?_, ?_, bar2 P⟩, n2,
    card_sylow_comm Z 2 zcomm, ?_, ⟨Q, QQ, QZ, ?_⟩, n3, card_sylow_comm Z 3 zcomm, ?_⟩
  · have e : DihedralGroup.r (3 : ZMod 6) * DihedralGroup.sr 0 = DihedralGroup.sr 3 := by decide
    rw [e]; exact Iff.rfl
  · rw [PP]; exact inf_eq_right.2 Z_le
  · rw [PP, inf_eq_right.2 Z_le, cZ]
  · rw [(QuotientInheritance.certificate Z Nat.prime_two P).count, PP,
      sup_eq_left.2 Z_le, ← PP]
    exact P.card_eq_index_normalizer.symm.trans n2
  · obtain ⟨S, hS⟩ := (QuotientInheritance.certificate Z Nat.prime_three Q).image
    rw [← QuotientInheritance.bar_eq, ← hS]
    exact card_sylow_group (k := 1) (m := 2) (cQ.trans (by norm_num)) (by norm_num) S
  · have := (QuotientInheritance.certificate Z Nat.prime_three Q).divides
    rw [n3] at this
    exact Nat.dvd_one.1 this

/-! ### Small symmetric groups -/

lemma cS4 : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl
lemma cS3 : Nat.card (Perm (Fin 3)) = 6 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

/-- A subgroup of order `p^k` in a group of order `p^k m`, `p ∤ m`, is a Sylow subgroup. -/
def mkSylow {G : Type*} [Group G] [Finite G] {p k m : ℕ} [hp : Fact p.Prime] (P : Subgroup G)
    (hP : Nat.card P = p ^ k) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) : Sylow p G :=
  Sylow.ofCard P (by
    have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
    rw [hP, hG, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) m0]
    simp [hp.out.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm])

lemma card_zp {α : Type*} [DecidableEq α] [Fintype α] (g : Perm α) (p : ℕ) [Fact p.Prime]
    (h : g ^ p = 1) (h1 : g ≠ 1) : Nat.card (zpowers g) = p := by
  rw [Nat.card_zpowers, orderOf_eq_prime h h1]

/-- A Sylow `p`-subgroup of prime index `q`, with two different ones: there are `q`. -/
lemma card_sylow_prime_index {G : Type*} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (P Q : Sylow p G) (ne : P ≠ Q) (i : (P : Subgroup G).index = q) :
    Nat.card (Sylow p G) = q := by
  have d : Nat.card (Sylow p G) ∣ q := i ▸ P.card_dvd_index
  rcases (Nat.dvd_prime hq).1 d with h | h
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    exact (ne (Subsingleton.elim _ _)).elim
  · exact h

lemma index_of_card {G : Type*} [Group G] [Finite G] (P : Subgroup G) {a b : ℕ}
    (hP : Nat.card P = a) (hG : Nat.card G = a * b) : P.index = b := by
  have h := P.card_mul_index
  rw [hP, hG] at h
  exact Nat.eq_of_mul_eq_mul_left (hP ▸ Nat.card_pos) h

lemma card_two {α : Type*} [DecidableEq α] [Fintype α] (i j : α) (h : i ≠ j) :
    Nat.card (zpowers (swap i j)) = 2 :=
  card_zp _ 2 (by rw [sq, swap_mul_self]) (fun e => h (swap_eq_one_iff.1 e))

def syl3 (i j : Fin 3) (h : i ≠ j) : Sylow 2 (Perm (Fin 3)) :=
  mkSylow (p := 2) (k := 1) (m := 3) (zpowers (swap i j)) (card_two i j h) cS3 (by decide)

lemma n2S3 : Nat.card (Sylow 2 (Perm (Fin 3))) = 3 := by
  refine card_sylow_prime_index Nat.prime_three (syl3 0 1 (by decide)) (syl3 0 2 (by decide)) ?_
    (index_of_card (a := 2) _ (card_two (0 : Fin 3) 1 (by decide)) cS3)
  intro e
  have m : swap (0 : Fin 3) 2 ∈ zpowers (swap (0 : Fin 3) 1) := by
    change swap (0 : Fin 3) 2 ∈ (syl3 0 1 (by decide) : Subgroup _)
    rw [e]; exact mem_zpowers _
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 m
  have := Perm.zpow_apply_eq_self_of_apply_eq_self (f := swap (0 : Fin 3) 1) (x := 2)
    (by decide) n
  rw [hn] at this
  exact absurd this (by decide)

/-! ### Exercise 2 -/

/-- `x.grp.sylow.normalisers-and-inheritance.02.solution`. -/
theorem ni02 :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      ∀ S : Sylow p G, (S : Subgroup G) ≤ N →
        (∀ X : Subgroup (G ⧸ N), IsPGroup p X → X = ⊥) ∧
        Nat.card (Sylow p (G ⧸ N)) = 1 ∧
        (S : Subgroup G).map (QuotientGroup.mk' N) = ⊥ ∧
        ∃ T : Sylow p (G ⧸ N), (T : Subgroup _) = (S : Subgroup G).map (QuotientGroup.mk' N)) ∧
    (∃ S : Sylow 3 (Perm (Fin 4)), (S : Subgroup (Perm (Fin 4))) = zpowers (swap 0 1 * swap 1 2) ∧
      (S : Subgroup (Perm (Fin 4))) ≤ alternatingGroup (Fin 4) ∧
      Nat.card (Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) = 2 ∧
      Nonempty (Sylow 3 (Perm (Fin 4) ⧸ alternatingGroup (Fin 4)))) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      (∃ S : Sylow p G, (S : Subgroup G) ≤ N) → IsEmpty (Sylow p (G ⧸ N))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c : Nat.card (zpowers (swap (0 : Fin 4) 1 * swap 1 2)) = 3 :=
    card_zp _ 3 (by decide) (by decide)
  let S : Sylow 3 (Perm (Fin 4)) :=
    mkSylow (p := 3) (k := 1) (m := 8) _ c cS4 (by decide)
  have le : (S : Subgroup _) ≤ alternatingGroup (Fin 4) := by
    change zpowers _ ≤ _
    rw [zpowers_le, Perm.mem_alternatingGroup]; decide
  have two : Nat.card (Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) = 2 := by
    rw [← index_eq_card]
    exact alternatingGroup.index_eq_two
  refine ⟨?_, ⟨S, rfl, le, two, inferInstance⟩, fun h => ?_⟩
  · intro G _ _ N _ p hp S hS
    have := Fact.mk hp
    have q := QuotientInheritance.certificate N hp S
    have nd : ¬ p ∣ N.index := q.le_iff.1 hS
    have triv : ∀ X : Subgroup (G ⧸ N), IsPGroup p X → X = ⊥ := by
      intro X hX
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hX
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · exact card_eq_one.1 (by simpa using hk)
      · refine (nd ?_).elim
        rw [index_eq_card]
        exact ((dvd_pow_self p k0.ne').trans (hk ▸ dvd_refl _)).trans X.card_subgroup_dvd_card
    have all : ∀ T : Sylow p (G ⧸ N), (T : Subgroup _) = ⊥ := fun T => triv _ T.isPGroup
    have bot : (S : Subgroup G).map (QuotientGroup.mk' N) = ⊥ := by
      rw [← QuotientInheritance.bar_eq]; exact (q.trivial_iff).2 hS
    refine ⟨triv, ?_, bot, ?_⟩
    · have : Subsingleton (Sylow p (G ⧸ N)) :=
        ⟨fun a b => Sylow.ext ((all a).trans (all b).symm)⟩
      exact Nat.card_of_subsingleton default
    · exact ⟨default, (all _).trans bot.symm⟩
  · have e := h (Perm (Fin 4)) (alternatingGroup (Fin 4)) 3 Nat.prime_three ⟨S, le⟩
    obtain ⟨T⟩ : Nonempty (Sylow 3 (Perm (Fin 4) ⧸ alternatingGroup (Fin 4))) := inferInstance
    exact e.false T

/-! ### Exercise 3 -/

/-- The three double transpositions of `S₄`; `D i` is the centraliser of the `i`-th. -/
def z : Fin 3 → Perm (Fin 4) := ![swap 0 2 * swap 1 3, swap 0 3 * swap 1 2, swap 0 1 * swap 2 3]
def D (i : Fin 3) : Subgroup (Perm (Fin 4)) := centralizer {z i}
def H : Subgroup (Perm (Fin 4)) := MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)
/-- The transposition of `D i` that fixes `3`. -/
def t : Fin 3 → Perm (Fin 4) := ![swap 0 2, swap 1 2, swap 0 1]

lemma mem_D {i σ} : σ ∈ D i ↔ z i * σ = σ * z i := mem_centralizer_singleton_iff.trans eq_comm
lemma mem_H {σ} : σ ∈ H ↔ σ 3 = 3 := Iff.rfl

instance (i : Fin 3) : DecidablePred (· ∈ D i) := fun _ => decidable_of_iff _ mem_D.symm
instance : DecidablePred (· ∈ H) := fun _ => decidable_of_iff _ mem_H.symm

lemma cD (i : Fin 3) : Nat.card (D i) = 8 := by
  have h : ∀ i, Fintype.card (D i) = 8 := by decide +kernel
  rw [Nat.card_eq_fintype_card]; exact h i
lemma cH : Nat.card H = 6 := by
  have h : Fintype.card H = 6 := by decide +kernel
  rw [Nat.card_eq_fintype_card]; exact h
lemma DH (i : Fin 3) : D i ⊓ H = zpowers (t i) := by
  have h : ∀ i σ, (σ ∈ D i ∧ σ ∈ H) ↔ (σ = 1 ∨ σ = t i) := by decide +kernel
  have two : ∀ i, t i ^ 2 = 1 ∧ t i ≠ 1 ∧ t i ∈ D i ∧ t i ∈ H := by decide +kernel
  apply le_antisymm
  · intro σ hσ
    rcases (h i σ).1 hσ with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  · exact zpowers_le.2 ⟨(two i).2.2.1, (two i).2.2.2⟩
lemma ct (i : Fin 3) : Nat.card (D i ⊓ H : Subgroup _) = 2 := by
  have two : ∀ i, t i ^ 2 = 1 ∧ t i ≠ 1 := by decide +kernel
  rw [DH]; exact card_zp _ 2 (two i).1 (two i).2

def S4syl (i : Fin 3) : Sylow 2 (Perm (Fin 4)) :=
  mkSylow (p := 2) (k := 3) (m := 3) (D i) (cD i) cS4 (by decide)

lemma cDH (i : Fin 3) : Nat.card ((D i).subgroupOf H) = 2 := by
  rw [← ct i, ← inf_subgroupOf_right]
  exact Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv

def Hsyl (i : Fin 3) : Sylow 2 H :=
  mkSylow (p := 2) (k := 1) (m := 3) ((D i).subgroupOf H) (cDH i) cH (by decide)

lemma D_inj : Function.Injective D := by
  intro i j e
  have h : ∀ i j : Fin 3, (∀ σ, σ ∈ D i ↔ σ ∈ D j) → i = j := by decide +kernel
  exact h i j fun σ => by rw [e]

lemma Hsyl_inj : Function.Injective Hsyl := by
  intro i j e
  have e' : (D i).subgroupOf H = (D j).subgroupOf H := congrArg Sylow.toSubgroup e
  rw [subgroupOf_inj, DH, DH] at e'
  have h : ∀ i j : Fin 3, t i = 1 ∨ t i = t j → i = j := by decide +kernel
  have m : t i ∈ zpowers (t j) := e' ▸ mem_zpowers _
  rw [← DH] at m
  have k : ∀ i j : Fin 3, t i ∈ D j → t i ∈ H → i = j := by decide +kernel
  exact k i j m.1 m.2

lemma n2S4 : Nat.card (Sylow 2 (Perm (Fin 4))) = 3 :=
  card_sylow_prime_index Nat.prime_three (S4syl 0) (S4syl 1)
    (fun e => absurd (D_inj (congrArg Sylow.toSubgroup e)) (by decide))
    (index_of_card (a := 8) _ (cD 0) cS4)

lemma n2H : Nat.card (Sylow 2 H) = 3 :=
  card_sylow_prime_index Nat.prime_three (Hsyl 0) (Hsyl 1)
    (fun e => absurd (Hsyl_inj e) (by decide)) (index_of_card (a := 2) _ (cDH 0) cH)

/-- `x.grp.sylow.normalisers-and-inheritance.03.solution`. -/
theorem ni03 :
    (∃ e : Fin 3 ≃ Sylow 2 (Perm (Fin 4)), ∃ f : Fin 3 ≃ Sylow 2 H,
      (∀ i, (e i : Subgroup _) = D i) ∧
      (∀ i, (f i : Subgroup H) = (e i : Subgroup _).subgroupOf H)) ∧
    D 0 ⊓ H = zpowers (swap 0 2) ∧ D 1 ⊓ H = zpowers (swap 1 2) ∧
    D 2 ⊓ H = zpowers (swap 0 1) ∧
    Nat.card H = 6 ∧ Nat.card (Sylow 2 H) = 3 ∧ Nat.card (Sylow 2 (Perm (Fin 4))) = 3 ∧
    ¬ H.Normal ∧
    (∃ P : Sylow 2 (Perm (Fin 3)), ¬ ∃ Q : Sylow 2 (zpowers (swap (0 : Fin 3) 2)),
      (Q : Subgroup _) = (P : Subgroup _).subgroupOf (zpowers (swap (0 : Fin 3) 2))) := by
  have inj : Function.Injective S4syl := fun i j h => D_inj (congrArg Sylow.toSubgroup h)
  have b1 : Function.Bijective S4syl :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨inj, by rw [n2S4, Nat.card_fin]⟩
  have b2 : Function.Bijective Hsyl :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨Hsyl_inj, by rw [n2H, Nat.card_fin]⟩
  refine ⟨⟨Equiv.ofBijective _ b1, Equiv.ofBijective _ b2, fun _ => rfl, fun _ => rfl⟩,
    DH 0, DH 1, DH 2, cH, n2H, n2S4, fun n => ?_, syl3 0 1 (by decide), ?_⟩
  · have := n.conj_mem (swap 0 1) (by rw [mem_H]; decide) (swap 1 3)
    rw [mem_H] at this
    exact absurd this (by decide)
  · rintro ⟨Q, hQ⟩
    have c2 : Nat.card (zpowers (swap (0 : Fin 3) 2)) = 2 := card_two _ _ (by decide)
    have q : Nat.card Q = 2 :=
      card_sylow_group (p := 2) (k := 1) (m := 1) (c2.trans (by norm_num)) (by norm_num) Q
    have bot : (syl3 0 1 (by decide) : Subgroup _).subgroupOf (zpowers (swap (0 : Fin 3) 2)) = ⊥ := by
      rw [subgroupOf_eq_bot, disjoint_iff]
      change zpowers (swap (0 : Fin 3) 1) ⊓ zpowers (swap (0 : Fin 3) 2) = ⊥
      rw [eq_bot_iff]
      rintro x ⟨h1, h2⟩
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 h1
      obtain ⟨m, hm⟩ := mem_zpowers_iff.1 h2
      have a : (swap (0 : Fin 3) 1 ^ n) 2 = 2 :=
        Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) n
      rw [← hm] at a
      rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have s : swap (0 : Fin 3) 2 ^ (2 * k) = 1 := by
          rw [zpow_mul, show swap (0 : Fin 3) 2 ^ (2 : ℤ) = 1 by decide, one_zpow]
        rw [mem_bot, ← hm, s]
      · have s : swap (0 : Fin 3) 2 ^ (2 * k + 1) = swap 0 2 := by
          rw [zpow_add_one, zpow_mul, show swap (0 : Fin 3) 2 ^ (2 : ℤ) = 1 by decide, one_zpow,
            one_mul]
        rw [s] at a
        exact absurd a (by decide)
    have : Nat.card (Q : Subgroup (zpowers (swap (0 : Fin 3) 2))) = 2 := q
    rw [hQ, bot, card_bot] at this
    omega

/-! ### Exercise 4 -/

/-- `x.grp.sylow.normalisers-and-inheritance.04.solution`. -/
theorem ni04 (n : ℕ) (hn : 3 ≤ n) (p : ℕ) (hp : p.Prime) (hd : p ∣ 2 * n) :
    ((∀ P : Sylow p (DihedralGroup n), normalizer ((P : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)) = P) ↔ p = 2) ∧
    (p ≠ 2 → ∀ P : Sylow p (DihedralGroup n), (P : Subgroup (DihedralGroup n)).Normal ∧
      normalizer ((P : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)) ≠ P) := by
  have : NeZero n := ⟨by omega⟩
  have := Fact.mk hp
  obtain ⟨a, k, k2, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 2 (by norm_num)
  have hk : Odd k := Nat.odd_iff.2 (by omega)
  obtain ⟨odd, two, -⟩ := DihedralGroups.sylow_of_dihedral h hk
  have cD : Nat.card (DihedralGroup n) = 2 * n := DihedralGroup.nat_card
  have notsn : p ≠ 2 → ∀ P : Sylow p (DihedralGroup n), (P : Subgroup (DihedralGroup n)).Normal ∧
      normalizer ((P : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)) ≠ P := by
    intro p2 P
    have pn : p ∣ n := by
      rcases (Nat.Prime.dvd_mul hp).1 hd with c | c
      · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 c |> p2).elim
      · exact c
    obtain ⟨b, m, pm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) p hp.ne_one
    have h1 : p ^ b ∣ n := ⟨m, e⟩
    have h2 : ¬ p ^ (b + 1) ∣ n := by
      rintro ⟨c, hc⟩
      refine pm ⟨c, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos b) ?_⟩
      rw [← e, hc, pow_succ, mul_assoc]
    obtain ⟨-, s, -, card, normal, -⟩ := odd p b hp p2 h1 h2
    have nP : (P : Subgroup (DihedralGroup n)).Normal := by rw [s P]; exact normal
    refine ⟨nP, fun c => ?_⟩
    have top : (P : Subgroup (DihedralGroup n)) = ⊤ := by
      rw [← c, normalizer_eq_top_iff.2 nP]
    have : p ^ b = 2 * n := by
      rw [← card, ← s P, top, card_top, cD]
    have d : (2 : ℕ) ∣ p ^ b := this ▸ dvd_mul_right 2 n
    exact p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow d)).symm
  refine ⟨⟨fun all => ?_, ?_⟩, notsn⟩
  · by_contra p2
    obtain ⟨P⟩ : Nonempty (Sylow p (DihedralGroup n)) := inferInstance
    exact (notsn p2 P).2 (all P)
  · rintro rfl
    have G : Nat.card (DihedralGroup n) = 2 ^ (a + 1) * k := by rw [cD, h, pow_succ]; ring
    exact (SelfNormalisingSylow.countTheConjugates G k2).2.2.2.2.2 two.2.2.1

/-! ### Exercise 5 -/

/-- `x.grp.sylow.normalisers-and-inheritance.05.solution`. -/
theorem ni05 (G : Type*) [Group G] [Finite G] (H : Subgroup G) [H.Normal] (p a : ℕ) (hp : p.Prime)
    (h1 : p ^ a ∣ Nat.card H) (h2 : ¬ p ^ (a + 1) ∣ Nat.card H) :
    let Y := {K : Subgroup G | K ≤ H ∧ Nat.card K = p ^ a}
    -- (a)
    (∀ (g : G), ∀ K ∈ Y, K.map (MulAut.conj g).toMonoidHom ∈ Y) ∧
    (∃ act : MulAction G Y, ∀ (g : G) (K : Y),
      (act.smul g K).1 = K.1.map (MulAut.conj g).toMonoidHom) ∧
    -- (b)
    Y.Nonempty ∧ (∀ K ∈ Y, ∀ L ∈ Y, ∃ h ∈ H, K.map (MulAut.conj h).toMonoidHom = L) ∧
    -- (c)
    (∀ K ∈ Y, (∀ g : G, ∃ h ∈ H, ∃ n ∈ normalizer (K : Set G), g = h * n) ∧
      Nat.card Y = (normalizer (K : Set G)).index ∧
    -- (d)
      H.index = H.relIndex (normalizer (K : Set G))) := by
  intro Y
  have := Fact.mk hp
  obtain ⟨b, m, pm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show Nat.card H ≠ 0 from Nat.card_pos.ne') p hp.ne_one
  have ab : a = b := by
    apply le_antisymm
    · by_contra! c
      have d : p ^ (b + 1) ∣ p ^ b * m := e ▸ (pow_dvd_pow p c).trans h1
      rw [pow_succ] at d
      exact pm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos b) d)
    · by_contra! c
      exact h2 ((pow_dvd_pow p c).trans ⟨m, e⟩)
  subst ab
  have stay : ∀ (g : G), ∀ K ∈ Y, K.map (MulAut.conj g).toMonoidHom ∈ Y := by
    rintro g K ⟨le, c⟩
    refine ⟨?_, by rw [card_map_of_injective (MulAut.conj g).injective]; exact c⟩
    rintro x ⟨y, hy, rfl⟩
    exact ‹H.Normal›.conj_mem y (le hy) g
  let act : MulAction G Y :=
    { smul := fun g K => ⟨K.1.map (MulAut.conj g).toMonoidHom, stay g K.1 K.2⟩
      one_smul := fun K => Subtype.ext (by
        change K.1.map (MulAut.conj (1 : G)).toMonoidHom = K.1
        have : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext; simp
        rw [this, map_id])
      mul_smul := fun g h K => Subtype.ext (by
        change K.1.map (MulAut.conj (g * h)).toMonoidHom =
          (K.1.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
        rw [map_map]; congr 1; ext; simp [mul_assoc]) }
  have syl : ∀ K ∈ Y, ∃ S : Sylow p H, (S : Subgroup H) = K.subgroupOf H := by
    rintro K ⟨le, c⟩
    refine ⟨mkSylow (p := p) (k := a) (m := m) (K.subgroupOf H) ?_ e pm, rfl⟩
    rw [← c]
    exact Nat.card_congr (subgroupOfEquivOfLe le).toEquiv
  have trans : ∀ K ∈ Y, ∀ L ∈ Y, ∃ h ∈ H, K.map (MulAut.conj h).toMonoidHom = L := by
    intro K hK L hL
    obtain ⟨S, hS⟩ := syl K hK
    obtain ⟨T, hT⟩ := syl L hL
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H S T
    refine ⟨h, h.2, ?_⟩
    have q : (S : Subgroup H).map (MulAut.conj h).toMonoidHom = T := by
      rw [← hh]; rfl
    rw [hS, hT] at q
    have q' := congrArg (Subgroup.map H.subtype) q
    have comp : H.subtype.comp (MulAut.conj h).toMonoidHom =
        (MulAut.conj (h : G)).toMonoidHom.comp H.subtype := by ext; simp
    rw [map_map, comp, ← map_map, map_subgroupOf_eq_of_le hK.1,
      map_subgroupOf_eq_of_le hL.1] at q'
    exact q'
  have ne : Y.Nonempty := by
    obtain ⟨S⟩ : Nonempty (Sylow p H) := inferInstance
    refine ⟨(S : Subgroup H).map H.subtype, map_subtype_le _, ?_⟩
    rw [card_map_of_injective H.subtype_injective]
    exact card_sylow_group (p := p) (k := a) (m := m) e pm S
  refine ⟨stay, ⟨act, fun _ _ => rfl⟩, ne, trans, fun K hK => ?_⟩
  have mem : ∀ g : G, g ∈ normalizer (K : Set G) ↔ K.map (MulAut.conj g).toMonoidHom = K := by
    intro g
    constructor
    · intro hg
      ext x
      rw [DihedralGroups.mem_map_conj, mem_normalizer_iff''.1 hg x]
    · intro hg
      rw [mem_normalizer_iff'']
      intro x
      rw [← DihedralGroups.mem_map_conj, hg]
  have fr : ∀ g : G, ∃ h ∈ H, ∃ n ∈ normalizer (K : Set G), g = h * n := by
    intro g
    obtain ⟨h, hH, q⟩ := trans K hK _ (stay g K hK)
    refine ⟨h, hH, h⁻¹ * g, (mem _).2 ?_, by group⟩
    have := congrArg (fun L => L.map (MulAut.conj h⁻¹).toMonoidHom) q
    have c (x y : G) (L : Subgroup G) : (L.map (MulAut.conj y).toMonoidHom).map
        (MulAut.conj x).toMonoidHom = L.map (MulAut.conj (x * y)).toMonoidHom := by
      rw [map_map]; congr 1; ext; simp [mul_assoc]
    have one : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext; simp
    rw [c, c, inv_mul_cancel, one, map_id] at this
    exact this.symm
  refine ⟨fr, ?_, ?_⟩
  · let := act
    have : MulAction.IsPretransitive G Y := ⟨fun A B => by
      obtain ⟨h, -, q⟩ := trans A.1 A.2 B.1 B.2
      exact ⟨h, Subtype.ext q⟩⟩
    have st : MulAction.stabilizer G (⟨K, hK⟩ : Y) = normalizer (K : Set G) := by
      ext g
      rw [MulAction.mem_stabilizer_iff, mem, Subtype.ext_iff]
      rfl
    rw [← st, MulAction.index_stabilizer_of_transitive]
  · have top : H ⊔ normalizer (K : Set G) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      obtain ⟨h, hH, n, hn, rfl⟩ := fr g
      exact mul_mem (Subgroup.mem_sup_left hH) (Subgroup.mem_sup_right hn)
    rw [← relIndex_top_right H, ← top, relIndex_sup_left]

/-! ### Exercise 8 -/

/-- `x.grp.sylow.normalisers-and-inheritance.08.solution`. -/
theorem ni08 :
    (Nat.card (alternatingGroup (Fin 3)) = 3 ∧ Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧
      Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 ∧
      Nat.card (Sylow 2 (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = 1 ∧
      ∀ P : Sylow 2 (Perm (Fin 3)),
        (P : Subgroup _).map (QuotientGroup.mk' (alternatingGroup (Fin 3))) = ⊤) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      ¬ p ∣ Nat.card N → Nat.card (Sylow p (G ⧸ N)) = Nat.card (Sylow p G)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      ¬ p ∣ Nat.card N → ∀ P : Sylow p G,
        (P : Subgroup G) ⊓ N = ⊥ ∧
        Nonempty (P ≃* (P : Subgroup G).map (QuotientGroup.mk' N)) ∧
        Nat.card (Sylow p (G ⧸ N)) = (N ⊔ normalizer ((P : Subgroup G) : Set G)).index ∧
        (Nat.card (Sylow p (G ⧸ N)) = Nat.card (Sylow p G) ↔
          N ≤ normalizer ((P : Subgroup G) : Set G))) := by
  have cA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have two : Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    rw [← index_eq_card]; exact alternatingGroup.index_eq_two
  have bar (P : Sylow 2 (Perm (Fin 3))) :
      (P : Subgroup _).map (QuotientGroup.mk' (alternatingGroup (Fin 3))) = ⊤ := by
    obtain ⟨S, hS⟩ :=
      (QuotientInheritance.certificate (alternatingGroup (Fin 3)) Nat.prime_two P).image
    rw [← QuotientInheritance.bar_eq, ← hS]
    refine eq_top_of_card_eq _ ?_
    rw [two]
    exact card_sylow_group (p := 2) (k := 1) (m := 1) (two.trans (by norm_num)) (by norm_num) S
  have one : Nat.card (Sylow 2 (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = 1 := by
    refine card_sylow_comm _ 2 fun a b => ?_
    have : IsCyclic (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := isCyclic_of_prime_card two
    exact IsCyclic.commGroup.mul_comm a b
  refine ⟨⟨cA, n2S3, two, one, bar⟩, fun h => ?_, ?_⟩
  · have := h (Perm (Fin 3)) (alternatingGroup (Fin 3)) 2 Nat.prime_two (by rw [cA]; decide)
    rw [one, n2S3] at this
    exact absurd this (by decide)
  · intro G _ _ N _ p hp nd P
    have := Fact.mk hp
    have q := QuotientInheritance.certificate N hp P
    have bot : (P : Subgroup G) ⊓ N = ⊥ := by
      apply (disjoint_of_coprime_natCard ?_).eq_bot
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup
      rw [hk]
      exact Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 nd)
    have iso : Nonempty (P ≃* (P : Subgroup G).map (QuotientGroup.mk' N)) := by
      refine ⟨MulEquiv.ofBijective ((QuotientGroup.mk' N).subgroupMap (P : Subgroup G))
        ⟨?_, MonoidHom.subgroupMap_surjective _ _⟩⟩
      rw [injective_iff_map_eq_one]
      intro x hx
      have xN : (x : G) ∈ N := (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val hx)
      have : (x : G) ∈ (P : Subgroup G) ⊓ N := ⟨x.2, xN⟩
      rw [bot, mem_bot] at this
      exact Subtype.ext this
    have nz : normalizer (((P : Subgroup G) ⊔ N : Subgroup G) : Set G) =
        N ⊔ normalizer ((P : Subgroup G) : Set G) := by
      apply le_antisymm
      · intro g hg
        let K : Subgroup G := (P : Subgroup G) ⊔ N
        have PK : (P : Subgroup G) ≤ K := le_sup_left
        have conjK : ∀ x ∈ (P : Subgroup G), g * x * g⁻¹ ∈ K := fun x hx =>
          (mem_normalizer_iff.1 hg x).1 (PK hx)
        have gP : ((g • P : Sylow p G) : Subgroup G) ≤ K := by
          intro x hx
          have hx' : x ∈ (P : Subgroup G).map (MulAut.conj g).toMonoidHom := hx
          obtain ⟨y, hy, rfl⟩ := hx'
          exact conjK y hy
        obtain ⟨h, hh⟩ := MulAction.exists_smul_eq K (P.subtype PK) ((g • P).subtype gP)
        have e : (h : G) • P = g • P := by
          have : (h • P).subtype (Sylow.smul_le PK h) = (g • P).subtype gP := by
            rw [← Sylow.smul_subtype]; exact hh
          exact Sylow.subtype_injective this
        have inN : (h : G)⁻¹ * g ∈ normalizer ((P : Subgroup G) : Set G) := by
          exact Sylow.smul_eq_iff_mem_normalizer.1 (by rw [mul_smul, ← e, inv_smul_smul])
        have hK : (h : G) ∈ N ⊔ normalizer ((P : Subgroup G) : Set G) :=
          (sup_le (le_normalizer.trans le_sup_right) le_sup_left : K ≤ _) h.2
        have := mul_mem hK (Subgroup.mem_sup_right (S := N) inN)
        simpa using this
      · refine sup_le (fun n hn => ?_) (fun g hg => ?_)
        · exact le_normalizer (Subgroup.mem_sup_right (S := (P : Subgroup G)) hn)
        · rw [mem_normalizer_iff_map_conj_eq] at hg ⊢
          rw [Subgroup.map_sup, hg, normal_iff_map_conj_eq.1 ‹N.Normal› g]
    have count : Nat.card (Sylow p (G ⧸ N)) =
        (N ⊔ normalizer ((P : Subgroup G) : Set G)).index := by rw [q.count, nz]
    refine ⟨bot, iso, count, ?_⟩
    rw [count, P.card_eq_index_normalizer]
    constructor
    · intro e
      have le : normalizer ((P : Subgroup G) : Set G) ≤
          N ⊔ normalizer ((P : Subgroup G) : Set G) := le_sup_right
      have r := relIndex_mul_index le
      rw [e] at r
      have i0 : (normalizer ((P : Subgroup G) : Set G)).index ≠ 0 := index_ne_zero_of_finite
      have r1 := (mul_eq_right₀ i0).1 r
      exact le_sup_left.trans (relIndex_eq_one.1 r1)
    · intro le
      rw [sup_eq_right.2 le]
      rfl

/-! ### Exercise 9 -/

/-- `x.grp.sylow.normalisers-and-inheritance.09.solution`. -/
theorem ni09 :
    (∃ P : Sylow 2 (zpowers (swap (0 : Fin 3) 1)),
      (P : Subgroup (zpowers (swap (0 : Fin 3) 1))) = ⊤ ∧
      (P : Subgroup (zpowers (swap (0 : Fin 3) 1))).Normal ∧
      ((P : Subgroup (zpowers (swap (0 : Fin 3) 1))).map (zpowers (swap (0 : Fin 3) 1)).subtype) = zpowers (swap 0 1) ∧
      swap 0 2 * swap 0 1 * (swap (0 : Fin 3) 2)⁻¹ = swap 2 1 ∧
      ¬ (zpowers (swap (0 : Fin 3) 1)).Normal) ∧
    (∃ P : Sylow 3 H,
      (P : Subgroup H).map H.subtype = zpowers (swap 0 1 * swap 1 2) ∧
      (P : Subgroup H).index = 2 ∧ (P : Subgroup H).Normal ∧ Nat.card H = 6 ∧
      swap 2 3 * (swap 0 1 * swap 1 2) * (swap (2 : Fin 4) 3)⁻¹ = swap 0 1 * swap 1 3 ∧
      ¬ (zpowers (swap (0 : Fin 4) 1 * swap 1 2)).Normal ∧ ¬ H.Normal) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have nH : ¬ H.Normal := fun n => by
    have := n.conj_mem (swap 0 1) (by rw [mem_H]; decide) (swap 1 3)
    rw [mem_H] at this
    exact absurd this (by decide)
  have n1 : ¬ (zpowers (swap (0 : Fin 3) 1)).Normal := fun n => by
    have m := n.conj_mem _ (mem_zpowers (swap (0 : Fin 3) 1)) (swap 0 2)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 m
    have a : (swap (0 : Fin 3) 1 ^ k) 2 = 2 :=
      Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) k
    rw [hk] at a
    exact absurd a (by decide)
  constructor
  · have c : Nat.card (zpowers (swap (0 : Fin 3) 1)) = 2 := card_two _ _ (by decide)
    let P : Sylow 2 (zpowers (swap (0 : Fin 3) 1)) :=
      mkSylow (p := 2) (k := 1) (m := 1) ⊤ (by rw [card_top]; exact c) (c.trans (by norm_num))
        (by norm_num)
    refine ⟨P, rfl, ?_, ?_, by decide, n1⟩
    · change (⊤ : Subgroup (zpowers (swap (0 : Fin 3) 1))).Normal
      infer_instance
    · change (⊤ : Subgroup (zpowers (swap (0 : Fin 3) 1))).map _ = _
      rw [← MonoidHom.range_eq_map, range_subtype]
  · let g : Perm (Fin 4) := swap 0 1 * swap 1 2
    have le : zpowers g ≤ H := by
      rw [zpowers_le, mem_H]; decide
    have cg : Nat.card (zpowers g) = 3 := card_zp _ 3 (by decide) (by decide)
    have cs : Nat.card ((zpowers g).subgroupOf H) = 3 := by
      rw [← cg]; exact Nat.card_congr (subgroupOfEquivOfLe le).toEquiv
    let P : Sylow 3 H := mkSylow (p := 3) (k := 1) (m := 2) _ cs cH (by decide)
    have i : (P : Subgroup H).index = 2 := index_of_card (a := 3) _ cs cH
    have np : ¬ (zpowers g).Normal := fun n => by
      have m := n.conj_mem _ (mem_zpowers g) (swap 2 3)
      have a := mem_H.1 (le m)
      exact absurd a (by decide)
    exact ⟨P, map_subgroupOf_eq_of_le le, i, normal_of_index_eq_two i, cH, by decide, np, nH⟩

/-! ### Exercise 10 -/

/-- `x.grp.sylow.normalisers-and-inheritance.10.solution`. -/
theorem ni10 :
    let s : Perm (Fin 3) := swap 0 1
    let Δ := zpowers ((s, s) : Perm (Fin 3) × Perm (Fin 3))
    (∀ x, x ∈ Δ ↔ x = 1 ∨ x = (s, s)) ∧ Nat.card Δ = 2 ∧
    (¬ ∃ A B : Subgroup (Perm (Fin 3)), Δ = A.prod B) ∧
    (∃ S : Sylow 2 (Perm (Fin 3) × Perm (Fin 3)),
      (S : Subgroup _) = (zpowers s).prod (zpowers s) ∧ Δ ≤ S ∧ Nat.card S = 4) ∧
    Nat.card (Sylow 2 (Perm (Fin 3) × Perm (Fin 3))) = 9 ∧
    Nat.card (Sylow 3 (Perm (Fin 3) × Perm (Fin 3))) = 1 ∧
    Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧ Nat.card (Sylow 3 (Perm (Fin 3))) = 1 := by
  intro s Δ
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have s1 : s ≠ 1 := by decide
  have s2 : s ^ 2 = 1 := by decide
  have o : orderOf ((s, s) : Perm (Fin 3) × Perm (Fin 3)) = 2 :=
    orderOf_eq_prime (by rw [Prod.pow_mk, s2]; rfl) (fun e => s1 (congrArg Prod.fst e))
  have cd : Nat.card Δ = 2 := by rw [Nat.card_zpowers, o]
  have mem : ∀ x, x ∈ Δ ↔ x = 1 ∨ x = (s, s) := by
    intro x
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 h
      rw [← zpow_mod_orderOf, o]
      rcases Int.emod_two_eq_zero_or_one k with h | h <;> push_cast <;> rw [h]
      · exact Or.inl (zpow_zero _)
      · exact Or.inr (zpow_one _)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have n3 : Nat.card (Sylow 3 (Perm (Fin 3))) = 1 := by
    have c : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    let A : Sylow 3 (Perm (Fin 3)) :=
      mkSylow (p := 3) (k := 1) (m := 2) _ c cS3 (by decide)
    have n : (A : Subgroup (Perm (Fin 3))).Normal := by
      change (alternatingGroup (Fin 3)).Normal
      infer_instance
    have := Sylow.unique_of_normal A n
    exact Nat.card_unique
  have prod (p : ℕ) [Fact p.Prime] : Nat.card (Sylow p (Perm (Fin 3) × Perm (Fin 3))) =
      Nat.card (Sylow p (Perm (Fin 3))) * Nat.card (Sylow p (Perm (Fin 3))) :=
    ((ProductOfTwoGroups.sylow_of_direct_product (p := p)).1
      (G := Perm (Fin 3)) (H := Perm (Fin 3))).2.2
  have c2 : Nat.card (zpowers s) = 2 := card_two _ _ (by decide)
  have c4 : Nat.card ((zpowers s).prod (zpowers s)) = 4 := by
    rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, c2]
  let S : Sylow 2 (Perm (Fin 3) × Perm (Fin 3)) :=
    mkSylow (p := 2) (k := 2) (m := 9) _ c4 (by rw [Nat.card_prod, cS3]; rfl) (by decide)
  refine ⟨mem, cd, ?_, ⟨S, rfl, ?_, c4⟩, by rw [prod 2, n2S3], by rw [prod 3, n3], n2S3, n3⟩
  · rintro ⟨A, B, e⟩
    have m : ((s, s) : Perm (Fin 3) × Perm (Fin 3)) ∈ A.prod B := e ▸ mem_zpowers _
    have m' : ((s, 1) : Perm (Fin 3) × Perm (Fin 3)) ∈ Δ := by
      rw [e]; exact ⟨m.1, one_mem _⟩
    rcases (mem _).1 m' with h | h
    · exact s1 (congrArg Prod.fst h)
    · exact s1 (congrArg Prod.snd h).symm
  · exact zpowers_le.2 ⟨mem_zpowers _, mem_zpowers _⟩

end Arche.Lessons.Sol.L5.C8
