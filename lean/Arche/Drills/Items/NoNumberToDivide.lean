import Arche.Developments.NoNumberToDivide.Claim4
import Arche.Developments.NoNumberToDivide.Claim5
import Arche.Developments.NoNumberToDivide.Claim6
import Arche.Lessons.First.W8Whole.CubicFields

/-! Certificates for the drills of `dev.nt.whole.splitting.no-number-to-divide`.

`K5` is the field `ℚ(√-5)` and `𝓞 K5` its ring of whole numbers, which is the ring of all `a + b θ`
with integers `a, b`, where `θ = √-5` (see `ring_eq`). `Nat.card (𝓞 K ⧸ I)` is the number of cosets of
the ideal `I`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.NoNumberToDivide

open NumberField Polynomial Ideal Module
open Arche.Lessons.First.W8Whole CubicSplitting
open Arche.Lessons.First.W8Whole.NormOfPrime (θ el el_eq el_surj θ_sq coe_el)
open Arche.Lessons.Frobenius.Factorisation (absNorm_eq card_red)
open Arche.Developments.NoNumberToDivide

/-- The field `ℚ(√-5)`. -/
abbrev K5 : Type := NormOfPrime.K

/-- The whole numbers of `ℚ(√-5)` are the `a + b √-5`, each in one way. -/
theorem ring_eq : θ ^ 2 = -5 ∧ ∀ z : 𝓞 K5, ∃! c : ℤ × ℤ, z = c.1 + c.2 * θ :=
  ⟨θ_sq, Claim4.certificate.1.2.2.2.2⟩

lemma coords {a b c d : ℤ} (h : (a + b * θ : 𝓞 K5) = c + d * θ) : a = c ∧ b = d := by
  have := (ring_eq.2 (a + b * θ)).unique (y₁ := (a, b)) (y₂ := (c, d)) rfl h
  exact Prod.ext_iff.mp this

/-! ### Sets of multiples -/

/-- The set of the `a + b √-5` for which `m` divides `a + r b`. -/
def cond (m r : ℤ) : Set (𝓞 K5) := {z | ∃ a b : ℤ, z = a + b * θ ∧ m ∣ a + r * b}

/-- The set of the `a + b √-5` for which `3` divides `b`. -/
def second : Set (𝓞 K5) := {z | ∃ a b : ℤ, z = a + b * θ ∧ 3 ∣ b}

/-- With every number the set contains its product with `√-5`. -/
def Closed (A : Set (𝓞 K5)) : Prop := ∀ z ∈ A, z * θ ∈ A

lemma mem_cond {m r a b : ℤ} : (a + b * θ : 𝓞 K5) ∈ cond m r ↔ m ∣ a + r * b := by
  constructor
  · rintro ⟨c, d, h, k⟩
    obtain ⟨rfl, rfl⟩ := coords h
    exact k
  · exact fun h => ⟨a, b, rfl, h⟩

lemma mem_second {a b : ℤ} : (a + b * θ : 𝓞 K5) ∈ second ↔ 3 ∣ b := by
  constructor
  · rintro ⟨c, d, h, k⟩
    obtain ⟨rfl, rfl⟩ := coords h
    exact k
  · exact fun h => ⟨a, b, rfl, h⟩

lemma times (a b : ℤ) : (a + b * θ) * θ = ((-5 * b : ℤ) : 𝓞 K5) + a * θ := by
  push_cast; linear_combination (b : 𝓞 K5) * θ_sq

/-- The condition "`m` divides `a + r b`" survives the multiplication exactly if `m` divides
`r ^ 2 + 5`. -/
theorem closed_iff (m r : ℤ) : Closed (cond m r) ↔ m ∣ r ^ 2 + 5 := by
  constructor
  · intro h
    have := h (((-r : ℤ) : 𝓞 K5) + (1 : ℤ) * θ) (mem_cond.mpr ⟨0, by ring⟩)
    rw [times, mem_cond] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨-k, by linear_combination -hk⟩
  · rintro ⟨k, hk⟩ _ ⟨a, b, rfl, l, hl⟩
    rw [times, mem_cond]
    exact ⟨r * l - k * b, by linear_combination r * hl - b * hk⟩

/-- The first, the fourth and the fifth set contain with every number its product with `√-5`, the
second and the third do not, with the counterexamples of the notes. The general rule, the product and
the numbers of the explanation; and all the sets are closed under sums. -/
theorem closed_sets :
    (Closed (cond 3 1) ∧ ¬ Closed second ∧ ¬ Closed (cond 7 1) ∧ Closed (cond 7 3) ∧
      Closed (cond 2 1)) ∧
    -- the notes
    ((1 : 𝓞 K5) ∈ second ∧ θ ∉ second) ∧
    ((1 - θ : 𝓞 K5) ∈ cond 7 1 ∧ (1 - θ) * θ = 5 + θ ∧ (5 + θ : 𝓞 K5) ∉ cond 7 1) ∧
    -- the explanation
    (∀ a b : ℤ, (a + b * θ) * θ = -5 * b + a * θ) ∧
    (∀ m r a b : ℤ, m ∣ a + r * b → (m ∣ -5 * b + r * a ↔ m ∣ -(r ^ 2 + 5) * b)) ∧
    (∀ m r : ℤ, Closed (cond m r) ↔ m ∣ r ^ 2 + 5) ∧
    ((1 : ℤ) ^ 2 + 5 = 6 ∧ (3 : ℤ) ^ 2 + 5 = 14) ∧
    -- closed under sums
    ((∀ m r : ℤ, ∀ z ∈ cond m r, ∀ w ∈ cond m r, z + w ∈ cond m r) ∧
      ∀ z ∈ second, ∀ w ∈ second, z + w ∈ second) := by
  have one : (1 : 𝓞 K5) ∈ second := by simpa using mem_second (a := 1) (b := 0)
  have th : θ ∉ second := by simpa using (mem_second (a := 0) (b := 1)).not
  have five : (5 + θ : 𝓞 K5) ∉ cond 7 1 := by
    have := (mem_cond (m := 7) (r := 1) (a := 5) (b := 1)).not.mpr (by norm_num)
    simpa using this
  refine ⟨⟨(closed_iff 3 1).mpr (by norm_num), fun h => th (by simpa using h 1 one),
    (closed_iff 7 1).not.mpr (by norm_num), (closed_iff 7 3).mpr (by norm_num),
    (closed_iff 2 1).mpr (by norm_num)⟩, ⟨one, th⟩,
    ⟨⟨1, -1, by push_cast; ring, by norm_num⟩, by linear_combination -θ_sq, five⟩,
    fun a b => by rw [times]; push_cast; ring, fun m r a b h => ?_, closed_iff,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [show -5 * b + r * a = -(r ^ 2 + 5) * b + r * (a + r * b) by ring]
    exact dvd_add_left (h.mul_left r)
  · rintro m r _ ⟨a, b, rfl, h⟩ _ ⟨c, d, rfl, k⟩
    exact ⟨a + c, b + d, by push_cast; ring, by
      rw [show a + c + r * (b + d) = (a + r * b) + (c + r * d) by ring]; exact dvd_add h k⟩
  · rintro _ ⟨a, b, rfl, h⟩ _ ⟨c, d, rfl, k⟩
    exact ⟨a + c, b + d, by push_cast; ring, dvd_add h k⟩

lemma one_ne : ((-1 : ℤ) : ZMod 3) ≠ (1 : ℤ) := by decide

/-- The first set of the drill `count_cosets` as an ideal. -/
theorem first_ideal : (span {(3 : 𝓞 K5), θ - 1} : Set (𝓞 K5)) = cond 3 1 := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨u, v, rfl⟩ := mem_span_pair.mp hz
    obtain ⟨⟨a, b⟩, rfl, -⟩ := ring_eq.2 u
    obtain ⟨⟨c, d⟩, rfl, -⟩ := ring_eq.2 v
    refine ⟨3 * a - c - 5 * d, 3 * b + c - d, ?_, a + b - 2 * d, by ring⟩
    push_cast
    linear_combination (d : 𝓞 K5) * θ_sq
  · rintro _ ⟨a, b, rfl, k, hk⟩
    refine mem_span_pair.mpr ⟨k, b, ?_⟩
    have := congrArg (Int.cast : ℤ → 𝓞 K5) hk
    push_cast at this
    linear_combination -this

/-- The numbers of cosets are `3` and `21`. The first set is an ideal, and two numbers lie in the same
coset exactly if their `a + b` have the same remainder modulo `3`. For the multiples of any
`α = a + b √-5` the number of cosets is `a ^ 2 + 5 b ^ 2` (for `α = 0` there are infinitely many
cosets, and `Nat.card` is `0`). -/
theorem count_cosets :
    (∃ I : Ideal (𝓞 K5), (I : Set (𝓞 K5)) = cond 3 1) ∧
    (∀ I : Ideal (𝓞 K5), (I : Set (𝓞 K5)) = cond 3 1 →
      Nat.card (𝓞 K5 ⧸ I) = 3 ∧
      ∀ a b c d : ℤ, (Ideal.Quotient.mk I (a + b * θ) = Ideal.Quotient.mk I (c + d * θ) ↔
        (a + b) % 3 = (c + d) % 3)) ∧
    Nat.card (𝓞 K5 ⧸ span {(4 + θ : 𝓞 K5)}) = 21 ∧
    (∀ a b : ℤ, (Nat.card (𝓞 K5 ⧸ span {(a + b * θ : 𝓞 K5)}) : ℤ) = a ^ 2 + 5 * b ^ 2) ∧
    (4 : ℤ) ^ 2 + 5 * 1 ^ 2 = 21 := by
  have gen (a b : ℤ) :
      (Nat.card (𝓞 K5 ⧸ span {(a + b * θ : 𝓞 K5)}) : ℤ) = a ^ 2 + 5 * b ^ 2 := by
    rw [← absNorm_eq, absNorm_span_singleton, Claim4.norm_eq, Int.natAbs_of_nonneg (by positivity)]
  refine ⟨⟨_, first_ideal⟩, fun I hI => ⟨?_, fun a b c d => ?_⟩, ?_, gen, by norm_num⟩
  · obtain rfl : I = span {(3 : 𝓞 K5), θ - 1} := SetLike.coe_injective (hI.trans first_ideal.symm)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    simpa using ((NormOfPrime.split_at 3 1 2 (by norm_num) one_ne).2.1 1).2
  · rw [Ideal.Quotient.eq, ← SetLike.mem_coe, hI,
      show (a + b * θ - (c + d * θ) : 𝓞 K5) = ((a - c : ℤ) : 𝓞 K5) + ((b - d : ℤ) : 𝓞 K5) * θ by
        push_cast; ring, mem_cond]
    omega
  · have := gen 4 1
    norm_num at this
    exact_mod_cast this

/-! ### Three kinds in a quadratic field -/

/-- A value of `√-5` modulo `p`, as an integer. -/
lemma lift_value {p : ℕ} [Fact p.Prime] {x : ZMod p} (h : x ^ 2 = -5) :
    ∃ r k : ℤ, (r : ZMod p) = x ∧ r ^ 2 + 5 = p * k := by
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective x
  have : ((r ^ 2 + 5 : ℤ) : ZMod p) = 0 := by push_cast; rw [h]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  exact ⟨r, k, rfl, hk⟩

/-- Two values modulo `p`: two different prime ideals. -/
theorem two_values {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hx : x ^ 2 = -5) (hy : y ^ 2 = -5)
    (ne : x ≠ y) : ∃ P Q : Ideal (𝓞 K5),
      P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(p : 𝓞 K5)} = P * Q := by
  obtain ⟨r, k, rfl, h⟩ := lift_value hx
  refine Claim4.split_of_root p r k h fun e => ?_
  push_cast at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h | h
  · exact ne h
  · exact ne (by rw [← e, h, neg_neg])

/-- One value modulo `p`: the square of a prime ideal. -/
theorem one_value {p : ℕ} [Fact p.Prime] (h : ∃! x : ZMod p, x ^ 2 = -5) :
    ∃ Q : Ideal (𝓞 K5), Q.IsPrime ∧ span {(p : 𝓞 K5)} = Q ^ 2 := by
  obtain ⟨x, hx, u⟩ := h
  have e : -x = x := u _ (by simpa using hx)
  obtain ⟨r, k, rfl, hk⟩ := lift_value hx
  have : ((2 * r : ℤ) : ZMod p) = 0 := by push_cast; linear_combination -e
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have h := kummer (p := p) θ NormOfPrime.gen NormOfPrime.adjoin_top ![lin r] ![2] (by simp)
    (by simpa using lin_ok p r) (Function.injective_of_subsingleton _) (by
      have e : (X ^ 2 + 5 : ℤ[X]) = lin r ^ 2 + C (p : ℤ) * (C m * X + C (k - m * r)) := by
        have h1 := congrArg (C : ℤ → ℤ[X]) hm
        have h2 := congrArg (C : ℤ → ℤ[X]) hk
        simp only [C_mul, C_add, C_pow, C_ofNat] at h1 h2
        rw [lin, C_sub, C_mul]
        linear_combination X * h1 + h2 - C r * h1
      rw [NormOfPrime.minpoly_θ, map_eq p e]
      simp)
  exact ⟨_, (h.2.1 0).1, by simpa using h.1⟩

/-- `p` stays a prime ideal exactly if there is no value modulo `p`. -/
theorem prime_iff (p : ℕ) [Fact p.Prime] :
    (span {(p : 𝓞 K5)}).IsPrime ↔ ¬ ∃ x : ZMod p, x ^ 2 = -5 := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro pr ⟨x, hx⟩
    obtain ⟨r, k, -, h⟩ := lift_value hx
    have e : ((r : 𝓞 K5) + (1 : ℤ) * θ) * (r + (-1 : ℤ) * θ) = p * k := by
      have := congrArg (Int.cast : ℤ → 𝓞 K5) h
      push_cast at this ⊢
      linear_combination this - θ_sq
    have no (u : ℤ) (hu : u = 1 ∨ u = -1) : (r + u * θ : 𝓞 K5) ∉ span {(p : 𝓞 K5)} := by
      intro m
      obtain ⟨z, hz⟩ := mem_span_singleton.mp m
      obtain ⟨⟨a, b⟩, rfl, -⟩ := ring_eq.2 z
      have := (coords (a := r) (b := u) (c := p * a) (d := p * b) (by
        rw [hz]; push_cast; ring)).2
      have d : (p : ℤ) ∣ 1 := by
        rcases hu with rfl | rfl
        · exact ⟨b, this⟩
        · exact ⟨-b, by linear_combination -this⟩
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) d)
    rcases pr.mem_or_mem (e ▸ mem_span_singleton.mpr ⟨_, rfl⟩ :
      ((r : 𝓞 K5) + (1 : ℤ) * θ) * (r + (-1 : ℤ) * θ) ∈ _) with m | m
    · exact no 1 (.inl rfl) m
    · exact no (-1) (.inr rfl) m
  · intro no
    have m : (X ^ 2 + 5 : ℤ[X]).Monic := by monicity!
    have dg : ((X ^ 2 + 5 : ℤ[X]).map (Int.castRingHom (ZMod p))).natDegree = 2 := by
      rw [m.natDegree_map]; compute_degree!
    have irr : Irreducible ((X ^ 2 + 5 : ℤ[X]).map (Int.castRingHom (ZMod p))) :=
      no_root (by omega) (by omega) fun x hx =>
        no ⟨x, by linear_combination (by simpa using hx : x ^ 2 + 5 = 0)⟩
    have h := (kummer (p := p) θ NormOfPrime.gen NormOfPrime.adjoin_top ![X ^ 2 + 5] ![1] (by simp)
      (by intro i; fin_cases i; exact ⟨m.map _, irr⟩) (Function.injective_of_subsingleton _)
      (by simp [NormOfPrime.minpoly_θ])).2.1 0
    have z : aeval θ (X ^ 2 + 5 : ℤ[X]) = 0 := by
      rw [map_add, map_pow, aeval_X, θ_sq, map_ofNat]; ring
    simp only [Matrix.cons_val_zero, z] at h
    rw [Set.pair_comm, span_insert_zero] at h
    exact h.1

/-- The same with congruences of integers. -/
lemma value_iff (p : ℕ) [Fact p.Prime] :
    (∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD p]) ↔ ∃ x : ZMod p, x ^ 2 = -5 := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨r, by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).mpr h⟩
  · rintro ⟨x, h⟩
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨r, (ZMod.intCast_eq_intCast_iff _ _ _).mp (by exact_mod_cast h)⟩

lemma squares :
    (Finset.univ.image fun x : ZMod 13 => x ^ 2) = {0, 1, 3, 4, 9, 10, 12} ∧
    (-5 : ZMod 13) = 8 ∧ (8 : ZMod 13) ∉ ({0, 1, 3, 4, 9, 10, 12} : Finset (ZMod 13)) ∧
    (Finset.univ.image fun x : ZMod 17 => x ^ 2) = {0, 1, 2, 4, 8, 9, 13, 15, 16} ∧
    (-5 : ZMod 17) = 12 ∧ (12 : ZMod 17) ∉ ({0, 1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17)) ∧
    (Finset.univ.image fun x : ZMod 19 => x ^ 2) = {0, 1, 4, 5, 6, 7, 9, 11, 16, 17} ∧
    (-5 : ZMod 19) = 14 ∧
    (14 : ZMod 19) ∉ ({0, 1, 4, 5, 6, 7, 9, 11, 16, 17} : Finset (ZMod 19)) := by decide

lemma no_values : (∀ x : ZMod 13, x ^ 2 ≠ -5) ∧ (∀ x : ZMod 17, x ^ 2 ≠ -5) ∧
    (∀ x : ZMod 19, x ^ 2 ≠ -5) := by decide

/-- Among `13, 17, 23, 19, 29` exactly `13`, `17` and `19` have no `r` with `r ^ 2 ≡ -5`, with the
values and the lists of squares of the explanation. For every prime number `p` the ideal `(p)` of the
ring of all `a + b √-5` is a prime ideal exactly if there is no `r`; with two values it is a product of
two different prime ideals, and with one value the square of a prime ideal. -/
theorem which_inert :
    ((¬ ∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD 13]) ∧ (¬ ∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD 17]) ∧
      (∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD 23]) ∧ (¬ ∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD 19]) ∧
      ∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD 29]) ∧
    -- the notes and the explanation
    ((8 ^ 2 ≡ -5 [ZMOD 23] ∧ (8 : ℤ) ^ 2 = 64 ∧ (64 : ℤ) = 3 * 23 - 5) ∧
      13 ^ 2 ≡ -5 [ZMOD 29] ∧ (13 : ℤ) ^ 2 = 169 ∧ (169 : ℤ) = 6 * 29 - 5) ∧
    ((Finset.univ.image fun x : ZMod 13 => x ^ 2) = {0, 1, 3, 4, 9, 10, 12} ∧
      (-5 : ZMod 13) = 8 ∧ (8 : ZMod 13) ∉ ({0, 1, 3, 4, 9, 10, 12} : Finset (ZMod 13)) ∧
      (Finset.univ.image fun x : ZMod 17 => x ^ 2) = {0, 1, 2, 4, 8, 9, 13, 15, 16} ∧
      (-5 : ZMod 17) = 12 ∧ (12 : ZMod 17) ∉ ({0, 1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17)) ∧
      (Finset.univ.image fun x : ZMod 19 => x ^ 2) = {0, 1, 4, 5, 6, 7, 9, 11, 16, 17} ∧
      (-5 : ZMod 19) = 14 ∧
      (14 : ZMod 19) ∉ ({0, 1, 4, 5, 6, 7, 9, 11, 16, 17} : Finset (ZMod 19))) ∧
    -- the sentence in brackets, for every prime number
    (∀ p : ℕ, p.Prime →
      ((span {(p : 𝓞 K5)}).IsPrime ↔ ¬ ∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD p])) ∧
    -- the note of the pile
    (∀ p : ℕ, p.Prime →
      ((∃ x y : ZMod p, x ^ 2 = -5 ∧ y ^ 2 = -5 ∧ x ≠ y) → ∃ P Q : Ideal (𝓞 K5),
        P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(p : 𝓞 K5)} = P * Q) ∧
      ((∃! x : ZMod p, x ^ 2 = -5) → ∃ Q : Ideal (𝓞 K5),
        Q.IsPrime ∧ span {(p : 𝓞 K5)} = Q ^ 2)) := by
  obtain ⟨n13, n17, n19⟩ := no_values
  have f13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have f17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have f19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine ⟨⟨?_, ?_, ⟨8, by decide⟩, ?_, ⟨13, by decide⟩⟩, by decide, squares,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact (value_iff 13).not.mpr fun ⟨x, h⟩ => n13 x h
  · exact (value_iff 17).not.mpr fun ⟨x, h⟩ => n17 x h
  · exact (value_iff 19).not.mpr fun ⟨x, h⟩ => n19 x h
  · have : Fact p.Prime := ⟨hp⟩
    rw [value_iff]; exact prime_iff p
  · have : Fact p.Prime := ⟨hp⟩
    exact ⟨fun ⟨x, y, hx, hy, ne⟩ => two_values hx hy ne, one_value⟩

lemma pairs : (∃ x y : ZMod 3, x ^ 2 = -5 ∧ y ^ 2 = -5 ∧ x ≠ y) ∧
    (∃ x y : ZMod 7, x ^ 2 = -5 ∧ y ^ 2 = -5 ∧ x ≠ y) ∧
    (∃ x y : ZMod 29, x ^ 2 = -5 ∧ y ^ 2 = -5 ∧ x ≠ y) ∧
    (∃ x y : ZMod 41, x ^ 2 = -5 ∧ y ^ 2 = -5 ∧ x ≠ y) ∧
    (∃ x y : ZMod 43, x ^ 2 = -5 ∧ y ^ 2 = -5 ∧ x ≠ y) :=
  ⟨⟨1, -1, by decide⟩, ⟨3, -3, by decide⟩, ⟨13, -13, by decide⟩, ⟨6, -6, by decide⟩,
    ⟨9, -9, by decide⟩⟩

lemma not_square {n : ℤ} (k : ℤ) (h0 : 0 ≤ k) (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    ¬ IsSquare n := by
  rintro ⟨x, rfl⟩
  have a : k < |x| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg x) (by rw [sq_abs]; linarith [sq x])
  have b : |x| < k + 1 := lt_of_pow_lt_pow_left₀ 2 (by omega) (by rw [sq_abs]; linarith [sq x])
  omega

/-- `43` is not of the form `a ^ 2 + 5 b ^ 2`. -/
lemma no_43 (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 43 := by
  intro h
  have b1 : b ≤ 2 := by nlinarith [sq_nonneg a]
  have b2 : -2 ≤ b := by nlinarith [sq_nonneg a]
  have key (n : ℤ) (e : a ^ 2 = n) : IsSquare n := ⟨a, by rw [← e, sq]⟩
  interval_cases b
  · exact not_square 4 (by norm_num) (by norm_num) (by norm_num) (key 23 (by linarith))
  · exact not_square 6 (by norm_num) (by norm_num) (by norm_num) (key 38 (by linarith))
  · exact not_square 6 (by norm_num) (by norm_num) (by norm_num) (key 43 (by linarith))
  · exact not_square 6 (by norm_num) (by norm_num) (by norm_num) (key 38 (by linarith))
  · exact not_square 4 (by norm_num) (by norm_num) (by norm_num) (key 23 (by linarith))

/-- For each of the five primes `-5` is a square and `(p)` is a product of two different prime ideals;
exactly `29` and `41` are norms. With the numbers of the notes and the explanation. -/
theorem split_but_no_norm :
    -- the premise of the question
    (∀ p ∈ ({3, 7, 29, 41, 43} : Set ℕ), IsSquare (-5 : ZMod p) ∧ ∃ P Q : Ideal (𝓞 K5),
      P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(p : 𝓞 K5)} = P * Q) ∧
    (∀ a b : ℤ, Algebra.norm ℤ (a + b * θ : 𝓞 K5) = a ^ 2 + 5 * b ^ 2) ∧
    -- the five options
    ((¬ ∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = 3) ∧ (¬ ∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = 7) ∧
      (∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = 29) ∧ (∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = 41) ∧
      ¬ ∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = 43) ∧
    -- the notes and the explanation
    ((29 : ℤ) = 3 ^ 2 + 5 * 2 ^ 2 ∧ (41 : ℤ) = 6 ^ 2 + 5 * 1 ^ 2 ∧
      (43 : ℤ) - 5 * 1 ^ 2 = 38 ∧ (43 : ℤ) - 5 * 2 ^ 2 = 23 ∧ (5 : ℤ) * 3 ^ 2 = 45 ∧
      (7 : ℤ) - 5 = 2) ∧
    (∀ a b : ℤ, b ≠ 0 → 5 ≤ a ^ 2 + 5 * b ^ 2) ∧
    (¬ IsSquare (3 : ℤ) ∧ ¬ IsSquare (7 : ℤ) ∧ ¬ IsSquare (2 : ℤ) ∧ ¬ IsSquare (43 : ℤ) ∧
      ¬ IsSquare (38 : ℤ) ∧ ¬ IsSquare (23 : ℤ)) := by
  have go (p : ℕ) (hp : p.Prime) (h : ∃ x y : ZMod p, x ^ 2 = -5 ∧ y ^ 2 = -5 ∧ x ≠ y) :
      IsSquare (-5 : ZMod p) ∧ ∃ P Q : Ideal (𝓞 K5),
        P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(p : 𝓞 K5)} = P * Q := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, y, hx, hy, ne⟩ := h
    exact ⟨⟨x, by rw [← hx, sq]⟩, two_values hx hy ne⟩
  obtain ⟨h3, h7, h29, h41, h43⟩ := pairs
  refine ⟨?_, Claim4.norm_eq, ⟨fun ⟨a, b, h⟩ => (Claim4.no_value a b).1 h,
    fun ⟨a, b, h⟩ => (Claim4.no_value a b).2 h, ⟨3, 2, by norm_num⟩, ⟨6, 1, by norm_num⟩,
    fun ⟨a, b, h⟩ => no_43 a b h⟩, by norm_num, fun a b hb => ?_, ?_⟩
  · rintro p (rfl | rfl | rfl | rfl | rfl)
    exacts [go 3 (by norm_num) h3, go 7 (by norm_num) h7, go 29 (by norm_num) h29,
      go 41 (by norm_num) h41, go 43 (by norm_num) h43]
  · have : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg a]
  · exact ⟨not_square 1 (by norm_num) (by norm_num) (by norm_num),
      not_square 2 (by norm_num) (by norm_num) (by norm_num),
      not_square 1 (by norm_num) (by norm_num) (by norm_num),
      not_square 6 (by norm_num) (by norm_num) (by norm_num),
      not_square 6 (by norm_num) (by norm_num) (by norm_num),
      not_square 4 (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### From a polynomial to prime ideals -/

section unique
variable {K : Type*} [Field K] [NumberField K]

/-- A product of prime ideals that is not `0` determines its factors. -/
theorem unique_factors {s t : Multiset (Ideal (𝓞 K))} (hs : ∀ P ∈ s, P.IsPrime)
    (ht : ∀ P ∈ t, P.IsPrime) (h : s.prod = t.prod) (h0 : t.prod ≠ 0) : s = t := by
  classical
  have irr {u : Multiset (Ideal (𝓞 K))} (hu : ∀ P ∈ u, P.IsPrime) (u0 : u.prod ≠ 0) :
      ∀ P ∈ u, Irreducible P := fun P hP =>
    (Ideal.prime_of_isPrime (fun e => u0 (Multiset.prod_eq_zero (by rw [Ideal.zero_eq_bot, ← e]; exact hP)))
      (hu P hP)).irreducible
  have r := UniqueFactorizationMonoid.factors_unique (irr hs (h ▸ h0)) (irr ht h0)
    (Associated.of_eq h)
  rw [associated_eq_eq] at r
  exact Multiset.rel_eq.mp r

/-- For every number field: if `p𝓞` is the product of the `Q i ^ e i` and `𝓞 / Q i` has `p ^ f i`
elements, the sum of the `e i * f i` is the degree. -/
theorem degree_sum {p : ℕ} (hp : p.Prime) {g : ℕ} (Q : Fin g → Ideal (𝓞 K)) (e f : Fin g → ℕ)
    (h : span {(p : 𝓞 K)} = ∏ i, Q i ^ e i) (c : ∀ i, Nat.card (𝓞 K ⧸ Q i) = p ^ f i) :
    ∑ i, e i * f i = finrank ℚ K := by
  have n := congrArg absNorm h
  rw [absNorm_eq, card_red, map_prod] at n
  have (i : Fin g) : absNorm (Q i ^ e i) = p ^ (e i * f i) := by
    rw [map_pow, absNorm_eq, c, ← pow_mul, mul_comm]
  simp only [this, Finset.prod_pow_eq_pow_sum] at n
  exact (Nat.pow_right_injective hp.two_le n).symm

end unique

lemma no_root_seven : ∀ x : ZMod 7, x ^ 2 + 5 * x + 3 ≠ 0 := by decide

theorem irreducible_seven : Irreducible (X ^ 2 + 5 * X + 3 : (ZMod 7)[X]) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have d : (X ^ 2 + 5 * X + 3 : (ZMod 7)[X]).natDegree = 2 := by compute_degree!
  exact no_root d.ge (by omega) fun x => by simpa using no_root_seven x

theorem factor_seven :
    (X ^ 3 - X - 1 : (ZMod 7)[X]) = (X - 5) * (X ^ 2 + 5 * X + 3) := by
  have c := Claim6.const_zero 7
  push_cast at c
  linear_combination (3 * X + 2) * c

/-- For every number field `K = ℚ(θ)` with `θ ^ 3 = θ + 1` (there is one): the whole numbers are the
`a + b θ + c θ ^ 2`, each in one way; the factorisation modulo `7` is right and its second factor has
no root and is irreducible; `7𝓞` is a product of two different prime ideals with `7` and `49` cosets.
It is a product of prime ideals only in this way, so the other three options are wrong. -/
theorem seven :
    (X ^ 3 - X - 1 : (ZMod 7)[X]) = (X - 5) * (X ^ 2 + 5 * X + 3) ∧
    (∀ x : ZMod 7, x ^ 2 + 5 * x + 3 ≠ 0) ∧
    (Irreducible (X - 5 : (ZMod 7)[X]) ∧ Irreducible (X ^ 2 + 5 * X + 3 : (ZMod 7)[X]) ∧
      (X - 5 : (ZMod 7)[X]) ≠ X ^ 2 + 5 * X + 3 ∧ ¬ Irreducible (X ^ 3 - X - 1 : (ZMod 7)[X])) ∧
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      θ ^ 3 = θ + 1 ∧ IntermediateField.adjoin ℚ {(θ : K)} = ⊤) ∧
    ∀ (K : Type*) [Field K] [NumberField K] (θ : 𝓞 K), θ ^ 3 = θ + 1 →
      IntermediateField.adjoin ℚ {(θ : K)} = ⊤ →
      finrank ℚ K = 3 ∧
      (∀ z : 𝓞 K, ∃! c : Fin 3 → ℤ, z = c 0 + c 1 * θ + c 2 * θ ^ 2) ∧
      -- the second option
      (∃ Q₁ Q₂ : Ideal (𝓞 K), Q₁.IsPrime ∧ Q₂.IsPrime ∧ Q₁ ≠ Q₂ ∧ span {(7 : 𝓞 K)} = Q₁ * Q₂ ∧
        Nat.card (𝓞 K ⧸ Q₁) = 7 ∧ Nat.card (𝓞 K ⧸ Q₂) = 7 ^ 2 ∧
        ∀ s : Multiset (Ideal (𝓞 K)), (∀ P ∈ s, P.IsPrime) → s.prod = span {(7 : 𝓞 K)} →
          s = {Q₁, Q₂}) ∧
      -- the first, the third and the fourth
      ¬ (span {(7 : 𝓞 K)}).IsPrime ∧
      (¬ ∃ P Q : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(7 : 𝓞 K)} = P * Q ∧
        Nat.card (𝓞 K ⧸ P) = 7 ∧ Nat.card (𝓞 K ⧸ Q) = 7) ∧
      ¬ ∃ P Q R : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ R.IsPrime ∧
        span {(7 : 𝓞 K)} = P * Q * R := by
  have f7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have l5 : Irreducible (X - 5 : (ZMod 7)[X]) := by
    simpa only [C_ofNat] using irreducible_X_sub_C (5 : ZMod 7)
  have d2 : (X ^ 2 + 5 * X + 3 : (ZMod 7)[X]).natDegree = 2 := by compute_degree!
  have d1 : (X - 5 : (ZMod 7)[X]).natDegree = 1 := by compute_degree!
  have ne : (X - 5 : (ZMod 7)[X]) ≠ X ^ 2 + 5 * X + 3 := fun e => by rw [e, d2] at d1; omega
  refine ⟨factor_seven, no_root_seven, ⟨l5, irreducible_seven, ne, fun h => ?_⟩,
    ?_, ?_⟩
  · rcases h.isUnit_or_isUnit factor_seven with u | u
    exacts [l5.not_isUnit u, irreducible_seven.not_isUnit u]
  · obtain ⟨K, i, j, θ, h, g⟩ := exists_field
    exact ⟨K, i, j, θ, by linear_combination h, g⟩
  intro K _ _ θ h gen
  have root : θ ^ 3 - θ - 1 = 0 := by linear_combination h
  have three := finrank_eq root gen
  let g : ℤ[X] := X ^ 2 + C 5 * X + C 3
  have gm : g.Monic := by unfold g; monicity!
  have gmap : g.map (Int.castRingHom (ZMod 7)) = X ^ 2 + 5 * X + 3 := by simp [g]
  have lmap : (lin 5).map (Int.castRingHom (ZMod 7)) = X - 5 := by simp [lin]
  obtain ⟨e, pr, inj, -, -⟩ := kummer (p := 7) θ gen (adjoin_top root gen) ![lin 5, g] ![1, 1]
    (by decide)
    (by intro i; fin_cases i; exacts [lin_ok 7 5, ⟨gm.map _, by
      change Irreducible (g.map _); rw [gmap]; exact irreducible_seven⟩])
    (by
      have ne' : (lin 5).map (Int.castRingHom (ZMod 7)) ≠ g.map (Int.castRingHom (ZMod 7)) := by
        rw [lmap, gmap]; exact ne
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h ne'
        | exact absurd h ne'.symm)
    (by
      rw [minpoly_eq root]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, lmap, gmap]
      rw [← factor_seven]; simp [f])
  have p1 := pr 0
  have p2 := pr 1
  have ne12 := inj.ne (show (0 : Fin 2) ≠ 1 by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lmap, gmap, d1, d2] at p1 p2 ne12
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one] at e
  generalize span {((7 : ℕ) : 𝓞 K), aeval θ (lin 5)} = Q₁ at *
  generalize span {((7 : ℕ) : 𝓞 K), aeval θ g} = Q₂ at *
  rw [Nat.cast_ofNat] at e
  have nz : span {(7 : 𝓞 K)} ≠ 0 := by simp
  have uniq : ∀ s : Multiset (Ideal (𝓞 K)), (∀ P ∈ s, P.IsPrime) →
      s.prod = span {(7 : 𝓞 K)} → s = {Q₁, Q₂} := by
    intro s hs h
    have pq : ({Q₁, Q₂} : Multiset (Ideal (𝓞 K))).prod = span {(7 : 𝓞 K)} := by
      rw [e]; exact Multiset.prod_pair _ _
    refine unique_factors hs (fun P hP => ?_) (h.trans pq.symm) (pq ▸ nz)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hP
    rcases hP with rfl | rfl
    exacts [p1.1, p2.1]
  refine ⟨three, fun z => ?_, ⟨Q₁, Q₂, p1.1, p2.1, ne12, e, p1.2, p2.2, uniq⟩, fun hp => ?_, ?_, ?_⟩
  · have B := (CubicFields.nothing_missing gen (θ := (θ : K)) (by
      have := congrArg (algebraMap (𝓞 K) K) root
      simpa only [map_sub, map_pow, map_one, map_zero] using this)).2.2.2.1
    have key (c : Fin 3 → ℤ) : z = c 0 + c 1 * θ + c 2 * θ ^ 2 ↔
        algebraMap (𝓞 K) K z = ∑ i, c i • CubicFields.powers (θ : K) i := by
      rw [← RingOfIntegers.coe_injective.eq_iff]
      simp [Fin.sum_univ_three, CubicFields.powers]
    simp only [key]
    exact B.2 _ z.isIntegral_coe
  · have := congrArg Multiset.card (uniq {span {(7 : 𝓞 K)}} (by simpa using hp) (by simp))
    simp at this
  · rintro ⟨P, Q, -, -, -, h, hP, hQ⟩
    have n := congrArg absNorm h
    have c : absNorm (span {((7 : ℕ) : 𝓞 K)}) = 7 ^ 3 := by rw [absNorm_eq, ← three]; exact card_red
    rw [map_mul, absNorm_eq P, absNorm_eq Q, hP, hQ, ← Nat.cast_ofNat (R := 𝓞 K), c] at n
    norm_num at n
  · rintro ⟨P, Q, R, hP, hQ, hR, h⟩
    have := congrArg Multiset.card (uniq {P, Q, R} (by simp [hP, hQ, hR]) (by
      rw [h]; simp [mul_assoc]))
    simp at this

/-- For every number field: if `p𝓞` is the product of the `Q i ^ e i` and `𝓞 / Q i` has `p ^ f i`
elements, the sum of the `e i * f i` is the degree. In the two cases `𝓞 / Q₂` has `3 ^ 2 = 9` and
`2 ^ 2 = 4` elements. -/
theorem degree_equation :
    (∀ (K : Type*) [Field K] [NumberField K] (p : ℕ), p.Prime → ∀ (g : ℕ)
      (Q : Fin g → Ideal (𝓞 K)) (e f : Fin g → ℕ), (∀ i, (Q i).IsPrime) → Function.Injective Q →
      span {(p : 𝓞 K)} = ∏ i, Q i ^ e i → (∀ i, Nat.card (𝓞 K ⧸ Q i) = p ^ f i) →
      ∑ i, e i * f i = finrank ℚ K) ∧
    (∀ (K : Type*) [Field K] [NumberField K] (Q₁ Q₂ : Ideal (𝓞 K)), finrank ℚ K = 4 →
      Q₁.IsPrime → Q₂.IsPrime → Q₁ ≠ Q₂ → span {(3 : 𝓞 K)} = Q₁ ^ 2 * Q₂ →
      Nat.card (𝓞 K ⧸ Q₁) = 3 →
      Nat.card (𝓞 K ⧸ Q₂) = 9 ∧ ∀ f₂, Nat.card (𝓞 K ⧸ Q₂) = 3 ^ f₂ → f₂ = 2) ∧
    (∀ (K : Type*) [Field K] [NumberField K] (Q₁ Q₂ Q₃ : Ideal (𝓞 K)), finrank ℚ K = 5 →
      Q₁.IsPrime → Q₂.IsPrime → Q₃.IsPrime → Q₁ ≠ Q₂ → Q₁ ≠ Q₃ → Q₂ ≠ Q₃ →
      span {(2 : 𝓞 K)} = Q₁ * Q₂ * Q₃ →
      Nat.card (𝓞 K ⧸ Q₁) = 2 → Nat.card (𝓞 K ⧸ Q₃) = 4 →
      Nat.card (𝓞 K ⧸ Q₂) = 4 ∧ ∀ f₂, Nat.card (𝓞 K ⧸ Q₂) = 2 ^ f₂ → f₂ = 2) ∧
    (2 * 1 + 2 = 4 ∧ 3 ^ 2 = 9 ∧ 1 + 2 + 2 = 5 ∧ 2 ^ 2 = 4) := by
  refine ⟨fun K _ _ p hp g Q e f _ _ h c => degree_sum hp Q e f h c,
    fun K _ _ Q₁ Q₂ d _ _ _ h c => ?_, fun K _ _ Q₁ Q₂ Q₃ d _ _ _ _ _ _ h c c' => ?_, by norm_num⟩
  · have n := congrArg absNorm h
    have r : absNorm (span {((3 : ℕ) : 𝓞 K)}) = 3 ^ 4 := by rw [absNorm_eq, ← d]; exact card_red
    rw [map_mul, map_pow, absNorm_eq Q₁, absNorm_eq Q₂, c, ← Nat.cast_ofNat (R := 𝓞 K), r] at n
    have n9 : Nat.card (𝓞 K ⧸ Q₂) = 9 := by omega
    exact ⟨n9, fun f₂ hf => Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 3))
      (hf.symm.trans n9)⟩
  · have n := congrArg absNorm h
    have r : absNorm (span {((2 : ℕ) : 𝓞 K)}) = 2 ^ 5 := by rw [absNorm_eq, ← d]; exact card_red
    rw [map_mul, map_mul, absNorm_eq Q₁, absNorm_eq Q₂, absNorm_eq Q₃, c, c',
      ← Nat.cast_ofNat (R := 𝓞 K), r] at n
    have n4 : Nat.card (𝓞 K ⧸ Q₂) = 4 := by omega
    exact ⟨n4, fun f₂ hf => Nat.pow_right_injective le_rfl (hf.symm.trans n4)⟩

/-! ### The field `ℚ(√13)` -/

open QuadraticDiscriminant (root)
open Arche.Lessons.QuadraticIdeals.Integers (K)

instance : Fact (¬ IsSquare (13 : ℤ)) :=
  ⟨not_square 3 (by norm_num) (by norm_num) (by norm_num)⟩

theorem sf13 : Squarefree (13 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  exact (by norm_num : Nat.Prime 13).prime.irreducible.squarefree

/-- In `ℚ(√13)`: the whole numbers are the `a + b (1 + √13)/2`, and `2` generates a prime ideal, which
is neither the square of a prime ideal nor a product of two prime ideals. The number `(1 + √13)/2` is
a root of `X ^ 2 - X - 3` and its powers give all whole numbers; this polynomial has the value `1` at
`0` and at `1` modulo `2` and is irreducible. Modulo `2` we have `X ^ 2 - 13 = (X + 1) ^ 2`, but the
`a + b √13` have the index `2` in the whole numbers, so they are not all of them. -/
theorem index_first :
    (root 13 ^ 2 = 13 ∧ finrank ℚ (K 13) = 2) ∧
    (∀ z : K 13, IsIntegral ℤ z ↔ ∃ a b : ℤ, z = a + b * ((1 + root 13) / 2)) ∧
    -- the three options
    ((span {(2 : 𝓞 (K 13))}).IsPrime ∧
      (¬ ∃ Q : Ideal (𝓞 (K 13)), Q.IsPrime ∧ span {(2 : 𝓞 (K 13))} = Q ^ 2) ∧
      ¬ ∃ P Q : Ideal (𝓞 (K 13)), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
        span {(2 : 𝓞 (K 13))} = P * Q) ∧
    -- the polynomial of `(1 + √13)/2`
    (((1 + root 13) / 2) ^ 2 - (1 + root 13) / 2 - 3 = 0 ∧
      ∃ w : 𝓞 (K 13), algebraMap (𝓞 (K 13)) (K 13) w = (1 + root 13) / 2 ∧
        Algebra.adjoin ℤ {w} = ⊤) ∧
    ((∀ x : ZMod 2, x ^ 2 - x - 3 = 1) ∧ (-3 : ZMod 2) = 1 ∧
      Irreducible (X ^ 2 - X - 3 : (ZMod 2)[X])) ∧
    -- the polynomial of `√13`
    (X ^ 2 - 13 : (ZMod 2)[X]) = (X + 1) ^ 2 ∧
    ((∀ z : K 13, z ∈ Claim5.small 13 ↔ ∃ a b : ℤ, z = a + b * root 13) ∧
      (Claim5.small 13).relIndex (Index.wholes (K 13)) = 2 ∧
      ∃ z : K 13, IsIntegral ℤ z ∧ z ∉ Claim5.small 13) := by
  have h8 : (13 : ℤ) % 8 = 5 := by norm_num
  have sq : root 13 ^ 2 = 13 := by simpa using QuadraticDiscriminant.root_sq 13
  have pr := (Claim5.two_prime sf13 h8).1
  have two : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast Claim6.const_zero 2
  have no (P Q : Ideal (𝓞 (K 13))) (hP : P.IsPrime) (hQ : Q.IsPrime) :
      span {(2 : 𝓞 (K 13))} ≠ P * Q := by
    intro h
    have := congrArg Multiset.card (unique_factors (s := {P, Q}) (t := {span {(2 : 𝓞 (K 13))}})
      (by simp [hP, hQ]) (by simpa using pr) (by simp [h]) (by simp))
    simp at this
  have idx := Claim5.index_two sf13 h8
  refine ⟨⟨sq, Claim5.deg_two 13⟩, Claim5.whole_iff sf13 h8,
    ⟨pr, fun ⟨Q, hQ, h⟩ => no Q Q hQ hQ (h.trans (pow_two Q)),
      fun ⟨P, Q, hP, hQ, _, h⟩ => no P Q hP hQ h⟩,
    ⟨by linear_combination sq / 4, Claim5.ω sf13 h8, rfl, Claim5.adjoin_ω sf13 h8⟩,
    ⟨by decide, by decide, by simpa using (Claim5.irreducible_mod_two (d := 13) h8).2⟩,
    by linear_combination (-X - 7) * two, Claim5.mem_small 13, idx.2, ?_⟩
  by_contra! all
  have := AddSubgroup.relIndex_eq_one.mpr (fun z hz => all z hz :
    Index.wholes (K 13) ≤ Claim5.small 13)
  omega

end Arche.Drills.Items.NoNumberToDivide
