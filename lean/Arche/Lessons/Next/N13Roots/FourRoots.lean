import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two square roots that do not belong together

Residues modulo `N = p * q` are the elements of `ZMod (p * q)`. The greatest common divisor of a
residue and `N` is computed with its representative `ZMod.val` in `0, …, N - 1`.
-/

namespace Arche.Lessons.Next.N13Roots.FourRoots

open Finset

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- A unit modulo `p * q`, as in the prose: a residue divisible neither by `p` nor by `q`. -/
def IsUnitResidue (p q : ℕ) (x : ZMod (p * q)) : Prop := ¬ p ∣ x.val ∧ ¬ q ∣ x.val

instance (p q : ℕ) : DecidablePred (IsUnitResidue p q) := fun _ => instDecidableAnd

/-- The greatest common divisor of `x` and `p * q` is one of the two primes. -/
def Finds (p q : ℕ) (x : ZMod (p * q)) : Prop :=
  Nat.gcd x.val (p * q) = p ∨ Nat.gcd x.val (p * q) = q

instance (p q : ℕ) : DecidablePred (Finds p q) := fun _ => instDecidableOr

/-- The units modulo `p * q`. -/
def units (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Finset (ZMod (p * q)) :=
  univ.filter (IsUnitResidue p q)

/-- The residues with the same square as `y`. -/
def roots (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (y : ZMod (p * q)) : Finset (ZMod (p * q)) :=
  univ.filter fun x => x ^ 2 = y ^ 2

/-! ### The Chinese remainder theorem -/

lemma coprime_of_ne (hpq : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes Fact.out Fact.out).2 hpq

/-- A residue modulo `p * q` as a pair of residues modulo `p` and modulo `q`. -/
noncomputable def crt (hpq : p ≠ q) : ZMod (p * q) ≃+* ZMod p × ZMod q :=
  ZMod.chineseRemainder (coprime_of_ne hpq)

lemma crt_val (hpq : p ≠ q) (x : ZMod (p * q)) :
    crt hpq x = ((x.val : ZMod p), (x.val : ZMod q)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rfl

lemma dvd_left_iff (hpq : p ≠ q) (x : ZMod (p * q)) : p ∣ x.val ↔ (crt hpq x).1 = 0 := by
  rw [crt_val]; exact (ZMod.natCast_eq_zero_iff _ _).symm

lemma dvd_right_iff (hpq : p ≠ q) (x : ZMod (p * q)) : q ∣ x.val ↔ (crt hpq x).2 = 0 := by
  rw [crt_val]; exact (ZMod.natCast_eq_zero_iff _ _).symm

lemma unit_iff (hpq : p ≠ q) (x : ZMod (p * q)) :
    IsUnitResidue p q x ↔ (crt hpq x).1 ≠ 0 ∧ (crt hpq x).2 ≠ 0 := by
  rw [IsUnitResidue, dvd_left_iff hpq, dvd_right_iff hpq]

/-! ### Step 1: four roots -/

/-- Modulo a prime, `(x - y) (x + y) = 0` exactly if `x = y` or `x = -y`. -/
lemma sq_eq_iff {r : ℕ} [Fact r.Prime] (x y : ZMod r) : x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y := by
  have h : x ^ 2 = y ^ 2 ↔ (x - y) * (x + y) = 0 := by
    rw [← sub_eq_zero]; ring_nf
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Modulo an odd prime, `2 y` is not `0` if `y` is not. -/
lemma two_mul_ne {r : ℕ} [Fact r.Prime] (hr : r ≠ 2) {y : ZMod r} (hy : y ≠ 0) : 2 * y ≠ 0 := by
  refine mul_ne_zero (fun h => hr ?_) hy
  have h2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 (by exact_mod_cast h)
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2

/-- The two signs give different residues. -/
lemma ne_neg {r : ℕ} [Fact r.Prime] (hr : r ≠ 2) {y : ZMod r} (hy : y ≠ 0) : y ≠ -y := by
  intro h
  exact two_mul_ne hr hy (by linear_combination h)

/-- The square is determined modulo `p` and modulo `q`: a sign can be chosen for each prime. -/
lemma sq_eq_iff_signs (hpq : p ≠ q) (x y : ZMod (p * q)) :
    x ^ 2 = y ^ 2 ↔
      ((crt hpq x).1 = (crt hpq y).1 ∨ (crt hpq x).1 = -(crt hpq y).1) ∧
      ((crt hpq x).2 = (crt hpq y).2 ∨ (crt hpq x).2 = -(crt hpq y).2) := by
  rw [← (crt hpq).injective.eq_iff, map_pow, map_pow, Prod.ext_iff, Prod.pow_fst, Prod.pow_fst,
    Prod.pow_snd, Prod.pow_snd, sq_eq_iff, sq_eq_iff]

/-- Each combination of signs belongs to exactly one residue, so there are four roots. -/
lemma card_roots (hpq : p ≠ q) (hp : p ≠ 2) (hq : q ≠ 2) {y : ZMod (p * q)}
    (hy : IsUnitResidue p q y) : (roots p q y).card = 4 := by
  obtain ⟨h1, h2⟩ := (unit_iff hpq y).1 hy
  have himg : (roots p q y).map (crt hpq).toEquiv.toEmbedding =
      ({(crt hpq y).1, -(crt hpq y).1} : Finset (ZMod p)) ×ˢ
        ({(crt hpq y).2, -(crt hpq y).2} : Finset (ZMod q)) := by
    ext z
    obtain ⟨x, rfl⟩ := (crt hpq).surjective z
    have hx : crt hpq x ∈ (roots p q y).map (crt hpq).toEquiv.toEmbedding ↔ x ∈ roots p q y :=
      Finset.mem_map' (crt hpq).toEquiv.toEmbedding
    rw [hx]
    simp only [roots, mem_filter, mem_univ, true_and, mem_product, mem_insert, mem_singleton]
    exact sq_eq_iff_signs hpq x y
  rw [← card_map (crt hpq).toEquiv.toEmbedding, himg, card_product, card_pair (ne_neg hp h1),
    card_pair (ne_neg hq h2)]

/-! ### Step 2: the greatest common divisor for each of the four roots -/

omit [Fact p.Prime] in
lemma gcd_eq_left {n : ℕ} (h1 : p ∣ n) (h2 : ¬ q ∣ n) : Nat.gcd n (p * q) = p := by
  have hc : Nat.Coprime q n := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h2
  rw [Nat.Coprime.gcd_mul_right_cancel_right p hc]
  exact Nat.gcd_eq_right h1

omit [Fact q.Prime] in
lemma gcd_eq_right {n : ℕ} (h1 : ¬ p ∣ n) (h2 : q ∣ n) : Nat.gcd n (p * q) = q := by
  rw [mul_comm]; exact gcd_eq_left h2 h1

lemma ne_and_ne_neg (hpq : p ≠ q) (hp : p ≠ 2) {y : ZMod (p * q)} (hy : IsUnitResidue p q y) :
    y ≠ -y := by
  intro h
  refine ne_neg hp ((unit_iff hpq y).1 hy).1 ?_
  have := congrArg (fun z => (crt hpq z).1) h
  simpa using this

/-- For a root with different signs the greatest common divisor is `p` or `q`. -/
lemma finds_of_ne (hpq : p ≠ q) (hp : p ≠ 2) (hq : q ≠ 2) {x y : ZMod (p * q)}
    (hy : IsUnitResidue p q y) (hxy : x ^ 2 = y ^ 2) (h : x ≠ y) (h' : x ≠ -y) :
    Finds p q (x - y) := by
  obtain ⟨h1, h2⟩ := (unit_iff hpq y).1 hy
  obtain ⟨s | s, t | t⟩ := (sq_eq_iff_signs hpq x y).1 hxy
  · exact absurd ((crt hpq).injective (Prod.ext s t)) h
  · left
    refine gcd_eq_left ((dvd_left_iff hpq _).2 ?_) (fun hd => ?_)
    · rw [map_sub, Prod.fst_sub, s, sub_self]
    · rw [dvd_right_iff hpq, map_sub, Prod.snd_sub, t] at hd
      exact two_mul_ne hq h2 (by linear_combination -hd)
  · right
    refine gcd_eq_right (fun hd => ?_) ((dvd_right_iff hpq _).2 ?_)
    · rw [dvd_left_iff hpq, map_sub, Prod.fst_sub, s] at hd
      exact two_mul_ne hp h1 (by linear_combination -hd)
    · rw [map_sub, Prod.snd_sub, t, sub_self]
  · refine absurd ((crt hpq).injective ?_) h'
    rw [map_neg]; exact Prod.ext s t

omit [Fact p.Prime] [Fact q.Prime] in
/-- For `x = y` the greatest common divisor is `N`. -/
lemma gcd_self (y : ZMod (p * q)) : Nat.gcd (y - y).val (p * q) = p * q := by simp

/-- For `x = -y` the greatest common divisor is `1`. -/
lemma gcd_neg (hpq : p ≠ q) (hp : p ≠ 2) (hq : q ≠ 2) {y : ZMod (p * q)}
    (hy : IsUnitResidue p q y) : Nat.gcd (-y - y).val (p * q) = 1 := by
  obtain ⟨h1, h2⟩ := (unit_iff hpq y).1 hy
  refine Nat.Coprime.mul_right
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hd => ?_).symm
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hd => ?_).symm
  · rw [dvd_left_iff hpq, map_sub, map_neg, Prod.fst_sub, Prod.fst_neg] at hd
    exact two_mul_ne hp h1 (by linear_combination -hd)
  · rw [dvd_right_iff hpq, map_sub, map_neg, Prod.snd_sub, Prod.snd_neg] at hd
    exact two_mul_ne hq h2 (by linear_combination -hd)

/-- `N` and `1` are neither `p` nor `q`. -/
lemma not_finds (hpq : p ≠ q) (hp : p ≠ 2) (hq : q ≠ 2) {y : ZMod (p * q)}
    (hy : IsUnitResidue p q y) : ¬ Finds p q (y - y) ∧ ¬ Finds p q (-y - y) := by
  have p1 := (Fact.out : p.Prime).one_lt
  have q1 := (Fact.out : q.Prime).one_lt
  unfold Finds
  rw [gcd_self, gcd_neg hpq hp hq hy]
  refine ⟨?_, by omega⟩
  rintro (h | h) <;> nlinarith

/-- Exactly two of the four roots `x` of `y ^ 2` give `p` or `q`. -/
lemma card_finds_roots (hpq : p ≠ q) (hp : p ≠ 2) (hq : q ≠ 2) {y : ZMod (p * q)}
    (hy : IsUnitResidue p q y) : ((roots p q y).filter fun x => Finds p q (x - y)).card = 2 := by
  have hset : ((roots p q y).filter fun x => Finds p q (x - y)) = roots p q y \ {y, -y} := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton, not_or]
    refine and_congr_right fun hx => ⟨fun hf => ⟨?_, ?_⟩, fun h => ?_⟩
    · rintro rfl; exact (not_finds hpq hp hq hy).1 hf
    · rintro rfl; exact (not_finds hpq hp hq hy).2 hf
    · exact finds_of_ne hpq hp hq hy (by simpa [roots] using hx) h.1 h.2
  have hsub : ({y, -y} : Finset (ZMod (p * q))) ⊆ roots p q y := by
    intro x hx
    rcases (by simpa using hx : x = y ∨ x = -y) with rfl | rfl <;> simp [roots]
  rw [hset, card_sdiff_of_subset hsub, card_roots hpq hp hq hy,
    card_pair (ne_and_ne_neg hpq hp hy)]

/-! ### Step 3: the classes of four -/

/-- A residue with the same square as a unit is a unit. -/
lemma unit_of_sq_eq (hpq : p ≠ q) {x y : ZMod (p * q)} (hy : IsUnitResidue p q y)
    (h : x ^ 2 = y ^ 2) : IsUnitResidue p q x := by
  rw [unit_iff hpq] at hy ⊢
  obtain ⟨s, t⟩ := (sq_eq_iff_signs hpq x y).1 h
  constructor
  · rcases s with s | s <;> rw [s] <;> simp [hy.1]
  · rcases t with t | t <;> rw [t] <;> simp [hy.2]

/-- The class of the units with the square `s = x₀ ^ 2` is the set of roots of `w s`. -/
lemma class_eq (hpq : p ≠ q) {x₀ y : ZMod (p * q)} (hx₀ : IsUnitResidue p q x₀)
    (hy : y ^ 2 = x₀ ^ 2) : (units p q).filter (fun x => x ^ 2 = x₀ ^ 2) = roots p q y := by
  ext x
  simp only [units, roots, mem_filter, mem_univ, true_and, hy]
  exact ⟨fun h => h.2, fun h => ⟨unit_of_sq_eq hpq hx₀ h, h⟩⟩

/-- Exactly half of the units `x` give `p` or `q`: count class by class. -/
lemma half (hpq : p ≠ q) (hp : p ≠ 2) (hq : q ≠ 2) (w : ZMod (p * q) → ZMod (p * q))
    (hw : ∀ x, IsUnitResidue p q x → w (x ^ 2) ^ 2 = x ^ 2) :
    2 * ((units p q).filter fun x => Finds p q (x - w (x ^ 2))).card = (units p q).card := by
  set S := (units p q).image fun x => x ^ 2
  have hall : (units p q).card = ∑ s ∈ S, ((units p q).filter fun x => x ^ 2 = s).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ hx
  have hgood : ((units p q).filter fun x => Finds p q (x - w (x ^ 2))).card =
      ∑ s ∈ S, (((units p q).filter fun x => Finds p q (x - w (x ^ 2))).filter
        fun x => x ^ 2 = s).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ (mem_filter.1 hx).1
  rw [hall, hgood, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hs
  have hu : IsUnitResidue p q x₀ := (mem_filter.1 hx₀).2
  have hy := hw x₀ hu
  have hyu : IsUnitResidue p q (w (x₀ ^ 2)) := unit_of_sq_eq hpq hu hy
  have hclass := class_eq hpq hu hy
  have hsame : ((units p q).filter fun x => Finds p q (x - w (x ^ 2))).filter
      (fun x => x ^ 2 = x₀ ^ 2) =
      (roots p q (w (x₀ ^ 2))).filter fun x => Finds p q (x - w (x₀ ^ 2)) := by
    rw [← hclass, filter_filter, filter_filter]
    refine filter_congr fun x _ => ⟨fun h => ⟨h.2, h.2 ▸ h.1⟩, fun h => ⟨?_, h.1⟩⟩
    rw [h.1]; exact h.2
  show 2 * (((units p q).filter fun x => Finds p q (x - w (x ^ 2))).filter
      (fun x => x ^ 2 = x₀ ^ 2)).card = ((units p q).filter fun x => x ^ 2 = x₀ ^ 2).card
  rw [hsame, hclass, card_finds_roots hpq hp hq hyu, card_roots hpq hp hq hyu]

lemma units_card_pos (hpq : p ≠ q) : 0 < (units p q).card := by
  refine card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, (unit_iff hpq 1).2 ?_⟩⟩
  simp

/-- The `k`-tuples of units in which no trial gives `p` or `q`. -/
def failures (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (w : ZMod (p * q) → ZMod (p * q)) (k : ℕ) :
    Finset (Fin k → ZMod (p * q)) :=
  Fintype.piFinset fun _ => (units p q).filter fun x => ¬ Finds p q (x - w (x ^ 2))

/-- Certifies `nt.computation.four-roots.proof`, which proves `nt.computation.four-roots`.
Part (a), part (b) as a count and as a quotient, the probability `2⁻ᵏ` that `k` independent trials
all fail, and the example `N = 91`. -/
theorem four_roots :
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ 2 → q ≠ 2 → p ≠ q →
      (∀ y : ZMod (p * q), IsUnitResidue p q y →
        (univ.filter fun x : ZMod (p * q) => x ^ 2 = y ^ 2).card = 4 ∧
        y ∈ (univ.filter fun x : ZMod (p * q) => x ^ 2 = y ^ 2) ∧
        -y ∈ (univ.filter fun x : ZMod (p * q) => x ^ 2 = y ^ 2) ∧ y ≠ -y ∧
        ∀ x : ZMod (p * q), x ^ 2 = y ^ 2 → x ≠ y → x ≠ -y →
          Nat.gcd (x - y).val (p * q) = p ∨ Nat.gcd (x - y).val (p * q) = q) ∧
      (∀ w : ZMod (p * q) → ZMod (p * q),
        (∀ x, IsUnitResidue p q x → w (x ^ 2) ^ 2 = x ^ 2) →
        2 * ((units p q).filter fun x => Finds p q (x - w (x ^ 2))).card = (units p q).card ∧
        (((units p q).filter fun x => Finds p q (x - w (x ^ 2))).card : ℚ) / (units p q).card
          = 1 / 2 ∧
        ∀ k : ℕ, ((failures p q w k).card : ℚ) /
          (Fintype.piFinset fun _ : Fin k => units p q).card = (1 / 2) ^ k)) ∧
    ((univ.filter fun x : ZMod 91 => x ^ 2 = 1) = {1, 27, 64, 90} ∧
      Nat.gcd (27 - 1) 91 = 13 ∧ Nat.gcd (64 - 1) 91 = 7) := by
  refine ⟨fun p q _ _ hp hq hpq => ⟨fun y hy => ⟨card_roots hpq hp hq hy, by simp, by simp,
    ne_and_ne_neg hpq hp hy, fun x hx h h' => finds_of_ne hpq hp hq hy hx h h'⟩,
    fun w hw => ?_⟩, by decide +kernel, by norm_num, by norm_num⟩
  have hhalf := half hpq hp hq w hw
  have hpos : (0 : ℚ) < (units p q).card := by exact_mod_cast units_card_pos hpq
  have hQ : 2 * (((units p q).filter fun x => Finds p q (x - w (x ^ 2))).card : ℚ) =
      (units p q).card := by exact_mod_cast hhalf
  refine ⟨hhalf, by rw [div_eq_iff hpos.ne']; linarith, fun k => ?_⟩
  have hsum := card_filter_add_card_filter_not (s := units p q)
    (fun x => Finds p q (x - w (x ^ 2)))
  have hsumQ : (((units p q).filter fun x => Finds p q (x - w (x ^ 2))).card : ℚ) +
      ((units p q).filter fun x => ¬ Finds p q (x - w (x ^ 2))).card = (units p q).card := by
    exact_mod_cast hsum
  rw [failures, Fintype.card_piFinset_const, Fintype.card_piFinset_const, Nat.cast_pow,
    Nat.cast_pow, ← div_pow]
  congr 1
  rw [div_eq_iff hpos.ne']; linarith

end Arche.Lessons.Next.N13Roots.FourRoots
