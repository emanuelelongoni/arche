import Arche.Lessons.Catalogue.Sylow.SharedS09Blocks
import Arche.Lessons.Catalogue.Sylow.BinomialFreshmanPower

/-! # Sylow subgroups of the symmetric groups, with the factorial split into runs -/

namespace Arche.Lessons.Catalogue.Sylow.SymmetricGroupsByRecursion

open Subgroup Equiv
open Arche.Lessons.Catalogue.Sylow.SharedS09Triangular
open Arche.Lessons.Catalogue.Sylow.SharedS09Blocks
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The case `n = p ^ k` -/

/-- `v_p(t p ^ m + s) = v_p(s)` for `0 < s < p ^ m`. -/
lemma factorization_run (m t : ℕ) {s : ℕ} (h0 : 0 < s) (hs : s < p ^ m) :
    (t * p ^ m + s).factorization p = s.factorization p := by
  refine eq_of_forall_le_iff fun i => ?_
  rw [← hp.out.pow_dvd_iff_le_factorization (by omega),
    ← hp.out.pow_dvd_iff_le_factorization (by omega)]
  rcases le_total i m with hi | hi
  · exact Nat.dvd_add_right ((pow_dvd_pow p hi).mul_left t)
  · have big : ¬ p ^ m ∣ s := fun h => absurd (Nat.le_of_dvd h0 h) (by omega)
    constructor
    · intro h
      exact absurd ((Nat.dvd_add_right (Dvd.intro_left t rfl)).mp ((pow_dvd_pow p hi).trans h)) big
    · intro h
      exact absurd ((pow_dvd_pow p hi).trans h) big

omit hp in
lemma factorization_mul' {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).factorization p = x.factorization p + y.factorization p := by
  rw [Nat.factorization_mul hx hy]; rfl

/-- Inside run `t`, up to its last factor. -/
lemma run_inner (m t : ℕ) {s : ℕ} (hs : s < p ^ m) :
    ((t * p ^ m + s)!).factorization p =
      ((t * p ^ m)!).factorization p + (s !).factorization p := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.factorial_succ,
      factorization_mul' (by omega) (Nat.factorial_ne_zero _),
      factorization_mul' (by omega) (Nat.factorial_ne_zero _), ih (by omega), add_assoc,
      factorization_run m t s.succ_pos hs]
    ring

/-- Run `t` contributes as much as `(p ^ m)!`, and the exponent of `t + 1` in addition. -/
lemma run (m t : ℕ) : (((t + 1) * p ^ m)!).factorization p =
    ((t * p ^ m)!).factorization p + ((p ^ m)!).factorization p + (t + 1).factorization p := by
  obtain ⟨s, hs⟩ : ∃ s, p ^ m = s + 1 :=
    ⟨p ^ m - 1, by have := pow_pos hp.out.pos m; omega⟩
  have h1 := run_inner (p := p) m t (s := s) (by omega)
  have h2 : ((t + 1) * p ^ m)! = ((t + 1) * p ^ m) * (t * p ^ m + s)! := by
    rw [show (t + 1) * p ^ m = (t * p ^ m + s) + 1 by rw [add_mul, one_mul]; omega,
      Nat.factorial_succ]
  have h3 : (p ^ m)! = p ^ m * s ! := by rw [hs, Nat.factorial_succ]
  have hq : p ^ m ≠ 0 := by omega
  rw [h2, factorization_mul' (Nat.mul_ne_zero t.succ_ne_zero hq) (Nat.factorial_ne_zero _), h1,
    factorization_mul' t.succ_ne_zero hq, h3, factorization_mul' hq (Nat.factorial_ne_zero _)]
  ring

/-- `e_{m+1} = p e_m + 1`. -/
theorem power_succ (m : ℕ) :
    ((p ^ (m + 1))!).factorization p = p * ((p ^ m)!).factorization p + 1 := by
  have early : ∀ t < p, ((t * p ^ m)!).factorization p = t * ((p ^ m)!).factorization p := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      rw [run, ih (by omega), Nat.factorization_eq_zero_of_not_dvd
        fun h => absurd (Nat.le_of_dvd t.succ_pos h) (by omega)]
      ring
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  have h := run (p := p) m q
  rw [← hq, early q (by omega), hp.out.factorization_self] at h
  rw [pow_succ', h]
  conv_rhs => rw [show p * ((p ^ m)!).factorization p =
    (q + 1) * ((p ^ m)!).factorization p from
      congrArg (fun x => x * ((p ^ m)!).factorization p) hq]
  ring

omit hp in
lemma geom_succ (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), p ^ i = p * ∑ i ∈ Finset.range k, p ^ i + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ => pow_succ' p i

theorem power (k : ℕ) : ((p ^ k)!).factorization p = ∑ i ∈ Finset.range k, p ^ i := by
  induction k with
  | zero => simp
  | succ m ih => rw [power_succ, ih, geom_succ]

/-- The order of `W_k`, by the same recursion. -/
theorem order_by_blocks (k : ℕ) : Nat.card (W p k) = p ^ ∑ i ∈ Finset.range k, p ^ i := by
  induction k with
  | zero => simpa using card_zero (p := p)
  | succ m ih => rw [card_succ, ih, geom_succ, pow_succ', ← pow_mul, mul_comm (∑ _ ∈ _, _) p]

/-! ### General `n` -/

/-- Choosing `c` blocks of size `p ^ j` out of `p ^ j (c + p T)` points: the number of ways, a
product of binomial coefficients, is prime to `p` when `c < p`. -/
lemma choose_blocks (j T : ℕ) {c : ℕ} (hc : c < p) :
    ∃ K, ¬ p ∣ K ∧ (p ^ j * (c + p * T))! = K * ((p ^ j)!) ^ c * (p ^ j * (p * T))! := by
  induction c with
  | zero => exact ⟨1, hp.out.one_lt.ne' ∘ Nat.dvd_one.mp, by simp⟩
  | succ c ih =>
    obtain ⟨K, hK, e⟩ := ih (by omega)
    have cong := BinomialFreshmanPower.certificate hp.out j
      (m := c + 1 + p * T) (by omega)
    have nd : ¬ p ∣ (p ^ j * (c + 1 + p * T)).choose (p ^ j) := by
      rw [Nat.dvd_iff_mod_eq_zero, cong, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      omega
    refine ⟨(p ^ j * (c + 1 + p * T)).choose (p ^ j) * K, hp.out.not_dvd_mul nd hK, ?_⟩
    have split : p ^ j * (c + 1 + p * T) = p ^ j * (c + p * T) + p ^ j := by ring
    have h := Nat.choose_mul_factorial_mul_factorial
      (show p ^ j ≤ p ^ j * (c + 1 + p * T) by omega)
    rw [show p ^ j * (c + 1 + p * T) - p ^ j = p ^ j * (c + p * T) by omega, e] at h
    rw [← h]; ring

/-- `n!` is the product of the orders of the symmetric groups of the blocks and of a number of
choices prime to `p`; the blocks are chosen in increasing order of size. -/
lemma factorial_split {n r : ℕ} {a : ℕ → ℕ} (h : IsDigits p n r a) {s : ℕ} (hs : s ≤ r + 1) :
    ∃ K, ¬ p ∣ K ∧ n ! = K * (∏ j ∈ Finset.range s, ((p ^ j)!) ^ a j) *
      (p ^ s * ∑ j ∈ Finset.Ico s (r + 1), a j * p ^ (j - s))! := by
  induction s with
  | zero =>
    refine ⟨1, hp.out.one_lt.ne' ∘ Nat.dvd_one.mp, ?_⟩
    have := h.split (Nat.zero_le _)
    rw [Finset.range_zero, Finset.sum_empty, zero_add] at this
    rw [← this]; simp
  | succ s ih =>
    obtain ⟨K, hK, e⟩ := ih (by omega)
    have tail : ∑ j ∈ Finset.Ico s (r + 1), a j * p ^ (j - s) =
        a s + p * ∑ j ∈ Finset.Ico (s + 1) (r + 1), a j * p ^ (j - (s + 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Nat.sub_self, pow_zero, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hj).1
      rw [show s + 1 + d - s = d + 1 by omega, Nat.add_sub_cancel_left, pow_succ]; ring
    obtain ⟨L, hL, e'⟩ := choose_blocks (p := p) s
      (∑ j ∈ Finset.Ico (s + 1) (r + 1), a j * p ^ (j - (s + 1))) (h.lt s (by omega))
    refine ⟨K * L, hp.out.not_dvd_mul hK hL, ?_⟩
    rw [e, tail, e', Finset.prod_range_succ, pow_succ, mul_assoc (p ^ s) p]
    ring

section Young

variable {n r : ℕ} {a : ℕ → ℕ}

/-- The subgroup of the permutations that carry every block onto itself. -/
def young (e : Splitting p n r a) : Subgroup (Perm (Fin n)) := (together e).range

omit hp in
lemma card_young (e : Splitting p n r a) :
    Nat.card (young e) = ∏ j ∈ Finset.range (r + 1), ((p ^ j)!) ^ a j := by
  rw [young, ← Nat.card_congr (MonoidHom.ofInjective (together_injective e)).toEquiv,
    Nat.card_pi, ← prod_blocks fun j => (p ^ j)!]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Nat.card_perm, Nat.card_fin]

omit hp in
/-- `young e` is what its description says. -/
lemma mem_young (e : Splitting p n r a) (g : Perm (Fin n)) :
    g ∈ young e ↔ ∀ b y, ∃ z, g (e ⟨b, y⟩) = e ⟨b, z⟩ := by
  constructor
  · rintro ⟨w, rfl⟩ b y
    exact ⟨w b y, together_apply e w b y⟩
  · intro h
    choose f hf using h
    have hi b : Function.Injective (f b) := fun y y' hy => by
      have h1 := g.injective ((hf b y).trans (hy ▸ (hf b y').symm))
      simpa using e.injective h1
    refine ⟨fun b => Equiv.ofBijective (f b) (Finite.injective_iff_bijective.mp (hi b)),
      Equiv.ext fun x => ?_⟩
    obtain ⟨⟨b, y⟩, rfl⟩ := e.surjective x
    rw [together_apply, hf]
    rfl

/-- The index of this subgroup is prime to `p`. -/
theorem young_index (h : IsDigits p n r a) (e : Splitting p n r a) : ¬ p ∣ (young e).index := by
  obtain ⟨K, hK, hn⟩ := factorial_split h le_rfl
  rw [Finset.Ico_self, Finset.sum_empty, mul_zero, Nat.factorial_zero, mul_one, ← card_young e]
    at hn
  have hi := card_mul_index (young e)
  rw [Nat.card_perm, Nat.card_fin, hn, mul_comm K] at hi
  rwa [Nat.eq_of_mul_eq_mul_left Nat.card_pos hi]

/-- The group `P` of the copies lies in it and has the full power of `p` in its order. -/
theorem general (h : IsDigits p n r a) : (n !).factorization p = exponent p r a := by
  obtain ⟨e⟩ := exists_splitting h
  have hi := card_mul_index (young e)
  rw [Nat.card_perm, Nat.card_fin] at hi
  rw [← hi, factorization_mul' Nat.card_pos.ne' index_ne_zero_of_finite,
    Nat.factorization_eq_zero_of_not_dvd (young_index h e), add_zero, card_young,
    Nat.factorization_prod fun j _ => pow_ne_zero _ (Nat.factorial_ne_zero _), exponent,
    sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.factorization_pow, smul_apply, power, smul_eq_mul]

end Young

/-- Atom: `grp.sylow.sylow-of-sn.proof-recursion-and-index`. -/
theorem certificate (p : ℕ) [hp : Fact p.Prime] : SymmetricSylow p :=
  assemble order_by_blocks power fun _ _ _ h => general h

end Arche.Lessons.Catalogue.Sylow.SymmetricGroupsByRecursion
