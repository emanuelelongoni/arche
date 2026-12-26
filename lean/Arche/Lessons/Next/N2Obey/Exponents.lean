import Arche.Lessons.Free.HigmanRelations

/-!
# Only squares leave nothing: the exponents `s` in `xᵢ xᵢ₊₁ xᵢ⁻¹ = xᵢ₊₁ˢ`
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Obey.Exponents

/-- The relations `xᵢ xᵢ₊₁ xᵢ⁻¹ = xᵢ₊₁ˢ` round a cycle of `n` elements. The indices are the residues
modulo `n`, so that the element after the last is the first. -/
def Relations {G : Type*} [Group G] (n : ℕ) (s : ℤ) (x : ZMod n → G) : Prop :=
  ∀ i, x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ s

/-! ### Step 1: the exponents -/

/-- For `s = 0` and `s = 2` all the elements are `e`. For `s = 2` this is the cited theorem. -/
lemma all_trivial {G : Type*} [Group G] [Finite G] {n : ℕ} [NeZero n] {s : ℤ}
    (hs : s = 0 ∨ s = 2) {x : ZMod n → G} (h : Relations n s x) (i : ZMod n) : x i = 1 := by
  rcases hs with rfl | rfl
  · have := h (i - 1)
    rwa [sub_add_cancel, zpow_zero, mul_inv_eq_one, mul_eq_left] at this
  · exact (Free.HigmanRelations.noFiniteQuotients (G := G) n).1 x
      (fun i => by exact_mod_cast h i) i

/-- In a commutative group the relations read `xᵢ₊₁ˢ⁻¹ = e`. -/
lemma commutative_iff {G : Type*} [CommGroup G] {n : ℕ} {s : ℤ} {x : ZMod n → G} :
    Relations n s x ↔ ∀ i, x (i + 1) ^ (s - 1) = 1 := by
  refine forall_congr' fun i => ?_
  rw [mul_right_comm, mul_inv_cancel, one_mul, zpow_sub_one, mul_inv_eq_one, eq_comm]

/-- The cyclic group with `d` elements, written multiplicatively. -/
abbrev Cyc (d : ℕ) : Type := Multiplicative (ZMod d)

/-- If `d` divides `s - 1`, the relations hold for all elements of the cyclic group with `d`
elements. -/
lemma cyclic {d n : ℕ} {s : ℤ} (hd : (d : ℤ) ∣ s - 1) (x : ZMod n → Cyc d) : Relations n s x := by
  rw [commutative_iff]
  intro i
  obtain ⟨c, hc⟩ := hd
  have : x (i + 1) ^ d = 1 := by
    apply Multiplicative.toAdd.injective
    simp
  rw [hc, zpow_mul, zpow_natCast, this, one_zpow]

/-- For every other `s` the relations hold for all elements of a cyclic group with at least two
elements: two if `s = 1`, and `|s - 1|` otherwise. -/
lemma counterexample {s : ℤ} (h0 : s ≠ 0) (h2 : s ≠ 2) (n : ℕ) :
    ∃ d : ℕ, 2 ≤ d ∧ (d = if s = 1 then 2 else (s - 1).natAbs) ∧
      ∀ x : ZMod n → Cyc d, Relations n s x := by
  by_cases h1 : s = 1
  · exact ⟨2, le_rfl, by simp [h1], cyclic (by simp [h1])⟩
  · exact ⟨(s - 1).natAbs, by omega, by simp [h1], cyclic (Int.natAbs_dvd.2 dvd_rfl)⟩

/-! ### Step 2: the place in the proof -/

section
variable {G : Type*} [Group G]

/-- Conjugate `k` times. -/
lemma repeated {a b : G} {s : ℤ} (h : a * b * a⁻¹ = b ^ s) (k : ℕ) :
    a ^ k * b * (a ^ k)⁻¹ = b ^ (s ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * b * (a ^ (k + 1))⁻¹ = a * (a ^ k * b * (a ^ k)⁻¹) * a⁻¹ := by
          rw [pow_succ']; group
      _ = (a * b * a⁻¹) ^ (s ^ k) := by rw [ih]; exact map_zpow (MulAut.conj a) b _
      _ = b ^ (s ^ (k + 1)) := by rw [h, ← zpow_mul, pow_succ']

/-- For `k = |a|` and a prime divisor `p` of `|b|` one has `sᵏ ≡ 1` modulo `p`. -/
lemma power_congruent {a b : G} {s : ℤ} (h : a * b * a⁻¹ = b ^ s) {p : ℕ} (hp : p ∣ orderOf b) :
    (s : ZMod p) ^ orderOf a = 1 := by
  have hb := repeated h (orderOf a)
  rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hb
  have : b ^ (s ^ orderOf a - 1) = 1 := by rw [zpow_sub_one, ← hb, mul_inv_cancel]
  have := (Int.natCast_dvd_natCast.2 hp).trans (orderOf_dvd_iff_zpow_eq_one.2 this)
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 this
  push_cast at this
  exact sub_eq_zero.1 this

/-- The step of the proof for `s = 2`, with any exponent `s`: if `p`, the smallest prime divisor of
`|b|`, does not divide `s - 1`, then `|a|` has a prime divisor smaller than `p`. The hypothesis is
used in `ne_one`. -/
lemma smaller_prime [Finite G] {a b : G} {s : ℤ} (h : a * b * a⁻¹ = b ^ s) (hb : b ≠ 1)
    (hs : ¬ ((orderOf b).minFac : ℤ) ∣ s - 1) :
    a ≠ 1 ∧ (orderOf a).minFac < (orderOf b).minFac := by
  set p := (orderOf b).minFac
  have hp : p.Prime := Nat.minFac_prime (mt orderOf_eq_one_iff.1 hb)
  have := Fact.mk hp
  have hk := power_congruent h (Nat.minFac_dvd (orderOf b))
  -- the smallest `d ≥ 1` with `s ^ d ≡ 1`
  let d := orderOf (s : ZMod p)
  have dk : d ∣ orderOf a := orderOf_dvd_of_pow_eq_one hk
  have ne_one : d ≠ 1 := by
    intro hd
    apply hs
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [orderOf_eq_one_iff.1 hd, sub_self]
  have s0 : (s : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (orderOf_pos a).ne'] at hk
    exact zero_ne_one hk
  have dp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one s0)
  have q := Nat.minFac_prime ne_one
  have qk : d.minFac ∣ orderOf a := (Nat.minFac_dvd d).trans dk
  refine ⟨fun h1 => ?_, ?_⟩
  · rw [h1, orderOf_one] at qk
    exact q.not_dvd_one qk
  · have h1 := Nat.minFac_le_of_dvd q.two_le qk
    have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ((Nat.minFac_dvd d).trans dp)
    have := hp.two_le
    omega

end

/-- If a prime `p` divides `s - 1`, the step fails: in the cyclic group with `p` elements the
relation holds for `a = b ≠ e`, and `|a|` has no prime divisor smaller than `p`. -/
lemma step_fails {s : ℤ} {p : ℕ} (hp : p.Prime) (hs : (p : ℤ) ∣ s - 1) :
    ∃ a b : Cyc p, a * b * a⁻¹ = b ^ s ∧ b ≠ 1 ∧ (orderOf b).minFac = p ∧
      ∀ q : ℕ, q.Prime → q ∣ orderOf a → ¬ q < p := by
  have := Fact.mk hp
  let g : Cyc p := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by
    intro h
    exact one_ne_zero (α := ZMod p) (ofAdd_eq_one.1 h)
  have og : orderOf g = p := orderOf_eq_prime (by
    apply Multiplicative.toAdd.injective; simp) hg
  refine ⟨g, g, cyclic (n := 1) hs (fun _ => g) 0, hg, by rw [og, hp.minFac_eq], ?_⟩
  intro q hq hqp
  rw [og, Nat.prime_dvd_prime_iff_eq hq hp] at hqp
  omega

/-- x.grp.obey.exponents.solution.
(a) For `n ≥ 1` and a whole number `s`, all `xᵢ` are always `e` in a finite group exactly if `s` is
`0` or `2`; for each other `s` the relations hold for all elements of a cyclic group with
`2` (if `s = 1`) or `|s - 1| ≥ 2` elements.
(b) The step of the proof for `s = 2` that finds a smaller prime works for the exponent `s` if the
smallest prime divisor `p` of `|b|` does not divide `s - 1`; it fails for every prime `p` that does;
and no prime divides `2 - 1`. -/
theorem exponents :
    (∀ (n : ℕ) [NeZero n] (s : ℤ),
      ((∀ (G : Type) [Group G] [Finite G] (x : ZMod n → G), Relations n s x → ∀ i, x i = 1) ↔
        s = 0 ∨ s = 2) ∧
      (s ≠ 0 → s ≠ 2 → ∃ d : ℕ, 2 ≤ d ∧ (d = if s = 1 then 2 else (s - 1).natAbs) ∧
        ∀ x : ZMod n → Cyc d, Relations n s x)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (a b : G) (s : ℤ), a * b * a⁻¹ = b ^ s → b ≠ 1 →
      ¬ ((orderOf b).minFac : ℤ) ∣ s - 1 →
      a ≠ 1 ∧ (orderOf a).minFac < (orderOf b).minFac) ∧
    (∀ (s : ℤ) (p : ℕ), p.Prime → (p : ℤ) ∣ s - 1 →
      ∃ a b : Cyc p, a * b * a⁻¹ = b ^ s ∧ b ≠ 1 ∧ (orderOf b).minFac = p ∧
        ∀ q : ℕ, q.Prime → q ∣ orderOf a → ¬ q < p) ∧
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 - 1 := by
  refine ⟨fun n _ s => ⟨⟨fun h => ?_, fun hs G _ _ x hx => all_trivial hs hx⟩,
    fun h0 h2 => counterexample h0 h2 n⟩, fun G _ _ a b s => smaller_prime,
    fun s p => step_fails, fun p hp h => ?_⟩
  · by_contra hs
    rw [not_or] at hs
    obtain ⟨d, hd, -, all⟩ := counterexample hs.1 hs.2 n
    have : NeZero d := ⟨by omega⟩
    have : Fact (1 < d) := ⟨hd⟩
    have := h (Cyc d) (fun _ => Multiplicative.ofAdd 1) (all _) 0
    exact one_ne_zero (α := ZMod d) (ofAdd_eq_one.1 this)
  · have : (p : ℤ) ∣ (1 : ℕ) := by simpa using h
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 this)

end Arche.Lessons.Next.N2Obey.Exponents
