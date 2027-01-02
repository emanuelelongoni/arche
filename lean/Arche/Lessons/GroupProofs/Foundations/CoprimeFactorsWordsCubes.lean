import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Coprime factorisations of an element, countable generation, the cube law

Two proofs that an element of order `m * n`, with `m` and `n` coprime, splits in exactly one way into
commuting factors of orders `m` and `n`; the proof that countably many generators give a countable
group, by coding words as products of prime powers; and the proof of the cube law.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CoprimeFactorsWordsCubes

open Subgroup

/-- `x` and `y` commute, have product `g`, and have orders `m` and `n`. -/
def Splits {G : Type*} [Group G] (g : G) (m n : ℕ) (x y : G) : Prop :=
  g = x * y ∧ x * y = y * x ∧ orderOf x = m ∧ orderOf y = n

/-! ## Splitting the exponent `1` -/

/-- Existence for one Bézout pair: `g ^ (v n)` has order `m`. -/
theorem orderOf_bezout {G : Type*} [Group G] {g : G} {m n : ℕ} (hn : 0 < n)
    (hg : orderOf g = m * n) {u v : ℤ} (h : u * m + v * n = 1) : orderOf (g ^ (v * n)) = m := by
  have hgcd : m.gcd v.natAbs = 1 := by
    have := Int.isCoprime_iff_gcd_eq_one.1 (⟨u, n, by linarith⟩ : IsCoprime (m : ℤ) v)
    simpa [Int.gcd] using this
  rcases eq_or_ne v 0 with rfl | hv
  · -- then `m = 1`, and the factor is the identity
    have hm1 : m = 1 := by simpa using hgcd
    simp [hm1]
  · rw [orderOf_zpow' g (mul_ne_zero hv (by exact_mod_cast hn.ne')), hg, Int.natAbs_mul,
      Int.natAbs_natCast, Nat.gcd_mul_right, hgcd, one_mul, Nat.mul_div_cancel _ hn]

/-- Uniqueness: from any splitting `g = x y`, the power `g ^ (v n)` is `x`. -/
theorem bezout_recovers {G : Type*} [Group G] {g x y : G} {m n : ℕ} (hs : Splits g m n x y)
    {u v : ℤ} (h : u * m + v * n = 1) : g ^ (v * n) = x := by
  obtain ⟨rfl, hc, hx, hy⟩ := hs
  have hxm : x ^ (m : ℤ) = 1 := by rw [zpow_natCast, ← hx, pow_orderOf_eq_one]
  have hyn : y ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← hy, pow_orderOf_eq_one]
  calc (x * y) ^ (v * n) = x ^ (v * n) * y ^ (v * n) := Commute.mul_zpow hc _
    _ = x ^ (v * n) := by rw [mul_comm v, zpow_mul y, hyn, one_zpow, mul_one]
    _ = x ^ (1 - m * u) := by congr 1; linarith
    _ = x := by rw [zpow_sub, zpow_mul, hxm, one_zpow, zpow_one, inv_one, mul_one]

/-- `grp.foundations.coprime-factorisation.proof-bezout-split`. The factors are `g ^ (v n)` and
`g ^ (u m)`; their orders come from the order of a power, and any other splitting is computed to have the
same factors. The last three parts are the remarks of the statement: the exponents are not `n` and `m`,
multiplication is a bijection from the commuting pairs onto the elements of order `m n`, and an element of
order four is not a product of two commuting elements of order two. -/
theorem bezoutSplit {G : Type*} [Group G] :
    (∀ (g : G) (m n : ℕ), 0 < m → 0 < n → m.Coprime n → orderOf g = m * n →
      (∃! p : G × G, Splits g m n p.1 p.2) ∧
      (∀ x y : G, Splits g m n x y → x ∈ zpowers g ∧ y ∈ zpowers g ∧
        ∀ u v : ℤ, u * m + v * n = 1 → x = g ^ (v * n) ∧ y = g ^ (u * m)) ∧
      (g ^ n * g ^ m = g ^ (m + n)) ∧ (g ^ n * g ^ m = g ↔ m = 1 ∨ n = 1)) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n →
      Set.BijOn (fun p : G × G => p.1 * p.2)
        {p | p.1 * p.2 = p.2 * p.1 ∧ orderOf p.1 = m ∧ orderOf p.2 = n} {g | orderOf g = m * n}) ∧
    (∀ g : G, orderOf g = 4 → ¬ ∃ x y : G, Splits g 2 2 x y) := by
  have swap : ∀ {g x y : G} {m n : ℕ}, Splits g m n x y → Splits g n m y x :=
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1.trans h2, h2.symm, h4, h3⟩
  have bez : ∀ {m n : ℕ}, m.Coprime n → ∃ u v : ℤ, u * m + v * n = 1 := fun h =>
    Nat.isCoprime_iff_coprime.2 h
  have exist : ∀ (g : G) (m n : ℕ), 0 < m → 0 < n → orderOf g = m * n →
      ∀ u v : ℤ, u * m + v * n = 1 → Splits g m n (g ^ (v * n)) (g ^ (u * m)) := by
    intro g m n hm hn hg u v h
    refine ⟨?_, ?_, orderOf_bezout hn hg h, ?_⟩
    · rw [← zpow_add, add_comm, h, zpow_one]
    · rw [← zpow_add, ← zpow_add, add_comm]
    · exact orderOf_bezout hm (hg.trans (mul_comm _ _)) (by linarith : v * n + u * m = 1)
  have formula : ∀ {g x y : G} {m n : ℕ}, Splits g m n x y → ∀ u v : ℤ, u * m + v * n = 1 →
      x = g ^ (v * n) ∧ y = g ^ (u * m) := fun hs u v h =>
    ⟨(bezout_recovers hs h).symm,
      (bezout_recovers (swap hs) (by linarith : v * _ + u * _ = (1 : ℤ))).symm⟩
  refine ⟨fun g m n hm hn hmn hg => ?_, fun m n hm hn hmn => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨u, v, h⟩ := bez hmn
    refine ⟨⟨(g ^ (v * n), g ^ (u * m)), exist g m n hm hn hg u v h, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨x, y⟩ hs
      exact Prod.ext (formula hs u v h).1 (formula hs u v h).2
    · intro x y hs
      exact ⟨(formula hs u v h).1 ▸ zpow_mem_zpowers g _, (formula hs u v h).2 ▸ zpow_mem_zpowers g _,
        formula hs⟩
    · rw [← pow_add, add_comm]
    · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
      have e : g ^ (b + 1) * g ^ (a + 1) = g ↔ g ^ (a + b + 1) = 1 := by
        rw [← pow_add, show b + 1 + (a + 1) = (a + b + 1) + 1 by ring, pow_succ, mul_eq_right]
      rw [e, ← orderOf_dvd_iff_pow_eq_one, hg]
      constructor
      · intro hd
        have := Nat.le_of_dvd (by omega) hd
        have h0 : a * b = 0 := by nlinarith
        rcases Nat.mul_eq_zero.1 h0 with h | h <;> simp [h]
      · rintro (h | h)
        · obtain rfl : a = 0 := by omega
          simp
        · obtain rfl : b = 0 := by omega
          simp
  · rintro ⟨x, y⟩ ⟨hc, hx, hy⟩
    change orderOf (x * y) = m * n
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hc (by rwa [hx, hy]), hx, hy]
  · rintro ⟨x, y⟩ ⟨hc, hx, hy⟩ ⟨x', y'⟩ ⟨hc', hx', hy'⟩ he
    obtain ⟨u, v, h⟩ := bez hmn
    have h1 := formula (g := x * y) ⟨rfl, hc, hx, hy⟩ u v h
    have h2 := formula (g := x * y) ⟨he, hc', hx', hy'⟩ u v h
    exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
  · intro g hg
    obtain ⟨u, v, h⟩ := bez hmn
    obtain ⟨h1, h2, h3, h4⟩ := exist g m n hm hn hg u v h
    exact ⟨(g ^ (v * n), g ^ (u * m)), ⟨h2, h3, h4⟩, h1.symm⟩
  · rintro g hg ⟨x, y, rfl, hc, hx, hy⟩
    have : (x * y) ^ 2 = 1 := by
      rw [Commute.mul_pow hc, ← hx, pow_orderOf_eq_one, hx, ← hy, pow_orderOf_eq_one, one_mul]
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg] at this
    omega

/-! ## Counting the products -/

/-- `grp.foundations.coprime-factorisation.proof-count-the-products-then-squeeze`. The products of the
subgroups generated by `g ^ n` and `g ^ m` are `m n` different powers of `g`, so `g` is one of them; the
orders of the two factors are forced by their product. For uniqueness the element `x'⁻¹ x = y' y⁻¹` is
killed by both `m` and `n`. -/
theorem countTheProducts {G : Type*} [Group G] (g : G) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) (hg : orderOf g = m * n) :
    (∃! p : G × G, Splits g m n p.1 p.2) ∧
      ∀ x y : G, Splits g m n x y → x ∈ zpowers g ∧ y ∈ zpowers g := by
  have hgn : orderOf (g ^ n) = m := by
    rw [orderOf_pow' g hn.ne', hg, Nat.gcd_eq_right (dvd_mul_left n m), Nat.mul_div_cancel _ hn]
  have hgm : orderOf (g ^ m) = n := by
    rw [orderOf_pow' g hm.ne', hg, Nat.gcd_eq_right (dvd_mul_right m n), Nat.mul_div_cancel_left _ hm]
  have hA : ∀ x ∈ zpowers (g ^ n), orderOf x ∣ m := fun x hx => hgn ▸ orderOf_dvd_of_mem_zpowers hx
  have hB : ∀ x ∈ zpowers (g ^ m), orderOf x ∣ n := fun x hx => hgm ▸ orderOf_dvd_of_mem_zpowers hx
  have one_of : ∀ z : G, orderOf z ∣ m → orderOf z ∣ n → z = 1 := fun z h1 h2 =>
    orderOf_eq_one_iff.1 (Nat.dvd_one.1 (hmn ▸ Nat.dvd_gcd h1 h2))
  have hAg : zpowers (g ^ n) ≤ zpowers g := zpowers_le.2 (pow_mem (mem_zpowers g) n)
  have hBg : zpowers (g ^ m) ≤ zpowers g := zpowers_le.2 (pow_mem (mem_zpowers g) m)
  -- the multiplication map between two finite sets of size `m * n`
  let f : zpowers (g ^ n) × zpowers (g ^ m) → zpowers g :=
    fun p => ⟨p.1 * p.2, mul_mem (hAg p.1.2) (hBg p.2.2)⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ h
    have h : x * y = x₁ * y₁ := congrArg Subtype.val h
    have hz : x₁⁻¹ * x = y₁ * y⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    have h1 : x₁⁻¹ * x = 1 := one_of _ (hA _ (mul_mem (inv_mem hx₁) hx))
      (hz ▸ hB _ (mul_mem hy₁ (inv_mem hy)))
    have h2 : y₁ * y⁻¹ = 1 := hz ▸ h1
    obtain rfl := inv_mul_eq_one.1 h1
    obtain rfl := mul_inv_eq_one.1 h2
    rfl
  have : Finite (zpowers g) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers, hg]; positivity)
  have hcard : Nat.card (zpowers (g ^ n) × zpowers (g ^ m)) = Nat.card (zpowers g) := by
    rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, Nat.card_zpowers, hgn, hgm, hg]
  have hsurj : Function.Surjective f := (hinj.bijective_of_nat_card_le hcard.ge).2
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩ := hsurj ⟨g, mem_zpowers g⟩
  have hxy : x * y = g := congrArg Subtype.val hxy
  have hc : Commute x y := by
    obtain ⟨i, rfl⟩ := hAg hx
    obtain ⟨j, rfl⟩ := hBg hy
    exact (Commute.refl g).zpow_zpow i j
  have hprod : orderOf x * orderOf y = m * n := by
    rw [← hg, ← hxy]
    exact (hc.orderOf_mul_eq_mul_orderOf_of_coprime
      (Nat.Coprime.of_dvd (hA x hx) (hB y hy) hmn)).symm
  have hxle := Nat.le_of_dvd hm (hA x hx)
  have hyle := Nat.le_of_dvd hn (hB y hy)
  have hxm : orderOf x = m := by
    refine le_antisymm hxle (not_lt.1 fun hlt => ?_)
    have : orderOf x * orderOf y < m * n := Nat.mul_lt_mul_of_lt_of_le hlt hyle hn
    omega
  have hyn : orderOf y = n := by
    rw [hxm] at hprod
    exact Nat.eq_of_mul_eq_mul_left hm hprod
  have uniq : ∀ x' y' : G, Splits g m n x' y' → x' = x ∧ y' = y := by
    rintro x' y' ⟨h1, h2, h3, h4⟩
    have hx'g : Commute x' g := by
      change x' * g = g * x'
      rw [h1]
      calc x' * (x' * y') = x' * (y' * x') := by rw [h2]
        _ = x' * y' * x' := (mul_assoc _ _ _).symm
    have hy'g : Commute y' g := by
      change y' * g = g * y'
      rw [h1]
      calc y' * (x' * y') = y' * x' * y' := (mul_assoc _ _ _).symm
        _ = x' * y' * y' := by rw [h2]
    have hx'x : Commute x' x := by
      obtain ⟨i, rfl⟩ := hAg hx
      exact hx'g.zpow_right i
    have hy'y : Commute y' y := by
      obtain ⟨j, rfl⟩ := hBg hy
      exact hy'g.zpow_right j
    have hz : x'⁻¹ * x = y' * y⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, ← hxy, mul_inv_cancel_right]
    have z1 : (x'⁻¹ * x) ^ m = 1 := by
      rw [hx'x.inv_left.mul_pow, inv_pow, ← h3, pow_orderOf_eq_one, h3, ← hxm, pow_orderOf_eq_one,
        inv_one, one_mul]
    have z2 : (x'⁻¹ * x) ^ n = 1 := by
      rw [hz, hy'y.inv_right.mul_pow, inv_pow, ← h4, pow_orderOf_eq_one, h4, ← hyn,
        pow_orderOf_eq_one, inv_one, one_mul]
    have hz1 := one_of _ (orderOf_dvd_of_pow_eq_one z1) (orderOf_dvd_of_pow_eq_one z2)
    exact ⟨inv_mul_eq_one.1 hz1, mul_inv_eq_one.1 (hz ▸ hz1)⟩
  refine ⟨⟨(x, y), ⟨hxy.symm, hc, hxm, hyn⟩, ?_⟩, ?_⟩
  · rintro ⟨x', y'⟩ hs
    exact Prod.ext (uniq _ _ hs).1 (uniq _ _ hs).2
  · intro x' y' hs
    obtain ⟨rfl, rfl⟩ := uniq x' y' hs
    exact ⟨hAg hx, hBg hy⟩

/-! ## Counting words -/

/-- The code of a word: the product of `p i ^ ι (a i)`, with `p i` the `i`-th prime. -/
noncomputable def code {A : Type*} (ι : A → ℕ) (w : List A) : ℕ :=
  ∏ i : Fin w.length, Nat.nth Nat.Prime i ^ ι (w.get i)

/-- The code of a word determines its exponent at each prime. -/
theorem code_factorization {A : Type*} (ι : A → ℕ) (w : List A) (j : ℕ) :
    (code ι w).factorization (Nat.nth Nat.Prime j) =
      if h : j < w.length then ι (w.get ⟨j, h⟩) else 0 := by
  have hp : ∀ i, (Nat.nth Nat.Prime i).Prime := fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hinj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [code, Nat.factorization_prod_apply (S := Finset.univ)
    (g := fun i : Fin w.length => Nat.nth Nat.Prime i ^ ι (w.get i))
    fun i _ => pow_ne_zero _ (hp i).ne_zero]
  simp only [(hp _).factorization_pow, Finsupp.single_apply, hinj.eq_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun hj => hb (Fin.ext (by simpa using hj.symm))
    · simp
  · refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hj => h ?_
    have := i.2
    omega

/-- Unique factorisation makes the code injective when all letters have positive numbers. -/
theorem code_injective {A : Type*} {ι : A → ℕ} (hι : Function.Injective ι) (hpos : ∀ a, 0 < ι a) :
    Function.Injective (code ι) := by
  intro w w' h
  have key : ∀ j, (if h : j < w.length then ι (w.get ⟨j, h⟩) else 0) =
      if h : j < w'.length then ι (w'.get ⟨j, h⟩) else 0 := fun j => by
    rw [← code_factorization, ← code_factorization, h]
  have hiff : ∀ j, j < w.length ↔ j < w'.length := by
    intro j
    have := key j
    split_ifs at this with h1 h2 h2
    · exact iff_of_true h1 h2
    · exact absurd this (hpos _).ne'
    · exact absurd this.symm (hpos _).ne'
    · exact iff_of_false h1 h2
  have hlen : w.length = w'.length :=
    le_antisymm (not_lt.1 fun h => lt_irrefl _ ((hiff _).1 h)) (not_lt.1 fun h => lt_irrefl _ ((hiff _).2 h))
  refine List.ext_get hlen fun j h1 h2 => hι ?_
  have := key j
  rwa [dite_eq_left h1, dite_eq_left h2] at this

/-- The value of a word in the letters `(x, 1)` and `(x, -1)`; `true` stands for the exponent `1`. -/
def value {G : Type*} [Group G] {S : Set G} (w : List (S × Bool)) : G :=
  (w.map fun a => if a.2 then (a.1 : G) else (a.1 : G)⁻¹).prod

/-- `grp.foundations.countable-generation.proof-count-the-words`. Letters get the numbers `2 j(x)` and
`2 j(x) - 1`, words get products of prime powers, and taking the value maps the countable set of words onto
the generated subgroup. -/
theorem countTheWords {G : Type*} [Group G] :
    (∀ S : Set G, S.Countable → (closure S : Set G).Countable) ∧ (Group.FG G → Countable G) := by
  have main : ∀ S : Set G, S.Countable → (closure S : Set G).Countable := by
    intro S hS
    obtain ⟨j₀, hj₀⟩ := hS.to_subtype.exists_injective_nat
    let ι : S × Bool → ℕ := fun a => if a.2 then 2 * (j₀ a.1 + 1) else 2 * (j₀ a.1 + 1) - 1
    have hpos : ∀ a, 0 < ι a := by
      rintro ⟨x, _ | _⟩ <;> simp only [ι, ite_true, Bool.false_eq_true, ite_false] <;> omega
    have hι : Function.Injective ι := by
      rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ h <;> simp only [ι, ite_true, Bool.false_eq_true, ite_false] at h
      · rw [hj₀ (by omega : j₀ x = j₀ y)]
      · omega
      · omega
      · rw [hj₀ (by omega : j₀ x = j₀ y)]
    have hwords : Countable (List (S × Bool)) := (code_injective hι hpos).countable
    refine (Set.countable_range (value (S := S))).mono ?_
    intro x hx
    induction hx using closure_induction'' with
    | one => exact ⟨[], rfl⟩
    | mem x hx => exact ⟨[(⟨x, hx⟩, true)], by simp [value]⟩
    | inv_mem x hx => exact ⟨[(⟨x, hx⟩, false)], by simp [value]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u ++ v, by simp [value]⟩
  refine ⟨main, fun h => ?_⟩
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 h
  have := main S hfin.countable
  rw [hS, coe_top] at this
  exact Set.countable_univ_iff.1 this

/-! ## The cube law -/

/-- `grp.foundations.cube-law.proof-squares-anticommute-then-fourth-powers`. The cube law gives
`(ab)² = b² a²`, twice this gives the law at exponent four, comparing the laws at three and four puts cubes
in the centre, and without elements of order three cubing is injective and does not separate `ab` from
`ba`. -/
theorem cubeLaw {G : Type*} [Group G] (h3 : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) :
    (∀ a b : G, (a * b) ^ 2 = b ^ 2 * a ^ 2) ∧
    (∀ a b : G, (a * b) ^ 4 = a ^ 4 * b ^ 4) ∧
    ((∀ x : G, x ^ 3 ∈ center G) ∧ ∀ x g : G, x ^ 3 * g = g * x ^ 3) ∧
    ((∀ x : G, orderOf x ≠ 3) → ∀ a b : G, a * b = b * a) := by
  -- the shifted law at `3`: `(x y)³ = x (y x)² y`
  have shifted : ∀ x y : G, (x * y) ^ 3 = x * (y * x) ^ 2 * y := fun x y => by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have s1 : ∀ a b : G, (a * b) ^ 2 = b ^ 2 * a ^ 2 := by
    intro a b
    have h := h3 b a
    rw [shifted, pow_succ' b, pow_succ a, ← mul_assoc] at h
    have h := mul_right_cancel h
    rw [mul_assoc] at h
    exact mul_left_cancel h
  have s2 : ∀ a b : G, (a * b) ^ 4 = a ^ 4 * b ^ 4 := by
    intro a b
    calc (a * b) ^ 4 = ((a * b) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (b ^ 2 * a ^ 2) ^ 2 := by rw [s1]
      _ = (a ^ 2) ^ 2 * (b ^ 2) ^ 2 := s1 _ _
      _ = a ^ 4 * b ^ 4 := by rw [← pow_mul, ← pow_mul]
  have s3 : ∀ x g : G, x ^ 3 * g = g * x ^ 3 := by
    intro b a
    have h : a ^ 3 * (b ^ 3 * a) * b = a ^ 3 * (a * b ^ 3) * b := by
      calc a ^ 3 * (b ^ 3 * a) * b = a ^ 3 * b ^ 3 * (a * b) := by simp only [mul_assoc]
        _ = (a * b) ^ 4 := by rw [← h3, ← pow_succ]
        _ = a ^ 4 * b ^ 4 := s2 a b
        _ = a ^ 3 * (a * b ^ 3) * b := by rw [pow_succ a 3, pow_succ b 3]; simp only [mul_assoc]
    exact mul_left_cancel (mul_right_cancel h)
  refine ⟨s1, s2, ⟨fun x => mem_center_iff.2 fun g => (s3 x g).symm, s3⟩, fun hno => ?_⟩
  have hinj : Function.Injective fun x : G => x ^ 3 := by
    intro x y (hxy : x ^ 3 = y ^ 3)
    have h : (x * y⁻¹) ^ 3 = 1 := by rw [h3, inv_pow, hxy, mul_inv_cancel]
    rcases (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one h) with h | h
    · exact mul_inv_eq_one.1 (orderOf_eq_one_iff.1 h)
    · exact absurd h (hno _)
  intro a b
  apply hinj
  change (a * b) ^ 3 = (b * a) ^ 3
  rw [h3, h3, s3]

end Arche.Lessons.GroupProofs.Foundations.CoprimeFactorsWordsCubes
