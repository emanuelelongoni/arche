import Mathlib.Data.Int.CardIntervalMod
import Arche.Lessons.ArithmeticFunctions.DivisorAverage
import Arche.Lessons.SieveMethods.Selberg

namespace Arche.Lessons.SieveMethods.Twins
open Finset Real
open Arche.Lessons.SieveMethods.Legendre (A S G sum_divisors squarefree_prod)
open Arche.Lessons.SieveMethods.Selberg (D H h mem_D sqfree primeFactors_lcm)

/-- The density of the two classes `0` and `-2`. -/
noncomputable def g (p : ℕ) : ℝ := if p = 2 then 1/2 else 2/p

/-- The number of the classes modulo `d` that solve `c * (c + 2) = 0`. -/
noncomputable def R (d : ℕ) : ℕ := Nat.card {c : ZMod d // c * (c + 2) = 0}

/-- By the Chinese remainder theorem the numbers of classes multiply. -/
lemma R_mul {a b : ℕ} (hab : a.Coprime b) : R (a*b) = R a * R b := by
  rw [R, R, R, ← Nat.card_prod]
  refine Nat.card_congr (((ZMod.chineseRemainder hab).toEquiv.subtypeEquiv fun c => ?_).trans
    Equiv.subtypeProdEquivProd)
  rw [← (ZMod.chineseRemainder hab).injective.eq_iff, map_mul, map_add, map_zero, map_ofNat]
  exact Prod.ext_iff

lemma R_prime {p : ℕ} (hp : p.Prime) : (R p : ℝ) = p * g p := by
  have : Fact p.Prime := ⟨hp⟩
  have h : {c : ZMod p | c * (c + 2) = 0} = {0, -2} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero,
      add_eq_zero_iff_eq_neg]
  have h' : R p = ({0, -2} : Set (ZMod p)).ncard := by rw [← h]; rfl
  rw [h', g]
  split_ifs with h2
  · subst h2
    rw [show (-2 : ZMod 2) = 0 from neg_eq_zero.mpr (by exact_mod_cast ZMod.natCast_self 2)]; simp
  · rw [Set.ncard_pair]
    · have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp; norm_num
    · intro h0
      have h3 : ((2:ℕ) : ZMod p) = 0 := by push_cast; exact neg_eq_zero.mp h0.symm
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)

/-- For squarefree `d` there are `d * g d ≤ 2 ^ ω(d)` classes. -/
lemma R_squarefree {d : ℕ} (hd : Squarefree d) :
    (R d : ℝ) = d * G g d ∧ (R d : ℝ) ≤ 2 ^ d.primeFactors.card := by
  have key : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      (R (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, (p * g p) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : R 1 = 1 := by
        have : Unique {c : ZMod 1 // c * (c + 2) = 0} :=
          ⟨⟨⟨0, by simp⟩⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
        exact Nat.card_unique
      simp [this]
    | insert p T hp ih =>
      intro hT
      have h1 := hT p (mem_insert_self _ _)
      have h2 : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
      rw [prod_insert hp, prod_insert hp, R_mul, Nat.cast_mul, R_prime h1, ih h2]
      exact Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes h1 (h2 q hq)).mpr fun h => hp (h ▸ hq)
  have hR := key d.primeFactors fun p => Nat.prime_of_mem_primeFactors
  rw [Nat.prod_primeFactors_of_squarefree hd] at hR
  constructor
  · rw [hR, prod_mul_distrib, G, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  · rw [hR, ← prod_const]
    have h0 : ∀ p ∈ d.primeFactors, (p:ℝ) * g p ≤ 2 := fun p hp => by
      have : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [g]; split_ifs with h
      · subst h; norm_num
      · exact le_of_eq (by field_simp)
    refine prod_le_prod₀ (fun p _ => ?_) h0
    rw [g]; split_ifs <;> positivity

/-- One class modulo `d` has `x / d` elements up to `x`, up to 1. -/
lemma oneClass {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) (c : ZMod d) :
    |(((Icc 1 ⌊x⌋₊).filter fun n : ℕ => (n : ZMod d) = c).card : ℝ) - x / d| ≤ 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  set v := c.val
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have e : (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod d) = c) =
      (Ioc 0 ⌊x⌋₊).filter (· ≡ v [MOD d]) := by
    refine filter_congr fun n _ => ?_
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [e]
  have h := Nat.Ioc_filter_modEq_card 0 ⌊x⌋₊ hd v
  have f1 : ⌊((⌊x⌋₊:ℚ) - v) / d⌋ = ⌊(x - v) / d⌋ := by
    rw [Int.floor_div_natCast (x - v) d, Int.floor_div_natCast ((⌊x⌋₊:ℚ) - v) d]
    congr 1
    rw [Int.floor_sub_natCast, Int.floor_sub_natCast, Int.floor_natCast, ← Int.natCast_floor_eq_floor hx]
  have f2 : ⌊(((0:ℕ):ℚ) - v) / d⌋ = ⌊((0:ℝ) - v) / d⌋ := by
    rw [Int.floor_div_natCast ((0:ℝ) - v) d, Int.floor_div_natCast (((0:ℕ):ℚ) - v) d]
    congr 1
    rw [Int.floor_sub_natCast, Int.floor_sub_natCast]; simp
  rw [f1, f2] at h
  have h' : (((Ioc 0 ⌊x⌋₊).filter (· ≡ v [MOD d])).card : ℝ) =
      max ((⌊(x - v) / d⌋:ℝ) - ⌊((0:ℝ) - v) / d⌋) 0 := by exact_mod_cast h
  rw [h']
  have a1 := Int.floor_le ((x - v) / d)
  have a2 := Int.lt_floor_add_one ((x - v) / d)
  have a3 := Int.floor_le (((0:ℝ) - v) / d)
  have a4 := Int.lt_floor_add_one (((0:ℝ) - v) / d)
  have a5 : (x - v) / d = x / d + (0 - v) / d := by ring
  have a6 : 0 ≤ x / d := by positivity
  rw [abs_le]
  constructor
  · have := le_max_left ((⌊(x - v) / d⌋:ℝ) - ⌊((0:ℝ) - v) / d⌋) 0
    linarith
  · have : max ((⌊(x - v) / d⌋:ℝ) - ⌊((0:ℝ) - v) / d⌋) 0 ≤ x / d + 1 :=
      max_le (by linarith) (by linarith)
    linarith

/-- The sifted numbers are the products `n * (n + 2)` with `n ≤ x`. -/
def products (N : ℕ) : Finset ℕ := (Icc 1 N).image fun n => n * (n + 2)

lemma products_inj : Function.Injective fun n : ℕ => n * (n + 2) := by
  intro a b h
  simp only at h
  nlinarith [lt_trichotomy a b]

/-- Step 1, the error terms. -/
lemma error {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : Squarefree d) :
    |A (products ⌊x⌋₊) (fun _ => 1) d - x * G g d| ≤ 2 ^ d.primeFactors.card := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have : NeZero d := ⟨hd0.ne'⟩
  let C : Finset (ZMod d) := univ.filter fun c => c * (c + 2) = 0
  have hC : (C.card : ℝ) = R d := by rw [R, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : A (products ⌊x⌋₊) (fun _ => 1) d =
      ∑ c ∈ C, (((Icc 1 ⌊x⌋₊).filter fun n : ℕ => (n : ZMod d) = c).card : ℝ) := by
    rw [A, products, filter_image, sum_image (products_inj.injOn), sum_const, nsmul_one]
    have hm : Set.MapsTo (fun n : ℕ => (n : ZMod d))
        ((Icc 1 ⌊x⌋₊).filter fun n => d ∣ n * (n+2)) C := by
      intro n hn
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      have := (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hn).2
      push_cast at this; exact this
    rw [card_eq_sum_card_fiberwise hm]
    push_cast
    refine sum_congr rfl fun c hc => ?_
    congr 2
    ext n
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast; rw [h.2]; exact (mem_filter.mp hc).2
  obtain ⟨r1, r2⟩ := R_squarefree hd
  have h2 : x * G g d = ∑ _c ∈ C, x / d := by
    have : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [sum_const, nsmul_eq_mul, hC, r1]; field_simp
  rw [h1, h2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun c _ => oneClass hx hd0 c).trans ?_)
  rw [nsmul_one, hC]; exact r2

/-- The function `n ↦ ∏ g p ^ e_p`, for `n = ∏ p ^ e_p`: a term in the expansion of `h (rad n)`. -/
noncomputable def F (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, g p ^ n.factorization p

lemma g_bounds {p : ℕ} (hp : p.Prime) : 0 < g p ∧ g p < 1 := by
  rw [g]
  split_ifs with h
  · norm_num
  · have h3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h)
    have h3' : (2:ℝ) < p := by exact_mod_cast h3
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr h3'⟩

/-- Multiply the geometric series: the terms with a fixed set `T` of primes. -/
lemma expansion (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (B : Finset ℕ)
    (hB : ∀ n ∈ B, n ≠ 0 ∧ n.primeFactors = T) :
    ∑ n ∈ B, F n ≤ ∏ p ∈ T, g p / (1 - g p) := by
  classical
  let K := B.sup id
  have h1 : ∏ p ∈ T, ∑ e ∈ Icc 1 K, g p ^ e ≤ ∏ p ∈ T, g p / (1 - g p) := by
    refine prod_le_prod₀ (fun p hp => sum_nonneg fun e _ => pow_nonneg (g_bounds (hT p hp)).1.le _)
      fun p hp => ?_
    obtain ⟨a, b⟩ := g_bounds (hT p hp)
    rw [le_div_iff₀ (by linarith)]
    have : ∀ K : ℕ, (∑ e ∈ Icc 1 K, g p ^ e) * (1 - g p) = g p - g p ^ (K+1) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih => rw [sum_Icc_succ_top (by omega), add_mul, ih]; ring
    rw [this]; linarith [pow_pos a (K+1)]
  refine le_trans ?_ h1
  rw [prod_sum]
  let φ : ℕ → (∀ p ∈ T, ℕ) := fun n p _ => n.factorization p
  have hinj : Set.InjOn φ B := by
    intro a ha b hb hab
    refine Nat.eq_of_factorization_eq (hB a ha).1 (hB b hb).1 fun p => ?_
    by_cases hp : p ∈ T
    · exact congrFun (congrFun hab p) hp
    · rw [Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization, (hB a ha).2]; exact hp),
        Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization, (hB b hb).2]; exact hp)]
  have hsub : B.image φ ⊆ T.pi fun _ => Icc 1 K := by
    intro f hf
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hf
    refine mem_pi.mpr fun p hp => mem_Icc.mpr ⟨?_, ?_⟩
    · have h2 := hp
      rw [← (hB n hn).2] at h2
      exact (hT p hp).factorization_pos_of_dvd (hB n hn).1 (Nat.dvd_of_mem_primeFactors h2)
    · exact (Nat.factorization_lt p (hB n hn).1).le.trans (le_sup (f := id) hn)
  calc ∑ n ∈ B, F n = ∑ f ∈ B.image φ, ∏ p ∈ T.attach, g p ^ f p p.2 := by
        rw [sum_image hinj]
        refine sum_congr rfl fun n hn => ?_
        rw [F, (hB n hn).2]
        exact (prod_attach T fun p => g p ^ n.factorization p).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun f _ _ =>
        prod_nonneg fun p _ => pow_nonneg (g_bounds (hT p p.2)).1.le _

/-- The product of the primes up to `z`. -/
noncomputable def P (z : ℝ) : ℕ := ∏ p ∈ (⌊z⌋₊+1).primesBelow, p

lemma P_facts (z : ℝ) : Squarefree (P z) ∧ (P z).primeFactors = (⌊z⌋₊+1).primesBelow :=
  ⟨squarefree_prod _ fun _ hp => Nat.prime_of_mem_primesBelow hp,
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesBelow hp⟩

/-- Step 2, first inequality: sort the numbers `n ≤ z` by the product of their prime divisors. -/
lemma H_ge {z : ℝ} (hz : 1 ≤ z) : ∑ n ∈ Icc 1 ⌊z⌋₊, F n ≤ H (P z) z g := by
  obtain ⟨hP, hPp⟩ := P_facts z
  have hrad : ∀ n ∈ Icc 1 ⌊z⌋₊, ∏ p ∈ n.primeFactors, p ∈ D (P z) z := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    have h3 := Nat.le_of_dvd h1 (Nat.prod_primeFactors_dvd n)
    refine mem_D.mpr ⟨⟨?_, hP.ne_zero⟩, (Nat.le_floor_iff (by linarith)).mp (h3.trans h2)⟩
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => Nat.mem_primesBelow.mpr ⟨?_, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans h2)
    · exact Nat.prime_of_mem_primeFactors hp
  rw [← sum_fiberwise_of_maps_to hrad, H]
  refine sum_le_sum fun d hd => ?_
  refine expansion d.primeFactors (fun p => Nat.prime_of_mem_primeFactors) _ fun n hn => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hn
  refine ⟨Nat.pos_iff_ne_zero.mp (mem_Icc.mp h1).1, ?_⟩
  rw [← h2, Nat.primeFactors_prod fun p => Nat.prime_of_mem_primeFactors]

/-- For odd `n` the term is `2 ^ Ω(n) / n`, which is at least the number of divisors over `n`. -/
lemma F_odd {n : ℕ} (hn : Odd n) : F n = 2 ^ (∑ p ∈ n.primeFactors, n.factorization p) / n ∧
    (n.divisors.card : ℝ) / n ≤ F n := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have h1 : F n = 2 ^ (∑ p ∈ n.primeFactors, n.factorization p) / n := by
    have e : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.prod_primeFactors_pow_factorization hn0)
      push_cast at h; exact h
    conv_rhs => rw [e]
    rw [F, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    rw [g, ite_eq_right this, div_pow]
  refine ⟨h1, ?_⟩
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [← prod_pow_eq_pow_sum, Nat.card_divisors hn0]
  push_cast
  refine prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
  exact_mod_cast Nat.lt_two_pow_self (n := n.factorization p)

/-- Pairs of odd divisors. -/
lemma pairs_le {z : ℝ} (hz : 1 ≤ z) :
    (∑ a ∈ Icc 1 ⌊√z⌋₊ with Odd a, 1 / (a:ℝ)) ^ 2 ≤
      ∑ n ∈ Icc 1 ⌊z⌋₊ with Odd n, (n.divisors.card : ℝ) / n := by
  set U := (Icc 1 ⌊√z⌋₊).filter fun a => Odd a
  have hm : ∀ x ∈ U ×ˢ U, x.1 * x.2 ∈ (Icc 1 ⌊z⌋₊).filter fun n => Odd n := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨a1, a2⟩ := mem_filter.mp h1
    obtain ⟨b1, b2⟩ := mem_filter.mp h2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp a1).1 (mem_Icc.mp b1).1, ?_⟩, a2.mul b2⟩
    refine Nat.le_floor ?_
    have c1 := (Nat.le_floor_iff (sqrt_nonneg z)).mp (mem_Icc.mp a1).2
    have c2 := (Nat.le_floor_iff (sqrt_nonneg z)).mp (mem_Icc.mp b1).2
    push_cast
    exact (mul_le_mul c1 c2 (Nat.cast_nonneg _) (sqrt_nonneg _)).trans
      (mul_self_sqrt (by linarith)).le
  rw [sq, sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun n hn => ?_
  have hn0 : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  rw [sum_congr rfl fun x hx => show 1 / (x.1:ℝ) * (1 / (x.2:ℝ)) = 1 / n by
    rw [← (mem_filter.mp hx).2]; push_cast; field_simp, sum_const, nsmul_eq_mul, mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  norm_cast
  refine card_le_card_of_injOn Prod.fst (fun x hx => ?_) ?_
  · exact mem_coe.mpr (Nat.mem_divisors.mpr ⟨Dvd.intro _ (mem_filter.mp hx).2, hn0.ne'⟩)
  · intro x hx y hy hxy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    refine Prod.ext hxy ?_
    have hx0 : 0 < x.1 := Nat.pos_of_dvd_of_pos (Dvd.intro _ h1) hn0
    rw [← h2, ← show x.1 = y.1 from hxy] at h1
    exact Nat.eq_of_mul_eq_mul_left hx0 h1

/-- The odd terms are at least half of the harmonic sum. -/
lemma half (M : ℕ) : (harmonic M : ℝ) / 2 ≤ ∑ a ∈ Icc 1 M with Odd a, 1 / (a:ℝ) := by
  have h1 : (harmonic M : ℝ) = ∑ a ∈ Icc 1 M, 1 / (a:ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; exact sum_congr rfl fun _ _ => (one_div _).symm
  have h2 : ∑ a ∈ Icc 1 M with ¬ Odd a, 1 / (a:ℝ) ≤ ∑ a ∈ Icc 1 M with Odd a, 1 / (a:ℝ) := by
    have hb : ∀ a ∈ (Icc 1 M).filter (fun a => ¬ Odd a), 2 ≤ a ∧ a ≤ M ∧ Even a := by
      intro a ha
      obtain ⟨h1, h2⟩ := mem_filter.mp ha
      have h1 := mem_Icc.mp h1
      have h2 := Nat.not_odd_iff_even.mp h2
      obtain ⟨c, hc⟩ := h2
      exact ⟨by omega, h1.2, c, hc⟩
    calc _ ≤ ∑ a ∈ Icc 1 M with ¬ Odd a, 1 / ((a - 1 : ℕ):ℝ) := by
          refine sum_le_sum fun a ha => ?_
          have := hb a ha
          refine one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < a - 1)) ?_
          exact_mod_cast Nat.sub_le a 1
      _ = ∑ b ∈ (((Icc 1 M).filter fun a => ¬ Odd a).image fun a => a - 1 : Finset ℕ), 1 / (b:ℝ) := by
          rw [sum_image]
          intro a ha b hb' h
          have := hb a ha; have := hb b hb'; simp only at h; omega
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro b hb'
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hb'
          obtain ⟨h1, h2, h3⟩ := hb a ha
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
            Nat.Even.sub_odd (by omega) h3 odd_one⟩
  rw [h1, ← sum_filter_add_sum_filter_not (Icc 1 M) (fun a => Odd a)]
  linarith

/-- nt.sieves.twins.proof, step 2: the main term. -/
theorem mainTerm {z : ℝ} (hz : 1 ≤ z) : 1/16 * log z ^ 2 ≤ H (P z) z g := by
  have hF : ∀ n, 0 ≤ F n := fun n => prod_nonneg fun p hp =>
    pow_nonneg (g_bounds (Nat.prime_of_mem_primeFactors hp)).1.le _
  have h1 : ∑ n ∈ Icc 1 ⌊z⌋₊ with Odd n, (n.divisors.card : ℝ) / n ≤ H (P z) z g :=
    (sum_le_sum fun n hn => (F_odd (mem_filter.mp hn).2).2).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => hF n).trans (H_ge hz))
  have h2 := (log_le_harmonic_floor (√z) (sqrt_nonneg _))
  rw [log_sqrt (by linarith)] at h2
  have h3 : log z / 4 ≤ ∑ a ∈ Icc 1 ⌊√z⌋₊ with Odd a, 1 / (a:ℝ) := by
    linarith [half ⌊√z⌋₊]
  have h4 := pow_le_pow_left₀ (by linarith [log_nonneg hz]) h3 2
  linarith [pairs_le hz]

/-- nt.sieves.twins.proof, step 3: the error. -/
theorem errorTerm {z : ℝ} (hz : 1 ≤ z) :
    ∑ a ∈ D (P z) z, ∑ b ∈ D (P z) z, (2:ℝ) ^ (a.lcm b).primeFactors.card ≤
      z^2 * (1 + log z)^2 := by
  obtain ⟨hP, -⟩ := P_facts z
  have h1 : ∑ a ∈ D (P z) z, (2:ℝ) ^ a.primeFactors.card ≤ z * (1 + log z) := by
    have e : ∀ a ∈ D (P z) z, (2:ℝ) ^ a.primeFactors.card = a.divisors.card := by
      intro a ha
      have := sum_divisors (sqfree hP ha) (fun _ => (1:ℕ))
      rw [sum_const, sum_const, card_powerset, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
      rw [this]; push_cast; rfl
    rw [sum_congr rfl e]
    calc _ ≤ ∑ n ∈ Icc 1 ⌊z⌋₊, (n.divisors.card : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => Nat.cast_nonneg _
          exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (sqfree hP ha).ne_zero, Nat.le_floor (mem_D.mp ha).2⟩
      _ = ∑ d ∈ Icc 1 ⌊z⌋₊, (⌊z/d⌋₊ : ℝ) := by
          exact_mod_cast (ArithmeticFunctions.DivisorAverage.average hz).1
      _ ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, z / d := sum_le_sum fun d _ => Nat.floor_le (by positivity)
      _ = z * harmonic ⌊z⌋₊ := by
          rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
          exact sum_congr rfl fun _ _ => div_eq_mul_inv _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log z hz) (by linarith)
  have h2 : ∑ a ∈ D (P z) z, ∑ b ∈ D (P z) z, (2:ℝ) ^ (a.lcm b).primeFactors.card ≤
      (∑ a ∈ D (P z) z, (2:ℝ) ^ a.primeFactors.card) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
    rw [← pow_add, primeFactors_lcm (sqfree hP ha).ne_zero (sqfree hP hb).ne_zero]
    exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)
  refine h2.trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h1 2

/-- The primes `p ≤ x` for which `p + 2` is a prime. -/
noncomputable def twins (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ (p+2).Prime

/-- nt.sieves.twins.proof, step 1: setting up. -/
theorem setup {x z : ℝ} (hz : 1 ≤ z) :
    ((twins x).card : ℝ) ≤ z + S (products ⌊x⌋₊) (fun _ => 1) (P z) := by
  obtain ⟨hP, hPp⟩ := P_facts z
  have hs : twins x ⊆ Icc 1 ⌊z⌋₊ ∪ (Icc 1 ⌊x⌋₊).filter fun n => (n*(n+2)).Coprime (P z) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hp
    rw [mem_union]
    by_cases h : p ≤ ⌊z⌋₊
    · exact Or.inl (mem_Icc.mpr ⟨h2.one_lt.le, h⟩)
    refine Or.inr (mem_filter.mpr ⟨h1, ?_⟩)
    have hc : ∀ q : ℕ, q.Prime → ⌊z⌋₊ < q → q.Coprime (P z) := by
      intro q hq hl
      refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => ?_
      have : q ∈ (P z).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hP.ne_zero⟩
      rw [hPp] at this
      have := Nat.lt_of_mem_primesBelow this
      omega
    exact Nat.Coprime.mul_left (hc p h2 (by omega)) (hc _ h3 (by omega))
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  have h2 : S (products ⌊x⌋₊) (fun _ => 1) (P z) =
      (((Icc 1 ⌊x⌋₊).filter fun n => (n*(n+2)).Coprime (P z)).card : ℝ) := by
    rw [S, products, filter_image, sum_image products_inj.injOn, sum_const, nsmul_one]
  rw [h2]
  have h3 := Nat.floor_le (show 0 ≤ z by linarith)
  have h4 : ((twins x).card : ℝ) ≤ ⌊z⌋₊ +
    ((Icc 1 ⌊x⌋₊).filter fun n => (n*(n+2)).Coprime (P z)).card := by exact_mod_cast h
  linarith

/-- nt.sieves.twins.proof, step 3: the three terms of the bound. -/
theorem explicit {x : ℝ} (hx : 2 ≤ x) : ((twins x).card : ℝ) ≤
    x^(1/4:ℝ) + 256 * x / log x ^ 2 + x^(1/2:ℝ) * (1 + log x)^2 := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  set z := x^(1/4:ℝ) with hzdef
  have hz : 1 ≤ z := one_le_rpow (by linarith) (by norm_num)
  have hlz : log z = 1/4 * log x := log_rpow hx0 _
  have hz2 : z^2 = x^(1/2:ℝ) := by
    rw [hzdef, ← rpow_natCast, ← rpow_mul hx0.le]; norm_num
  obtain ⟨hP, -⟩ := P_facts z
  have h1 := Selberg.selberg (products ⌊x⌋₊) (fun _ => 1) (fun _ _ => zero_le_one) (P z) hP g
    (fun p hp => g_bounds (Nat.prime_of_mem_primeFactors hp)) x
    (fun d => A (products ⌊x⌋₊) (fun _ => 1) d - x * G g d) (fun d _ => by ring) z hz
  change _ ≤ x / H (P z) z g + ∑ a ∈ D (P z) z, ∑ b ∈ D (P z) z, _ at h1
  have h2 : x / H (P z) z g ≤ 256 * x / log x ^ 2 := by
    have := mainTerm hz
    rw [hlz] at this
    calc _ ≤ x / (1/16 * (1/4 * log x)^2) := div_le_div_of_nonneg_left hx0.le (by positivity) this
      _ = _ := by field_simp; norm_num
  have h3 := (sum_le_sum fun a ha => sum_le_sum fun b hb => error hx0.le (d := a.lcm b)
    (hP.squarefree_of_dvd (Nat.lcm_dvd (mem_D.mp ha).1.1 (mem_D.mp hb).1.1))).trans (errorTerm hz)
  have h4 : z^2 * (1 + log z)^2 ≤ x^(1/2:ℝ) * (1 + log x)^2 := by
    rw [hz2, hlz]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
  linarith [setup (x := x) hz]

/-- nt.sieves.twins.proof. The number of prime pairs is at most `C x / (log x)^2`. -/
theorem twinBound : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ((((Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ (p+2).Prime).card : ℕ) : ℝ) ≤ C * x / log x ^ 2 := by
  refine ⟨256 + 256 + 289 * 256, fun x hx => (explicit hx).trans ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  set t := x^(1/16:ℝ) with ht
  have ht1 : 1 ≤ t := one_le_rpow (by linarith) (by norm_num)
  have hLt : log x ≤ 16 * t := by
    have := log_le_rpow_div hx0.le (show (0:ℝ) < 1/16 by norm_num)
    rw [← ht] at this; linarith
  have pw : ∀ k : ℕ, t^k = x^((k:ℝ)/16) := fun k => by
    rw [ht, ← rpow_natCast, ← rpow_mul hx0.le]; congr 1; ring
  have e1 : x^(1/4:ℝ) = t^4 := by rw [pw]; norm_num
  have e2 : x^(1/2:ℝ) = t^8 := by rw [pw]; norm_num
  have e3 : x = t^16 := by rw [pw]; norm_num
  have hL2 : log x ^ 2 ≤ 256 * t^2 := by nlinarith
  have hL3 : (1 + log x)^2 ≤ 289 * t^2 := by nlinarith
  have b1 : t^4 * log x ^ 2 ≤ 256 * x := by
    calc _ ≤ t^4 * (256 * t^2) := by gcongr
      _ = 256 * t^6 := by ring
      _ ≤ 256 * t^16 := by gcongr; norm_num
      _ = _ := by rw [← e3]
  have b2 : t^8 * (1 + log x)^2 * log x ^ 2 ≤ 289 * 256 * x := by
    calc _ ≤ t^8 * (289 * t^2) * (256 * t^2) := by gcongr
      _ = 289 * 256 * t^12 := by ring
      _ ≤ 289 * 256 * t^16 := by gcongr; norm_num
      _ = _ := by rw [← e3]
  rw [e1, e2, le_div_iff₀ (by positivity), add_mul, add_mul,
    div_mul_cancel₀ _ (by positivity)]
  linarith

end Arche.Lessons.SieveMethods.Twins
