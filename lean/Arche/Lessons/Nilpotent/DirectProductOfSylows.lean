import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-!
# Normal Sylow subgroups multiply directly

Ordered products `x₁ x₂ ⋯ x_k` are written as products of lists; the factors are numbered by
`Fin k`, so from `0`.
-/

namespace Arche.Lessons.Nilpotent.DirectProductOfSylows

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- By Lagrange's theorem the order of `H ∩ K` divides both orders. -/
theorem inf_eq_bot_of_coprime_card {H K : Subgroup G} (h : (Nat.card H).Coprime (Nat.card K)) :
    H ⊓ K = ⊥ :=
  card_eq_one.1 (Nat.eq_one_of_dvd_coprimes h (card_dvd_of_le inf_le_left)
    (card_dvd_of_le inf_le_right))

/-- Elements of two normal subgroups that meet only in `1` commute: their commutator lies in both. -/
theorem commute_of_normal {H K : Subgroup G} [hH : H.Normal] [hK : K.Normal] (h : H ⊓ K = ⊥)
    {x y : G} (hx : x ∈ H) (hy : y ∈ K) : Commute x y := by
  have h₁ : x⁻¹ * y⁻¹ * x * y ∈ H := by
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hx) (hH.conj_mem x hx y⁻¹)
  have h₂ : x⁻¹ * y⁻¹ * x * y ∈ K := by
    simpa [mul_assoc] using K.mul_mem (hK.conj_mem y⁻¹ (K.inv_mem hy) x⁻¹) hy
  have e : x⁻¹ * y⁻¹ * x * y = 1 := by
    rw [← mem_bot, ← h]; exact ⟨h₁, h₂⟩
  have : (y * x)⁻¹ * (x * y) = 1 := by simpa [mul_assoc] using e
  exact (inv_mul_eq_one.1 this).symm

/-- The product formula for a normal second factor and trivial intersection. -/
theorem card_sup_of_inf_eq_bot {H K : Subgroup G} [K.Normal] (h : H ⊓ K = ⊥) :
    Nat.card (H ⊔ K : Subgroup G) = Nat.card H * Nat.card K := by
  have e := relIndex_mul_relIndex ⊥ K (H ⊔ K) bot_le le_sup_right
  rw [relIndex_sup_right, ← inf_relIndex_left H K, h] at e
  simpa [relIndex_bot_left, mul_comm] using e.symm

/-- The set `P₁ P₂ ⋯ P_k` of ordered products. -/
def productSet {k : ℕ} (P : Fin k → Subgroup G) : Set G :=
  (List.ofFn fun i => (P i : Set G)).prod

theorem mem_productSet {k : ℕ} {P : Fin k → Subgroup G} {g : G} :
    g ∈ productSet P ↔ ∃ x : ∀ i, P i, (List.ofFn fun i => (x i : G)).prod = g :=
  Set.mem_prod_list_ofFn

/-- The orders of the subgroups are powers of distinct primes. -/
structure DistinctPrimes {k : ℕ} (p : Fin k → ℕ) (P : Fin k → Subgroup G) : Prop where
  prime : ∀ i, (p i).Prime
  injective : Function.Injective p
  card : ∀ i, ∃ a, Nat.card (P i) = p i ^ a

theorem DistinctPrimes.castSucc {k : ℕ} {p : Fin (k + 1) → ℕ} {P : Fin (k + 1) → Subgroup G}
    (h : DistinctPrimes p P) :
    DistinctPrimes (fun i => p i.castSucc) (fun i => P i.castSucc) :=
  ⟨fun _ => h.prime _, fun _ _ e => Fin.castSucc_injective _ (h.injective e), fun _ => h.card _⟩

/-- A subgroup whose order is the product of the orders of the first `k` factors meets the last
one trivially: the order of the intersection divides two coprime numbers. -/
theorem inf_last {k : ℕ} {p : Fin (k + 1) → ℕ} {P : Fin (k + 1) → Subgroup G}
    (h : DistinctPrimes p P) {Q : Subgroup G}
    (hQ : Nat.card Q = ∏ i : Fin k, Nat.card (P i.castSucc)) : Q ⊓ P (Fin.last k) = ⊥ := by
  refine inf_eq_bot_of_coprime_card ?_
  rw [hQ]
  refine Nat.Coprime.prod_left fun i _ => ?_
  obtain ⟨a, ha⟩ := h.card i.castSucc
  obtain ⟨b, hb⟩ := h.card (Fin.last k)
  rw [ha, hb]
  exact Nat.coprime_pow_primes a b (h.prime _) (h.prime _)
    fun e => (Fin.castSucc_lt_last i).ne (h.injective e)

/-- The partial products: `P₁ ⋯ P_k` is a normal subgroup of order `|P₁| ⋯ |P_k|`. -/
theorem exists_partialProduct {k : ℕ} (p : Fin k → ℕ) (P : Fin k → Subgroup G)
    (h : DistinctPrimes p P) (hn : ∀ i, (P i).Normal) :
    ∃ Q : Subgroup G, Q.Normal ∧ (Q : Set G) = productSet P ∧
      Nat.card Q = ∏ i, Nat.card (P i) := by
  induction k with
  | zero => exact ⟨⊥, inferInstance, by simp [productSet, Set.singleton_one], by simp⟩
  | succ k ih =>
    obtain ⟨Q, hQn, hQ, hQc⟩ := ih _ _ h.castSucc fun i => hn _
    have := hn (Fin.last k)
    refine ⟨Q ⊔ P (Fin.last k), inferInstance, ?_, ?_⟩
    · rw [mul_normal, hQ, productSet, productSet, List.ofFn_succ', List.concat_eq_append,
        List.prod_append, List.prod_singleton]
    · rw [card_sup_of_inf_eq_bot (inf_last h hQc), hQc, Fin.prod_univ_castSucc]

/-- `P₁ ⋯ P_k` meets the next subgroup only in `1`. -/
theorem productSet_inter_last {k : ℕ} {p : Fin (k + 1) → ℕ} {P : Fin (k + 1) → Subgroup G}
    (h : DistinctPrimes p P) (hn : ∀ i, (P i).Normal) :
    productSet (fun i : Fin k => P i.castSucc) ∩ (P (Fin.last k) : Set G) = {1} := by
  obtain ⟨Q, -, hQ, hQc⟩ := exists_partialProduct _ _ h.castSucc fun i => hn _
  rw [← hQ, ← coe_inf, inf_last h hQc, coe_bot]

/-- Factors that commute can be sorted: `x₁ ⋯ x_k y₁ ⋯ y_k = (x₁ y₁) ⋯ (x_k y_k)`. -/
theorem prod_mul_prod {k : ℕ} (x y : Fin k → G) (h : ∀ i j, i ≠ j → Commute (x i) (y j)) :
    (List.ofFn x).prod * (List.ofFn y).prod = (List.ofFn fun i => x i * y i).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    have c : Commute (x (Fin.last k)) (List.ofFn fun i : Fin k => y i.castSucc).prod := by
      refine Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      exact h _ _ (Fin.castSucc_lt_last i).ne'
    have e := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
      fun i j hij => h _ _ fun e => hij (Fin.castSucc_injective _ e)
    simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rw [← e]
    simp only [mul_assoc]
    rw [← mul_assoc (x (Fin.last k)), c.eq, mul_assoc]

/-- If `x₁ ⋯ x_k = 1` then every `x_i` is `1`: the last one lies in the intersection of its
subgroup with the product of the earlier ones. -/
theorem eq_one_of_prod_eq_one {k : ℕ} (p : Fin k → ℕ) (P : Fin k → Subgroup G)
    (h : DistinctPrimes p P) (hn : ∀ i, (P i).Normal) (x : ∀ i, P i)
    (hx : (List.ofFn fun i => (x i : G)).prod = 1) : ∀ i, (x i : G) = 1 := by
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at hx
    have last : (x (Fin.last k) : G) = 1 := by
      obtain ⟨Q, -, hQ, hQc⟩ := exists_partialProduct _ _ h.castSucc fun i => hn _
      have mem : (List.ofFn fun i : Fin k => (x i.castSucc : G)).prod ∈ Q := by
        rw [← SetLike.mem_coe, hQ]
        exact mem_productSet.2 ⟨fun i => x i.castSucc, rfl⟩
      rw [eq_inv_of_mul_eq_one_left hx, inv_mem_iff] at mem
      rw [← mem_bot, ← inf_last h hQc]
      exact ⟨mem, (x _).2⟩
    rw [last, mul_one] at hx
    have first := ih _ _ h.castSucc (fun i => hn _) (fun i => x i.castSucc) hx
    exact Fin.lastCases last first

/-- Certifies
`grp.nilpotent.direct-product-of-sylows.proof-normal-subgroups-of-coprime-order-commute`.
The distinct primes dividing `|G|` are `p 0, …, p (k-1)`, and `P i` is a normal Sylow subgroup for
`p i`. -/
theorem normal_sylows_multiply_directly (G : Type*) [Group G] [Finite G] {k : ℕ} (p : Fin k → ℕ)
    (hinj : Function.Injective p) (hp : Set.range p = {q | q.Prime ∧ q ∣ Nat.card G})
    (P : ∀ i, Sylow (p i) G) (hn : ∀ i, (P i : Subgroup G).Normal) :
    -- 1
    (∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, x * y = y * x) ∧
    -- 2
    (∃ μ : (∀ i, (P i : Subgroup G)) ≃* G, ∀ x, μ x = (List.ofFn fun i => (x i : G)).prod) ∧
    -- 3
    ((∀ i, (P i : Subgroup G).Normal) ∧
      productSet (fun i => (P i : Subgroup G)) = Set.univ ∧
      ∀ i : Fin k, productSet (fun j : Fin i => (P (Fin.castLE i.is_lt.le j) : Subgroup G)) ∩
        ((P i : Subgroup G) : Set G) = {1}) := by
  have prime (i) : (p i).Prime := (hp.le ⟨i, rfl⟩ : _ ∧ _).1
  have fact (i) : Fact (p i).Prime := ⟨prime i⟩
  have order (i) : Nat.card (P i) = p i ^ (Nat.card G).factorization (p i) :=
    (P i).card_eq_multiplicity
  have dist : DistinctPrimes p fun i => (P i : Subgroup G) :=
    ⟨prime, hinj, fun i => ⟨_, order i⟩⟩
  -- part 1
  have comm : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, x * y = y * x := fun i j hij x hx y hy => by
    have := hn i
    have := hn j
    refine commute_of_normal (H := (P i : Subgroup G)) (K := (P j : Subgroup G)) ?_ hx hy
    refine inf_eq_bot_of_coprime_card ?_
    rw [order, order]
    exact Nat.coprime_pow_primes _ _ (prime i) (prime j) fun e => hij (hinj e)
  -- part 2: a homomorphism, injective, between sets of the same size
  let μ : (∀ i, (P i : Subgroup G)) →* G := MonoidHom.mk'
    (fun x => (List.ofFn fun i => (x i : G)).prod) fun x y =>
      (prod_mul_prod _ _ fun i j hij => comm i j hij _ (x i).2 _ (y j).2).symm
  have inj : Function.Injective μ := (injective_iff_map_eq_one μ).2 fun x hx =>
    funext fun i => Subtype.ext (eq_one_of_prod_eq_one p _ dist hn x hx i)
  have count : Nat.card (∀ i, (P i : Subgroup G)) = Nat.card G := by
    have image : Finset.univ.image p = (Nat.card G).primeFactors := by
      ext q
      have := Set.ext_iff.1 hp q
      simpa [Nat.card_pos.ne'] using this
    calc Nat.card (∀ i, (P i : Subgroup G)) = ∏ i, Nat.card (P i) := Nat.card_pi
      _ = ∏ i, p i ^ (Nat.card G).factorization (p i) := Finset.prod_congr rfl fun i _ => order i
      _ = ∏ q ∈ (Nat.card G).primeFactors, q ^ (Nat.card G).factorization q := by
        rw [← image, Finset.prod_image hinj.injOn]
      _ = Nat.card G := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  have bij : Function.Bijective μ := (Nat.bijective_iff_injective_and_card μ).2 ⟨inj, count⟩
  refine ⟨comm, ⟨MulEquiv.ofBijective μ bij, fun x => rfl⟩, hn, ?_, fun i => ?_⟩
  · -- part 3: `μ` is onto
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨x, hx⟩ := bij.2 g
    exact mem_productSet.2 ⟨x, hx⟩
  · -- the first `i + 1` factors
    let f : Fin (i.val + 1) → Fin k := Fin.castLE i.is_lt
    exact productSet_inter_last (p := fun j => p (f j)) (P := fun j => (P (f j) : Subgroup G))
      ⟨fun j => prime _, fun _ _ e => Fin.castLE_injective _ (hinj e), fun j => dist.card _⟩
      fun j => hn _

end Arche.Lessons.Nilpotent.DirectProductOfSylows
