import Arche.Lessons.Nilpotent.SevenCharacterisations
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Orders that multiply

A finite group is nilpotent exactly if `o(xy) = o(x) o(y)` for all `x`, `y` whose orders have no
common prime factor. The products of Sylow elements are counted.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Quiet.OrdersMultiply

open Arche.Lessons.Nilpotent.SevenCharacterisations

variable {G : Type*} [Group G]

/-- The orders multiply for all pairs whose orders have no common prime factor. -/
def Multiplies (G : Type*) [Group G] : Prop :=
  ∀ x y : G, (∀ q : ℕ, q.Prime → ¬(q ∣ orderOf x ∧ q ∣ orderOf y)) →
    orderOf (x * y) = orderOf x * orderOf y

/-- Step 1, for one pair of commuting elements. -/
theorem order_of_commuting {x y : G} (comm : x * y = y * x)
    (h : (orderOf x).Coprime (orderOf y)) : orderOf (x * y) = orderOf x * orderOf y := by
  have pow (m : ℕ) : (x * y) ^ m = x ^ m * y ^ m := Commute.mul_pow comm m
  -- if `(xy)^m = e`, then `x^m = y^(-m)` has an order that divides both orders
  have key (m : ℕ) (hm : (x * y) ^ m = 1) : orderOf x * orderOf y ∣ m := by
    have e : x ^ m = (y ^ m)⁻¹ := eq_inv_of_mul_eq_one_left ((pow m).symm.trans hm)
    have dx : orderOf (x ^ m) ∣ orderOf x := orderOf_pow_dvd m
    have dy : orderOf (x ^ m) ∣ orderOf y := by
      rw [e, orderOf_inv]
      exact orderOf_pow_dvd m
    have hx : x ^ m = 1 := orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h dx dy)
    have hy : y ^ m = 1 := by rwa [hx, eq_comm, inv_eq_one] at e
    exact h.mul_dvd_of_dvd_of_dvd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hy)
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (key _ (pow_orderOf_eq_one _))
  rw [pow, pow_mul, pow_orderOf_eq_one, one_pow, mul_comm (orderOf x), pow_mul,
    pow_orderOf_eq_one, one_pow, one_mul]

/-- The order of the first factor has no common prime factor with the orders of the later ones. -/
theorem coprime_tail {k : ℕ} {p : Fin (k + 1) → ℕ} (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) {x : Fin (k + 1) → G} (hx : ∀ i, ∃ n, orderOf (x i) = p i ^ n) :
    (p 0).Coprime (∏ i : Fin k, orderOf (x i.succ)) := by
  refine Nat.Coprime.prod_right fun i _ => ?_
  obtain ⟨n, hn⟩ := hx i.succ
  rw [hn]
  exact Nat.Coprime.pow_right n
    ((Nat.coprime_primes (hp _) (hp _)).2 fun h => (Fin.succ_ne_zero i) (inj h).symm)

/-- Step 2. The order of `x₁ ⋯ x_k` is the product of the orders, from the right to the left. -/
theorem order_of_product (mult : Multiplies G) {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) {x : Fin k → G}
    (hx : ∀ i, ∃ n, orderOf (x i) = p i ^ n) :
    orderOf (List.ofFn x).prod = ∏ i, orderOf (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have tail := ih (p := fun i => p i.succ) (x := fun i => x i.succ) (fun i => hp _)
      (inj.comp (Fin.succ_injective k)) (fun i => hx _)
    have cop := coprime_tail hp inj hx
    obtain ⟨n, hn⟩ := hx 0
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ← tail]
    refine mult _ _ fun q hq h => ?_
    rw [tail, hn] at h
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (cop.pow_left n) h.1 h.2)

/-- Step 3. Different tuples have different products. -/
theorem products_differ (mult : Multiplies G) {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) {P : Fin k → Subgroup G}
    (hP : ∀ i, ∀ x ∈ P i, ∃ n, orderOf x = p i ^ n) {x y : Fin k → G}
    (hx : ∀ i, x i ∈ P i) (hy : ∀ i, y i ∈ P i)
    (h : (List.ofFn x).prod = (List.ofFn y).prod) : x = y := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons] at h
    -- `(y₁⁻¹ x₁) x₂ ⋯ x_k = y₂ ⋯ y_k`
    have move : (y 0)⁻¹ * x 0 * (List.ofFn fun i : Fin k => x i.succ).prod =
        (List.ofFn fun i : Fin k => y i.succ).prod := by
      rw [mul_assoc, h, inv_mul_cancel_left]
    have mem : (y 0)⁻¹ * x 0 ∈ P 0 := (P 0).mul_mem ((P 0).inv_mem (hy 0)) (hx 0)
    have left := order_of_product mult hp inj
      (x := Fin.cons ((y 0)⁻¹ * x 0) fun i : Fin k => x i.succ)
      (Fin.cases (hP 0 _ mem) fun i => hP _ _ (hx i.succ))
    have right := order_of_product mult (p := fun i : Fin k => p i.succ)
      (x := fun i : Fin k => y i.succ) (fun i => hp _)
      (inj.comp (Fin.succ_injective k)) (fun i => hP _ _ (hy _))
    have cop := coprime_tail hp inj (fun i => hP i _ (hy i))
    rw [← right, ← move] at cop
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ] at left
    obtain ⟨n, hn⟩ := hP 0 _ mem
    have one : (y 0)⁻¹ * x 0 = 1 := orderOf_eq_one_iff.1 <|
      Nat.eq_one_of_dvd_coprimes (cop.pow_left n) hn.dvd (left ▸ Dvd.intro _ rfl)
    have first : x 0 = y 0 := (inv_mul_eq_one.1 one).symm
    rw [first] at h
    have rest := ih (p := fun i => p i.succ) (P := fun i => P i.succ) (fun i => hp _)
      (inj.comp (Fin.succ_injective k)) (fun i => hP _) (fun i => hx _) (fun i => hy _)
      (mul_left_cancel h)
    exact funext (Fin.cases first fun i => congrFun rest i)

/-- The Sylow subgroups for all primes that divide `|G|` have together `|G|` tuples. -/
theorem card_tuples [Finite G] {k : ℕ} {p : Fin k → ℕ} (hp : ListsPrimes G p)
    (P : ∀ i, Sylow (p i) G) : Nat.card (∀ i, (P i : Subgroup G)) = Nat.card G := by
  have im : Finset.univ.image p = (Nat.card G).primeFactors := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.mem_primeFactors, hp.2 q]
    exact ⟨fun h => ⟨h.1, h.2, Nat.card_pos.ne'⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have c (i : Fin k) : Nat.card (P i : Subgroup G) = p i ^ (Nat.card G).factorization (p i) :=
    haveI : Fact (p i).Prime := ⟨hp.prime i⟩
    (P i).card_eq_multiplicity
  rw [Nat.card_pi, Finset.prod_congr rfl fun i _ => c i,
    ← Finset.prod_image (f := fun q => q ^ (Nat.card G).factorization q) hp.1.injOn, im]
  exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'

/-- Step 3. Every element is a product `x₁ ⋯ x_k` with `x_i` in `P_i`. -/
theorem every_element_is_product [Finite G] (mult : Multiplies G) {k : ℕ} {p : Fin k → ℕ}
    (hp : ListsPrimes G p) (P : ∀ i, Sylow (p i) G) :
    Function.Bijective fun x : ∀ i, (P i : Subgroup G) => (List.ofFn fun i => (x i : G)).prod := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, card_tuples hp P⟩
  have := products_differ mult hp.prime hp.1 (P := fun i => (P i : Subgroup G))
    (fun i x hx => ?_) (fun i => (x i).2) (fun i => (y i).2) h
  · exact funext fun i => Subtype.ext (congrFun this i)
  · have : Fact (p i).Prime := ⟨hp.prime i⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 (P i).isPGroup ⟨x, hx⟩
    exact ⟨n, by rwa [Subgroup.orderOf_mk] at hn⟩

/-- A product with at most one factor other than `e`. -/
theorem single_factor {k : ℕ} (x : Fin k → G) (i : Fin k) (h : ∀ j, j ≠ i → x j = 1) :
    (List.ofFn x).prod = x i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero =>
      have : (fun j : Fin k => x j.succ) = fun _ => 1 := funext fun j => h _ (Fin.succ_ne_zero j)
      simp [this]
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact ih _ i fun j hj => h _ fun e => hj (Fin.succ_injective k e)

/-- Step 4. `P_i` contains all elements whose order is a power of `p_i`. -/
theorem contains_all [Finite G] (mult : Multiplies G) {k : ℕ} {p : Fin k → ℕ}
    (hp : ListsPrimes G p) (P : ∀ i, Sylow (p i) G) (i : Fin k) (g : G) {n : ℕ}
    (hg : orderOf g = p i ^ n) : g ∈ (P i : Subgroup G) := by
  obtain ⟨x, rfl⟩ := (every_element_is_product mult hp P).2 g
  have pow (j : Fin k) : ∃ m, orderOf (x j : G) = p j ^ m := by
    have : Fact (p j).Prime := ⟨hp.prime j⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.1 (P j).isPGroup (x j)
    exact ⟨m, by rwa [Subgroup.orderOf_coe]⟩
  have ord := order_of_product mult hp.prime hp.1 pow
  have others (j : Fin k) (hj : j ≠ i) : (x j : G) = 1 := by
    obtain ⟨m, hm⟩ := pow j
    have d : orderOf (x j : G) ∣ p i ^ n := by
      rw [← hg]
      exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans ord.symm.dvd
    exact orderOf_eq_one_iff.1 <| Nat.eq_one_of_dvd_coprimes
      (Nat.Coprime.pow m n ((Nat.coprime_primes (hp.prime j) (hp.prime i)).2 (hp.1.ne hj)))
      hm.dvd d
  change (List.ofFn fun i => (x i : G)).prod ∈ (P i : Subgroup G)
  rw [single_factor _ i others]
  exact (x i).2

/-- Step 4. Every Sylow subgroup is normal. -/
theorem sylow_normal [Finite G] (mult : Multiplies G) {k : ℕ} {p : Fin k → ℕ}
    (hp : ListsPrimes G p) (P : ∀ i, Sylow (p i) G) (i : Fin k) : (P i : Subgroup G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have : Fact (p i).Prime := ⟨hp.prime i⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 (P i).isPGroup ⟨x, hx⟩
  rw [Subgroup.orderOf_mk] at hn
  refine contains_all mult hp P i _ (n := n) ?_
  rw [← hn]
  exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x

/-- Step 5. The pair in `C₃ × S₃`, with `C₃` written as the integers modulo `3`. -/
theorem example_pair :
    let x : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3) := (Multiplicative.ofAdd 1, c[0, 1, 2])
    let y : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3) := (1, c[0, 1])
    orderOf x = 3 ∧ orderOf y = 2 ∧ orderOf (x * y) = 6 ∧ x * y ≠ y * x := by
  intro x y
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide), ?_,
    fun h => absurd (congrArg Prod.snd h) (by decide)⟩
  -- the entries of `xy` have the orders `3` and `2`
  have a : orderOf (x * y).1 = 3 := by
    have e : (x * y).1 = (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) := mul_one _
    rw [e, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have b : orderOf (x * y).2 = 2 := by
    change orderOf (c[0, 1, 2] * c[0, 1] : Equiv.Perm (Fin 3)) = 2
    exact orderOf_eq_prime (by decide) (by decide)
  rw [Prod.orderOf, a, b]
  rfl

/-- grp.quiet.orders-multiply.proof. A finite group is nilpotent if and only if the orders multiply
for all pairs whose orders have no common prime factor; and one pair for which they multiply need not
commute. -/
theorem ordersMultiply :
    (∀ (G : Type*) [Group G] [Finite G], Group.IsNilpotent G ↔
      ∀ x y : G, (∀ q : ℕ, q.Prime → ¬(q ∣ orderOf x ∧ q ∣ orderOf y)) →
        orderOf (x * y) = orderOf x * orderOf y) ∧
    (let x : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3) := (Multiplicative.ofAdd 1, c[0, 1, 2])
     let y : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3) := (1, c[0, 1])
     orderOf x = 3 ∧ orderOf y = 2 ∧ orderOf (x * y) = 6 ∧ x * y ≠ y * x) := by
  refine ⟨fun G _ _ => ?_, example_pair⟩
  obtain ⟨k, p, hp⟩ := exists_listsPrimes G
  have seven := (cycleThroughSylowNormalisers G p hp).1
  constructor
  · intro nil x y h
    have cop : (orderOf x).Coprime (orderOf y) :=
      Nat.coprime_of_dvd fun q hq hx hy => h q hq ⟨hx, hy⟩
    have commute : ∀ x y : G, (orderOf x).Coprime (orderOf y) → x * y = y * x :=
      (seven.out 1 8).1 nil
    exact order_of_commuting (commute x y cop) cop
  · intro mult
    refine (seven.out 1 5).2 fun q hq Q => ?_
    by_cases hd : q ∣ Nat.card G
    · obtain ⟨i, rfl⟩ := (hp.2 q).2 ⟨hq, hd⟩
      have := sylow_normal mult hp (Function.update (fun _ => default) i Q) i
      rwa [Function.update_self] at this
    · -- a prime that does not divide `|G|` has the trivial Sylow subgroup
      have : Fact q.Prime := ⟨hq⟩
      have c := Q.card_eq_multiplicity
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero] at c
      rw [Subgroup.card_eq_one.1 c]
      infer_instance

end Arche.Lessons.Next.N11Quiet.OrdersMultiply
