import Arche.Lessons.ClassicalNumbers.FermatIteration
import Arche.Lessons.ArithmeticFunctions.MoebiusSum

namespace Arche.Lessons.ClassicalNumbers.GaussCongruence

open Finset

/-- The points that return to themselves for the first time after `d` steps. -/
def A {α : Type*} (f : α → α) (d : ℕ) : Set α :=
  {x | f^[d] x = x ∧ ∀ i, 1 ≤ i → i < d → f^[i] x ≠ x}

section Returns
variable {α : Type*} {f : α → α}

/-- Step 1, the union: a point returns after `n` steps exactly if its first
return takes a number of steps that divides `n`. -/
lemma union {n : ℕ} (hn : 1 ≤ n) :
    {x | f^[n] x = x} = ⋃ d ∈ n.divisors, A f d := by
  classical
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Nat.mem_divisors]
  constructor
  · intro ret
    have ex : ∃ d, 1 ≤ d ∧ f^[d] x = x := ⟨n, hn, ret⟩
    obtain ⟨pos, back⟩ := Nat.find_spec ex
    have least : ∀ i, 1 ≤ i → i < Nat.find ex → f^[i] x ≠ x :=
      fun i hi lt e => Nat.find_min ex lt ⟨hi, e⟩
    generalize Nat.find ex = d at pos back least
    refine ⟨d, ⟨?_, by omega⟩, back, least⟩
    -- Divide `n` by `d` with remainder.
    have rem : f^[n % d] x = x := by
      have h := ret
      rw [← Nat.mod_add_div n d, Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed back] at h
      exact h
    apply Nat.dvd_of_mod_eq_zero
    by_contra ne
    exact least _ (Nat.one_le_iff_ne_zero.mpr ne) (Nat.mod_lt _ pos) rem
  · rintro ⟨d, ⟨⟨k, rfl⟩, -⟩, back, -⟩
    rw [Function.iterate_mul]
    exact Function.iterate_fixed back k

/-- Step 1: the sets `A_d` are disjoint. -/
lemma disjoint {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (ne : d ≠ e) :
    Disjoint (A f d) (A f e) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases lt_or_gt_of_ne ne with h | h
  · exact hy.2 d hd h hx.1
  · exact hx.2 e he h hy.1

/-- Step 3: the points `x, f x, …, f^{n-1} x` of a point of `A_n` are different. -/
lemma different {n : ℕ} {x : α} (hx : x ∈ A f n) :
    Set.InjOn (fun i => f^[i] x) (range n) := by
  have key : ∀ i j, i < j → j < n → f^[i] x ≠ f^[j] x := fun i j hij hj e =>
    hx.2 (j - i) (by omega) (by omega) (FermatIteration.early_return hx.1 hij hj e)
  intro i hi j hj e
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj' e).elim
  · exact h
  · exact (key j i h hi' e.symm).elim

/-- Step 3: the next point of a point of `A_n` belongs to `A_n` too. -/
lemma next {n : ℕ} (hn : 1 ≤ n) {x : α} (hx : x ∈ A f n) : f x ∈ A f n := by
  constructor
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx.1]
  · intro m hm lt e
    -- Apply `f^{n-1}` to `f^m (f x) = f x`.
    have h := congrArg f^[n - 1] e
    rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply, show (n - 1 + m).succ = m + n by omega,
      show (n - 1).succ = n by omega, Function.iterate_add_apply, hx.1] at h
    exact hx.2 m hm lt h

/-- Step 3: the number of points in a finite `A_n` is divisible by `n`. -/
lemma cycles {n : ℕ} (hn : 1 ≤ n) (fin : (A f n).Finite) : n ∣ (A f n).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ fin]
  refine ⟨_, (FermatIteration.card_divide (f := f) hn fin.toFinset ?_ ?_ ?_).trans
    (Nat.mul_comm _ _)⟩
  · exact fun x hx => fin.mem_toFinset.mpr (next hn (fin.mem_toFinset.mp hx))
  · exact fun x hx => (fin.mem_toFinset.mp hx).1
  · exact fun x hx => different (fin.mem_toFinset.mp hx)

end Returns

lemma finiteA {a : ℕ} (ha : 2 ≤ a) {d : ℕ} (hd : 1 ≤ d) :
    (A (ChebyshevPoints.map a) d).Finite :=
  (ChebyshevPoints.finite ha hd).subset fun _ hx => hx.1

/-- nt.second-proofs.gauss-congruence.proof, step 1, in numbers. -/
theorem powers {a : ℕ} (ha : 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    a ^ n = ∑ d ∈ n.divisors, (A (ChebyshevPoints.map a) d).ncard := by
  classical
  rw [← ChebyshevPoints.count ha hn, union hn]
  have pos : ∀ d ∈ n.divisors, 1 ≤ d := fun d hd => Nat.pos_of_mem_divisors hd
  have eq : (⋃ d ∈ n.divisors, A (ChebyshevPoints.map a) d) =
      (n.divisors.attach.biUnion fun d => (finiteA ha (pos d d.2)).toFinset : Finset ℝ) := by
    ext x
    simp
  rw [eq, Set.ncard_coe_finset, card_biUnion]
  · rw [← sum_attach n.divisors fun d => (A (ChebyshevPoints.map a) d).ncard]
    exact sum_congr rfl fun d _ => (Set.ncard_eq_toFinset_card _ _).symm
  · intro d _ e _ ne
    refine Set.Finite.disjoint_toFinset.mpr ?_
    exact disjoint (pos d d.2) (pos e e.2) fun h => ne (Subtype.ext h)

/-- nt.second-proofs.gauss-congruence.proof, step 2, by Möbius inversion. -/
theorem first_returns {a : ℕ} (ha : 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    ((A (ChebyshevPoints.map a) n).ncard : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (a : ℤ) ^ d := by
  have h := (ArithmeticFunctions.MoebiusSum.viaExchange (A := ℤ)
    (fun d => ((A (ChebyshevPoints.map a) d).ncard : ℤ)) (fun d => (a : ℤ) ^ d)).mp
    (fun m hm => by exact_mod_cast powers ha hm) n hn
  simpa using h

/-- nt.second-proofs.gauss-congruence.proof. For integers `n ≥ 1` and `a`, the
number `n` divides the sum of `μ(n/d) a^d` over the positive divisors of `n`. -/
theorem gaussCongruence (n : ℕ) (hn : 1 ≤ n) (a : ℤ) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * a ^ d := by
  have pos : (0 : ℤ) < n := by exact_mod_cast hn
  -- A number `a' ≥ 2` with the same remainder.
  obtain ⟨b, hb, e⟩ : ∃ b : ℕ, 2 ≤ b ∧ (b : ℤ) ≡ a [ZMOD n] := by
    have h0 := Int.emod_nonneg a pos.ne'
    refine ⟨(a % n).toNat + 2 * n, by omega, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg h0]
    simp [Int.ModEq]
  have large : (n : ℤ) ∣ ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (b : ℤ) ^ d := by
    rw [← first_returns hb hn]
    exact_mod_cast cycles hn (finiteA hb hn)
  refine (Int.ModEq.dvd_iff ?_).mp large
  exact Int.ModEq.sum fun d _ => (e.pow d).mul_left _

end Arche.Lessons.ClassicalNumbers.GaussCongruence
