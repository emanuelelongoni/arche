import Mathlib

noncomputable section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
namespace Arche.Lessons.ArithmeticFunctions.IrreducibleFactor

variable (F : Type*) [Field F] [Fintype F]
local notation "q" => Fintype.card F

def M (d : ℕ) : Finset F[X] :=
  let e := (monicEquivDegreeLT (R := F) d).trans (degreeLTEquiv F d).toEquiv
  letI := Fintype.ofEquiv _ e.symm
  univ.map (Function.Embedding.subtype (fun P : F[X] => P.Monic ∧ P.natDegree = d))

@[simp] lemma memM (d : ℕ) (P : F[X]) : P ∈ M F d ↔ P.Monic ∧ P.natDegree = d := by
  simp [M]

lemma cardM (d : ℕ) : (M F d).card = q ^ d := by
  let := Fintype.ofEquiv _ ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv).symm
  unfold M
  rw [card_map, card_univ, Fintype.card_congr
    ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv)]
  simp

def I (d : ℕ) := (M F d).filter Irreducible
def N (d : ℕ) := (I F d).card

@[simp] lemma memI (d : ℕ) (P : F[X]) :
    P ∈ I F d ↔ (P.Monic ∧ P.natDegree = d) ∧ Irreducible P := by simp [I]

lemma finiteI (d : ℕ) :
    {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P}.Finite ∧
    N F d = Set.ncard {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P} := by
  have h : {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P} = ↑(I F d) :=
    Set.ext fun P => (memI F d P).symm
  rw [h, Set.ncard_coe_finset]
  exact ⟨(I F d).finite_toSet, rfl⟩

lemma criterion {P : F[X]} (hi : Irreducible P) {n : ℕ} :
    P ∣ X ^ q ^ n - X ↔ P.natDegree ∣ n := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let := Module.finite_of_finite F (M := AdjoinRoot P)
  let := Fintype.ofFinite (AdjoinRoot P)
  let x := AdjoinRoot.root P
  have size : Fintype.card (AdjoinRoot P) = q ^ P.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis hi.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  have fixed (y : AdjoinRoot P) (k : ℕ) : y ^ q ^ (P.natDegree * k) = y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, ← size, FiniteField.pow_card]
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  -- Step 1
  refine Iff.intro ?_ (fun ⟨k, hk⟩ => hk ▸ fixed x k)
  -- Step 2
  intro hx
  have allFix (y : AdjoinRoot P) : y ^ q ^ n = y := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    let S := FiniteField.frobeniusAlgHom F (AdjoinRoot P)
    have act (z : AdjoinRoot P) : (S ^ n) z = z ^ q ^ n := by
      rw [AlgHom.coe_pow, show ⇑S = (· ^ q) from rfl, pow_iterate]
    rw [← act, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, act, hx]
  let r := n % P.natDegree
  have hr := Nat.mod_lt n (Irreducible.natDegree_pos hi)
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have small (y : AdjoinRoot P) : y ^ q ^ r = y := by
    have a := allFix y
    conv at a => lhs; arg 2; arg 2; rw [← Nat.mod_add_div n P.natDegree]
    rw [pow_add, pow_mul, fixed] at a
    exact a
  have big : 1 < q ^ r := one_lt_pow₀ Fintype.one_lt_card h
  have b := card_le_degree_of_subset_roots (R := AdjoinRoot P)
    (p := X ^ q ^ r - X) (Z := univ) fun y _ => by
      rw [mem_roots (X_pow_sub_X_ne_zero big)]
      rw [IsRoot, eval_sub, eval_pow, eval_X, small, sub_self]
  rw [card_univ, size, natDegree_X_pow_sub_X big] at b
  exact (not_le_of_gt (pow_lt_pow_right₀ Fintype.one_lt_card hr)) b

-- Step 3
lemma once {P : F[X]} (hi : Irreducible P) {n : ℕ} (hn : 0 < n) :
    ¬ P ^ 2 ∣ X ^ q ^ n - X := by
  rintro ⟨A, h⟩
  have hd : P ∣ derivative (X ^ q ^ n - X) := by
    rw [h, derivative_mul, derivative_pow]
    apply dvd_add
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by simp) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  simp [derivative_pow, Nat.cast_card_eq_zero, zero_pow hn.ne'] at hd
  exact hi.not_isUnit (isUnit_of_dvd_one hd)

-- Step 4
lemma divisorCount (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d * N F d) = q ^ n := by
  let G : F[X] := X ^ q ^ n - X
  have big : 1 < q ^ n := one_lt_pow₀ Fintype.one_lt_card hn.ne'
  have hm : G.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast big)
  let t := normalizedFactors G
  have mem (P : F[X]) : P ∈ t.toFinset ↔
      Irreducible P ∧ P.Monic ∧ P.natDegree ∣ n := by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hm.ne_zero]
    exact and_congr_right fun hi => and_congr_right fun _ => criterion F hi
  have single (P) (hp : P ∈ t.toFinset) : t.count P = 1 := by
    have hi := ((mem P).mp hp).1
    have h := once F hi hn
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hm.ne_zero,
      ENat.natCast_le_natCast, ((mem P).mp hp).2.1.normalize_eq_self] at h
    have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
    change ¬ 2 ≤ t.count P at h
    omega
  have nz : 0 ∉ t := fun h =>
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp h).1.ne_zero rfl
  have deg : (∑ P ∈ t.toFinset, P.natDegree) = q ^ n := by
    have e := natDegree_multiset_prod t nz
    rw [sum_multiset_map_count, prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self,
      natDegree_X_pow_sub_X big] at e
    exact (sum_congr rfl fun P hp => by rw [single P hp, one_smul]).trans e.symm
  have maps (P) (hp : P ∈ t.toFinset) : P.natDegree ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨((mem P).mp hp).2.2, hn.ne'⟩
  rw [← deg, ← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun d hd => ?_
  have fiber : t.toFinset.filter (fun P => P.natDegree = d) = I F d := by
    ext P
    simp only [mem_filter, mem, memI]
    have := (Nat.mem_divisors.mp hd).1
    grind
  rw [fiber, sum_congr rfl (g := fun _ => d) (fun P hp => ((memI F d P).mp hp).1.2)]
  simp [N, mul_comm]

/-- nt.functions.irreducible-count.proof-factor-one-polynomial. Divisor count, integer inversion and rational formula. -/
theorem formula (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d * N F d) = q ^ n ∧
    (n : ℤ) * N F n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (q : ℤ) ^ (n / d) ∧
    (N F n : ℚ) = 1 / (n : ℚ) *
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * (q : ℚ) ^ (n / d) := by
  have h : ∀ m : ℕ, m > 0 → (m.divisors.sum (fun d : ℕ => (d : ℤ) * N F d)) = (q : ℤ) ^ m := by
    intro m hm
    exact_mod_cast divisorCount F m hm
  have e := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h n hn
  simp only [Int.cast_id] at e
  rw [Nat.sum_divisorsAntidiagonal (fun d j => ArithmeticFunction.moebius d * (q : ℤ) ^ j)] at e
  refine ⟨divisorCount F n hn, e.symm, ?_⟩
  rw [one_div, ← div_eq_inv_mul, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast e.symm

end Arche.Lessons.ArithmeticFunctions.IrreducibleFactor

