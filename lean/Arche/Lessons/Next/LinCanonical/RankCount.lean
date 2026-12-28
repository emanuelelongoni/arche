import Arche.Lessons.Next.LinCanonical.Split
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The ranks of the powers of an irreducible polynomial in an operator count the cyclic pieces
whose polynomial contains a given power. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.LinCanonical.RankCount
open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Equation Arche.Lessons.First.L2Annihilate.Vector
open Arche.Lessons.Next.LinCanonical.Split

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Step 1. The image of the cyclic subspace of `u` under `h(T)` is the cyclic subspace of
`h(T)u`. -/
lemma image_cyc (T : End K V) (u : V) (h : K[X]) :
    (cyc T u).map (aeval T h) = cyc T (aeval T h u) := by
  have comm (g : K[X]) : aeval T h (aeval T g u) = aeval T g (aeval T h u) := by
    rw [← aeval_mul_apply, ← aeval_mul_apply, mul_comm]
  ext y
  rw [Submodule.mem_map, mem_cyc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨g, rfl⟩ := mem_cyc.mp hz
    exact ⟨g, (comm g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, mem_cyc.mpr ⟨g, rfl⟩, comm g⟩

open Classical in
/-- Step 1. The polynomial of `h(T)u` is `f / gcd(h, f)` up to a constant factor, and so the rank
of `h(T)` on the cyclic subspace of `u` is `deg f - deg gcd(h, f)`. -/
lemma rank_piece {T : End K V} {u : V} {f : K[X]} (hf : VectorMinimal T u f) (h : K[X]) :
    finrank K ((cyc T u).map (aeval T h)) + (EuclideanDomain.gcd h f).natDegree =
      f.natDegree := by
  set c := EuclideanDomain.gcd h f with hc
  have f0 := hf.1.ne_zero
  obtain ⟨h', eh⟩ := EuclideanDomain.gcd_dvd_left h f
  obtain ⟨f', ef⟩ := EuclideanDomain.gcd_dvd_right h f
  rw [← hc] at eh ef
  have c0 : c ≠ 0 := by intro e; rw [e, zero_mul] at ef; exact f0 ef
  have f'0 : f' ≠ 0 := by intro e; rw [e, mul_zero] at ef; exact f0 ef
  have cop : IsCoprime f' h' := by
    refine ⟨EuclideanDomain.gcdB h f, EuclideanDomain.gcdA h f, mul_left_cancel₀ c0 ?_⟩
    have := EuclideanDomain.gcd_eq_gcd_ab h f
    rw [← hc] at this
    calc c * (EuclideanDomain.gcdB h f * f' + EuclideanDomain.gcdA h f * h')
        = (c * h') * EuclideanDomain.gcdA h f + (c * f') * EuclideanDomain.gcdB h f := by ring
      _ = c * 1 := by rw [← eh, ← ef, mul_one]; exact this.symm
  have hw : VectorMinimal T (aeval T h u) (f' * C f'.leadingCoeff⁻¹) := by
    refine of_kills_iff (monic_mul_leadingCoeff_inv f'0) fun g => ?_
    have unit : IsUnit (C f'.leadingCoeff⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr f'0)).isUnit
    rw [← aeval_mul_apply, kills_iff hf, unit.mul_right_dvd]
    nth_rewrite 1 [ef, eh]
    rw [mul_left_comm, mul_dvd_mul_iff_left c0]
    exact ⟨cop.dvd_of_dvd_mul_right, fun hd => hd.mul_right h'⟩
  rw [image_cyc, show finrank K (cyc T (aeval T h u)) = _ from dimension hw,
    natDegree_mul_leadingCoeff_inv f' f'0]
  conv_rhs => rw [ef, natDegree_mul c0 f'0]
  exact add_comm _ _

open Classical in
/-- Step 2. If `a` is the exponent of `p` in `f`, then `gcd(p^e, f)` is `p^min(e,a)` up to a
constant factor. -/
lemma degree_gcd {p f : K[X]} (hp : Irreducible p) (f0 : f ≠ 0) (e : ℕ) :
    (EuclideanDomain.gcd (p ^ e) f).natDegree = min e (multiplicity p f) * p.natDegree := by
  have fin : FiniteMultiplicity p f := FiniteMultiplicity.of_prime_left hp.prime f0
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow hp.prime _).mp (EuclideanDomain.gcd_dvd_left (p ^ e) f)
  have h1 : i ≤ multiplicity p f := fin.pow_dvd_iff_le_multiplicity.mp
    (assoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
  have h2 : min e (multiplicity p f) ≤ i := by
    refine (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp ((EuclideanDomain.dvd_gcd
      (pow_dvd_pow p (min_le_left _ _)) ?_).trans assoc.dvd)
    exact fin.pow_dvd_iff_le_multiplicity.mpr (min_le_right _ _)
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated assoc), natDegree_pow,
    show i = min e (multiplicity p f) by omega]

open Classical in
/-- Step 2. The difference on one piece. -/
lemma difference_piece {T : End K V} {u : V} {f p : K[X]} (hf : VectorMinimal T u f)
    (hp : Irreducible p) {e : ℕ} (he : 1 ≤ e) :
    finrank K ((cyc T u).map (aeval T (p ^ (e - 1)))) =
      finrank K ((cyc T u).map (aeval T (p ^ e))) + if p ^ e ∣ f then p.natDegree else 0 := by
  have h1 := rank_piece hf (p ^ (e - 1))
  have h2 := rank_piece hf (p ^ e)
  rw [degree_gcd hp hf.1.ne_zero] at h1 h2
  have fin : FiniteMultiplicity p f := FiniteMultiplicity.of_prime_left hp.prime hf.1.ne_zero
  split_ifs with hd
  · have := fin.pow_dvd_iff_le_multiplicity.mp hd
    rw [min_eq_left (by omega)] at h1 h2
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    rw [Nat.add_sub_cancel] at h1 ⊢
    rw [add_mul, one_mul] at h2
    omega
  · have : multiplicity p f < e := by
      by_contra hlt; exact hd (fin.pow_dvd_iff_le_multiplicity.mpr (by omega))
    rw [min_eq_right (by omega)] at h1 h2
    omega

/-- The dimension of a direct sum is the sum of the dimensions. -/
lemma finrank_sum [FiniteDimensional K V] {ι : Type*} [Fintype ι] {q : ι → Submodule K V}
    (h : iSupIndep q) : finrank K (⨆ i, q i : Submodule K V) = ∑ i, finrank K (q i) := by
  classical
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj
    h.dfinsupp_lsum_injective]
  exact finrank_directSum K fun i => q i

/-- Step 3. The rank on `V` is the sum of the ranks on the pieces. -/
lemma rank_sum [FiniteDimensional K V] {ι : Type*} [Fintype ι] [DecidableEq ι] {T : End K V}
    {u : ι → V} (hV : DirectSum.IsInternal fun i => cyc T (u i)) (h : K[X]) :
    finrank K (LinearMap.range (aeval T h)) =
      ∑ i, finrank K ((cyc T (u i)).map (aeval T h)) := by
  obtain ⟨ind, top⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hV
  have inv (i : ι) : (cyc T (u i)).map (aeval T h) ≤ cyc T (u i) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := mem_cyc.mp hx
    exact mem_cyc.mpr ⟨h * g, aeval_mul_apply T h g (u i)⟩
  rw [← finrank_sum (ind.mono inv), ← Submodule.map_iSup, top, Submodule.map_top]

/-- Step 3 without division. -/
lemma count [FiniteDimensional K V] {ι : Type*} [Fintype ι] [DecidableEq ι] {T : End K V}
    {u : ι → V} {f : ι → K[X]} (hV : DirectSum.IsInternal fun i => cyc T (u i))
    (hf : ∀ i, VectorMinimal T (u i) (f i)) {p : K[X]} (hp : Irreducible p) {e : ℕ} (he : 1 ≤ e) :
    finrank K (LinearMap.range (aeval T p ^ (e - 1))) =
      finrank K (LinearMap.range (aeval T p ^ e)) + Nat.card {i // p ^ e ∣ f i} * p.natDegree := by
  classical
  rw [← map_pow, ← map_pow, rank_sum hV, rank_sum hV,
    Finset.sum_congr rfl fun i _ => difference_piece (hf i) hp he, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- lin.canonical.rank-count.proof. If `V` is the direct sum of the cyclic subspaces of `u₁, …, u_k`
with the polynomials `f₁, …, f_k`, then the number of `i` with `p^e ∣ fᵢ` is
`(rank p(T)^(e-1) - rank p(T)^e) / deg p`. -/
theorem rankCount [FiniteDimensional K V] (T : End K V) (k : ℕ) (u : Fin k → V)
    (f : Fin k → K[X]) (hV : DirectSum.IsInternal fun i => cyc T (u i))
    (hf : ∀ i, VectorMinimal T (u i) (f i)) (p : K[X]) (hp : Irreducible p) (e : ℕ) (he : 1 ≤ e) :
    (Nat.card {i // p ^ e ∣ f i} : ℚ) =
      ((finrank K (LinearMap.range (aeval T p ^ (e - 1))) : ℚ) -
        finrank K (LinearMap.range (aeval T p ^ e))) / p.natDegree := by
  have : (p.natDegree : ℚ) ≠ 0 := by exact_mod_cast hp.natDegree_pos.ne'
  rw [eq_div_iff this, count hV hf hp he]
  push_cast
  ring

end Arche.Lessons.Next.LinCanonical.RankCount
