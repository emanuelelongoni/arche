import Arche.Lessons.Next.N1Near.MinimalGenerators
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness

/-!
# What generates at a point generates around it

Certificate for `ring.near.spread.proof`.  Here `M_P` is `LocalizedModule P.primeCompl M` over
`Localization.AtPrime P`, `M_f` is `LocalizedModule (.powers f) M` over `Localization (.powers f)`,
and `M(P)` is the quotient of `M_P` by `P R_P · M_P`, over `R_P / P R_P`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N1Near.Spread

open Submodule Module

section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The ideal `P R_P` of `R_P`. -/
abbrev top (P : Ideal R) [P.IsPrime] : Ideal (Localization.AtPrime P) :=
  P.map (algebraMap R (Localization.AtPrime P))

/-- The field `k(P) = R_P / P R_P`. -/
abbrev k (P : Ideal R) [P.IsPrime] : Type _ := Localization.AtPrime P ⧸ top P

/-- The space `M(P) = M_P / P M_P`. -/
abbrev Fibre (M : Type*) [AddCommGroup M] [Module R M] (P : Ideal R) [P.IsPrime] : Type _ :=
  LocalizedModule P.primeCompl M ⧸
    (top P • ⊤ : Submodule (Localization.AtPrime P) (LocalizedModule P.primeCompl M))

/-- The image `x / 1` of `x` in a module of fractions. -/
abbrev frac (S : Submonoid R) (x : M) : LocalizedModule S M := LocalizedModule.mk x 1

/-- The image of `x` in `M(P)`. -/
abbrev image (P : Ideal R) [P.IsPrime] (x : M) : Fibre M P :=
  MinimalGenerators.cls (top P) _ (frac P.primeCompl x)

theorem top_maximal (P : Ideal R) [P.IsPrime] : (top P).IsMaximal := by
  rw [top, Localization.AtPrime.map_eq_maximalIdeal]
  infer_instance

theorem top_unique (P : Ideal R) [P.IsPrime] (J : Ideal (Localization.AtPrime P))
    (hJ : J.IsMaximal) : J = top P := by
  rw [top, Localization.AtPrime.map_eq_maximalIdeal]
  exact IsLocalRing.eq_maximalIdeal hJ

instance (P : Ideal R) [P.IsPrime] [Module.Finite R M] :
    Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
  Module.Finite.of_isLocalizedModule P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)

/-- Step 1: elements whose images span `M(P)` generate `M_P`, and conversely. -/
theorem at_point [Module.Finite R M] (P : Ideal R) [P.IsPrime] {n : ℕ} (x : Fin n → M) :
    span (k P) (Set.range fun i => image P (x i)) = ⊤ ↔
      span (Localization.AtPrime P) (Set.range fun i => frac P.primeCompl (x i)) = ⊤ := by
  rw [MinimalGenerators.generate_iff (top P) (top_unique P), ← Set.range_comp]
  rfl

/-- Step 2, the end: if each of the generators `y` of `M` is brought into the span of the `x i` by
an element of `S`, then the `x i / 1` generate `S⁻¹M`. -/
theorem generate {S : Submonoid R} {t : Set M} (ht : span R t = ⊤) {n : ℕ} (x : Fin n → M)
    (h : ∀ y ∈ t, ∃ s ∈ S, s • y ∈ span R (Set.range x)) :
    span (Localization S) (Set.range fun i => frac S (x i)) = ⊤ := by
  set N := span (Localization S) (Set.range fun i => frac S (x i))
  -- the elements of `M` with an image in `N` form a submodule, which contains the `x i`
  let N' : Submodule R M := (N.restrictScalars R).comap (LocalizedModule.mkLinearMap S M)
  have small : span R (Set.range x) ≤ N' := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨i, rfl⟩
  have divide (s : S) (y : M) : LocalizedModule.mk y s = Localization.mk 1 s • frac S y := by
    rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
  have cancel (s : S) (y : M) (hy : s.1 • y ∈ N') : y ∈ N' := by
    change frac S y ∈ N
    have e : frac S y = Localization.mk 1 s • frac S (s.1 • y) := by
      rw [← divide]
      exact (LocalizedModule.mk_cancel s y).symm
    rw [e]
    exact N.smul_mem _ hy
  have all : N' = ⊤ := by
    rw [← top_le_iff, ← ht, span_le]
    intro y hy
    obtain ⟨s, hs, hN⟩ := h y hy
    exact cancel ⟨s, hs⟩ y (small hN)
  refine eq_top_iff.mpr fun z _ => ?_
  induction z using LocalizedModule.induction_on with
  | _ y s =>
    rw [divide]
    exact N.smul_mem _ (show y ∈ N' from all ▸ trivial)

/-- Step 2: if the `x i / 1` generate `S⁻¹M`, then each `y` is brought into the span of the `x i`
by an element of `S`: clear the denominators, and multiply by a further element of `S`. -/
theorem denominator {S : Submonoid R} {n : ℕ} (x : Fin n → M)
    (h : span (Localization S) (Set.range fun i => frac S (x i)) = ⊤) (y : M) :
    ∃ s ∈ S, s • y ∈ span R (Set.range x) := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).mp
    (show frac S y ∈ span (Localization S) (Set.range fun i => frac S (x i)) from h ▸ trivial)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite S c
  choose a ha using hb
  have eq : LocalizedModule.mkLinearMap S M (b.1 • y) =
      LocalizedModule.mkLinearMap S M (∑ i, a i • x i) := by
    rw [map_smul, map_sum]
    change b.1 • frac S y = _
    rw [← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← smul_assoc, ← ha i, algebraMap_smul]
    rfl
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_iff_exists S _).mp eq
  refine ⟨u * b, S.mul_mem u.2 b.2, ?_⟩
  rw [mul_smul]
  have hu' : u.1 • b.1 • y = u.1 • ∑ i, a i • x i := hu
  rw [hu']
  exact smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))

/-- Part (a). -/
theorem around [Module.Finite R M] (P : Ideal R) [P.IsPrime] {n : ℕ} (x : Fin n → M)
    (hx : span (k P) (Set.range fun i => image P (x i)) = ⊤) :
    ∃ f ∉ P,
      span (Localization (.powers f)) (Set.range fun i => frac (.powers f) (x i)) = ⊤ ∧
      ∀ (Q : Ideal R) [Q.IsPrime], f ∉ Q →
        span (Localization.AtPrime Q) (Set.range fun i => frac Q.primeCompl (x i)) = ⊤ := by
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose s hs hN using fun j => denominator x ((at_point P x).mp hx) (y j)
  have kill (j : Fin m) : (∏ j, s j) • y j ∈ span R (Set.range x) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul]
    exact smul_mem _ _ (hN j)
  refine ⟨∏ j, s j, P.primeCompl.prod_mem fun j _ => hs j, generate hy x ?_,
    fun Q _ hQ => generate hy x ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, Submonoid.mem_powers _, kill j⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, hQ, kill j⟩

/-- Step 3: the images of the elements of `M` span `M(P)`. -/
theorem images_span (P : Ideal R) [P.IsPrime] :
    span (k P) (Set.range (image P : M → Fibre M P)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨z, rfl⟩ := mkQ_surjective _ z
  induction z using LocalizedModule.induction_on with
  | _ y s =>
    have e : LocalizedModule.mk y s = Localization.mk 1 s • frac P.primeCompl y := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [e, map_smul]
    exact smul_mem _ (Ideal.Quotient.mk (top P) (Localization.mk 1 s))
      (subset_span (Set.mem_range_self y))

theorem fibre_finite [Module.Finite R M] (P : Ideal R) [P.IsPrime] :
    Module.Finite (k P) (Fibre M P) :=
  (MinimalGenerators.certificate.{_, _, 0} (top P) (top_maximal P) (top_unique P)).1

/-- Step 3: part (b). -/
theorem dimension [Module.Finite R M] (P : Ideal R) [P.IsPrime] :
    ∃ f ∉ P, ∀ (Q : Ideal R) [Q.IsPrime], f ∉ Q →
      finrank (k Q) (Fibre M Q) ≤ finrank (k P) (Fibre M P) := by
  have := top_maximal P
  let _ : Field (k P) := Ideal.Quotient.field (top P)
  have := fibre_finite (M := M) P
  -- elements of `M` whose images form a basis
  obtain ⟨b, sub, hb, li⟩ := exists_linearIndependent (k P) (Set.range (image P : M → Fibre M P))
  rw [images_span] at hb
  let B : Basis b (k P) (Fibre M P) := Basis.mk li (by rw [Subtype.range_coe, hb])
  have := FiniteDimensional.fintypeBasisIndex B
  let e := (Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm).symm
  choose x hx using fun i => sub (e i).2
  have full : span (k P) (Set.range fun i => image P (x i)) = ⊤ := by
    rw [show (fun i => image P (x i)) = Subtype.val ∘ e from funext hx, e.surjective.range_comp,
      Subtype.range_coe, hb]
  obtain ⟨f, hf, -, h⟩ := around P x full
  refine ⟨f, hf, fun Q _ hQ => ?_⟩
  have := top_maximal Q
  let _ : Field (k Q) := Ideal.Quotient.field (top Q)
  have le := finrank_range_le_card (R := k Q) fun i => image Q (x i)
  rwa [Set.finrank, (at_point Q x).mpr (h Q hQ), finrank_top, Fintype.card_fin] at le

end

section Example

open scoped DirectSum

/-- The direct sum of the groups `ℤ/p` over all prime numbers `p`. -/
abbrev Sum : Type := ⨁ p : Nat.Primes, ZMod p

/-- Step 4: each element of the sum is killed by some integer other than `0`. -/
theorem killed (x : Sum) : ∃ d : ℤ, d ≠ 0 ∧ d • x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨1, one_ne_zero, smul_zero _⟩
  | of p a =>
    refine ⟨p.1, by exact_mod_cast p.2.ne_zero, ?_⟩
    rw [← map_zsmul, zsmul_eq_mul]
    simp
  | add x y hx hy =>
    obtain ⟨c, hc, ex⟩ := hx
    obtain ⟨d, hd, ey⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    rw [smul_add, mul_comm, mul_smul, ex, smul_zero, zero_add, mul_comm, mul_smul, ey, smul_zero]

/-- Step 4: `M_(0) = 0`. -/
theorem generic : Subsingleton (LocalizedModule (⊥ : Ideal ℤ).primeCompl Sum) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using LocalizedModule.induction_on with
  | _ x s =>
    obtain ⟨d, hd, e⟩ := killed x
    rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    exact ⟨⟨d, hd⟩, by
      change d • s.1 • x = d • s.1 • (0 : Sum)
      rw [smul_comm, e, smul_zero, smul_zero]⟩

/-- Step 4: if `p` does not divide `f`, then `M_f` contains a copy of `ℤ/p`. -/
theorem copy (f : ℤ) (p : Nat.Primes) (h : ¬ (p : ℤ) ∣ f) :
    Function.Injective fun a : ZMod p => frac (.powers f) (DirectSum.of (fun p : Nat.Primes =>
      ZMod p) p a : Sum) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  intro a b e
  obtain ⟨⟨_, n, rfl⟩, hu⟩ := LocalizedModule.mk_eq.mp e
  have hu' : (f ^ n) • (DirectSum.of (fun p : Nat.Primes => ZMod p) p a : Sum) =
      (f ^ n) • (DirectSum.of (fun p : Nat.Primes => ZMod p) p b : Sum) := by
    rw [one_smul, one_smul] at hu
    exact hu
  rw [← map_zsmul, ← map_zsmul] at hu'
  have eq := DirectSum.of_injective (β := fun p : Nat.Primes => ZMod p) p hu'
  rw [zsmul_eq_mul, zsmul_eq_mul] at eq
  refine mul_left_cancel₀ (fun h0 => h ?_) eq
  rw [Int.cast_pow] at h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd f p).mp (eq_zero_of_pow_eq_zero h0)

/-- Step 4: `M_f ≠ 0` for every `f ≠ 0`. -/
theorem nowhere (f : ℤ) (hf : f ≠ 0) : Nontrivial (LocalizedModule (.powers f) Sum) := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (f.natAbs + 1)
  have : Fact p.Prime := ⟨prime⟩
  refine (copy f ⟨p, prime⟩ fun h => ?_).nontrivial
  have : p ≤ f.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hf) (Int.natCast_dvd.mp h)
  omega

end Example

/-- **ring.near.spread.proof**: `M(P)` has finite dimension; (a); (b) with the case `Q ⊆ P`; and
the example of the sum of the groups `ℤ/p`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (P : Ideal R) [P.IsPrime],
      Module.Finite (k P) (Fibre M P) ∧
      (∀ (n : ℕ) (x : Fin n → M), span (k P) (Set.range fun i => image P (x i)) = ⊤ →
        ∃ f ∉ P,
          span (Localization (.powers f)) (Set.range fun i => frac (.powers f) (x i)) = ⊤ ∧
          ∀ (Q : Ideal R) [Q.IsPrime], f ∉ Q →
            span (Localization.AtPrime Q) (Set.range fun i => frac Q.primeCompl (x i)) = ⊤) ∧
      (∃ f ∉ P, ∀ (Q : Ideal R) [Q.IsPrime], f ∉ Q →
        finrank (k Q) (Fibre M Q) ≤ finrank (k P) (Fibre M P)) ∧
      ∀ (Q : Ideal R) [Q.IsPrime], Q ≤ P →
        finrank (k Q) (Fibre M Q) ≤ finrank (k P) (Fibre M P)) ∧
    Subsingleton (LocalizedModule (⊥ : Ideal ℤ).primeCompl Sum) ∧
    ∀ f : ℤ, f ≠ 0 → Nontrivial (LocalizedModule (.powers f) Sum) := by
  refine ⟨fun R _ M _ _ _ P _ => ⟨fibre_finite P, fun n x => around P x, dimension P,
    fun Q _ hQ => ?_⟩, generic, nowhere⟩
  obtain ⟨f, hf, h⟩ := dimension (M := M) P
  exact h Q fun hn => hf (hQ hn)

end Arche.Lessons.Next.N1Near.Spread
