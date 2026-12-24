import Arche.Lessons.HallAlgebra.PolynomialRing
import Arche.Lessons.HallAlgebra.Socle

/-!
# Hall polynomials
-/

namespace Arche.Lessons.HallAlgebra.Polynomials

open Shared Types PolynomialRing TauCeti TauCeti.FinAbPGroupClass
open scoped Polynomial

instance (q : Nat.Primes) : Fact (q : ℕ).Prime := ⟨q.2⟩

/-- The families with one element of `H(p)` for each prime number `p`. -/
abbrev Fam := (q : Nat.Primes) → H (q : ℕ)

/-- A polynomial `f` acts on `H(p)` as the multiplication by `f(p)`. -/
noncomputable instance (q : Nat.Primes) : Algebra ℤ[X] (H (q : ℕ)) :=
  ((Int.castRingHom (H (q : ℕ))).comp (Polynomial.evalRingHom ((q : ℕ) : ℤ))).toAlgebra

theorem smul_apply (f : ℤ[X]) (x : Fam) (q : Nat.Primes) :
    (f • x) q = f.eval ((q : ℕ) : ℤ) • x q := by
  rw [Pi.smul_apply, Algebra.smul_def, zsmul_eq_mul]
  rfl

/-- The family of the basis elements `u_κ`. -/
noncomputable def U (κ : Par) : Fam := fun q => u (q : ℕ) κ

/-- The combinations of the basis elements whose coefficients are polynomials in `p`. -/
noncomputable def P : Submodule ℤ[X] Fam := Submodule.span ℤ[X] (Set.range U)

theorem coeff_of_mem {x : Fam} (hx : x ∈ P) (κ : Par) :
    ∃ f : ℤ[X], ∀ q : Nat.Primes, coeff (q : ℕ) κ (x q) = f.eval ((q : ℕ) : ℤ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ := hx
    refine ⟨if κ = μ then 1 else 0, fun q => ?_⟩
    change coeff _ κ (u _ μ) = _
    rw [coeff_u]
    split_ifs <;> simp
  | zero => exact ⟨0, fun q => by rw [Polynomial.eval_zero]; exact map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, fun q => by rw [Pi.add_apply, map_add, hf, hg, Polynomial.eval_add]⟩
  | smul a x _ hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨a * f, fun q => by rw [smul_apply, map_zsmul, hf, Polynomial.eval_mul, smul_eq_mul]⟩

/-- The combinations of the monomials in `e₁, e₂, …` whose coefficients are polynomials in `p`. -/
noncomputable def Mon : Subalgebra ℤ[X] Fam :=
  Algebra.adjoin ℤ[X] (Set.range fun (r : ℕ) => U (elem r))

/-- By the third step the coefficients of `e_r u_μ` are polynomials in `p`. -/
theorem e_mul_mem (r : ℕ) {x : Fam} (hx : x ∈ P) : U (elem r) * x ∈ P := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ := hx
    choose f hf using fun κ => Socle.socle_polynomial κ μ r
    have h : U (elem r) * U μ = ∑ κ ∈ parts ((elem r).1 + μ.1), f κ • U κ := by
      funext q
      rw [Finset.sum_apply]
      simp_rw [smul_apply]
      have h1 : U (elem r) q * U μ q = basisProduct (q : ℕ) (elem r) μ := hallMul_u _ _
      rw [Pi.mul_apply, h1]
      refine (sum_coeff _ (parts ((elem r).1 + μ.1)) fun κ hκ => ?_).trans
        (Finset.sum_congr rfl fun κ _ => ?_)
      · rw [mem_parts]
        by_contra h2
        rw [coeff_basisProduct, hallNumber_eq_zero h2] at hκ
        exact hκ rfl
      · rw [coeff_basisProduct, hf]; rfl
    rw [h]
    exact sum_mem fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, rfl⟩)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- If we multiply step by step, the same follows for all monomials. -/
theorem Mon_le {x : Fam} (hx : x ∈ Mon) : x ∈ P := by
  have key : ∀ y ∈ P, x * y ∈ P := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact fun y hy => e_mul_mem r hy
    | algebraMap f =>
      intro y hy
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy
    | add x x' _ _ h h' => intro y hy; rw [add_mul]; exact add_mem (h y hy) (h' y hy)
    | mul x x' _ _ h h' => intro y hy; rw [mul_assoc]; exact h _ (h' y hy)
  have h1 : (1 : Fam) ∈ P := Submodule.subset_span ⟨0, rfl⟩
  simpa using key 1 h1

/-- The entries of the inverse matrix are also polynomials: each `u_κ` is a combination of
monomials with such coefficients. -/
theorem U_mem (κ : Par) : U κ ∈ Mon := by
  classical
  induction hn : w κ using Nat.strong_induction_on generalizing κ with
  | _ n ih =>
  subst hn
  let Eκ : Fam := fun q => E (q : ℕ) κ
  have hE : Eκ ∈ Mon := by
    have h : Eκ = (List.ofFn fun i : Fin κ.1 => U (elem (c κ i))).prod := by
      funext q
      rw [Pi.list_prod_apply, List.map_ofFn]
      rfl
    rw [h]
    refine list_prod_mem fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  choose f hf using coeff_of_mem (Mon_le hE)
  have h : U κ = Eκ - ∑ μ ∈ (parts κ.1).erase κ, f μ • U μ := by
    funext q
    rw [Pi.sub_apply, Finset.sum_apply]
    simp_rw [smul_apply]
    have h1 := E_expand (p := (q : ℕ)) κ
    rw [← Finset.add_sum_erase _ _ (mem_parts.2 rfl), (leading_term κ).1, one_smul] at h1
    refine (eq_sub_of_add_eq h1.symm).trans (congrArg _ (Finset.sum_congr rfl fun μ _ => ?_))
    rw [← hf]; rfl
  rw [h]
  refine sub_mem hE (sum_mem fun μ hμ => ?_)
  by_cases h0 : w μ < w κ
  · exact Mon.smul_mem (ih _ h0 μ rfl) _
  · have h2 : f μ • U μ = 0 := by
      funext q
      rw [smul_apply, ← hf]
      by_cases h3 : coeff (q : ℕ) μ (Eκ q) = 0
      · rw [h3, zero_smul]; rfl
      · exact absurd ((triangular κ μ h3).resolve_left (Finset.ne_of_mem_erase hμ)) h0
    rw [h2]; exact zero_mem _

/-- Step 4, which is part (b). -/
theorem hall_polynomials (κ μ ν : Par) : ∃ g : ℤ[X], ∀ (p : ℕ) [Fact p.Prime],
    (hallNumber p κ μ ν : ℤ) = g.eval (p : ℤ) := by
  obtain ⟨g, hg⟩ := coeff_of_mem (Mon_le (mul_mem (U_mem μ) (U_mem ν))) κ
  refine ⟨g, fun p hp => ?_⟩
  rw [← hg ⟨p, hp.out⟩, ← coeff_basisProduct, ← hallMul_u]
  rfl

/-- Certificate for `grp.hall.polynomials.proof`. With `e_r = u_{(1ʳ)}`: (a) `H(p)` is the
polynomial ring over `ℤ` in the variables `e₁, e₂, …`, that is, the homomorphism
`ℤ[X₀, X₁, …] → H(p)` with `X_i ↦ e_{i+1}` is bijective; (b) for all partitions `κ, μ, ν` there is
a polynomial `g` with integer coefficients such that `G^κ_{μν}(p) = g(p)` for all prime numbers
`p`. -/
theorem hallPolynomials :
    (∀ (p : ℕ) [Fact p.Prime],
      Function.Bijective (MvPolynomial.aeval (R := ℤ) fun i : ℕ => u p (elem (i + 1)))) ∧
    ∀ κ μ ν : Par, ∃ g : ℤ[X], ∀ (p : ℕ) [Fact p.Prime],
      (hallNumber p κ μ ν : ℤ) = g.eval (p : ℤ) :=
  ⟨fun _ _ => polynomial_ring, hall_polynomials⟩

end Arche.Lessons.HallAlgebra.Polynomials
