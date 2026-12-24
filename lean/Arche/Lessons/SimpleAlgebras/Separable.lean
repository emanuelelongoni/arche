import Mathlib

/-! Step 2 of `ring.simple-algebras.splitting.proof`: a division algebra `D ≠ K` with the centre `K` has a
separable element outside `K`. Mathlib knows this as the theorem of Jacobson and Noether; it is proved here
again by the argument of the text. -/

namespace Arche.Lessons.SimpleAlgebras.Separable
open Polynomial Module
variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]

/-- In characteristic `p` some power `v^q` with `q` a power of `p` is separable. -/
lemma powSeparable (p : ℕ) [CharP K p] (hp : p ≠ 0) (v : D) : ∃ n, IsSeparable K (v^p^n) := by
  have int : IsIntegral K v := .of_finite K v
  obtain ⟨n,g,hg,e⟩ := exists_separable_of_irreducible p (minpoly.irreducible int) hp
  refine ⟨n, hg.of_dvd (minpoly.dvd K _ ?_)⟩
  rw [← expand_aeval, e, minpoly.aeval]

/-- The map `∂(x) = ax - xa`. -/
def der (a : D) : End K D := LinearMap.mulLeft K a - LinearMap.mulRight K a

omit [FiniteDimensional K D] in
lemma der_apply (a x : D) : der (K := K) a x = a*x - x*a := rfl

omit [FiniteDimensional K D] in
/-- If `aᵖ` lies in `K`, then `∂ᵖ(x) = aᵖx - xaᵖ = 0`. -/
lemma der_pow (p : ℕ) [Fact p.Prime] [CharP K p] {a : D} (ha : a^p ∈ (⊥ : Subalgebra K D)) :
    der (K := K) a ^ p = 0 := by
  have : CharP (End K D) p := charP_of_injective_algebraMap (algebraMap K (End K D)).injective p
  obtain ⟨k,hk⟩ := Algebra.mem_bot.mp ha
  rw [der, sub_pow_char_of_commute p (LinearMap.commute_mulLeft_right a a), LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight, ← hk]
  exact LinearMap.ext fun x => sub_eq_zero.mpr (Algebra.commutes k x)

/-- A nonzero nilpotent map has an element `u` with `∂u ≠ 0` and `∂(∂u) = 0`. -/
lemma last {V : Type*} [AddCommGroup V] [Module K V] (d : End K V) (h : d ≠ 0) {p : ℕ} (hp : d^p = 0) :
    ∃ u, d u ≠ 0 ∧ d (d u) = 0 := by
  by_contra! H
  apply h
  have all : ∀ n, d^(n+1) = 0 → d = 0 := by
    intro n
    induction n with
    | zero => intro e; simpa using e
    | succ n ih =>
      refine fun e => ih (LinearMap.ext fun x => ?_)
      by_contra hx
      rw [pow_succ'] at hx
      exact H _ hx (by simpa [pow_succ'] using LinearMap.congr_fun e x)
  exact all p (by rw [pow_succ, hp, zero_mul])

variable [Algebra.IsCentral K D]

/-- Step 2. If `D ≠ K`, some element outside `K` is separable over `K`. -/
theorem separable (h : (⊥ : Subalgebra K D) ≠ ⊤) :
    ∃ x : D, x ∉ (⊥ : Subalgebra K D) ∧ IsSeparable K x := by
  obtain ⟨b,-,hb⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr h)
  obtain ⟨p,_⟩ := CharP.exists K
  by_cases hp : p = 0
  · -- In characteristic 0 every element is separable.
    subst p
    have := CharP.charP_to_charZero K
    exact ⟨b,hb,(minpoly.irreducible (.of_finite K b)).separable⟩
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp⟩
  have : CharP D p := charP_of_injective_algebraMap (algebraMap K D).injective p
  by_contra! con
  -- Each element has a power `v^q` in `K`.
  have pow (v : D) : ∃ n, v^p^n ∈ (⊥ : Subalgebra K D) := by
    obtain ⟨n,hn⟩ := powSeparable (K := K) p hp v
    exact ⟨n, by_contra fun hv => con _ hv hn⟩
  -- So there is `a` outside `K` with `aᵖ` in `K`.
  obtain ⟨a,ha,hap⟩ : ∃ a : D, a ∉ (⊥ : Subalgebra K D) ∧ a^p ∈ (⊥ : Subalgebra K D) := by
    classical
    obtain ⟨n,hn⟩ : ∃ n, Nat.find (pow b) = n+1 := Nat.exists_eq_succ_of_ne_zero fun e => hb (by
      simpa [e] using Nat.find_spec (pow b))
    refine ⟨b^p^n, Nat.find_min (pow b) (by omega), ?_⟩
    rw [← pow_mul, ← pow_succ, ← hn]
    exact Nat.find_spec (pow b)
  have a0 : a ≠ 0 := by rintro rfl; exact ha (Subalgebra.zero_mem _)
  have d0 : der (K := K) a ≠ 0 := by
    intro e
    apply ha
    apply Algebra.IsCentral.out (K := K)
    rw [Subalgebra.mem_center_iff]
    exact fun x => (sub_eq_zero.mp (LinearMap.congr_fun e x)).symm
  obtain ⟨u,hw,hw'⟩ := last _ d0 (der_pow p hap)
  set w := der (K := K) a u with w_def
  rw [der_apply, sub_eq_zero] at hw'
  -- As `w` commutes with `a`, the element `v = u w⁻¹ a` has `av - va = a`, so `ava⁻¹ = v + 1`.
  let v := u*w⁻¹*a
  have wa : a*w⁻¹ = w⁻¹*a := (Commute.inv_right₀ (show Commute a w from hw')).eq
  have rel : a*v = (v+1)*a := by
    have : a*v - v*a = a := by
      calc a*v - v*a = a*u*(w⁻¹*a) - u*(w⁻¹*a)*a := by simp only [v, mul_assoc]
        _ = (a*u - u*a)*(w⁻¹*a) := by
          rw [sub_mul, mul_assoc u a, ← mul_assoc a w⁻¹ a, wa, mul_assoc u]
        _ = a := by rw [← der_apply (K := K), ← w_def, mul_inv_cancel_left₀ hw]
    rw [add_mul, one_mul]
    exact sub_eq_iff_eq_add'.mp this
  obtain ⟨n,hn⟩ := pow v
  obtain ⟨k,hk⟩ := Algebra.mem_bot.mp hn
  have q : a * v^p^n = (v+1)^p^n * a := (show SemiconjBy a v (v+1) from rel).pow_right _
  rw [add_pow_char_pow_of_commute p n (Commute.one_right v), one_pow, add_mul, one_mul, ← hk,
    Algebra.commutes k a] at q
  exact a0 (by simpa using q)

end Arche.Lessons.SimpleAlgebras.Separable
