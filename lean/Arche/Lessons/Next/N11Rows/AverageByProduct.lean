import Arche.Lessons.Next.N11Rows.GaloisValues

/-!
`grp.chars.average.proof-multiply-the-images`: an average of roots of unity that is an algebraic integer
is `0`, or the roots of unity are all equal. The proof multiplies the images of the average under all
automorphisms of the cyclotomic field `ℚ(ζ)`, `ζ = e^{2πi/N}`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.AverageByProduct
open Finset IntermediateField
open GaloisValues (ζ primitive integerOfFixed)
open scoped ComplexConjugate

variable {n : ℕ}

/-- The triangle inequality: an average of numbers of absolute value `1` has absolute value at most `1`. -/
lemma norm_average (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖(1 / n : ℂ) * ∑ i, z i‖ ≤ 1 := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ‖∑ i, z i‖ ≤ n := (norm_sum_le _ _).trans_eq (by simp [hz])
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div_mul_eq_div]
  exact (div_le_one pos).mpr h

/-- There is a number `N ≥ 1` with `ζᵢ^N = 1` for all `i`, and then all `ζᵢ` are powers of `e^{2πi/N}`. -/
lemma common (z : Fin n → ℂ) (hz : ∀ i, ∃ k : ℕ, 1 ≤ k ∧ z i ^ k = 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a : Fin n → ℕ, ∀ i, z i = ζ N ^ a i := by
  choose k pos hk using hz
  have hN : 1 ≤ ∏ i, k i := Nat.one_le_iff_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun i _ => Nat.one_le_iff_ne_zero.mp (pos i))
  have : NeZero (∏ i, k i) := ⟨Nat.one_le_iff_ne_zero.mp hN⟩
  have ex (i) : ∃ a : ℕ, z i = ζ (∏ i, k i) ^ a := by
    obtain ⟨m, hm⟩ := dvd_prod_of_mem k (mem_univ i)
    obtain ⟨a, -, ha⟩ := (primitive (∏ i, k i)).eq_pow_of_pow_eq_one
      (show z i ^ (∏ i, k i) = 1 by rw [hm, pow_mul, hk, one_pow])
    exact ⟨a, ha.symm⟩
  choose a ha using ex
  exact ⟨_, hN, a, ha⟩

/-- Step 1. If `|α| < 1`, then `α = 0`. -/
lemma small (hn : 1 ≤ n) {N : ℕ} (hN : 1 ≤ N) (a : Fin n → ℕ) (α : ℂ)
    (hα : α = (1 / n : ℂ) * ∑ i, ζ N ^ a i) (int : IsIntegral ℤ α) (lt : ‖α‖ < 1) : α = 0 := by
  classical
  have : NeZero N := ⟨Nat.one_le_iff_ne_zero.mp hN⟩
  have : FiniteDimensional ℚ ℚ⟮ζ N⟯ :=
    adjoin.finiteDimensional ((primitive N).isIntegral (NeZero.pos N)).tower_top
  -- `α` lies in `ℚ(ζ)`
  let w : ℚ⟮ζ N⟯ := AdjoinSimple.gen ℚ (ζ N)
  have w1 : w ^ N = 1 := Subtype.ext (by simpa [w] using (primitive N).pow_eq_one)
  let x : ℚ⟮ζ N⟯ := (1 / n : ℚ⟮ζ N⟯) * ∑ i, w ^ a i
  have hx : (x : ℂ) = α := by rw [hα]; simp [x, w]
  -- each `σ(α)` is an average of `n` roots of unity
  have bound (s : Gal(ℚ⟮ζ N⟯/ℚ)) : ‖(s x : ℂ)‖ ≤ 1 := by
    have root : (s w : ℂ) ^ N = 1 := by
      have : s w ^ N = 1 := by rw [← map_pow, w1, map_one]
      exact_mod_cast congrArg (Subtype.val : ℚ⟮ζ N⟯ → ℂ) this
    have e : (s x : ℂ) = (1 / n : ℂ) * ∑ i, (s w : ℂ) ^ a i := by simp [x]
    rw [e]
    refine norm_average hn _ fun i => ?_
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one root (NeZero.ne N), one_pow]
  -- each `σ(α)` is an algebraic integer: it is a root of the same polynomial
  have integral (s : Gal(ℚ⟮ζ N⟯/ℚ)) : IsIntegral ℤ (s x : ℂ) := by
    obtain ⟨p, monic, root⟩ := int
    have rx : Polynomial.eval₂ (algebraMap ℤ ℚ⟮ζ N⟯) x p = 0 := by
      apply (ℚ⟮ζ N⟯).val.injective
      change (ℚ⟮ζ N⟯).val.toRingHom _ = (ℚ⟮ζ N⟯).val.toRingHom _
      rw [Polynomial.hom_eval₂, map_zero, ← root, ← hx]
      congr 1
    refine ⟨p, monic, ?_⟩
    have := congrArg ((ℚ⟮ζ N⟯).val.toRingHom.comp (s : ℚ⟮ζ N⟯ →+* ℚ⟮ζ N⟯)) rx
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [← this]
    congr 1
    exact Subsingleton.elim _ _
  -- the product `β` of all images is an integer
  let β : ℚ⟮ζ N⟯ := ∏ s : Gal(ℚ⟮ζ N⟯/ℚ), s x
  have hβ : (β : ℂ) = ∏ s : Gal(ℚ⟮ζ N⟯/ℚ), (s x : ℂ) := map_prod (ℚ⟮ζ N⟯).val _ _
  obtain ⟨m, hm⟩ := integerOfFixed N β
    (fun t => by
      rw [map_prod]
      exact Equiv.prod_comp (Equiv.mulLeft t) fun s : Gal(ℚ⟮ζ N⟯/ℚ) => s x)
    (by rw [hβ]; exact IsIntegral.prod _ fun s _ => integral s)
  -- one factor is `α`, so `|β| < 1` and `β = 0`
  have small : ‖(β : ℂ)‖ < 1 := by
    rw [hβ, ← mul_prod_erase _ _ (mem_univ (1 : Gal(ℚ⟮ζ N⟯/ℚ))), norm_mul, norm_prod,
      AlgEquiv.one_apply, hx]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => bound s)).trans_lt lt
  have zero : m = 0 := by
    rw [hm, Complex.norm_intCast] at small
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast small)
  have : β = 0 := Subtype.ext (by rw [hm, zero]; simp)
  -- some `σ(α)` is `0`
  obtain ⟨s, -, hs⟩ := prod_eq_zero_iff.mp this
  rw [← hx, (map_eq_zero_iff s s.injective).mp hs]
  rfl

/-- Step 2. If `|α| = 1`, then `ζᵢ = α` for all `i`. -/
lemma equal (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) (α : ℂ)
    (hα : α = (1 / n : ℂ) * ∑ i, z i) (one : ‖α‖ = 1) (i : Fin n) : z i = α := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have self : α * conj α = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, one]; simp
  have norm (j) : ‖z j * conj α‖ = 1 := by rw [norm_mul, hz, Complex.norm_conj, one, one_mul]
  have le (j) : (z j * conj α).re ≤ 1 := (Complex.re_le_norm _).trans_eq (norm j)
  -- `1 = (1/n) ∑ Re(ζⱼ ᾱ)`
  have avg : 1 = (1 / n : ℝ) * ∑ j, (z j * conj α).re := by
    have e : (1 : ℂ) = ((1 / n : ℝ) : ℂ) * ∑ j, z j * conj α := by
      rw [← sum_mul, ← mul_assoc, ← self]
      conv_lhs => rw [hα]
      push_cast
      rw [hα]
    have := congrArg Complex.re e
    rwa [Complex.re_ofReal_mul, Complex.re_sum, Complex.one_re] at this
  have total : ∑ j, (z j * conj α).re = ∑ _j : Fin n, (1 : ℝ) := by
    rw [one_div_mul_eq_div, eq_div_iff pos.ne', one_mul] at avg
    rw [← avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have re := (sum_eq_sum_iff_of_le fun j _ => le j).mp total i (mem_univ i)
  have u : z i * conj α = 1 := by
    have sq := Complex.sq_norm (z i * conj α)
    rw [norm, Complex.normSq_apply, re] at sq
    exact Complex.ext re (by rw [Complex.one_im]; nlinarith)
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one self) (u.trans self.symm)

/-- Certifies `grp.chars.average.proof-multiply-the-images`. -/
theorem average {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, ∃ k : ℕ, 1 ≤ k ∧ z i ^ k = 1)
    (int : IsIntegral ℤ ((1 / n : ℂ) * ∑ i, z i)) :
    (1 / n : ℂ) * ∑ i, z i = 0 ∨ ∀ i j, z i = z j := by
  have unit (i) : ‖z i‖ = 1 := by
    obtain ⟨k, pos, hk⟩ := hz i
    exact Complex.norm_eq_one_of_pow_eq_one hk (by omega)
  obtain ⟨N, hN, a, ha⟩ := common z hz
  rcases (norm_average hn z unit).lt_or_eq with lt | one
  · exact .inl (small hn hN a _ (by simp_rw [ha]) int lt)
  · have h := equal hn z unit _ rfl one
    exact .inr fun i j => (h i).trans (h j).symm

end Arche.Lessons.Next.N11Rows.AverageByProduct
