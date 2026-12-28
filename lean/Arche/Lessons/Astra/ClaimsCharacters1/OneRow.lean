import Arche.Lessons.Induction.Support

noncomputable section
namespace Arche.Lessons.Astra.ClaimsCharacters1.OneRow
open Arche.Lessons.Induction.Support Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {χ ψ : G → ℂ}

omit [Finite G] in
/-- Multiply by the linear factors of the interpolating polynomial, one
at a time. Vanishing of all moments survives each multiplication. -/
lemma vanish [Fintype G] (h : ∀ k : ℕ, ∑ g, χ g ^ k * ψ g⁻¹ = 0) (s : Finset G) (k : ℕ) :
    ∑ g, χ g ^ k * ψ g⁻¹ * ∏ x ∈ s, (χ g - χ x) = 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using h k
  | @insert x s hx ih =>
    have e : (0 : ℂ) = (∑ g, χ g ^ (k+1) * ψ g⁻¹ * ∏ y ∈ s, (χ g - χ y)) - χ x * (∑ g, χ g ^ k * ψ g⁻¹ * ∏ y ∈ s, (χ g - χ y)) := by rw [ih,ih,mul_zero,sub_zero]
    rw [e, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro g _
    rw [prod_insert hx,pow_succ]
    ring

/-- Nonzero character inner product means positive multiplicity by
Support.pr_char, the dimension formula for the intertwiner space. -/
theorem certificate (hc : χ ∈ Irr ℂ G) (h : ∀ g, χ g = χ 1 → g = 1)
    (hp : ψ ∈ Irr ℂ G) : ∃ k : ℕ, χ ^ k ∈ Chars ℂ G ∧ pr (χ ^ k) ψ ≠ 0 := by
  let := Fintype.ofFinite G
  have cp (k : ℕ) : χ ^ k ∈ Chars ℂ G := by
    induction k with
    | zero => rw [pow_zero]; exact chars_one
    | succ k ih => rw [pow_succ]; exact chars_mul ih (irr_sub hc)
  by_contra! hn
  have hv (k : ℕ) : ∑ g, χ g ^ k * ψ g⁻¹ = 0 := by
    have e := hn k (cp k)
    unfold pr at e
    exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero (by exact_mod_cast Nat.card_pos.ne'))
  have e := vanish hv (univ.erase 1) 0
  rw [sum_eq_single 1] at e
  · obtain ⟨n,hn',he⟩ := irr_one hp
    simp only [pow_zero,one_mul,inv_one,he] at e
    refine (mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (prod_ne_zero_iff.mpr ?_)) e
    intro x hx
    exact sub_ne_zero.mpr fun hx' => (mem_erase.mp hx).1 (h x hx'.symm)
  · intro g _ hg
    rw [prod_eq_zero (mem_erase.mpr ⟨hg,mem_univ g⟩) (sub_self _),mul_zero]
  · simp
end Arche.Lessons.Astra.ClaimsCharacters1.OneRow
