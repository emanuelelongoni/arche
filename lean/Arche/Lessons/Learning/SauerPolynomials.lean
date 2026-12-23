import Arche.Lessons.Learning.SharedA
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The lemma of Sauer and Shelah by polynomials

`prob.learning.sauer.proof-by-polynomials`. The space of all real functions on the family is
spanned by the monomials of degree at most `d`.
-/

namespace Arche.Lessons.Learning.SauerPolynomials

open Finset Shatter SharedA

variable {X : Type*} [DecidableEq X] (𝒜 : Finset (Finset X))

/-- The coordinate function `x_j` on the family: `1` at `A` if `j ∈ A`, and `0` otherwise. -/
def coord (j : X) : 𝒜 → ℝ := fun A => if j ∈ A.1 then 1 else 0

/-- The monomial `x_I`. -/
def mon (I : Finset X) : 𝒜 → ℝ := ∏ j ∈ I, coord 𝒜 j

theorem coord_mul_self (j : X) : coord 𝒜 j * coord 𝒜 j = coord 𝒜 j := by
  funext A
  simp only [Pi.mul_apply, coord]
  split_ifs <;> simp

omit [DecidableEq X] in
theorem prod_at (I : Finset X) (f : X → 𝒜 → ℝ) (A : 𝒜) : (∏ j ∈ I, f j) A = ∏ j ∈ I, f j A :=
  map_prod (Pi.evalRingHom (fun _ : 𝒜 => ℝ) A) f I

/-- The product of `x_j` over `B` and `1 - x_j` over `U` is `1` at the members that contain `B`
and avoid `U`, and `0` at the others. -/
theorem product_apply (B U : Finset X) (A : 𝒜) :
    (mon 𝒜 B * ∏ j ∈ U, (1 - coord 𝒜 j)) A = if B ⊆ A.1 ∧ Disjoint U A.1 then 1 else 0 := by
  have h1 : mon 𝒜 B A = if B ⊆ A.1 then 1 else 0 := by
    rw [mon, prod_at]
    simp only [coord]
    rw [prod_ite_zero]
    simp [subset_iff]
  have h2 : (∏ j ∈ U, (1 - coord 𝒜 j)) A = if Disjoint U A.1 then 1 else 0 := by
    have : ∀ j, (1 - coord 𝒜 j) A = if j ∉ A.1 then (1 : ℝ) else 0 := by
      intro j
      simp only [Pi.sub_apply, Pi.one_apply, coord]
      split_ifs <;> simp_all
    rw [prod_at, prod_congr rfl fun j _ => this j, prod_ite_zero]
    simp [disjoint_left]
  rw [Pi.mul_apply, h1, h2]
  split_ifs <;> simp_all

/-- The product of disjoint monomials is a monomial. -/
theorem mon_mul {I J : Finset X} (h : Disjoint I J) : mon 𝒜 I * mon 𝒜 J = mon 𝒜 (I ∪ J) :=
  (prod_union h).symm

/-- The expansion of the product. -/
theorem expand {B U : Finset X} (h : Disjoint B U) :
    mon 𝒜 B * ∏ j ∈ U, (1 - coord 𝒜 j) = ∑ t ∈ U.powerset, (-1 : ℝ) ^ #t • mon 𝒜 (B ∪ t) := by
  simp only [sub_eq_add_neg]
  rw [prod_one_add, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [← mon_mul 𝒜 (h.mono_right (mem_powerset.1 ht)), prod_neg]
  funext A
  simp only [mon, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, Pi.neg_apply,
    Pi.one_apply]
  ring

/-- Step 1: the monomials `x_I` with `I ⊆ S` span the space of all functions. -/
theorem span_mon (S : Finset X) (hS : ∀ A ∈ 𝒜, A ⊆ S) :
    Submodule.span ℝ (mon 𝒜 '' {I | I ⊆ S}) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro f
  -- the function that is `1` at `B` and `0` elsewhere
  have key : ∀ B : 𝒜, (Pi.single B 1 : 𝒜 → ℝ) ∈ Submodule.span ℝ (mon 𝒜 '' {I | I ⊆ S}) := by
    intro B
    have e : (Pi.single B 1 : 𝒜 → ℝ) = mon 𝒜 B.1 * ∏ j ∈ S \ B.1, (1 - coord 𝒜 j) := by
      funext A
      rw [product_apply, Pi.single_apply]
      congr 1
      rw [eq_iff_iff]
      constructor
      · rintro rfl
        exact ⟨subset_rfl, sdiff_disjoint⟩
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        refine subset_antisymm (fun a ha => ?_) h1
        by_contra hn
        exact disjoint_left.1 h2 (mem_sdiff.2 ⟨hS _ A.2 ha, hn⟩) ha
    rw [e, expand 𝒜 disjoint_sdiff]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, union_subset (hS _ B.2) ((mem_powerset.1 ht).trans sdiff_subset), rfl⟩
  have e : f = ∑ B, f B • (Pi.single B 1 : 𝒜 → ℝ) := by
    funext A
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun B _ => Submodule.smul_mem _ _ (key B)

/-- Step 2: if no set with `d + 1` elements is shattered and `|I| > d`, then `x_I` is a linear
combination of monomials `x_K` with `K ⊆ I` and `|K| < |I|`. -/
theorem lower {d : ℕ} {I : Finset X} (hns : ∀ J ⊆ I, #J = d + 1 → ¬ Cuts 𝒜 J) (hI : d < #I) :
    mon 𝒜 I ∈ Submodule.span ℝ (mon 𝒜 '' {K | K ⊆ I ∧ #K < #I}) := by
  obtain ⟨J, hJ, hJd⟩ := exists_subset_card_eq (Nat.succ_le_iff.2 hI)
  have hn := hns J hJ hJd
  simp only [Cuts, not_forall, not_exists, not_and] at hn
  obtain ⟨B, hB, hmiss⟩ := hn
  -- the missing trace gives an equation in `V`
  have zero : mon 𝒜 B * ∏ j ∈ J \ B, (1 - coord 𝒜 j) = 0 := by
    funext A
    rw [product_apply, Pi.zero_apply, ite_eq_right]
    rintro ⟨h1, h2⟩
    apply hmiss A.1 A.2
    refine subset_antisymm (fun a ha => ?_) (subset_inter h1 hB)
    by_contra hc
    exact disjoint_left.1 h2 (mem_sdiff.2 ⟨(mem_inter.1 ha).2, hc⟩) (mem_inter.1 ha).1
  rw [expand 𝒜 disjoint_sdiff, ← add_sum_erase _ _ (mem_powerset_self (J \ B)),
    union_sdiff_of_subset hB] at zero
  -- so `x_J` is a combination of `x_L` with `L ⊂ J`
  have hJeq : mon 𝒜 J = ∑ t ∈ (J \ B).powerset.erase (J \ B),
      (-(-1 : ℝ) ^ #(J \ B) * (-1) ^ #t) • mon 𝒜 (B ∪ t) := by
    have h1 : (-1 : ℝ) ^ #(J \ B) * (-1) ^ #(J \ B) = 1 := by
      rw [← mul_pow]; simp
    have h2 := eq_neg_of_add_eq_zero_left zero
    calc mon 𝒜 J = ((-1 : ℝ) ^ #(J \ B)) • ((-1 : ℝ) ^ #(J \ B)) • mon 𝒜 J := by
          rw [smul_smul, h1, one_smul]
      _ = _ := by
          rw [h2, smul_neg, smul_sum, ← sum_neg_distrib]
          refine sum_congr rfl fun t _ => ?_
          rw [smul_smul, neg_mul, neg_smul]
  -- multiply by `x_{I \ J}`
  have hIeq : mon 𝒜 I = mon 𝒜 J * mon 𝒜 (I \ J) := by
    rw [mon_mul 𝒜 disjoint_sdiff, union_sdiff_of_subset hJ]
  rw [hIeq, hJeq, sum_mul]
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨hne, ht⟩ := mem_erase.1 ht
  have ht := mem_powerset.1 ht
  have hL : B ∪ t ⊆ J := union_subset hB (ht.trans sdiff_subset)
  have hLlt : #(B ∪ t) < #J := by
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right ht), ← card_sdiff_add_card_eq_card hB,
      add_comm]
    exact Nat.add_lt_add_right (card_lt_card (ht.ssubset_of_ne hne)) _
  rw [smul_mul_assoc, mon_mul 𝒜 (disjoint_sdiff.mono_left hL)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
  · exact union_subset (hL.trans hJ) sdiff_subset
  · rw [card_union_of_disjoint (disjoint_sdiff.mono_left hL)]
    have := card_sdiff_add_card_eq_card hJ
    omega

/-- Step 3: if no subset of `S` with `d + 1` elements is shattered, then the family has at most
`∑_{i ≤ d} (|S| choose i)` members. -/
theorem card_le (S : Finset X) (hS : ∀ A ∈ 𝒜, A ⊆ S) (d : ℕ)
    (hns : ∀ J ⊆ S, #J = d + 1 → ¬ Cuts 𝒜 J) : #𝒜 ≤ ∑ i ∈ range (d + 1), (#S).choose i := by
  set small : Finset (Finset X) := {A ∈ S.powerset | #A ≤ d}
  have low : ∀ I ⊆ S, mon 𝒜 I ∈ Submodule.span ℝ (small.image (mon 𝒜) : Set (𝒜 → ℝ)) := by
    intro I
    induction hm : #I using Nat.strong_induction_on generalizing I with
    | _ m ih =>
      intro hI
      by_cases hd : #I ≤ d
      · exact Submodule.subset_span
          (mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨mem_powerset.2 hI, hd⟩)))
      · refine Submodule.span_le.2 ?_ (lower 𝒜 (fun J hJ => hns J (hJ.trans hI)) (not_le.1 hd))
        rintro _ ⟨K, ⟨hK, hlt⟩, rfl⟩
        exact ih _ (hm ▸ hlt) K rfl (hK.trans hI)
  have top : Submodule.span ℝ (small.image (mon 𝒜) : Set (𝒜 → ℝ)) = ⊤ := by
    rw [eq_top_iff, ← span_mon 𝒜 S hS, Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    exact low I hI
  calc #𝒜 = Module.finrank ℝ (𝒜 → ℝ) := by simp
    _ = Module.finrank ℝ (Submodule.span ℝ (small.image (mon 𝒜) : Set (𝒜 → ℝ))) := by
        rw [top, finrank_top]
    _ ≤ #(small.image (mon 𝒜)) := finrank_span_finset_le_card _
    _ ≤ #small := card_image_le
    _ = _ := card_small S d

/-- `prob.learning.sauer.proof-by-polynomials`. The lemma of Sauer and Shelah: a family of subsets
of a finite set `S` with more than `∑_{i ≤ d} (|S| choose i)` members shatters a subset of `S`
with `d + 1` elements. -/
theorem sauer {X : Type*} (S : Finset X) (F : Set (Set X)) (hF : ∀ A ∈ F, A ⊆ (S : Set X)) (d : ℕ)
    (h : ∑ i ∈ range (d + 1), (#S).choose i < F.ncard) :
    ∃ T ⊆ S, #T = d + 1 ∧ Shatters F T := by
  classical
  by_contra hc
  push Not at hc
  have := card_le (members F S) S (fun A hA => (mem_members.1 hA).1) d
    fun J hJ e hcut => hc J hJ e hcut.shatters
  rw [card_members hF] at this
  omega

end Arche.Lessons.Learning.SauerPolynomials
