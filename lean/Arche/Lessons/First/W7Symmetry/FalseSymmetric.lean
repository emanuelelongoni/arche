import Arche.Lessons.First.W7Extensions.SumMatrix
import Arche.Lessons.First.W7Symmetry.Roots
import Arche.Lessons.First.W7Symmetry.SharedSigns

/-!
# Four roots and four automorphisms

Certifies `fld.symmetry.false-symmetric.witness` with `f = X⁴ - 10X² + 1` and `L = ℚ(√2, √3)`.
-/

namespace Arche.Lessons.First.W7Symmetry.FalseSymmetric

open Polynomial IntermediateField W7Embeddings.EgCount W7Extensions

noncomputable section

/-- The claim `fld.symmetry.false-symmetric`: every permutation of the roots of an irreducible `f`
over `ℚ` is the restriction of an automorphism of the splitting field. -/
def Claim : Prop :=
  ∀ f : ℚ[X], Irreducible f → ∀ (E : Type) [Field E] [Algebra ℚ E], IsSplittingField ℚ E f →
    ∀ π : Equiv.Perm (f.rootSet E), ∃ σ : E ≃ₐ[ℚ] E, ∀ a : f.rootSet E, σ a = π a

/-- The polynomial `X⁴ - 10X² + 1`. -/
def f : ℚ[X] := X ^ 4 - 10 * X ^ 2 + 1

theorem f_minpoly : minpoly ℚ (√2 + √(3 : ℝ)) = f := SumMatrix.minimal

theorem f_eval {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    aeval x f = x ^ 4 - 10 * x ^ 2 + 1 := by
  have ten : aeval x (10 : ℚ[X]) = 10 := map_ofNat _ 10
  simp [f, ten]

theorem f_degree : f.natDegree = 4 := by
  have h : f = X ^ 4 - C 10 * X ^ 2 + 1 := rfl
  rw [h]; compute_degree!

theorem f_monic : f.Monic := by
  have h : f = X ^ 4 - C 10 * X ^ 2 + 1 := rfl
  rw [h]; monicity!

/-- As the minimal polynomial of `√2 + √3`, it is irreducible. -/
theorem f_irreducible : Irreducible f := by
  rw [← f_minpoly]
  refine minpoly.irreducible ⟨f, f_monic, ?_⟩
  rw [← aeval_def, f_eval]
  exact SumMatrix.root

/-- The number `r = √2 + √3` in `L`. -/
def r : L := s2 + s3

theorem r_root : r ∈ f.rootSet L := by
  refine mem_rootSet.mpr ⟨f_irreducible.ne_zero, ?_⟩
  rw [f_eval]
  exact Subtype.ext SumMatrix.root

/-- The four numbers `±√2 ± √3`. -/
def number (e : ℤˣ × ℤˣ) : L := ((e.1 : ℤ) : L) * s2 + ((e.2 : ℤ) : L) * s3

/-- They are the images of `r` under the automorphisms, so they are roots. -/
theorem number_root (e : ℤˣ × ℤˣ) : number e ∈ f.rootSet L := by
  obtain ⟨σ, ⟨h2, h3⟩, -⟩ := SharedSigns.all_signs e.1 e.2
  have : σ r = number e := by rw [r, map_add, h2, h3, number]
  exact this ▸ Roots.maps σ r_root

/-- They are different, because `√2` and `√3` are linearly independent over `ℚ`. -/
theorem number_injective : Function.Injective number := by
  intro e e' h
  have hr : (((e.1 : ℤ) : L) * s2 + ((e.2 : ℤ) : L) * s3 : ℝ) =
      (((e'.1 : ℤ) : L) * s2 + ((e'.2 : ℤ) : L) * s3 : ℝ) := congrArg Subtype.val h
  have h0 : FourNumbers.num 0 ((e.1 : ℤ) - (e'.1 : ℤ)) ((e.2 : ℤ) - (e'.2 : ℤ)) 0 = 0 := by
    simp only [FourNumbers.num]
    push_cast at hr ⊢
    linear_combination hr
  obtain ⟨-, h1, h2, -⟩ := FourNumbers.compare h0
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · exact_mod_cast sub_eq_zero.mp h1
  · exact_mod_cast sub_eq_zero.mp h2

/-- `f` has degree 4, so these four different numbers are all roots, and `f` splits. -/
theorem all_roots : f.rootSet L = Set.range number ∧ (f.map (algebraMap ℚ L)).Splits := by
  classical
  have h0 : f.map (algebraMap ℚ L) ≠ 0 := Polynomial.map_ne_zero f_irreducible.ne_zero
  have hdeg : (f.map (algebraMap ℚ L)).natDegree = 4 := by rw [natDegree_map, f_degree]
  have hsub : Finset.univ.image number ⊆ (f.map (algebraMap ℚ L)).roots.toFinset := by
    intro x hx
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_map_algebraMap]
    exact (mem_rootSet.mp (number_root e)).2
  have hcard : (Finset.univ.image number).card = 4 := by
    rw [Finset.card_image_of_injective _ number_injective]; decide
  have h1 := Multiset.toFinset_card_le (f.map (algebraMap ℚ L)).roots
  have h2 := card_roots' (f.map (algebraMap ℚ L))
  have h3 := Finset.card_le_card hsub
  refine ⟨?_, splits_iff_card_roots.mpr (by omega)⟩
  have he := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext x
  rw [mem_rootSet', ← eval_map_algebraMap, ← IsRoot, ← mem_roots', ← Multiset.mem_toFinset, ← he]
  simp

/-- The roots generate `L`. -/
theorem splitting : IsSplittingField ℚ L f := by
  refine isSplittingField_iff_intermediateField.mpr ⟨all_roots.2, ?_⟩
  have hp : number (1, 1) ∈ adjoin ℚ (f.rootSet L) := subset_adjoin _ _ (number_root _)
  have hm : number (1, -1) ∈ adjoin ℚ (f.rootSet L) := subset_adjoin _ _ (number_root _)
  have e2 : s2 = (2 : L)⁻¹ * (number (1, 1) + number (1, -1)) := by
    simp only [number, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    ring
  have e3 : s3 = (2 : L)⁻¹ * (number (1, 1) - number (1, -1)) := by
    simp only [number, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    ring
  have h2 : (2 : L)⁻¹ ∈ adjoin ℚ (f.rootSet L) := inv_mem (ofNat_mem _ 2)
  rw [eq_top_iff, ← gen_L, adjoin_le_iff]
  rintro x (rfl | rfl)
  · rw [e2]; exact mul_mem h2 (add_mem hp hm)
  · rw [e3]; exact mul_mem h2 (sub_mem hp hm)

theorem card_roots : Nat.card (f.rootSet L) = 4 := by
  rw [all_roots.1, Nat.card_range_of_injective number_injective, Nat.card_eq_fintype_card]
  decide

/-- The four roots have 24 permutations. -/
theorem card_perm : Nat.card (Equiv.Perm (f.rootSet L)) = 24 := by
  rw [Nat.card_perm, card_roots]; rfl

/-- `(√3 + √2)(√3 - √2) = 1`. -/
theorem product : r * (s3 - s2) = 1 := by
  rw [r]; linear_combination sq_s3 - sq_s2

theorem r_inv : r⁻¹ = s3 - s2 := inv_eq_of_mul_eq_one_right product

/-- The four roots are `r, -r, 1/r, -1/r`. -/
theorem roots_r : f.rootSet L = {r, -r, r⁻¹, -r⁻¹} := by
  have h (x : L) : x ∈ Set.range number ↔
      x = s2 + s3 ∨ x = s2 - s3 ∨ x = -s2 + s3 ∨ x = -s2 - s3 := by
    constructor
    · rintro ⟨⟨ε, δ⟩, rfl⟩
      rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
        simp [number, sub_eq_add_neg]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨(1, 1), by simp [number]⟩, ⟨(1, -1), by simp [number, sub_eq_add_neg]⟩,
        ⟨(-1, 1), by simp [number]⟩, ⟨(-1, -1), by simp [number, sub_eq_add_neg]⟩]
  ext x
  rw [all_roots.1, h, r_inv, r]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [show -(s2 + s3) = -s2 - s3 by ring, show s3 - s2 = -s2 + s3 by ring,
    show -(-s2 + s3) = s2 - s3 by ring]
  tauto

/-- The image of the root `r` determines the automorphism. -/
theorem choice {a : L} (ha : a ∈ f.rootSet L) : ∃! σ : L ≃ₐ[ℚ] L, σ r = a := by
  obtain ⟨⟨ε, δ⟩, rfl⟩ := all_roots.1 ▸ ha
  obtain ⟨σ, ⟨h2, h3⟩, hu⟩ := SharedSigns.all_signs ε δ
  refine ⟨σ, by simp only [r, map_add, h2, h3, number], fun τ hτ => hu τ ?_⟩
  obtain ⟨ε', δ', h2', h3'⟩ := SharedSigns.signs τ
  have : number (ε', δ') = number (ε, δ) := by
    rw [← hτ, r, map_add, h2', h3', number]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (number_injective this)
  exact ⟨h2', h3'⟩

/-- The count: 24 permutations and 4 automorphisms, so the claim is false. -/
theorem refuted : ¬ Claim := by
  intro h
  choose σ hσ using h f f_irreducible L splitting
  have inj : Function.Injective σ := fun π π' e =>
    Equiv.ext fun a => Subtype.ext (by rw [← hσ, ← hσ, e])
  have : Finite (L ≃ₐ[ℚ] L) := Nat.finite_of_card_ne_zero (by rw [SharedSigns.card]; norm_num)
  have := Nat.card_le_card_of_injective σ inj
  rw [card_perm, SharedSigns.card] at this
  omega

/-- `fld.symmetry.false-symmetric.witness`. -/
theorem witness :
    -- the polynomial
    minpoly ℚ (√2 + √(3 : ℝ)) = X ^ 4 - 10 * X ^ 2 + 1 ∧
    Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) ∧
    (∀ ε δ : ℤˣ, ∃! σ : L ≃ₐ[ℚ] L, σ s2 = ((ε : ℤ) : L) * s2 ∧ σ s3 = ((δ : ℤ) : L) * s3) ∧
    Function.Injective (fun e : ℤˣ × ℤˣ => ((e.1 : ℤ) : L) * s2 + ((e.2 : ℤ) : L) * s3) ∧
    (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]).rootSet L =
      Set.range (fun e : ℤˣ × ℤˣ => ((e.1 : ℤ) : L) * s2 + ((e.2 : ℤ) : L) * s3) ∧
    IsSplittingField ℚ L (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) ∧
    -- the count
    Nat.card (Equiv.Perm ((X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]).rootSet L)) = 24 ∧
    Nat.card (L ≃ₐ[ℚ] L) = 4 ∧
    ¬ Claim ∧
    -- where the argument breaks
    (∀ a ∈ f.rootSet L, ∀ b ∈ f.rootSet L, ∃! σ : L ≃ₐ[ℚ] L, σ a = b) ∧
    (√3 + √2) * (√3 - √2) = (1 : ℝ) ∧
    f.rootSet L = {s2 + s3, -(s2 + s3), (s2 + s3)⁻¹, -(s2 + s3)⁻¹} ∧
    (∀ σ : L ≃ₐ[ℚ] L, σ (s2 + s3)⁻¹ = (σ (s2 + s3))⁻¹) := by
  refine ⟨f_minpoly, f_irreducible, SharedSigns.all_signs, number_injective, all_roots.1, splitting,
    card_perm, SharedSigns.card, refuted, fun a ha b hb => ?_, ?_, roots_r, fun σ => map_inv₀ σ _⟩
  · -- go from `a` to `r`, then from `r` to `b`
    obtain ⟨ρ, hρ, -⟩ := choice ha
    obtain ⟨σ, hσ, hu⟩ := choice hb
    refine ⟨σ * ρ⁻¹, ?_, fun τ hτ => ?_⟩
    · change σ (ρ.symm a) = b
      rw [← hρ, ρ.symm_apply_apply, hσ]
    · rw [← hu (τ * ρ) (by change τ (ρ r) = b; rw [hρ, hτ]), mul_inv_cancel_right]
  · linear_combination FourNumbers.sq3 - FourNumbers.sq2

end

end Arche.Lessons.First.W7Symmetry.FalseSymmetric
