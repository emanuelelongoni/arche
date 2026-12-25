import Arche.Lessons.First.W7Embeddings.Count
import Arche.Lessons.First.W7Extensions.CubeRoots
import Arche.Lessons.First.W7Extensions.FourNumbers
import Arche.Lessons.First.W7Extensions.SamePolynomial

/-!
# Embeddings of `ℚ(∛2)` and `ℚ(√2, √3)`

Certifies `fld.embeddings.eg-count`.
-/

namespace Arche.Lessons.First.W7Embeddings.EgCount

open Polynomial IntermediateField Module SharedCount
open Arche.Lessons.First.W7Extensions

noncomputable section

/-! ### A field of degree three -/

/-- The real cube root of 2. -/
abbrev c : ℝ := CubeRoots.root

/-- The field `F = ℚ(∛2)` inside `ℝ`. -/
abbrev F : IntermediateField ℚ ℝ := ℚ⟮c⟯

/-- The generator as an element of `F`. -/
abbrev g : F := AdjoinSimple.gen ℚ c

theorem minpoly_c : minpoly ℚ c = X ^ 3 - C 2 :=
  (minpoly.eq_of_irreducible_of_monic SamePolynomial.irred (by simp [CubeRoots.root_cube])
    SamePolynomial.monic).symm

theorem integral_c : IsIntegral ℚ c :=
  ⟨X ^ 3 - C 2, SamePolynomial.monic, by simp [CubeRoots.root_cube]⟩

instance : FiniteDimensional ℚ F := adjoin.finiteDimensional integral_c

theorem degree_F : finrank ℚ F = 3 := by
  rw [adjoin.finrank integral_c, minpoly_c, natDegree_X_pow_sub_C]

theorem g_cube : g ^ 3 = 2 := Subtype.ext CubeRoots.root_cube

/-- An embedding of `F` is the choice of a cube root of 2. -/
def choice (Ω : Type*) [Field Ω] [Algebra ℚ Ω] : (F →ₐ[ℚ] Ω) ≃ {x : Ω // x ^ 3 = 2} :=
  (algHomAdjoinIntegralEquiv ℚ integral_c).trans (Equiv.subtypeEquivRight fun x => by
    rw [minpoly_c, mem_aroots, and_iff_right SamePolynomial.monic.ne_zero]
    simp [sub_eq_zero])

theorem choice_apply {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (τ : F →ₐ[ℚ] Ω) :
    (choice Ω τ : Ω) = τ g := rfl

/-- A real number has only one real cube root. -/
theorem real_unique {x y : ℝ} (hx : x ^ 3 = 2) (hy : y ^ 3 = 2) : x = y :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective (hx.trans hy.symm)

theorem card_rat : Nat.card (F →ₐ[ℚ] ℚ) = 0 := by
  have : IsEmpty {x : ℚ // x ^ 3 = 2} := ⟨fun x => SamePolynomial.no_root x x.2⟩
  rw [Nat.card_congr (choice ℚ), Nat.card_of_isEmpty]

theorem card_real : Nat.card (F →ₐ[ℚ] ℝ) = 1 := by
  have : Unique {x : ℝ // x ^ 3 = 2} :=
    ⟨⟨⟨c, CubeRoots.root_cube⟩⟩, fun x => Subtype.ext (real_unique x.2 CubeRoots.root_cube)⟩
  rw [Nat.card_congr (choice ℝ), Nat.card_unique]

theorem F_unique {x : F} (hx : x ^ 3 = 2) : x = g :=
  Subtype.ext (real_unique (congrArg Subtype.val hx) CubeRoots.root_cube)

theorem card_self : Nat.card (F →ₐ[ℚ] F) = 1 := by
  have : Unique {x : F // x ^ 3 = 2} := ⟨⟨⟨g, g_cube⟩⟩, fun x => Subtype.ext (F_unique x.2)⟩
  rw [Nat.card_congr (choice F), Nat.card_unique]

theorem card_complex : Nat.card (F →ₐ[ℚ] ℂ) = 3 := by
  rw [← Nat.card_congr (RingHom.equivRatAlgHom _ _), Count.complex F, degree_F]

/-- The images in `ℂ` are different subfields: `F` contains only one cube root of 2. -/
theorem images_differ : Function.Injective fun τ : F →ₐ[ℚ] ℂ => τ.fieldRange := by
  intro τ τ' h
  obtain ⟨y, hy⟩ : τ g ∈ τ'.fieldRange := by
    rw [← show τ.fieldRange = τ'.fieldRange from h]
    exact ⟨g, rfl⟩
  have hy : τ' y = τ g := hy
  have h3 : y ^ 3 = 2 := by
    apply τ'.toRingHom.injective
    change τ' (y ^ 3) = τ' 2
    rw [map_pow, hy, ← map_pow, g_cube, map_ofNat, map_ofNat]
  rw [F_unique h3] at hy
  exact (choice ℂ).injective (Subtype.ext hy.symm)

/-! ### A field of degree four -/

/-- The field `L = ℚ(√2, √3)` inside `ℝ`. -/
abbrev L : IntermediateField ℚ ℝ := FourNumbers.L

abbrev s2 : L := ⟨√2, subset_adjoin ℚ _ (by simp)⟩
abbrev s3 : L := ⟨√3, subset_adjoin ℚ _ (by simp)⟩

theorem degree_L : finrank ℚ L = 4 := FourNumbers.four_numbers.2.2.2.2.1

instance : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by rw [degree_L]; norm_num)

theorem gen_L : adjoin ℚ {s2, s3} = ⊤ := adjoin_top _ (by simp)

/-- The inclusion of `L` into `ℂ`. -/
def incl : L →ₐ[ℚ] ℂ := (Complex.ofRealAm.restrictScalars ℚ).comp L.val

theorem incl_apply (x : L) : incl x = ((x : ℝ) : ℂ) := rfl

theorem sign_of_sq {z : ℂ} {r : ℝ} (h : z ^ 2 = (r : ℂ) ^ 2) : ∃ ε : ℤˣ, z = ((ε : ℤ) : ℂ) * r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

theorem sq_s2 : s2 ^ 2 = 2 := Subtype.ext FourNumbers.sq2
theorem sq_s3 : s3 ^ 2 = 3 := Subtype.ext FourNumbers.sq3

/-- An embedding sends `√2` to `±√2` and `√3` to `±√3`. -/
theorem signs (τ : L →ₐ[ℚ] ℂ) : ∃ e : ℤˣ × ℤˣ,
    τ s2 = ((e.1 : ℤ) : ℂ) * (√2 : ℝ) ∧ τ s3 = ((e.2 : ℤ) : ℂ) * (√3 : ℝ) := by
  obtain ⟨ε, h2⟩ := sign_of_sq (z := τ s2) (r := √2) (by
    rw [← map_pow, sq_s2, map_ofNat, ← Complex.ofReal_pow, FourNumbers.sq2, Complex.ofReal_ofNat])
  obtain ⟨δ, h3⟩ := sign_of_sq (z := τ s3) (r := √3) (by
    rw [← map_pow, sq_s3, map_ofNat, ← Complex.ofReal_pow, FourNumbers.sq3, Complex.ofReal_ofNat])
  exact ⟨(ε, δ), h2, h3⟩

/-- The images of `√2` and `√3` determine the embedding. -/
theorem determined {τ τ' : L →ₐ[ℚ] ℂ} (h2 : τ s2 = τ' s2) (h3 : τ s3 = τ' s3) : τ = τ' := by
  refine algHom_ext_of_eq_adjoin ℚ (s := {√(2 : ℝ), √3}) rfl fun x hx => ?_
  rcases hx with rfl | rfl
  · exact h2
  · exact h3

/-- By the count there are four embeddings. -/
theorem card_L : Nat.card (L →ₐ[ℚ] ℂ) = 4 := by
  rw [← Nat.card_congr (RingHom.equivRatAlgHom _ _), Count.complex L, degree_L]

/-- So all four pairs of signs occur. -/
theorem all_signs (ε δ : ℤˣ) : ∃! τ : L →ₐ[ℚ] ℂ,
    τ s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ) ∧ τ s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ) := by
  choose e he using signs
  have inj : Function.Injective e := fun τ τ' h =>
    determined (by rw [(he τ).1, (he τ').1, h]) (by rw [(he τ).2, (he τ').2, h])
  have surj := (inj.bijective_of_nat_card_le (by
    rw [card_L, Nat.card_eq_fintype_card]
    decide)).surjective
  obtain ⟨τ, hτ⟩ := surj (ε, δ)
  refine ⟨τ, by simpa [hτ] using he τ, fun τ' h => ?_⟩
  have h' := he τ
  rw [hτ] at h'
  exact determined (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

theorem range_le (τ τ' : L →ₐ[ℚ] ℂ) : τ.fieldRange ≤ τ'.fieldRange := by
  obtain ⟨e, h2, h3⟩ := signs τ
  obtain ⟨e', h2', h3'⟩ := signs τ'
  have unit (ε ε' : ℤˣ) (r z : ℂ) (h : z = ((ε' : ℤ) : ℂ) * r) (hz : z ∈ τ'.fieldRange) :
      ((ε : ℤ) : ℂ) * r ∈ τ'.fieldRange := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h ⊢
    · exact h ▸ hz
    · exact neg_mem_iff.mp (h ▸ hz)
    · exact neg_mem (h ▸ hz)
    · exact h ▸ hz
  have : (⊤ : IntermediateField ℚ L) ≤ τ'.fieldRange.comap τ := by
    rw [← gen_L, adjoin_le_iff]
    rintro x (rfl | rfl)
    · change τ s2 ∈ τ'.fieldRange
      rw [h2]
      exact unit _ _ _ _ h2' ⟨s2, rfl⟩
    · change τ s3 ∈ τ'.fieldRange
      rw [h3]
      exact unit _ _ _ _ h3' ⟨s3, rfl⟩
  rintro _ ⟨x, rfl⟩
  exact this (mem_top (x := x))

/-- All images are the same field `L`. -/
theorem same_image (τ : L →ₐ[ℚ] ℂ) : τ.fieldRange = incl.fieldRange :=
  le_antisymm (range_le _ _) (range_le _ _)

/-- So the embeddings are the automorphisms of `L`, followed by the inclusion. -/
theorem automorphisms :
    Function.Bijective fun σ : L ≃ₐ[ℚ] L => incl.comp (σ : L →ₐ[ℚ] L) := by
  have inj : Function.Injective incl := incl.toRingHom.injective
  constructor
  · intro σ σ' h
    exact AlgEquiv.ext fun x => inj (DFunLike.congr_fun h x)
  · intro τ
    have mem (x : L) : τ x ∈ incl.range := by
      have : τ x ∈ incl.fieldRange := same_image τ ▸ ⟨x, rfl⟩
      exact this
    let e := AlgEquiv.ofInjective incl inj
    let σ : L →ₐ[ℚ] L := (e.symm : incl.range →ₐ[ℚ] L).comp (τ.codRestrict incl.range mem)
    refine ⟨AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ), AlgHom.ext fun x => ?_⟩
    change incl (e.symm ⟨τ x, mem x⟩) = τ x
    exact congrArg Subtype.val (e.apply_symm_apply ⟨τ x, mem x⟩)

/-- `fld.embeddings.eg-count`. -/
theorem eg_count :
    -- `F = ℚ(∛2)`: an embedding is the choice of a cube root of 2
    (∀ (Ω : Type*) [Field Ω] [Algebra ℚ Ω], (∀ τ : F →ₐ[ℚ] Ω, (τ g) ^ 3 = 2) ∧
      ∀ x : Ω, x ^ 3 = 2 → ∃! τ : F →ₐ[ℚ] Ω, τ g = x) ∧
    finrank ℚ F = 3 ∧ Nat.card (F →ₐ[ℚ] ℚ) = 0 ∧ Nat.card (F →ₐ[ℚ] F) = 1 ∧
    Nat.card (F →ₐ[ℚ] ℝ) = 1 ∧ Nat.card (F →ₐ[ℚ] ℂ) = 3 ∧
    Nat.card (Set.range fun τ : F →ₐ[ℚ] ℂ => τ.fieldRange) = 3 ∧
    -- `L = ℚ(√2, √3)`: the four pairs of signs
    finrank ℚ L = 4 ∧ Nat.card (L →ₐ[ℚ] ℂ) = 4 ∧
    (∀ τ : L →ₐ[ℚ] ℂ, ∃ e : ℤˣ × ℤˣ,
      τ s2 = ((e.1 : ℤ) : ℂ) * (√2 : ℝ) ∧ τ s3 = ((e.2 : ℤ) : ℂ) * (√3 : ℝ)) ∧
    (∀ ε δ : ℤˣ, ∃! τ : L →ₐ[ℚ] ℂ,
      τ s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ) ∧ τ s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ)) ∧
    -- all images are `L`, and the embeddings are the four automorphisms
    (∀ τ : L →ₐ[ℚ] ℂ, τ.fieldRange = incl.fieldRange) ∧
    (Function.Bijective fun σ : L ≃ₐ[ℚ] L => incl.comp (σ : L →ₐ[ℚ] L)) ∧
    Nat.card (L ≃ₐ[ℚ] L) = 4 := by
  refine ⟨fun Ω _ _ => ⟨fun τ => (choice Ω τ).2, fun x hx => ?_⟩, degree_F, card_rat, card_self,
    card_real, card_complex, ?_, degree_L, card_L, signs, all_signs, same_image, automorphisms, ?_⟩
  · refine ⟨(choice Ω).symm ⟨x, hx⟩, ?_, fun τ h => ?_⟩
    · change (choice Ω ((choice Ω).symm ⟨x, hx⟩) : Ω) = x
      rw [Equiv.apply_symm_apply]
    · exact ((choice Ω).eq_symm_apply).mpr (Subtype.ext h)
  · rw [← card_complex]
    exact Nat.card_range_of_injective images_differ
  · rw [Nat.card_congr (Equiv.ofBijective _ automorphisms), card_L]

end

end Arche.Lessons.First.W7Embeddings.EgCount
