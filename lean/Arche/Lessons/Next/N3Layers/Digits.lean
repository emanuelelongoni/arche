import Arche.Lessons.First.W7Embeddings.Generator

/-!
# Three digits, and 972 of 1000 are right

Certifies `fld.layers.eg-digits`. The embeddings of `L = ℚ(√2, √3)` and the coordinates in the
basis `1, √2, √3, √6` come from the files on `fld.embeddings.eg-count` and
`x.fld.embeddings.generator`.
-/

namespace Arche.Lessons.Next.N3Layers.Digits

open IntermediateField Module
open Arche.Lessons.First.W7Extensions.FourNumbers (num sq2 sq3 root6)
open Arche.Lessons.First.W7Embeddings.EgCount (L s2 s3 signs all_signs determined degree_L)
open Arche.Lessons.First.W7Embeddings.Generator (s6 criterion compare sign_ext)

noncomputable section

/-- The element `b√2 + c√3 + d√6` of `L`. -/
def γ (b c d : ℚ) : L := (b : L) * s2 + (c : L) * s3 + (d : L) * s6

theorem γ_val (b c d : ℚ) : (γ b c d : ℝ) = b * √2 + c * √3 + d * √6 := by
  rw [root6]; rfl

/-- The roots `√2, √3, √6` are linearly independent over `ℚ`. -/
theorem independent : LinearIndependent ℚ ![√(2 : ℝ), √3, √6] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨-, h0, h1, h2⟩ := First.W7Extensions.FourNumbers.compare
    (w := 0) (x := g 0) (y := g 1) (z := g 2) (by
      simpa [num, Fin.sum_univ_three, Algebra.smul_def] using hg)
  intro i
  fin_cases i
  exacts [h0, h1, h2]

/-- The embedding with the signs `ε, δ` sends `γ` to `εb√2 + δc√3 + εδd√6`. -/
theorem image {τ : L →ₐ[ℚ] ℂ} {ε δ : ℤˣ} (h2 : τ s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ))
    (h3 : τ s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ)) (b c d : ℚ) :
    τ (γ b c d) = (num 0 ((ε : ℤ) * b) ((δ : ℤ) * c) ((ε : ℤ) * (δ : ℤ) * d) : ℝ) := by
  simp only [γ, num, map_add, map_mul, map_ratCast, h2, h3, root6]
  push_cast
  ring

/-- The images under the four embeddings. -/
theorem images (b c d : ℚ) :
    (Set.range fun τ : L →ₐ[ℚ] ℂ => τ (γ b c d)) =
      {((b * √2 + c * √3 + d * √6 : ℝ) : ℂ), ((-(b * √2) + c * √3 - d * √6 : ℝ) : ℂ),
        ((b * √2 - c * √3 - d * √6 : ℝ) : ℂ), ((-(b * √2) - c * √3 + d * √6 : ℝ) : ℂ)} := by
  ext z
  constructor
  · rintro ⟨τ, rfl⟩
    obtain ⟨⟨ε, δ⟩, h2, h3⟩ := signs τ
    simp only [image h2 h3, num, Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    · left; push_cast; ring
    · right; right; left; push_cast; ring
    · right; left; push_cast; ring
    · right; right; right; push_cast; ring
  · have mk (ε δ : ℤˣ) (hz : z = (num 0 ((ε : ℤ) * b) ((δ : ℤ) * c) ((ε : ℤ) * (δ : ℤ) * d) : ℝ)) :
        z ∈ Set.range fun τ : L →ₐ[ℚ] ℂ => τ (γ b c d) := by
      obtain ⟨τ, ⟨h2, h3⟩, -⟩ := all_signs ε δ
      exact ⟨τ, (image h2 h3 b c d).trans hz.symm⟩
    rintro (rfl | rfl | rfl | rfl)
    · refine mk 1 1 (congrArg _ ?_); simp only [num]; push_cast; ring
    · refine mk (-1) 1 (congrArg _ ?_); simp only [num]; push_cast; ring
    · refine mk 1 (-1) (congrArg _ ?_); simp only [num]; push_cast; ring
    · refine mk (-1) (-1) (congrArg _ ?_); simp only [num]; push_cast; ring

/-- Two of the images differ by twice a combination of two of the three roots, up to sign. -/
theorem differences (b c d : ℚ) {τ τ' : L →ₐ[ℚ] ℂ} (h : τ ≠ τ') : ∃ e e' : ℤˣ,
    τ (γ b c d) - τ' (γ b c d) =
      ((2 * ((e : ℤ) * b * √2 + (e' : ℤ) * c * √3) : ℝ) : ℂ) ∨
    τ (γ b c d) - τ' (γ b c d) =
      ((2 * ((e : ℤ) * b * √2 + (e' : ℤ) * d * √6) : ℝ) : ℂ) ∨
    τ (γ b c d) - τ' (γ b c d) =
      ((2 * ((e : ℤ) * c * √3 + (e' : ℤ) * d * √6) : ℝ) : ℂ) := by
  obtain ⟨⟨ε, δ⟩, h2, h3⟩ := signs τ
  obtain ⟨⟨ε', δ'⟩, h2', h3'⟩ := signs τ'
  rw [image h2 h3, image h2' h3', ← Complex.ofReal_sub]
  simp only [Complex.ofReal_inj, num]
  have flip : ∀ {x y : ℤˣ}, x ≠ y → y = -x := by decide
  by_cases hε : ε = ε'
  · subst hε
    have hδ : δ ≠ δ' := by
      rintro rfl
      exact h (determined (h2.trans h2'.symm) (h3.trans h3'.symm))
    obtain rfl := flip hδ
    exact ⟨δ, ε * δ, .inr (.inr (by push_cast; ring))⟩
  · obtain rfl := flip hε
    by_cases hδ : δ = δ'
    · subst hδ
      exact ⟨ε, ε * δ, .inr (.inl (by push_cast; ring))⟩
    · obtain rfl := flip hδ
      exact ⟨ε, δ, .inl (by push_cast; ring)⟩

/-- Two of the images are equal exactly if two of the coefficients are 0. -/
theorem coincide (b c d : ℚ) :
    (∃ τ τ' : L →ₐ[ℚ] ℂ, τ ≠ τ' ∧ τ (γ b c d) = τ' (γ b c d)) ↔
      (b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 0) := by
  have unit (e : ℤˣ) : ((e : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr e.ne_zero
  constructor
  · rintro ⟨τ, τ', ne, h⟩
    obtain ⟨e, e', hd | hd | hd⟩ := differences b c d ne <;>
      rw [h, sub_self, eq_comm, Complex.ofReal_eq_zero, mul_eq_zero] at hd <;>
      replace hd := hd.resolve_left two_ne_zero
    · obtain ⟨-, h1, h2, -⟩ := First.W7Extensions.FourNumbers.compare (w := 0) (x := e * b)
        (y := e' * c) (z := 0) (by simpa [num] using hd)
      exact .inl ⟨(mul_eq_zero.mp h1).resolve_left (unit e),
        (mul_eq_zero.mp h2).resolve_left (unit e')⟩
    · obtain ⟨-, h1, -, h2⟩ := First.W7Extensions.FourNumbers.compare (w := 0) (x := e * b)
        (y := 0) (z := e' * d) (by simpa [num] using hd)
      exact .inr (.inl ⟨(mul_eq_zero.mp h1).resolve_left (unit e),
        (mul_eq_zero.mp h2).resolve_left (unit e')⟩)
    · obtain ⟨-, -, h1, h2⟩ := First.W7Extensions.FourNumbers.compare (w := 0) (x := 0)
        (y := e * c) (z := e' * d) (by simpa [num] using hd)
      exact .inr (.inr ⟨(mul_eq_zero.mp h1).resolve_left (unit e),
        (mul_eq_zero.mp h2).resolve_left (unit e')⟩)
  · -- the embedding with the signs `ε, δ` agrees with the inclusion at `γ`
    have mk (ε δ : ℤˣ) (ne : ¬ (ε = 1 ∧ δ = 1)) (h1 : ((ε : ℤ) : ℚ) * b = b)
        (h2 : ((δ : ℤ) : ℚ) * c = c) (h3 : ((ε : ℤ) : ℚ) * (δ : ℤ) * d = d) :
        ∃ τ τ' : L →ₐ[ℚ] ℂ, τ ≠ τ' ∧ τ (γ b c d) = τ' (γ b c d) := by
      obtain ⟨τ, ⟨t2, t3⟩, -⟩ := all_signs ε δ
      obtain ⟨τ', ⟨t2', t3'⟩, -⟩ := all_signs 1 1
      refine ⟨τ, τ', ?_, ?_⟩
      · rintro rfl
        have n2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
        have n3 : ((√3 : ℝ) : ℂ) ≠ 0 := by simp
        have e1 := mul_right_cancel₀ n2 (t2.symm.trans t2')
        have e2 := mul_right_cancel₀ n3 (t3.symm.trans t3')
        exact ne ⟨Units.ext (Int.cast_injective e1), Units.ext (Int.cast_injective e2)⟩
      · rw [image t2 t3, image t2' t3', h1, h2, h3]
        simp
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mk (-1) (-1) (by decide) (by simp) (by simp) (by simp)
    · exact mk (-1) 1 (by decide) (by simp) (by simp) (by simp)
    · exact mk 1 (-1) (by decide) (by simp) (by simp) (by simp)

/-- So `b√2 + c√3 + d√6` generates `L` exactly if at most one coefficient is 0. -/
theorem generates (b c d : ℚ) : ℚ⟮(b * √2 + c * √3 + d * √6 : ℝ)⟯ = L ↔
    ¬ ((b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 0)) := by
  rw [← γ_val, criterion, ← coincide]
  constructor
  · rintro inj ⟨τ, τ', ne, h⟩
    exact ne (inj h)
  · intro h τ τ' e
    by_contra ne
    exact h ⟨τ, τ', ne, e⟩

abbrev Triple := Fin 10 × Fin 10 × Fin 10

/-- `x√2 + y√3 + z√6` for three digits. -/
def number (t : Triple) : ℝ := (t.1 : ℕ) * √2 + (t.2.1 : ℕ) * √3 + (t.2.2 : ℕ) * √6

/-- The number of digits different from 0. -/
def nonzero (t : Triple) : ℕ :=
  (if t.1 = 0 then 0 else 1) + (if t.2.1 = 0 then 0 else 1) + if t.2.2 = 0 then 0 else 1

theorem number_generates (t : Triple) : ℚ⟮number t⟯ = L ↔ 2 ≤ nonzero t := by
  obtain ⟨b, c, d⟩ := t
  have h := generates (b : ℕ) (c : ℕ) (d : ℕ)
  have z (x : Fin 10) : ((x : ℕ) : ℚ) = 0 ↔ x = 0 := by
    rw [Nat.cast_eq_zero]; exact Fin.val_eq_zero_iff
  simp only [Rat.cast_natCast, z] at h
  rw [number, h, nonzero]
  by_cases h1 : b = 0 <;> by_cases h2 : c = 0 <;> by_cases h3 : d = 0 <;> simp [h1, h2, h3]

theorem counts : Fintype.card {t : Triple // nonzero t = 1} = 27 ∧
    Fintype.card {t : Triple // nonzero t = 0} = 1 ∧
    Fintype.card {t : Triple // 2 ≤ nonzero t} = 972 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- `fld.layers.eg-digits`. -/
theorem eg_digits :
    -- the field, its embeddings, and the images of `γ = b√2 + c√3 + d√6`
    finrank ℚ L = 4 ∧
    (∀ τ : L →ₐ[ℚ] ℂ, ∃ ε δ : ℤˣ,
      τ s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ) ∧ τ s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ)) ∧
    (∀ ε δ : ℤˣ, ∃! τ : L →ₐ[ℚ] ℂ,
      τ s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ) ∧ τ s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ)) ∧
    (∀ b c d : ℚ, (γ b c d : ℝ) = b * √2 + c * √3 + d * √6 ∧
      (Set.range fun τ : L →ₐ[ℚ] ℂ => τ (γ b c d)) =
        {((b * √2 + c * √3 + d * √6 : ℝ) : ℂ), ((-(b * √2) + c * √3 - d * √6 : ℝ) : ℂ),
          ((b * √2 - c * √3 - d * √6 : ℝ) : ℂ), ((-(b * √2) - c * √3 + d * √6 : ℝ) : ℂ)} ∧
      -- two of the images are equal exactly if two of the coefficients are 0
      ((∃ τ τ' : L →ₐ[ℚ] ℂ, τ ≠ τ' ∧ τ (γ b c d) = τ' (γ b c d)) ↔
        (b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 0))) ∧
    LinearIndependent ℚ ![√(2 : ℝ), √3, √6] ∧
    -- the count
    (∀ t : Triple, ℚ⟮number t⟯ = L ↔ 2 ≤ nonzero t) ∧
    Nat.card {t : Triple // nonzero t = 1} = 27 ∧ Nat.card {t : Triple // nonzero t = 0} = 1 ∧
    Nat.card Triple = 1000 ∧ Nat.card {t : Triple // ℚ⟮number t⟯ = L} = 972 ∧
    -- the roots from `√2 + √3`
    (√2 + √3) ^ 3 = 11 * √2 + 9 * √(3 : ℝ) ∧
    √2 = 1 / 2 * ((√2 + √3) ^ 3 - 9 * (√2 + √(3 : ℝ))) ∧
    √3 = 1 / 2 * (11 * (√2 + √3) - (√2 + √(3 : ℝ)) ^ 3) := by
  have cube : (√2 + √3) ^ 3 = 11 * √2 + 9 * √(3 : ℝ) := by
    linear_combination (√2 + 3 * √3) * sq2 + (3 * √2 + √3) * sq3
  refine ⟨degree_L, fun τ => ?_, all_signs, fun b c d => ⟨γ_val b c d, images b c d,
    coincide b c d⟩, independent, number_generates, ?_, ?_, ?_, ?_, cube, ?_, ?_⟩
  · obtain ⟨e, h⟩ := signs τ
    exact ⟨e.1, e.2, h⟩
  · rw [Nat.card_eq_fintype_card, counts.1]
  · rw [Nat.card_eq_fintype_card, counts.2.1]
  · simp [Triple]
  · rw [Nat.card_congr (Equiv.subtypeEquivRight number_generates), Nat.card_eq_fintype_card,
      counts.2.2]
  · rw [cube]; ring
  · rw [cube]; ring

end

end Arche.Lessons.Next.N3Layers.Digits
