import Arche.Lessons.First.W7Embeddings.Count
import Arche.Lessons.First.W7Embeddings.FourthRoot
import Arche.Lessons.First.W7Symmetry.Roots

/-!
# Four roots that form a square

Certifies `fld.symmetry.eg-square`. The corners are numbered by `Fin 4`, with addition modulo 4, so
that the corner opposite to `i` is `i + 2`.
-/

namespace Arche.Lessons.First.W7Symmetry.Square

open Polynomial IntermediateField W7Embeddings W7Embeddings.Normal
open Complex (I)
open FourthRoot (quartic)

noncomputable section

/-- A symmetry of the square: a permutation of the four corners that keeps opposite corners
opposite. -/
def IsSymmetry (π : Equiv.Perm (Fin 4)) : Prop := ∀ i j, j = i + 2 → π j = π i + 2

instance : DecidablePred IsSymmetry := fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- The image of corner 0 is chosen in 4 ways, then the image of corner 2 is determined, and there
are 2 ways for corner 1. -/
theorem choices : ∀ a b : Fin 4, b ≠ a → b ≠ a + 2 →
    ∃! π : Equiv.Perm (Fin 4), IsSymmetry π ∧ π 0 = a ∧ π 1 = b := by
  intro a b h1 h2
  refine existsUnique_of_exists_of_unique ?_ ?_
  · revert a b; decide
  · rintro π π' ⟨h, h0, h1⟩ ⟨h', h0', h1'⟩
    ext i
    fin_cases i
    · simp [h0, h0']
    · simp [h1, h1']
    · simp [h 0 2 rfl, h' 0 2 rfl, h0, h0']
    · simp [h 1 3 rfl, h' 1 3 rfl, h1, h1']

/-- So there are 8 symmetries. -/
theorem card_symmetries : Nat.card {π : Equiv.Perm (Fin 4) // IsSymmetry π} = 8 := by
  let P := {p : Fin 4 × Fin 4 // p.2 ≠ p.1 ∧ p.2 ≠ p.1 + 2}
  let F : {π : Equiv.Perm (Fin 4) // IsSymmetry π} → P := fun π => ⟨(π.1 0, π.1 1),
    fun h => absurd (π.1.injective h) (by decide),
    fun h => absurd (π.1.injective (h.trans (π.2 0 2 rfl).symm)) (by decide)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro π π' h
      have h0 : π.1 0 = π'.1 0 := congrArg (fun p : P => p.1.1) h
      have h1 : π.1 1 = π'.1 1 := congrArg (fun p : P => p.1.2) h
      have hp := (F π).2
      exact Subtype.ext ((choices _ _ hp.1 hp.2).unique ⟨π.2, rfl, rfl⟩
        ⟨π'.2, h0.symm, h1.symm⟩)
    · rintro ⟨⟨a, b⟩, h1, h2⟩
      obtain ⟨π, ⟨h, rfl, rfl⟩, -⟩ := choices a b h1 h2
      exact ⟨⟨π, h⟩, rfl⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card]
  decide

/-- The splitting field `ℚ(c, i)` inside `ℂ`. -/
abbrev L (c : ℝ) : IntermediateField ℚ ℂ := ℚ⟮(c : ℂ), I⟯

/-- The numbers `c` and `i` in `L`. -/
def cL (c : ℝ) : L c := ⟨c, subset_adjoin ℚ _ (by simp)⟩
def iL (c : ℝ) : L c := ⟨I, subset_adjoin ℚ _ (by simp)⟩

theorem iL_sq (c : ℝ) : iL c ^ 2 = -1 := Subtype.ext Complex.I_sq

/-- The corners `r₀ = c`, `r₁ = ic`, `r₂ = -c`, `r₃ = -ic`. -/
def corner (c : ℝ) : Fin 4 → L c := ![cL c, iL c * cL c, -cL c, -(iL c * cL c)]

/-- Opposite corners are negatives of each other: the centre is 0. -/
theorem opposite (c : ℝ) (i : Fin 4) : corner c (i + 2) = -corner c i := by
  fin_cases i <;> simp [corner]

/-- The next corner is `i` times the corner. -/
theorem next (c : ℝ) (i : Fin 4) : corner c (i + 1) = iL c * corner c i := by
  have h := iL_sq c
  fin_cases i <;> simp [corner]
  · linear_combination -(cL c) * h
  · linear_combination (cL c) * h

variable {c : ℝ} (hpos : 0 < c) (hc : c ^ 4 = 2)

include hc in
theorem corner_range : Set.range (corner c) = quartic.rootSet (L c) := by
  ext x
  have hx : x ∈ quartic.rootSet (L c) ↔ (x : ℂ) ∈ quartic.rootSet ℂ := by
    have h : aeval x quartic = x ^ 4 - 2 := by simp [quartic]
    rw [FourthRoot.mem_roots, mem_rootSet, and_iff_right FourthRoot.quartic_irreducible.ne_zero, h,
      sub_eq_zero]
    exact Subtype.ext_iff
  rw [hx, FourthRoot.roots_eq hc]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [corner, cL, iL]
  · rintro (h | h | h | h)
    exacts [⟨0, Subtype.ext h.symm⟩, ⟨2, Subtype.ext h.symm⟩, ⟨1, Subtype.ext h.symm⟩,
      ⟨3, Subtype.ext h.symm⟩]

include hpos in
theorem corner_injective : Function.Injective (corner c) := by
  have h0 : c ≠ 0 := hpos.ne'
  have h1 : c ≠ -c := by linarith
  have h2 : -c ≠ c := by linarith
  intro i j h
  have h := congrArg (Subtype.val : L c → ℂ) h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert h; simp [corner, cL, iL, Complex.ext_iff, h0, h1, h2])

include hpos in
/-- The corners form a square with the centre 0: a permutation keeps all distances exactly if it
keeps opposite corners opposite. -/
theorem distances (π : Equiv.Perm (Fin 4)) : IsSymmetry π ↔
    ∀ i j, ‖(corner c (π i) : ℂ) - corner c (π j)‖ = ‖(corner c i : ℂ) - corner c j‖ := by
  -- the squares of the distances are `0`, `2c²`, `4c²`
  let d : Fin 4 → Fin 4 → ℕ := fun i j => if i = j then 0 else if j = i + 2 then 4 else 2
  have hd (i j : Fin 4) : ‖(corner c i : ℂ) - corner c j‖ ^ 2 = d i j * c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases i <;> fin_cases j <;> simp [corner, cL, iL, d] <;> ring
  have key (i j k l : Fin 4) : ‖(corner c i : ℂ) - corner c j‖ = ‖(corner c k : ℂ) - corner c l‖ ↔
      d i j = d k l := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hd, hd,
      mul_left_inj' (pow_ne_zero 2 hpos.ne'), Nat.cast_inj]
  simp only [key]
  revert π
  decide

/-- The numbering of the roots. -/
def numbering : Fin 4 ≃ quartic.rootSet (L c) :=
  (Equiv.ofInjective _ (corner_injective hpos)).trans
    (Equiv.subtypeEquivRight fun x => Set.ext_iff.mp (corner_range hc) x)

/-- The permutation of the corners that belongs to an automorphism. -/
def perm : (L c ≃ₐ[ℚ] L c) →* Equiv.Perm (Fin 4) :=
  ((numbering hpos hc).symm.permCongrHom.toMonoidHom).comp (Roots.action quartic)

theorem perm_apply (σ : L c ≃ₐ[ℚ] L c) (i : Fin 4) :
    σ (corner c i) = corner c (perm hpos hc σ i) := by
  have : numbering hpos hc (perm hpos hc σ i) = Roots.action quartic σ (numbering hpos hc i) :=
    (numbering hpos hc).apply_symm_apply _
  exact (congrArg Subtype.val this).symm

/-- An automorphism is given by its permutation of the corners (`fld.symmetry.roots`). -/
theorem perm_injective : Function.Injective (perm hpos hc) :=
  ((numbering hpos hc).symm.permCongrHom.injective).comp
    (Roots.faithful (FourthRoot.splitting hpos hc))

/-- What is forbidden: `σ(-a) = -σ(a)`, so opposite corners go to opposite corners. -/
theorem forbidden (σ : L c ≃ₐ[ℚ] L c) : IsSymmetry (perm hpos hc σ) := by
  rintro i _ rfl
  apply corner_injective hpos
  rw [opposite, ← perm_apply, ← perm_apply, opposite, map_neg]

include hpos hc in
/-- So there are at most 8 automorphisms. -/
theorem at_most : Nat.card (L c ≃ₐ[ℚ] L c) ≤ 8 := by
  rw [← card_symmetries]
  exact Nat.card_le_card_of_injective
    (fun σ => (⟨perm hpos hc σ, forbidden hpos hc σ⟩ : {π // IsSymmetry π}))
    fun _ _ h => perm_injective hpos hc (congrArg Subtype.val h)

include hpos hc in
/-- There are `[L : ℚ] = 8` embeddings into `ℂ`. -/
theorem card_embeddings : Nat.card (L c →+* ℂ) = 8 := by
  have := FourthRoot.splitting hpos hc
  have := IsSplittingField.finiteDimensional (L c) quartic
  rw [Count.complex, FourthRoot.closure_degree hc]

include hpos hc in
/-- `L` is a splitting field, so all embeddings have the image `L`. -/
theorem image (τ : L c →+* ℂ) : τ.fieldRange = (L c).toSubfield := by
  have := FourthRoot.splitting hpos hc
  have := IsSplittingField.finiteDimensional (L c) quartic
  rw [normal.2 (of_splitting (FourthRoot.splitting hpos hc)) ℂ τ (L c).val.toRingHom
    fun x => by simp]
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

include hpos hc in
/-- So the embeddings are the automorphisms. -/
theorem automorphisms :
    Function.Bijective fun σ : L c ≃ₐ[ℚ] L c => (L c).val.toRingHom.comp (σ : L c →+* L c) := by
  have := FourthRoot.splitting hpos hc
  have := IsSplittingField.finiteDimensional (L c) quartic
  constructor
  · intro σ σ' h
    exact AlgEquiv.ext fun x => Subtype.ext (RingHom.congr_fun h x)
  · intro τ
    have mem (x : L c) : τ x ∈ L c := by
      have h : τ x ∈ τ.fieldRange := ⟨x, rfl⟩
      rw [image hpos hc] at h
      exact h
    have sur (y : L c) : ∃ x, τ x = y := by
      have h : (y : ℂ) ∈ (L c).toSubfield := y.2
      rw [← image hpos hc τ] at h
      exact h
    let σ : L c →+* L c := τ.codRestrict (L c) mem
    have hσ : Function.Bijective σ := ⟨σ.injective, fun y => by
      obtain ⟨x, hx⟩ := sur y
      exact ⟨x, Subtype.ext hx⟩⟩
    exact ⟨AlgEquiv.ofBijective (RingHom.toRatAlgHom σ) hσ, rfl⟩

include hpos hc in
theorem card_aut : Nat.card (L c ≃ₐ[ℚ] L c) = 8 := by
  rw [Nat.card_eq_of_bijective _ (automorphisms hpos hc), card_embeddings hpos hc]

/-- What is allowed: all 8 symmetries of the square occur. -/
theorem allowed (π : Equiv.Perm (Fin 4)) (h : IsSymmetry π) : ∃ σ, perm hpos hc σ = π := by
  let F : (L c ≃ₐ[ℚ] L c) → {π // IsSymmetry π} := fun σ => ⟨perm hpos hc σ, forbidden hpos hc σ⟩
  have inj : Function.Injective F := fun _ _ h => perm_injective hpos hc (congrArg Subtype.val h)
  obtain ⟨σ, hσ⟩ := (inj.bijective_of_nat_card_le
    (by rw [card_aut hpos hc, card_symmetries])).2 ⟨π, h⟩
  exact ⟨σ, congrArg Subtype.val hσ⟩

include hpos in
theorem cL_ne : cL c ≠ 0 := fun h => hpos.ne' (by
  have := congrArg (Subtype.val : L c → ℂ) h
  simpa [cL] using this)

/-- An automorphism is determined by the images of `c` and `i`. -/
theorem determined {σ τ : L c ≃ₐ[ℚ] L c} (h1 : σ (cL c) = τ (cL c)) (h2 : σ (iL c) = τ (iL c)) :
    σ = τ := by
  have : (σ : L c →ₐ[ℚ] L c) = τ := by
    refine algHom_ext_of_eq_adjoin ℚ (s := {(c : ℂ), I}) rfl fun x hx => ?_
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  exact AlgEquiv.ext fun x => DFunLike.congr_fun this x

include hpos hc in
/-- The quarter turn: `c ↦ ic` and `i ↦ i`. It moves each corner to the next one. -/
theorem quarter_turn : ∃! ρ : L c ≃ₐ[ℚ] L c, (ρ (cL c) = iL c * cL c ∧ ρ (iL c) = iL c) ∧
    ∀ i, ρ (corner c i) = corner c (i + 1) := by
  obtain ⟨ρ, hρ⟩ := allowed hpos hc (Equiv.addRight 1) (by decide)
  have h (i : Fin 4) : ρ (corner c i) = corner c (i + 1) := by
    rw [perm_apply hpos hc, hρ]; rfl
  have h0 : ρ (cL c) = iL c * cL c := h 0
  have h1 : ρ (iL c * cL c) = -cL c := h 1
  refine ⟨ρ, ⟨⟨h0, ?_⟩, h⟩, fun τ hτ => ?_⟩
  · -- `ρ(i) · ic = ρ(ic) = -c = i · ic`
    have hi : iL c ≠ 0 := fun h => by simpa [h] using iL_sq c
    apply mul_right_cancel₀ (mul_ne_zero hi (cL_ne hpos))
    rw [← h0, ← map_mul, h1, h0]
    linear_combination -(cL c) * iL_sq c
  · refine determined (hτ.1.1.trans h0.symm) (hτ.1.2.trans ?_)
    have hi : iL c ≠ 0 := fun h => by simpa [h] using iL_sq c
    apply mul_right_cancel₀ (mul_ne_zero hi (cL_ne hpos))
    rw [← h0, ← map_mul, h1, h0]
    linear_combination (cL c) * iL_sq c

include hpos hc in
/-- The reflection in the real axis: complex conjugation, with `c ↦ c` and `i ↦ -i`. It fixes the
corners `r₀`, `r₂` and exchanges `r₁`, `r₃`. -/
theorem reflection : ∃! s : L c ≃ₐ[ℚ] L c, (s (cL c) = cL c ∧ s (iL c) = -iL c) ∧
    (∀ x, (s x : ℂ) = (starRingEnd ℂ) x) ∧ ∀ i, s (corner c i) = corner c (-i) := by
  -- conjugation is an embedding, so it is an automorphism of `L`
  obtain ⟨s, hs⟩ := (automorphisms hpos hc).2 ((starRingEnd ℂ).comp (L c).val.toRingHom)
  have h (x : L c) : (s x : ℂ) = (starRingEnd ℂ) x := RingHom.congr_fun hs x
  have h1 : s (cL c) = cL c := Subtype.ext ((h _).trans (Complex.conj_ofReal c))
  have h2 : s (iL c) = -iL c := Subtype.ext ((h _).trans Complex.conj_I)
  refine ⟨s, ⟨⟨h1, h2⟩, h, fun i => ?_⟩, fun τ hτ => determined (hτ.1.1.trans h1.symm)
    (hτ.1.2.trans h2.symm)⟩
  fin_cases i
  · exact h1
  · change s (iL c * cL c) = -(iL c * cL c)
    rw [map_mul, h1, h2, neg_mul]
  · change s (-cL c) = -cL c
    rw [map_neg, h1]
  · change s (-(iL c * cL c)) = iL c * cL c
    rw [map_neg, map_mul, h1, h2, neg_mul, neg_neg]

include hpos in
/-- Two orders: `c ↦ c ↦ ic`, but `c ↦ ic ↦ -ic`. -/
theorem two_orders {ρ s : L c ≃ₐ[ℚ] L c} (hρ : ρ (cL c) = iL c * cL c) (h1 : s (cL c) = cL c)
    (h2 : s (iL c) = -iL c) :
    (ρ * s) (cL c) = iL c * cL c ∧ (s * ρ) (cL c) = -(iL c * cL c) ∧ ρ * s ≠ s * ρ := by
  have a : (ρ * s) (cL c) = iL c * cL c := by
    change ρ (s (cL c)) = _
    rw [h1, hρ]
  have b : (s * ρ) (cL c) = -(iL c * cL c) := by
    change s (ρ (cL c)) = _
    rw [hρ, map_mul, h1, h2, neg_mul]
  refine ⟨a, b, fun h => ?_⟩
  have h13 : corner c 1 = corner c 3 := a.symm.trans ((DFunLike.congr_fun h _).trans b)
  exact absurd (corner_injective hpos h13) (by decide)

/-- `fld.symmetry.eg-square`, for the positive real `c` with `c⁴ = 2` and `L = ℚ(c, i) ⊆ ℂ`. -/
theorem eg_square (c : ℝ) (hpos : 0 < c) (hc : c ^ 4 = 2) :
    -- the roots: four different corners `c, ic, -c, -ic` with the centre 0, and the splitting field
    (corner c = ![cL c, iL c * cL c, -cL c, -(iL c * cL c)] ∧ (cL c : ℂ) = c ∧ (iL c : ℂ) = I ∧
      Function.Injective (corner c) ∧
      (X ^ 4 - C 2 : ℚ[X]).rootSet ℂ = Set.range (fun i => (corner c i : ℂ)) ∧
      (∀ i, corner c (i + 1) = iL c * corner c i) ∧ (∀ i, corner c (i + 2) = -corner c i) ∧
      IsSplittingField ℚ (L c) (X ^ 4 - C 2 : ℚ[X]) ∧ Module.finrank ℚ (L c) = 8) ∧
    -- the symmetries of the square are the permutations that keep opposite corners opposite; they
    -- are those that keep the distances, and there are `4 · 2 = 8`
    ((∀ π : Equiv.Perm (Fin 4), (∀ i j, j = i + 2 → π j = π i + 2) ↔
        ∀ i j, ‖(corner c (π i) : ℂ) - corner c (π j)‖ = ‖(corner c i : ℂ) - corner c j‖) ∧
      (∀ a b : Fin 4, b ≠ a → b ≠ a + 2 → ∃! π : Equiv.Perm (Fin 4),
        (∀ i j, j = i + 2 → π j = π i + 2) ∧ π 0 = a ∧ π 1 = b) ∧
      Nat.card {π : Equiv.Perm (Fin 4) // ∀ i j, j = i + 2 → π j = π i + 2} = 8) ∧
    -- the embeddings of `L` are 8, all have the image `L`, and they are the automorphisms
    (Nat.card (L c →+* ℂ) = 8 ∧ (∀ τ : L c →+* ℂ, τ.fieldRange = (L c).toSubfield) ∧
      (Function.Bijective fun σ : L c ≃ₐ[ℚ] L c => (L c).val.toRingHom.comp (σ : L c →+* L c)) ∧
      Nat.card (L c ≃ₐ[ℚ] L c) = 8) ∧
    -- the group acts on the corners faithfully, by symmetries of the square, and all of them occur
    (∃ Φ : (L c ≃ₐ[ℚ] L c) →* Equiv.Perm (Fin 4),
      (∀ σ i, σ (corner c i) = corner c (Φ σ i)) ∧ Function.Injective Φ ∧
      Set.range Φ = {π | ∀ i j, j = i + 2 → π j = π i + 2}) ∧
    -- the quarter turn `ρ` and the reflection `s`, and their two products
    ∃ ρ s : L c ≃ₐ[ℚ] L c,
      ((ρ (cL c) = iL c * cL c ∧ ρ (iL c) = iL c) ∧ ∀ i, ρ (corner c i) = corner c (i + 1)) ∧
      ((s (cL c) = cL c ∧ s (iL c) = -iL c) ∧ (∀ x, (s x : ℂ) = (starRingEnd ℂ) x) ∧
        ∀ i, s (corner c i) = corner c (-i)) ∧
      (∀ σ τ : L c ≃ₐ[ℚ] L c, σ (cL c) = τ (cL c) → σ (iL c) = τ (iL c) → σ = τ) ∧
      (ρ * s) (cL c) = iL c * cL c ∧ (s * ρ) (cL c) = -(iL c * cL c) ∧ ρ * s ≠ s * ρ := by
  obtain ⟨ρ, hρ, -⟩ := quarter_turn hpos hc
  obtain ⟨s, hs, -⟩ := reflection hpos hc
  refine ⟨⟨rfl, rfl, rfl, corner_injective hpos, ?_, next c, opposite c,
    FourthRoot.splitting hpos hc, FourthRoot.closure_degree hc⟩,
    ⟨distances hpos, choices, card_symmetries⟩,
    ⟨card_embeddings hpos hc, image hpos hc, automorphisms hpos hc, card_aut hpos hc⟩,
    ⟨perm hpos hc, perm_apply hpos hc, perm_injective hpos hc, ?_⟩,
    ρ, s, hρ, hs, fun σ τ => determined, two_orders hpos hρ.1.1 hs.1.1 hs.1.2⟩
  · refine (FourthRoot.roots_eq hc).trans ?_
    ext x
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [corner, cL, iL]
  · ext π
    exact ⟨by rintro ⟨σ, rfl⟩; exact forbidden hpos hc σ, allowed hpos hc π⟩

end

end Arche.Lessons.First.W7Symmetry.Square
