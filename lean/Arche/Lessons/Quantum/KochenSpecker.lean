import Arche.Lessons.Quantum.Shared

/-! ana.quantum.kochen-specker.proof. -/

open Matrix
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.KochenSpecker

/-- The table of the text: nine rows of four vectors. -/
def table : Fin 9 → Fin 4 → Fin 4 → ℤ := ![
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![1, -1, 0, 0]],
  ![![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0]],
  ![![1, -1, 1, -1], ![1, -1, -1, 1], ![1, 1, 0, 0], ![0, 0, 1, 1]],
  ![![1, -1, 1, -1], ![1, 1, 1, 1], ![1, 0, -1, 0], ![0, 1, 0, -1]],
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 1], ![1, 0, 0, -1]],
  ![![1, -1, -1, 1], ![1, 1, 1, 1], ![1, 0, 0, -1], ![0, 1, -1, 0]],
  ![![1, 1, -1, 1], ![1, 1, 1, -1], ![1, -1, 0, 0], ![0, 0, 1, 1]],
  ![![1, 1, -1, 1], ![-1, 1, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, -1]],
  ![![1, 1, 1, -1], ![-1, 1, 1, 1], ![1, 0, 0, 1], ![0, 1, -1, 0]]]

/-- The 18 vectors that occur, in the order of their first occurrence. -/
def vec : Fin 18 → Fin 4 → ℤ := ![
  ![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 1, 0, 0], ![1, 0, 1, 0],
  ![1, 0, -1, 0], ![1, -1, 1, -1], ![1, -1, -1, 1], ![0, 0, 1, 1], ![1, 1, 1, 1], ![0, 1, 0, -1],
  ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, -1, 0], ![1, 1, -1, 1], ![1, 1, 1, -1], ![-1, 1, 1, 1]]

/-- The numbers of the vectors in the nine rows. -/
def row : Fin 9 → Fin 4 → Fin 18 := ![
  ![0, 1, 2, 3], ![0, 4, 5, 6], ![7, 8, 2, 9], ![7, 10, 6, 11], ![1, 4, 12, 13], ![8, 10, 13, 14],
  ![15, 16, 3, 9], ![15, 17, 5, 11], ![16, 17, 12, 14]]

theorem table_eq : ∀ i a, table i a = vec (row i a) := by decide

/-- Step 1: four pairwise orthogonal vectors in each row. -/
theorem orthogonal : ∀ i a b, a ≠ b → vec (row i a) ⬝ᵥ vec (row i b) = 0 := by decide

theorem square_pos : ∀ k, 0 < vec k ⬝ᵥ vec k := by decide

/-- Step 1: each of the 18 vectors is at exactly two places of the table. -/
theorem twice : ∀ k, (Finset.univ.filter fun p : Fin 9 × Fin 4 => row p.1 p.2 = k).card = 2 := by
  decide

theorem row_injective : ∀ i a b, row i a = row i b → a = b := by decide

/-- Step 1: so each of them is in exactly two rows. -/
theorem two_rows : ∀ k, (Finset.univ.filter fun i => ∃ a, row i a = k).card = 2 := by decide

/-- The rows are different as sets. -/
theorem rows_differ : ∀ i j, (∀ a, ∃ b, row i a = row j b) → i = j := by decide

/-- Two different vectors of the list are not proportional: some minor is not 0. -/
theorem minors : ∀ k l, k ≠ l → ∃ s t, vec k s * vec l t ≠ vec k t * vec l s := by decide

/-- Step 2: the sum over all places of the table would be 9, but each of the 18 is counted twice. -/
theorem parity (g : Fin 18 → ℕ) : ¬ ∀ i, ∑ a, g (row i a) = 1 := by
  intro h
  have nine : ∑ p : Fin 9 × Fin 4, g (row p.1 p.2) = 9 := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h i]
    simp
  have even : ∑ p : Fin 9 × Fin 4, g (row p.1 p.2) = 2 * ∑ k, g k := by
    rw [← Finset.sum_fiberwise Finset.univ (fun p : Fin 9 × Fin 4 => row p.1 p.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun p hp => congrArg g (Finset.mem_filter.mp hp).2, Finset.sum_const,
      twice, smul_eq_mul]
  omega

section Lines
variable {F : Type*} [Field F] [CharZero F]

/-- The vectors with coordinates in a field. -/
def cast (F : Type*) [Field F] (k : Fin 18) : Fin 4 → F := fun s => (vec k s : F)

omit [CharZero F] in
theorem cast_dot (k l : Fin 18) : cast F k ⬝ᵥ cast F l = ((vec k ⬝ᵥ vec l : ℤ) : F) := by
  simp [cast, dotProduct]

/-- The line through 0 with the number `k`. -/
def line (F : Type*) [Field F] (k : Fin 18) : Submodule F (Fin 4 → F) := F ∙ cast F k

theorem cast_ne (k : Fin 18) : cast F k ≠ 0 := by
  intro h
  have := cast_dot (F := F) k k
  rw [h, zero_dotProduct] at this
  exact (square_pos k).ne (by exact_mod_cast this)

/-- Step 1: the 18 lines are different. -/
theorem line_injective : Function.Injective (line F) := by
  intro k l h
  by_contra hkl
  obtain ⟨s, t, hst⟩ := minors k l hkl
  have : cast F k ∈ line F l := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  apply hst
  have hs : c * (vec l s : F) = vec k s := congrFun hc s
  have ht : c * (vec l t : F) = vec k t := congrFun hc t
  have : (vec k s : F) * vec l t = vec k t * vec l s := by rw [← hs, ← ht]; ring
  exact_mod_cast this

end Lines

open Classical in
/-- The set of the lines in the row `i`. -/
def frame (i : Fin 9) : Finset (Submodule ℝ (Fin 4 → ℝ)) := Finset.univ.image fun a => line ℝ (row i a)

/-- The statement about lines in `ℝ⁴`: 18 lines, and nine sets of four pairwise orthogonal ones. -/
theorem lines : ∃ (L : Finset (Submodule ℝ (Fin 4 → ℝ))) (S : Finset (Finset (Submodule ℝ (Fin 4 → ℝ)))),
    L.card = 18 ∧ (∀ l ∈ L, Module.finrank ℝ l = 1) ∧ S.card = 9 ∧
    (∀ s ∈ S, s ⊆ L ∧ s.card = 4 ∧
      ∀ l ∈ s, ∀ l' ∈ s, l ≠ l' → ∀ v ∈ l, ∀ w ∈ l', v ⬝ᵥ w = 0) ∧
    ¬ ∃ f : L → Fin 2, ∀ s ∈ S, (Finset.univ.filter fun l : L => l.1 ∈ s ∧ f l = 1).card = 1 := by
  classical
  have inj (i : Fin 9) : Function.Injective fun a => line ℝ (row i a) :=
    fun a b h => row_injective i a b (line_injective h)
  refine ⟨Finset.univ.image (line ℝ), Finset.univ.image frame, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ line_injective]
    simp
  · intro l hl
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hl
    exact finrank_span_singleton (cast_ne k)
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      refine rows_differ i j fun a => ?_
      have : line ℝ (row i a) ∈ frame j := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp this
      exact ⟨b, (line_injective hb).symm⟩
  · intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [frame, Finset.card_image_of_injective _ (inj i)]
      simp
    · intro l hl l' hl' hne v hv w hw
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hl'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hab : a ≠ b := fun h => hne (by rw [h])
      rw [smul_dotProduct, dotProduct_smul, cast_dot, orthogonal i a b hab]
      simp
  · rintro ⟨f, hf⟩
    have mem (k : Fin 18) : line ℝ k ∈ Finset.univ.image (line ℝ) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    refine parity (fun k => if f ⟨line ℝ k, mem k⟩ = 1 then 1 else 0) fun i => ?_
    rw [← Finset.card_filter]
    refine Eq.trans ?_ (hf (frame i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    refine Finset.card_bij (fun a _ => ⟨line ℝ (row i a), mem _⟩) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ a), (Finset.mem_filter.mp ha).2⟩
    · intro a _ b _ h
      exact inj i (congrArg Subtype.val h)
    · rintro ⟨l, hl⟩ h
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h1
      simp only at ha
      subst ha
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩

/-- The conclusion on measurements: no choice of the values 0 and 1 for the lines of `ℂ⁴` gives the
value 1 to exactly one vector of every orthonormal basis. -/
theorem no_values : ¬ ∃ f : Submodule ℂ (Fin 4 → ℂ) → Fin 2,
    ∀ e : Fin 4 → Fin 4 → ℂ, Shared.Orthonormal e →
      (Finset.univ.filter fun j => f (ℂ ∙ e j) = 1).card = 1 := by
  rintro ⟨f, hf⟩
  refine parity (fun k => if f (line ℂ k) = 1 then 1 else 0) fun i => ?_
  rw [← Finset.card_filter]
  -- the vectors of the row `i`, divided by their lengths
  let c (a : Fin 4) : ℝ := (√((vec (row i a) ⬝ᵥ vec (row i a) : ℤ) : ℝ))⁻¹
  have pos (a : Fin 4) : (0 : ℝ) < ((vec (row i a) ⬝ᵥ vec (row i a) : ℤ) : ℝ) := by
    exact_mod_cast square_pos _
  have cne (a : Fin 4) : (c a : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (pos a)).ne'
  have real (k : Fin 18) : star (cast ℂ k) = cast ℂ k := by
    ext s
    simp [cast]
  have on : Shared.Orthonormal fun a => (c a : ℂ) • cast ℂ (row i a) := by
    intro a b
    rw [dot_smul_smul, real, cast_dot]
    split_ifs with h
    · subst h
      have : c a * c a * ((vec (row i a) ⬝ᵥ vec (row i a) : ℤ) : ℝ) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (pos a).le, inv_mul_cancel₀ (pos a).ne']
      rw [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast this
    · rw [orthogonal i a b h]
      simp
  have := hf _ on
  simp only [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (cne _))] at this
  exact this

/-- ana.quantum.kochen-specker.proof: the table of step 1, the statement about lines, and the conclusion
about measurements. -/
theorem kochen_specker :
    ((∀ i a, table i a = vec (row i a)) ∧
      (∀ i a b, a ≠ b → table i a ⬝ᵥ table i b = 0) ∧
      Function.Injective (line ℝ) ∧
      ∀ k, (Finset.univ.filter fun i => ∃ a, row i a = k).card = 2) ∧
    (∃ (L : Finset (Submodule ℝ (Fin 4 → ℝ))) (S : Finset (Finset (Submodule ℝ (Fin 4 → ℝ)))),
      L.card = 18 ∧ (∀ l ∈ L, Module.finrank ℝ l = 1) ∧ S.card = 9 ∧
      (∀ s ∈ S, s ⊆ L ∧ s.card = 4 ∧
        ∀ l ∈ s, ∀ l' ∈ s, l ≠ l' → ∀ v ∈ l, ∀ w ∈ l', v ⬝ᵥ w = 0) ∧
      ¬ ∃ f : L → Fin 2, ∀ s ∈ S, (Finset.univ.filter fun l : L => l.1 ∈ s ∧ f l = 1).card = 1) ∧
    ¬ ∃ f : Submodule ℂ (Fin 4 → ℂ) → Fin 2,
      ∀ e : Fin 4 → Fin 4 → ℂ, Shared.Orthonormal e →
        (Finset.univ.filter fun j => f (ℂ ∙ e j) = 1).card = 1 :=
  ⟨⟨table_eq, by decide, line_injective, two_rows⟩, lines, no_values⟩

end Arche.Lessons.Quantum.KochenSpecker
