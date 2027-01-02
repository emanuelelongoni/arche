import Arche.Lessons.Next.N9Climb.Words
import Arche.Lessons.Next.N9Climb.Equations
import Mathlib.Tactic

/-!
# Finitely many words test every pair of codes

Certificates for `ring.climb.test-words.proof` and `x.ring.climb.test-sets.solution`.  A code `g`
sends the letter `σ` to the word `g σ`, and the word `w` to `w.flatMap g`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.TestWords

universe u

/-- `T` is a finite part of `S`, and two codes that agree on `T` agree on `S`.  The words that the
codes have as values are over any alphabet. -/
def Tests {Γ : Type*} (T S : Set (List Γ)) : Prop :=
  T.Finite ∧ T ⊆ S ∧ ∀ (α : Type u) (g h : Γ → List α),
    (∀ w ∈ T, w.flatMap g = w.flatMap h) → ∀ w ∈ S, w.flatMap g = w.flatMap h

section General

open MvPolynomial

variable {Γ : Type*}

/-- The variables: the entries of the matrices `X σ` (first component `0`) and `Y σ` (`1`). -/
abbrev Var (Γ : Type*) := Fin 2 × Γ × Fin 2 × Fin 2

/-- The matrices `X σ` for `s = 0` and `Y σ` for `s = 1`, whose entries are different variables. -/
noncomputable def gen (s : Fin 2) (σ : Γ) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Var Γ) ℤ) :=
  fun i j => X (s, σ, i, j)

/-- The product `X_w` or `Y_w` along the word `w`. -/
noncomputable def along (s : Fin 2) (w : List Γ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Var Γ) ℤ) :=
  (w.map (gen s)).prod

/-- The four entries of `X_w - Y_w`. -/
noncomputable def E (w : List Γ) : Set (MvPolynomial (Var Γ) ℤ) :=
  Set.range fun ij : Fin 2 × Fin 2 => (along 0 w - along 1 w) ij.1 ij.2

/-- The point that belongs to two systems of matrices. -/
def point (M : Fin 2 → Γ → Matrix (Fin 2) (Fin 2) ℤ) : Var Γ → ℤ :=
  fun v => M v.1 v.2.1 v.2.2.1 v.2.2.2

theorem along_point (M : Fin 2 → Γ → Matrix (Fin 2) (Fin 2) ℤ) (s : Fin 2) (w : List Γ) :
    (eval (point M)).mapMatrix (along s w) = (w.map (M s)).prod := by
  rw [along, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun σ _ => ?_
  ext i j
  simp [gen, point]

/-- Step 1. The polynomials in `E w` vanish exactly if the two products along `w` are equal. -/
theorem vanish_iff (M : Fin 2 → Γ → Matrix (Fin 2) (Fin 2) ℤ) (w : List Γ) :
    (∀ p ∈ E w, eval (point M) p = 0) ↔ (w.map (M 0)).prod = (w.map (M 1)).prod := by
  rw [← along_point, ← along_point]
  constructor
  · intro h
    ext i j
    have : eval (point M) ((along 0 w - along 1 w) i j) = 0 := h _ ⟨(i, j), rfl⟩
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    exact this
  · rintro h _ ⟨⟨i, j⟩, rfl⟩
    have := congrFun (congrFun h i) j
    change eval (point M) ((along 0 w - along 1 w) i j) = 0
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    exact this

/-- Step 2. Finitely many words of `S` give equations with the same integer zeros as all of `S`. -/
theorem finite_words [Finite Γ] (S : Set (List Γ)) :
    ∃ T : Set (List Γ), T.Finite ∧ T ⊆ S ∧ ∀ c : Var Γ → ℤ,
      (∀ w ∈ T, ∀ p ∈ E w, eval c p = 0) → ∀ w ∈ S, ∀ p ∈ E w, eval c p = 0 := by
  classical
  obtain ⟨P, hP, hspan⟩ := Equations.finite_part
    (IsNoetherian.noetherian (Ideal.span (⋃ w ∈ S, E w)))
  -- for each of the polynomials one word from which it comes
  have word : ∀ p : P, ∃ w ∈ S, (p : MvPolynomial (Var Γ) ℤ) ∈ E w := fun p => by
    simpa using hP p.2
  choose f hfS hfE using word
  refine ⟨Set.range f, Set.finite_range f, Set.range_subset_iff.mpr hfS, fun c hc w hw p hp => ?_⟩
  have le : Ideal.span (P : Set (MvPolynomial (Var Γ) ℤ)) ≤ RingHom.ker (eval c) :=
    Ideal.span_le.mpr fun q hq => hc _ ⟨⟨q, hq⟩, rfl⟩ q (hfE ⟨q, hq⟩)
  rw [hspan] at le
  exact le (Ideal.subset_span (Set.mem_biUnion hw hp))

/-- For finitely many letters there is a map from all words to integer matrices that respects
products and is injective on the words over these letters. -/
theorem exists_mu {α : Type*} (L : Set α) (hL : L.Finite) :
    ∃ μ : List α → Matrix (Fin 2) (Fin 2) ℤ, μ [] = 1 ∧ (∀ v w, μ (v ++ w) = μ v * μ w) ∧
      ∀ v w, (∀ x ∈ v, x ∈ L) → (∀ x ∈ w, x ∈ L) → μ v = μ w → v = w := by
  classical
  have : Finite L := hL
  -- all other letters are replaced by one further letter
  obtain ⟨F, hF, hmul, hone⟩ := Words.words_as_matrices.2 (Option L)
  let r : α → Option L := fun x => if h : x ∈ L then some ⟨x, h⟩ else none
  have back : ∀ v : List α, (∀ x ∈ v, x ∈ L) → (v.map r).map (Option.map Subtype.val) =
      v.map some := by
    intro v hv
    rw [List.map_map]
    exact List.map_congr_left fun x hx => by simp [r, hv x hx]
  refine ⟨fun w => F (w.map r), hone, fun v w => by
    change F ((v ++ w).map r) = _
    rw [List.map_append, hmul], ?_⟩
  intro v w hv hw h
  have h' := congrArg (List.map (Option.map Subtype.val)) (hF h)
  rw [back v hv, back w hw] at h'
  exact List.map_injective_iff.mpr (Option.some_injective α) h'

/-- The matrix of `g(w)` is the product along `w` of the matrices of the `g(σ)`. -/
theorem mu_code {α : Type*} {μ : List α → Matrix (Fin 2) (Fin 2) ℤ} (hone : μ [] = 1)
    (hmul : ∀ v w, μ (v ++ w) = μ v * μ w) (g : Γ → List α) (w : List Γ) :
    (w.map fun σ => μ (g σ)).prod = μ (w.flatMap g) := by
  induction w with
  | nil => exact hone.symm
  | cons σ w ih => rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, hmul]

/-- `ring.climb.test-words.proof`: every set `S` of words over a finite alphabet has a finite subset
`T` such that any two codes that agree on `T` agree on `S`. -/
theorem test_words [Finite Γ] (S : Set (List Γ)) : ∃ T : Set (List Γ), Tests.{u} T S := by
  obtain ⟨T, hfin, hTS, hT⟩ := finite_words S
  refine ⟨T, hfin, hTS, fun α g h hgh w hw => ?_⟩
  -- Step 3. The words `g(σ)` and `h(σ)` use only finitely many letters.
  let L : Set α := ⋃ σ, ({x | x ∈ g σ} ∪ {x | x ∈ h σ})
  have hL : L.Finite :=
    Set.finite_iUnion fun σ => (List.finite_toSet (g σ)).union (List.finite_toSet (h σ))
  have hg : ∀ w : List Γ, ∀ x ∈ w.flatMap g, x ∈ L := fun w x hx => by
    obtain ⟨σ, -, hσ⟩ := List.mem_flatMap.mp hx
    exact Set.mem_iUnion.mpr ⟨σ, Or.inl hσ⟩
  have hh : ∀ w : List Γ, ∀ x ∈ w.flatMap h, x ∈ L := fun w x hx => by
    obtain ⟨σ, -, hσ⟩ := List.mem_flatMap.mp hx
    exact Set.mem_iUnion.mpr ⟨σ, Or.inr hσ⟩
  obtain ⟨μ, hone, hmul, hinj⟩ := exists_mu L hL
  let M : Fin 2 → Γ → Matrix (Fin 2) (Fin 2) ℤ := ![fun σ => μ (g σ), fun σ => μ (h σ)]
  have key : ∀ w : List Γ, (∀ p ∈ E w, eval (point M) p = 0) ↔
      μ (w.flatMap g) = μ (w.flatMap h) := fun w => by
    rw [vanish_iff, ← mu_code hone hmul g, ← mu_code hone hmul h]
    rfl
  exact hinj _ _ (hg w) (hh w)
    ((key w).mp (hT (point M) (fun v hv => (key v).mpr (by rw [hgh v hv])) w hw))

end General

section TestSets

open Words Words.Letter

variable {α : Type*}

/-- Equal products whose first factors have equal length have equal factors. -/
theorem factors {p q p' q' : List α} (h : p ++ q = p' ++ q') (hl : p.length = p'.length) :
    p = p' ∧ q = q' :=
  List.append_inj h hl

/-- Two codes that agree on the letters are equal. -/
theorem code_ext {g h : Letter → List α} (ha : g a = h a) (hb : g b = h b) : g = h := by
  funext l
  cases l
  exacts [ha, hb]

/-- Step 1, for one letter. -/
theorem square {p q : List α} (h : p ++ p = q ++ q) : p = q := by
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  exact (factors h (by omega)).1

/-- Step 1. Agreement on `aa` and `bb` is enough. -/
theorem part_a {g h : Letter → List α} (h₁ : [a, a].flatMap g = [a, a].flatMap h)
    (h₂ : [b, b].flatMap g = [b, b].flatMap h) : g = h := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h₁ h₂
  exact code_ext (square h₁) (square h₂)

/-- Step 2. Agreement on `ab` and `aab` is enough. -/
theorem part_b {g h : Letter → List α} (h₁ : [a, b].flatMap g = [a, b].flatMap h)
    (h₂ : [a, a, b].flatMap g = [a, a, b].flatMap h) : g = h := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h₁ h₂
  -- `g(a) W = h(a) W`
  rw [h₁] at h₂
  have hl := congrArg List.length h₂
  simp only [List.length_append] at hl
  have ha : g a = h a := (factors h₂ (by omega)).1
  exact code_ext ha (factors h₁ (by rw [ha])).2

/-- Step 3. Agreement on `b` and `aba` is enough. -/
theorem part_c {g h : Letter → List α} (h₁ : [b].flatMap g = [b].flatMap h)
    (h₂ : [a, b, a].flatMap g = [a, b, a].flatMap h) : g = h := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h₁ h₂
  have hl := congrArg List.length h₂
  simp only [List.length_append, h₁] at hl
  exact code_ext (factors h₂ (by omega)).1 h₁

/-- One step of the reading: if the second row of the matrix `A N` is not the larger one and `A N` is
not the identity, then the word begins with `a`, and the rest has the matrix `N`. -/
theorem read_a {w : List Letter} (M N : Mat) (h : mat w = M) (e : M = letter a * N)
    (hne : M ≠ 1) (hM : ∃ j, M 1 j < M 0 j) : ∃ w', w = a :: w' ∧ mat w' = N := by
  match w with
  | [] => exact absurd h.symm hne
  | a :: w => exact ⟨w, rfl, cancel a (by rw [← mat_cons, h, e])⟩
  | b :: w =>
    obtain ⟨j, hj⟩ := hM
    exact absurd (h ▸ lower_b w j) (not_le.mpr hj)

/-- The same for the letter `b`. -/
theorem read_b {w : List Letter} (M N : Mat) (h : mat w = M) (e : M = letter b * N)
    (hne : M ≠ 1) (hM : ∃ j, M 0 j < M 1 j) : ∃ w', w = b :: w' ∧ mat w' = N := by
  match w with
  | [] => exact absurd h.symm hne
  | a :: w =>
    obtain ⟨j, hj⟩ := hM
    exact absurd (h ▸ upper_a w j) (not_le.mpr hj)
  | b :: w => exact ⟨w, rfl, cancel b (by rw [← mat_cons, h, e])⟩

/-- Only the empty word has the identity matrix. -/
theorem read_nil {w : List Letter} (h : mat w = 1) : w = [] :=
  List.head?_eq_none_iff.mp (first_letter (w := []) h)

/-- Step 4. The word with the matrix `(7 5; 4 3)` is `abaab`. -/
theorem part_d (w : List Letter) : mat w = !![7, 5; 4, 3] ↔ w = [a, b, a, a, b] := by
  constructor
  · intro h₀
    obtain ⟨w₁, rfl, h₁⟩ := read_a _ !![3, 2; 4, 3] h₀ (by decide) (by decide) (by decide)
    obtain ⟨w₂, rfl, h₂⟩ := read_b _ !![3, 2; 1, 1] h₁ (by decide) (by decide) (by decide)
    obtain ⟨w₃, rfl, h₃⟩ := read_a _ !![2, 1; 1, 1] h₂ (by decide) (by decide) (by decide)
    obtain ⟨w₄, rfl, h₄⟩ := read_a _ !![1, 0; 1, 1] h₃ (by decide) (by decide) (by decide)
    obtain ⟨w₅, rfl, h₅⟩ := read_b _ 1 h₄ (by decide) (by decide) (by decide)
    rw [read_nil h₅]
  · rintro rfl
    decide

/-- `x.ring.climb.test-sets.solution`: (a) `aa` and `bb` test all words of length at least `2`,
(b) `ab` and `aab` test the words `aⁿb` with `n ≥ 1`, (c) `b` and `aba` test the words `aⁿbaⁿ` with
`n ≥ 0`, and (d) `abaab` is the word with the matrix `(7 5; 4 3)`. -/
theorem test_sets :
    Tests.{u} {[a, a], [b, b]} {w : List Letter | 2 ≤ w.length} ∧
    Tests.{u} {[a, b], [a, a, b]}
      {w : List Letter | ∃ n, 1 ≤ n ∧ w = List.replicate n a ++ [b]} ∧
    Tests.{u} {[b], [a, b, a]}
      {w : List Letter | ∃ n, w = List.replicate n a ++ [b] ++ List.replicate n a} ∧
    ∀ w : List Letter, mat w = !![7, 5; 4, 3] ↔ w = [a, b, a, a, b] := by
  refine ⟨⟨Set.toFinite _, ?_, ?_⟩, ⟨Set.toFinite _, ?_, ?_⟩, ⟨Set.toFinite _, ?_, ?_⟩, part_d⟩
  · rintro _ (rfl | rfl) <;> exact le_refl 2
  · intro α g h hT w _
    rw [part_a (hT _ (Or.inl rfl)) (hT _ (Or.inr rfl))]
  · rintro _ (rfl | rfl)
    exacts [⟨1, le_refl 1, rfl⟩, ⟨2, by omega, rfl⟩]
  · intro α g h hT w _
    rw [part_b (hT _ (Or.inl rfl)) (hT _ (Or.inr rfl))]
  · rintro _ (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · intro α g h hT w _
    rw [part_c (hT _ (Or.inl rfl)) (hT _ (Or.inr rfl))]

end TestSets

end Arche.Lessons.Next.N9Climb.TestWords
