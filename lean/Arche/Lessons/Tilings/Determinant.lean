import Arche.Lessons.Tilings.Flips
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Counting domino tilings with a determinant

Lying dominoes have the weight `1` and upright ones the weight `i`. A flip changes the sign of
the permutation and the sign of the product of the weights.
-/

namespace Arche.Lessons.Tilings.Determinant

open Shared Relation Equiv

/-- The weight of a pair of squares: `1` for neighbours in a row, `i` for neighbours in a
column, `0` otherwise. -/
noncomputable def weight (c d : Cell) : ℂ :=
  if RowAdj c d then 1 else if ColAdj c d then Complex.I else 0

theorem weight_row {c d : Cell} (h : RowAdj c d) : weight c d = 1 := by simp [weight, h]

theorem weight_col {c d : Cell} (h : ColAdj c d) : weight c d = Complex.I := by
  have : ¬ RowAdj c d := by unfold RowAdj; unfold ColAdj at h; omega
  simp [weight, h, this]

theorem weight_ne_zero {c d : Cell} : weight c d ≠ 0 ↔ Adj c d := by
  unfold weight Adj
  split_ifs with h1 h2 <;> simp [*]

theorem norm_weight {c d : Cell} (h : Adj c d) : ‖weight c d‖ = 1 := by
  rcases h with h | h
  · simp [weight_row h]
  · simp [weight_col h]

section

variable {R : Finset Cell} {k : ℕ} (eb : Fin k ≃ {c // c ∈ R ∧ Black c})
  (ew : Fin k ≃ {c // c ∈ R ∧ ¬ Black c})

/-- The matrix `K`. The rows belong to the black squares and the columns to the white ones. -/
noncomputable def K : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun b w => weight (eb b).1 (ew w).1

/-- Each black square is a neighbour of the white square that belongs to it. -/
def Good (π : Perm (Fin k)) : Prop := ∀ b, Adj (eb b).1 (ew (π b)).1

/-- The pairs of a black square and the white square that belongs to it. -/
def pairs (π : Perm (Fin k)) : Finset (Finset Cell) :=
  Finset.univ.image fun b => {(eb b).1, (ew (π b)).1}

/-- The term of the determinant that belongs to `π`. -/
noncomputable def term (π : Perm (Fin k)) : ℂ := (Perm.sign π : ℤ) * ∏ b, K eb ew b (π b)

/-! ### Step 1: terms and tilings -/

theorem black_ne_white (b w : Fin k) : (eb b).1 ≠ (ew w).1 :=
  fun h => (ew w).2.2 (h ▸ (eb b).2.2)

theorem mem_pairs {π : Perm (Fin k)} {b w : Fin k} :
    ({(eb b).1, (ew w).1} : Finset Cell) ∈ pairs eb ew π ↔ π b = w := by
  simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b', h⟩
    rcases pair_eq.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [← eb.injective (Subtype.ext h1)]; exact ew.injective (Subtype.ext h2)
    · exact absurd h1 (black_ne_white eb ew _ _)
  · rintro rfl; exact ⟨b, rfl⟩

/-- If the term is not `0`, the pairs are the dominoes of a tiling. -/
theorem isTiling_pairs {π : Perm (Fin k)} (h : Good eb ew π) : IsTiling R (pairs eb ew π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hd
    obtain ⟨b, rfl⟩ := hd
    exact ⟨_, _, h b, rfl⟩
  · intro d hd
    simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hd
    obtain ⟨b, rfl⟩ := hd
    simp [Finset.insert_subset_iff, (eb b).2.1, (ew (π b)).2.1]
  · intro c hc
    by_cases hb : Black c
    · obtain ⟨b, hb'⟩ := eb.surjective ⟨c, hc, hb⟩
      have hb'' : (eb b).1 = c := by rw [hb']
      refine ⟨{(eb b).1, (ew (π b)).1}, ⟨(mem_pairs eb ew).2 rfl, by simp [hb'']⟩, ?_⟩
      rintro d ⟨hd, hcd⟩
      simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hd
      obtain ⟨b', rfl⟩ := hd
      rcases Finset.mem_insert.1 hcd with h1 | h1
      · rw [eb.injective (Subtype.ext (hb''.trans h1))]
      · rw [Finset.mem_singleton] at h1
        exact absurd (hb''.trans h1) (black_ne_white eb ew _ _)
    · obtain ⟨w, hw'⟩ := ew.surjective ⟨c, hc, hb⟩
      have hw'' : (ew w).1 = c := by rw [hw']
      refine ⟨{(eb (π.symm w)).1, (ew w).1}, ⟨(mem_pairs eb ew).2 (by simp), by simp [hw'']⟩, ?_⟩
      rintro d ⟨hd, hcd⟩
      simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hd
      obtain ⟨b', rfl⟩ := hd
      rcases Finset.mem_insert.1 hcd with h1 | h1
      · exact absurd (h1.symm.trans hw''.symm) (black_ne_white eb ew _ _)
      · rw [Finset.mem_singleton] at h1
        rw [ew.injective (Subtype.ext (hw''.trans h1))]; simp

/-- Each tiling arises in this way. -/
theorem exists_perm {T : Finset (Finset Cell)} (hT : IsTiling R T) :
    ∃ π, Good eb ew π ∧ pairs eb ew π = T := by
  have h1 : ∀ b, ∃ w, ({(eb b).1, (ew w).1} : Finset Cell) ∈ T := by
    intro b
    obtain ⟨d, hd⟩ := hT.partner (eb b).2.1
    have hb := (hT.adj hd).black.1 (eb b).2.2
    obtain ⟨w, hw⟩ := ew.surjective ⟨d, hT.right_mem hd, hb⟩
    exact ⟨w, by rw [hw]; exact hd⟩
  choose f hf using h1
  have hinj : Function.Injective f := by
    intro b b' h
    have h2 := hf b
    have h3 := hf b'
    rw [← h, Finset.pair_comm] at h3
    rw [Finset.pair_comm] at h2
    exact eb.injective (Subtype.ext (hT.partner_unique h2 h3))
  let π : Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hg : Good eb ew π := fun b => hT.adj (hf b)
  refine ⟨π, hg, (isTiling_pairs eb ew hg).eq_of_subset hT ?_⟩
  intro d hd
  simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hd
  obtain ⟨b, rfl⟩ := hd
  exact hf b

theorem pairs_injective : Function.Injective (pairs eb ew) := by
  intro π π' h
  ext b
  have : ({(eb b).1, (ew (π b)).1} : Finset Cell) ∈ pairs eb ew π := (mem_pairs eb ew).2 rfl
  rw [h, mem_pairs] at this
  rw [this]

theorem term_ne_zero {π : Perm (Fin k)} : term eb ew π ≠ 0 ↔ Good eb ew π := by
  have hs : ((Perm.sign π : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  simp only [term, mul_ne_zero_iff, hs, ne_eq, not_false_eq_true, true_and,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun b => weight_ne_zero

theorem norm_term {π : Perm (Fin k)} (h : Good eb ew π) : ‖term eb ew π‖ = 1 := by
  have hs : ‖((Perm.sign π : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  rw [term, norm_mul, hs, norm_prod, one_mul]
  exact Finset.prod_eq_one fun b _ => norm_weight (h b)

/-! ### Step 2: all terms agree -/

/-- Two black squares exchange their partners: the sign changes, and `1 · 1` is replaced by
`i · i = -1`. -/
theorem term_exchange {π π' : Perm (Fin k)} {b₁ b₂ : Fin k} (hne : b₁ ≠ b₂)
    (hπ : π' = π * swap b₁ b₂) (h1 : K eb ew b₁ (π b₁) = 1) (h2 : K eb ew b₂ (π b₂) = 1)
    (h3 : K eb ew b₁ (π b₂) = Complex.I) (h4 : K eb ew b₂ (π b₁) = Complex.I) :
    term eb ew π' = term eb ew π := by
  have split : ∀ f : Fin k → ℂ,
      ∏ b, f b = f b₁ * (f b₂ * ∏ b ∈ (Finset.univ.erase b₁).erase b₂, f b) := by
    intro f
    rw [Finset.mul_prod_erase _ _ (by simp [hne.symm]), Finset.mul_prod_erase _ _ (by simp)]
  have hrest : ∏ b ∈ (Finset.univ.erase b₁).erase b₂, K eb ew b (π' b) =
      ∏ b ∈ (Finset.univ.erase b₁).erase b₂, K eb ew b (π b) := by
    refine Finset.prod_congr rfl fun b hb => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
    rw [hπ, Perm.mul_apply, swap_apply_of_ne_of_ne hb.2 hb.1]
  have e1 : π' b₁ = π b₂ := by rw [hπ, Perm.mul_apply, swap_apply_left]
  have e2 : π' b₂ = π b₁ := by rw [hπ, Perm.mul_apply, swap_apply_right]
  have hsign : Perm.sign π' = - Perm.sign π := by
    rw [hπ, Perm.sign_mul, Perm.sign_swap hne]; simp
  unfold term
  rw [split fun b => K eb ew b (π' b), split fun b => K eb ew b (π b), hrest, e1, e2, h1, h2, h3,
    h4, hsign]
  push_cast
  linear_combination (-(Perm.sign π : ℤ) * ∏ b ∈ (Finset.univ.erase b₁).erase b₂,
    K eb ew b (π b) : ℂ) * Complex.I_mul_I

/-- If the lying dominoes of a block are replaced by the upright ones, the term is the same. -/
theorem term_lying {π π' : Perm (Fin k)} (hg : Good eb ew π) {a : Cell}
    (hs : lying a ⊆ pairs eb ew π)
    (h : pairs eb ew π' = (pairs eb ew π \ lying a) ∪ upright a) :
    term eb ew π' = term eb ew π := by
  have hT := isTiling_pairs eb ew hg
  obtain ⟨x, y⟩ := a
  -- `b₁, w₁` and `b₂, w₂` are the lying dominoes, `b₁, w₂` and `b₂, w₁` the upright ones
  have main : ∀ B₁ W₁ B₂ W₂ : Cell, Black B₁ → Black B₂ → RowAdj B₁ W₁ → RowAdj B₂ W₂ →
      ColAdj B₁ W₂ → ColAdj B₂ W₁ → B₁ ≠ B₂ →
      lying (x, y) = {{B₁, W₁}, {B₂, W₂}} → upright (x, y) = {{B₁, W₂}, {B₂, W₁}} →
      term eb ew π' = term eb ew π := by
    intro B₁ W₁ B₂ W₂ hB₁ hB₂ r1 r2 c1 c2 hne hl hu
    rw [hl] at hs h
    rw [hu] at h
    have m1 : ({B₁, W₁} : Finset Cell) ∈ pairs eb ew π := hs (by simp)
    have m2 : ({B₂, W₂} : Finset Cell) ∈ pairs eb ew π := hs (by simp)
    obtain ⟨b₁, e1⟩ := eb.surjective ⟨B₁, hT.left_mem m1, hB₁⟩
    obtain ⟨b₂, e2⟩ := eb.surjective ⟨B₂, hT.left_mem m2, hB₂⟩
    obtain ⟨w₁, f1⟩ := ew.surjective ⟨W₁, hT.right_mem m1, (show Adj B₁ W₁ from Or.inl r1).black.1 hB₁⟩
    obtain ⟨w₂, f2⟩ := ew.surjective ⟨W₂, hT.right_mem m2, (show Adj B₂ W₂ from Or.inl r2).black.1 hB₂⟩
    replace e1 : (eb b₁).1 = B₁ := by rw [e1]
    replace e2 : (eb b₂).1 = B₂ := by rw [e2]
    replace f1 : (ew w₁).1 = W₁ := by rw [f1]
    replace f2 : (ew w₂).1 = W₂ := by rw [f2]
    subst e1 e2 f1 f2
    have p1 := (mem_pairs eb ew).1 m1
    have p2 := (mem_pairs eb ew).1 m2
    have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
    have q1 : π' b₁ = w₂ := (mem_pairs eb ew).1 (by rw [h]; simp)
    have q2 : π' b₂ = w₁ := (mem_pairs eb ew).1 (by rw [h]; simp)
    refine term_exchange eb ew hb ?_ (by rw [p1]; exact weight_row r1)
      (by rw [p2]; exact weight_row r2) (by rw [p2]; exact weight_col c1)
      (by rw [p1]; exact weight_col c2)
    refine Equiv.ext fun b => ?_
    rw [Perm.mul_apply]
    by_cases h1 : b = b₁
    · rw [h1, swap_apply_left, q1, p2]
    by_cases h2 : b = b₂
    · rw [h2, swap_apply_right, q2, p1]
    rw [swap_apply_of_ne_of_ne h1 h2]
    refine (mem_pairs eb ew).1 ?_
    rw [h, Finset.mem_union, Finset.mem_sdiff]
    refine Or.inl ⟨(mem_pairs eb ew).2 rfl, ?_⟩
    have n1 : (eb b).1 ≠ (eb b₁).1 := fun h => h1 (eb.injective (Subtype.ext h))
    have n2 : (eb b).1 ≠ (eb b₂).1 := fun h => h2 (eb.injective (Subtype.ext h))
    simp [pair_eq, n1, n2, black_ne_white]
  by_cases hb : (x + y) % 2 = 0
  · refine main (x, y) (x + 1, y) (x + 1, y + 1) (x, y + 1) hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [Black]; omega
    · simp [RowAdj]
    · simp [RowAdj]
    · simp [ColAdj]
    · simp [ColAdj]
    · simp
    · simp [lying, Finset.pair_comm]
    · simp [upright, Finset.pair_comm]
  · refine main (x + 1, y) (x, y) (x, y + 1) (x + 1, y + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [Black]; omega
    · simp only [Black]; omega
    · simp [RowAdj]
    · simp [RowAdj]
    · simp [ColAdj]
    · simp [ColAdj]
    · simp
    · simp [lying, Finset.pair_comm]
    · rw [Finset.pair_comm]; simp [upright, Finset.pair_comm]

theorem term_flip {π π' : Perm (Fin k)} (hg : Good eb ew π) (hg' : Good eb ew π')
    (h : Flip (pairs eb ew π) (pairs eb ew π')) : term eb ew π' = term eb ew π := by
  obtain ⟨a, ⟨hs, h1⟩ | ⟨hs, h1⟩⟩ := id h
  · exact term_lying eb ew hg hs h1
  · -- conversely, `π` arises from `π'` by the inverse flip
    have hup : lying a ⊆ pairs eb ew π' := h1 ▸ Finset.subset_union_right
    refine (term_lying eb ew hg' hup ?_).symm
    have hT := isTiling_pairs eb ew hg
    have hd : Disjoint (pairs eb ew π) (lying a) := by
      rw [Finset.disjoint_left]
      intro e he hl
      have : ∃ d ∈ upright a, ∃ c, c ∈ d ∧ c ∈ e := by
        refine ⟨{a, (a.1, a.2 + 1)}, by simp [upright], ?_⟩
        simp only [lying, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact ⟨a, by simp, by simp⟩
        · exact ⟨(a.1, a.2 + 1), by simp, by simp⟩
      obtain ⟨d, hd, c, hc, hc'⟩ := this
      exact Finset.disjoint_left.1 (lying_disjoint_upright a) hl
        (hT.eq_of_mem (hs hd) he hc hc' ▸ hd)
    rw [h1, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint
      (hd.mono_left Finset.sdiff_subset), Finset.sdiff_union_of_subset hs]

theorem term_eq (hR : Heights.NoHoles R) {π π' : Perm (Fin k)} (hg : Good eb ew π)
    (hg' : Good eb ew π') : term eb ew π' = term eb ew π := by
  have key : ∀ T, ReflTransGen Flip (pairs eb ew π) T →
      ∀ ρ, Good eb ew ρ → pairs eb ew ρ = T → term eb ew ρ = term eb ew π := by
    intro T h
    induction h with
    | refl => intro ρ _ h; rw [pairs_injective eb ew h]
    | tail h1 h2 ih =>
      rintro ρ hρ rfl
      have hT : ∀ T, ReflTransGen Flip (pairs eb ew π) T → IsTiling R T := by
        intro T h
        induction h with
        | refl => exact isTiling_pairs eb ew hg
        | tail _ h ih => exact ih.flip h
      obtain ⟨σ, hσ, rfl⟩ := exists_perm eb ew (hT _ h1)
      rw [term_flip eb ew hσ hρ h2, ih σ hσ rfl]
  exact key _ (Flips.flips hR (isTiling_pairs eb ew hg) (isTiling_pairs eb ew hg')) π' hg' rfl

/-- `comb.tilings.determinant.proof`. Let `R` be a region without holes with `k` black and `k`
white squares, numbered in some way. The number of the tilings of `R` is `|det K|`. -/
theorem determinant (hR : Heights.NoHoles R) :
    ({T | IsTiling R T}.ncard : ℝ) = ‖(K eb ew).det‖ := by
  classical
  let G : Finset (Perm (Fin k)) := Finset.univ.filter (Good eb ew)
  have hcard : {T | IsTiling R T}.ncard = G.card := by
    have : {T | IsTiling R T} = pairs eb ew '' (G : Set (Perm (Fin k))) := by
      ext T
      constructor
      · intro hT
        obtain ⟨π, h1, h2⟩ := exists_perm eb ew hT
        exact ⟨π, by simpa [G] using h1, h2⟩
      · rintro ⟨π, h1, rfl⟩
        exact isTiling_pairs eb ew (by simpa [G] using h1)
    rw [this, Set.ncard_image_of_injective _ (pairs_injective eb ew), Set.ncard_coe_finset]
  have hdet : (K eb ew).det = ∑ π ∈ G, term eb ew π := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_filter_of_ne]
    · rfl
    · exact fun π _ h => (term_ne_zero eb ew).1 h
  rw [hcard, hdet]
  rcases G.eq_empty_or_nonempty with h | ⟨π, hπ⟩
  · simp [h]
  · have hπ' : Good eb ew π := by simpa [G] using hπ
    rw [Finset.sum_congr rfl fun ρ hρ => term_eq eb ew hR hπ' (by simpa [G] using hρ),
      Finset.sum_const, nsmul_eq_mul, norm_mul, norm_term eb ew hπ', mul_one]
    simp

end

end Arche.Lessons.Tilings.Determinant
