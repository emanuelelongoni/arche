import Arche.Lessons.ClassicalVarieties.FivePlanes
import Mathlib.Data.Set.Card.Arithmetic

/-!
# From one line to twenty-seven

The counts in Steps 3 and 4 of geo.classical-varieties.twenty-seven.proof, for a symmetric
trilinear map `T` on a space of rank 4. Every line meets exactly ten others, and if there is one
line, there are 27.
-/

namespace Arche.Lessons.ClassicalVarieties.TenLines

open Module Submodule Shared CubicForms Frames PlaneSections FivePlanes

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

/-- Two different lines span at least a plane. -/
theorem sup_rank {L M : Submodule K V} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (ne : M ≠ L) : 3 ≤ finrank K (L ⊔ M : Submodule K V) := by
  have h : L < L ⊔ M := by
    refine lt_of_le_of_ne le_sup_left fun e => ne ?_
    exact eq_of_le_of_finrank_eq (e ▸ le_sup_right) (by omega)
  have := finrank_lt_finrank_of_lt h
  omega

/-- Two different lines of a plane span it. -/
theorem sup_eq {L M E : Submodule K V} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (hE : finrank K E = 3) (ne : M ≠ L) (LE : L ≤ E) (ME : M ≤ E) : L ⊔ M = E := by
  apply eq_of_le_of_finrank_le (sup_le LE ME)
  have := sup_rank hL hM ne
  omega

/-- The further lines that meet `ℓ` are those in the planes through `ℓ`. -/
theorem meeting {L : Submodule K V} (hL : L ∈ lines T) :
    {M ∈ lines T | M ≠ L ∧ M ⊓ L ≠ ⊥} = ⋃ E ∈ planes T L, further T L E := by
  ext M
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hM, ne, mt⟩
    have h1 := finrank_sup_add_finrank_inf_eq L M
    have h2 : finrank K (L ⊓ M : Submodule K V) ≠ 0 := by
      rw [Ne, finrank_eq_zero, inf_comm]; exact mt
    have h3 := sup_rank hL.1 hM.1 ne
    have h4 := hL.1
    have h5 := hM.1
    have h : M ≤ L ⊔ M ∧ M ≠ L := ⟨le_sup_right, ne⟩
    exact ⟨L ⊔ M, ⟨by omega, le_sup_left, M, hM, h⟩, hM, h⟩
  · rintro ⟨E, ⟨hE, LE, -⟩, hM, ME, ne⟩
    refine ⟨hM, ne, fun e => ?_⟩
    have h1 := finrank_sup_add_finrank_inf_eq L M
    rw [inf_comm, e, finrank_bot] at h1
    have h2 := finrank_mono (sup_le LE ME)
    have h4 := hL.1
    have h5 := hM.1
    omega

variable [CharZero K] [IsAlgClosed K]

/-- Step 3: every line meets exactly ten others. -/
theorem ten (hV : finrank K V = 4) (H : Sym T) (sm : ∀ x, (∀ v, T x x v = 0) → x = 0)
    {L : Submodule K V} (hL : L ∈ lines T) :
    {M ∈ lines T | M ≠ L ∧ M ⊓ L ≠ ⊥}.ncard = 10 := by
  obtain ⟨h5, h2⟩ := five hV H sm hL
  have fin : (planes T L).Finite := Set.finite_of_ncard_ne_zero (by omega)
  rw [meeting hL, fin.ncard_biUnion
    (fun E hE => Set.finite_of_ncard_ne_zero (by rw [h2 E hE]; omega)) ?_]
  · rw [finsum_mem_congr rfl h2, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_const,
      ← Set.ncard_eq_toFinset_card _ fin, h5]
    rfl
  · intro E hE E' hE' ne
    rw [Function.onFun, Set.disjoint_left]
    rintro M ⟨hM, ME, n⟩ ⟨-, ME', -⟩
    exact ne ((sup_eq hL.1 hM.1 hE.1 n hE.2.1 ME).symm.trans
      (sup_eq hL.1 hM.1 hE'.1 n hE'.2.1 ME'))

/-- Step 4: eight of the ten lines that meet `ℓ` are not in the plane `E`. -/
theorem eight (hV : finrank K V = 4) (H : Sym T) (sm : ∀ x, (∀ v, T x x v = 0) → x = 0)
    {L A B E : Submodule K V} (hE : finrank K E = 3)
    (all : {M ∈ lines T | M ≤ E} = {L, A, B}) (LA : A ≠ L) (LB : B ≠ L) (AB : A ≠ B) :
    {M ∈ lines T | ¬ M ≤ E ∧ M ⊓ L ≠ ⊥}.ncard = 8 := by
  have mem : ∀ M, M = L ∨ M = A ∨ M = B ↔ M ∈ lines T ∧ M ≤ E := fun M =>
    (Set.ext_iff.mp all M).symm
  have hL := (mem L).mp (.inl rfl)
  have hA := (mem A).mp (.inr (.inl rfl))
  have hB := (mem B).mp (.inr (.inr rfl))
  have t := ten hV H sm hL.1
  have fin : {M ∈ lines T | M ≠ L ∧ M ⊓ L ≠ ⊥}.Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  have inE : ∀ M ∈ lines T, M ≤ E → M ≠ L → M ⊓ L ≠ ⊥ := by
    intro M hM ME ne e
    have h1 := finrank_sup_add_finrank_inf_eq L M
    rw [sup_eq hL.1.1 hM.1 hE ne hL.2 ME, inf_comm, e, finrank_bot, hL.1.1, hM.1, hE] at h1
    omega
  have e : {M ∈ lines T | M ≠ L ∧ M ⊓ L ≠ ⊥} =
      {M ∈ lines T | ¬ M ≤ E ∧ M ⊓ L ≠ ⊥} ∪ {A, B} := by
    ext M
    constructor
    · rintro ⟨hM, ne, mt⟩
      by_cases ME : M ≤ E
      · rcases (mem M).mpr ⟨hM, ME⟩ with h | h | h
        exacts [absurd h ne, .inr (.inl h), .inr (.inr h)]
      · exact .inl ⟨hM, ME, mt⟩
    · rintro (⟨hM, ME, mt⟩ | rfl | rfl)
      · exact ⟨hM, fun h => ME (h ▸ hL.2), mt⟩
      · exact ⟨hA.1, LA, inE _ hA.1 hA.2 LA⟩
      · exact ⟨hB.1, LB, inE _ hB.1 hB.2 LB⟩
  have dis : Disjoint {M ∈ lines T | ¬ M ≤ E ∧ M ⊓ L ≠ ⊥} {A, B} := by
    rw [Set.disjoint_left]
    rintro M ⟨-, ME, -⟩ (rfl | rfl)
    exacts [ME hA.2, ME hB.2]
  rw [e, Set.ncard_union_eq dis (fin.subset (e ▸ Set.subset_union_left)) (Set.toFinite _),
    Set.ncard_pair AB] at t
  omega

omit [IsAlgClosed K] in
/-- Step 4: a line outside `E` does not meet two of the lines in `E`, because the tangent plane
at the common point would contain `E` and this line. -/
theorem apart (hV : finrank K V = 4) (H : Sym T) (sm : ∀ x, (∀ v, T x x v = 0) → x = 0)
    {L A E : Submodule K V} (hE : finrank K E = 3) (hL : L ∈ lines T) (hA : A ∈ lines T)
    (LE : L ≤ E) (AE : A ≤ E) (ne : A ≠ L) :
    Disjoint {M ∈ lines T | ¬ M ≤ E ∧ M ⊓ L ≠ ⊥} {M ∈ lines T | ¬ M ≤ E ∧ M ⊓ A ≠ ⊥} := by
  rw [Set.disjoint_left]
  rintro M ⟨hM, ME, m1⟩ ⟨-, -, m2⟩
  obtain ⟨p, ⟨pM, pL⟩, p0⟩ := exists_mem_ne_zero_of_ne_bot m1
  obtain ⟨q, ⟨qM, qA⟩, q0⟩ := exists_mem_ne_zero_of_ne_bot m2
  -- `M` and `E` have only one common point
  have pA : p ∈ A := by
    by_contra hp
    apply ME
    have li : LinearIndependent K ![p, q] := by
      rw [LinearIndependent.pair_iff]
      intro a b e
      have a0 : a = 0 := by
        by_contra n
        apply hp
        have : a • p ∈ A := by
          rw [show a • p = -(b • q) by linear_combination (norm := module) e]
          exact A.neg_mem (A.smul_mem _ qA)
        exact (A.smul_mem_iff n).mp this
      rw [a0, zero_smul, zero_add] at e
      exact ⟨a0, (smul_eq_zero.mp e).resolve_right q0⟩
    rw [span_eq hM.1 li (by intro i; fin_cases i <;> assumption), range2, span_le]
    rintro v (rfl | rfl)
    exacts [LE pL, AE qA]
  have tE : ∀ v ∈ E, T p p v = 0 := by
    intro v hv
    rw [← sup_eq hL.1 hA.1 hE ne LE AE] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hv
    rw [map_add, flat H hL.2 pL ha, flat H hA.2 pA hb, add_zero]
  have top : E ⊔ M = ⊤ := by
    apply eq_top_of_finrank_eq
    have h : E < E ⊔ M := lt_of_le_of_ne le_sup_left fun e => ME (e ▸ le_sup_right)
    have h1 := finrank_lt_finrank_of_lt h
    have h2 := Submodule.finrank_le (E ⊔ M)
    omega
  refine p0 (sm p fun v => ?_)
  have hv : v ∈ E ⊔ M := top ▸ trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hv
  rw [map_add, tE a ha, flat H hM.2 pM hb, add_zero]

/-- Step 4: one line gives 27. -/
theorem count (hV : finrank K V = 4) (H : Sym T) (sm : ∀ x, (∀ v, T x x v = 0) → x = 0)
    {L : Submodule K V} (hL : L ∈ lines T) : (lines T).ncard = 27 := by
  obtain ⟨h5, -⟩ := five hV H sm hL
  obtain ⟨E, hE, LE, M, hM, ME, ne⟩ : (planes T L).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨l₁, l₂, l₃, -, -, h⟩ := split H hE hL.1 hM.1 hL.2 hM.2 (Ne.symm ne) LE ME
  obtain ⟨all, n1, n2, n3⟩ := lines_of_product hV H sm hE h
  generalize e1 : zeros l₁ = A at *
  generalize e2 : zeros l₂ = B at *
  generalize e3 : zeros l₃ = C at *
  have all1 : {M ∈ lines T | M ≤ E} = {A, B, C} := all
  have all2 : {M ∈ lines T | M ≤ E} = {B, A, C} := by rw [all1, Set.insert_comm]
  have all3 : {M ∈ lines T | M ≤ E} = {C, A, B} := by
    rw [all1, Set.pair_comm, Set.insert_comm]
  have hA : A ∈ lines T ∧ A ≤ E := by
    change A ∈ {M ∈ lines T | M ≤ E}; rw [all1]; simp
  have hB : B ∈ lines T ∧ B ≤ E := by
    change B ∈ {M ∈ lines T | M ≤ E}; rw [all1]; simp
  have hC : C ∈ lines T ∧ C ≤ E := by
    change C ∈ {M ∈ lines T | M ≤ E}; rw [all1]; simp
  have c1 := eight hV H sm hE all1 n1.symm n2.symm n3
  have c2 := eight hV H sm hE all2 n1 n3.symm n2
  have c3 := eight hV H sm hE all3 n2 n3 n1
  have d12 := apart hV H sm hE hA.1 hB.1 hA.2 hB.2 n1.symm
  have d13 := apart hV H sm hE hA.1 hC.1 hA.2 hC.2 n2.symm
  have d23 := apart hV H sm hE hB.1 hC.1 hB.2 hC.2 n3.symm
  set O : Submodule K V → Set (Submodule K V) := fun L =>
    {M ∈ lines T | ¬ M ≤ E ∧ M ⊓ L ≠ ⊥} with hO
  have f1 : (O A).Finite := Set.finite_of_ncard_ne_zero (by rw [c1]; omega)
  have f2 : (O B).Finite := Set.finite_of_ncard_ne_zero (by rw [c2]; omega)
  have f3 : (O C).Finite := Set.finite_of_ncard_ne_zero (by rw [c3]; omega)
  have union : lines T = {M ∈ lines T | M ≤ E} ∪ (O A ∪ (O B ∪ O C)) := by
    ext N
    constructor
    · intro hN
      by_cases NE : N ≤ E
      · exact .inl ⟨hN, NE⟩
      · right
        -- `N` meets `E` in a point, and this point is on one of the three lines
        have mt : N ⊓ E ≠ ⊥ := by
          intro e
          have h1 := finrank_sup_add_finrank_inf_eq N E
          have h2 := Submodule.finrank_le (N ⊔ E)
          rw [e, finrank_bot, hN.1, hE] at h1
          omega
        obtain ⟨p, ⟨pN, pE⟩, p0⟩ := exists_mem_ne_zero_of_ne_bot mt
        have hp := h ⟨p, pE⟩
        rw [hN.2 p pN] at hp
        have key : ∀ l : E →ₗ[K] K, l ⟨p, pE⟩ = 0 → N ∈ O (zeros l) := by
          intro l hl
          refine ⟨hN, NE, fun e => p0 ?_⟩
          have : p ∈ N ⊓ zeros l := ⟨pN, (mem_zeros l p).mpr ⟨pE, hl⟩⟩
          rw [e] at this
          exact (mem_bot K).mp this
        rcases mul_eq_zero.mp hp.symm with hp | hp
        · rcases mul_eq_zero.mp hp with hp | hp
          · exact .inl (e1 ▸ key _ hp)
          · exact .inr (.inl (e2 ▸ key _ hp))
        · exact .inr (.inr (e3 ▸ key _ hp))
    · rintro (h | h | h | h) <;> exact h.1
  have three : {M ∈ lines T | M ≤ E}.ncard = 3 := by
    rw [all1, Set.ncard_eq_three]
    exact ⟨_, _, _, n1, n2, n3, rfl⟩
  have d0 : Disjoint {M ∈ lines T | M ≤ E} (O A ∪ (O B ∪ O C)) := by
    rw [Set.disjoint_left]
    rintro N ⟨-, NE⟩ (h | h | h) <;> exact h.2.1 NE
  rw [union, Set.ncard_union_eq d0 (Set.finite_of_ncard_ne_zero (by omega))
      (f1.union (f2.union f3)),
    Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨d12, d13⟩) f1 (f2.union f3),
    Set.ncard_union_eq d23 f2 f3, three, c1, c2, c3]

end Arche.Lessons.ClassicalVarieties.TenLines
