import Arche.Lessons.ClassicalVarieties.ThreeLines

/-!
# Four lines without common points need not have exactly two transversals
-/

namespace Arche.Lessons.ClassicalVarieties.FalseGeneral

open Module Shared Quadric ThreeLines

/-- The refuted claim `geo.classical-varieties.false-general` for the field `K`. -/
def Claim (K : Type*) [Field K] : Prop :=
  ∀ L : Fin 4 → Submodule K (Fin 4 → K), (∀ i, IsLine (L i)) →
    (∀ i j, i ≠ j → ¬ Meets (L i) (L j)) → (common L).encard = 2

variable {K : Type*} [Field K]

/-! ### Infinitely many -/

/-- Every line of the second family meets every line of the first. -/
lemma C_meets_R {a v : Fin 2 → K} (ha : a ≠ 0) (hv : v ≠ 0) : Meets (C v) (R a) :=
  meets_iff.mpr ⟨pt a v, pt_eq_zero.not.mpr (not_or.mpr ⟨ha, hv⟩), ⟨a, rfl⟩, ⟨v, rfl⟩⟩

/-- Any four different lines of the first family: no two meet, and infinitely many lines meet
all four. -/
theorem infinitely_many [Infinite K] (a : Fin 4 → Fin 2 → K) (ha : ∀ i, a i ≠ 0)
    (ne : ∀ i j, i ≠ j → R (a i) ≠ R (a j)) :
    (∀ i, IsLine (R (a i))) ∧ (∀ i j, i ≠ j → ¬ Meets (R (a i)) (R (a j))) ∧
      (∀ v, v ≠ 0 → C v ∈ common fun i => R (a i)) ∧ (common fun i => R (a i)).Infinite := by
  have all (v : Fin 2 → K) (hv : v ≠ 0) : C v ∈ common fun i => R (a i) :=
    ⟨isLine_C hv, fun i => C_meets_R (ha i) hv⟩
  have nz (t : K) : (![1, t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨fun i => isLine_R (ha i), fun i j h => R_disjoint (ha i) (ha j) (ne i j h), all, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun t : K => C ![1, t]) ?_
    fun t => all _ (nz t)
  intro s t h
  obtain ⟨c, -, e⟩ := (C_inj (nz s) (nz t)).mp h
  have e0 : 1 = c := by simpa using congrFun e 0
  have e1 : t = c * s := by simpa using congrFun e 1
  rw [e1, ← e0, one_mul]

/-- Such lines exist: the parameters `[1:0], [1:1], [1:2], [1:3]`. -/
lemma four_parameters [CharZero K] : ∃ a : Fin 4 → Fin 2 → K, (∀ i, a i ≠ 0) ∧
    ∀ i j, i ≠ j → R (a i) ≠ R (a j) := by
  have nz (t : K) : (![1, t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨fun i => ![1, ((i : ℕ) : K)], fun i => nz _, fun i j ne h => ne ?_⟩
  obtain ⟨c, -, e⟩ := (R_inj (nz _) (nz _)).mp h
  have e0 : 1 = c := by simpa using congrFun e 0
  have e1 : ((j : ℕ) : K) = c * ((i : ℕ) : K) := by simpa using congrFun e 1
  rw [← e0, one_mul] at e1
  exact Fin.ext (Nat.cast_injective e1).symm

/-! ### Only one -/

/-- `(r,s) ↦ (r+s, s, 2r, 2s)`. -/
def fourthMap : (Fin 2 → K) →ₗ[K] (Fin 4 → K) where
  toFun w := ![w 0 + w 1, w 1, 2 * w 0, 2 * w 1]
  map_add' v w := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c v := by ext j; fin_cases j <;> simp <;> ring

/-- The line `{(r+s, s, 2r, 2s)}`. -/
def fourth : Submodule K (Fin 4 → K) := LinearMap.range fourthMap

lemma fourth_isLine : IsLine (fourth (K := K)) := by
  have inj : Function.Injective (fourthMap (K := K)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have h0 : w 0 + w 1 = 0 := congrFun hw 0
    have h1 : w 1 = 0 := congrFun hw 1
    ext i; fin_cases i
    · simpa [h1] using h0
    · exact h1
  exact (LinearMap.finrank_range_of_inj inj).trans (by simp)

/-- The four lines `{(v,0)}`, `{(0,v)}`, `{(v,v)}` and `{(r+s,s,2r,2s)}`. -/
def tangentLines : Fin 4 → Submodule K (Fin 4 → K) := ![R ![1, 0], R ![0, 1], R ![1, 1], fourth]

/-- A point of the fourth line on one of the first three is 0. -/
lemma fourth_disjoint [CharZero K] : ¬ Meets (fourth (K := K)) (R ![1, 0]) ∧
    ¬ Meets (fourth (K := K)) (R ![0, 1]) ∧ ¬ Meets (fourth (K := K)) (R ![1, 1]) := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  have zero (w : Fin 2 → K) (h0 : w 0 = 0) (h1 : w 1 = 0) : fourthMap w = 0 := by
    have : w = 0 := by ext i; fin_cases i <;> assumption
    rw [this, map_zero]
  refine ⟨?_, ?_, ?_⟩ <;> rw [meets_iff] <;> rintro ⟨_, n, ⟨w, rfl⟩, v, e⟩ <;>
    apply n <;> change pt _ v = fourthMap w at e
  · have e2 : 1 * 0 = 2 * w 0 := by simpa [pt, fourthMap] using congrFun e 2
    have e3 : 1 * 0 = 2 * w 1 := by simpa [pt, fourthMap] using congrFun e 3
    exact zero w (by simpa using e2.symm) (by simpa using e3.symm)
  · have e0 : 0 = w 0 + w 1 := by simpa [pt, fourthMap] using congrFun e 0
    have e1 : 0 = w 1 := by simpa [pt, fourthMap] using congrFun e 1
    exact zero w (by linear_combination e1 - e0) e1.symm
  · have e0 : v 0 = w 0 + w 1 := by simpa [pt, fourthMap] using congrFun e 0
    have e1 : v 1 = w 1 := by simpa [pt, fourthMap] using congrFun e 1
    have e2 : v 0 = 2 * w 0 := by simpa [pt, fourthMap] using congrFun e 2
    have e3 : v 1 = 2 * w 1 := by simpa [pt, fourthMap] using congrFun e 3
    exact zero w (by linear_combination e0 - e2 + e1 - e3) (by linear_combination e1 - e3)

/-- The four lines are lines, no two meet, and `C_{[1:0]}` is the only line that meets all. -/
theorem only_one [CharZero K] : (∀ i, IsLine (tangentLines (K := K) i)) ∧
    (∀ i j, i ≠ j → ¬ Meets (tangentLines (K := K) i) (tangentLines j)) ∧
    common (tangentLines (K := K)) = {C ![1, 0]} := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  have symm {L M : Submodule K (Fin 4 → K)} (h : ¬ Meets L M) : ¬ Meets M L := by
    unfold Meets at *; rwa [inf_comm]
  -- the first three parameters are different
  have d₁₂ : R (![1, 0] : Fin 2 → K) ≠ R ![0, 1] := by
    intro h
    obtain ⟨c, hc, e⟩ := (R_inj one_ne ne_one).mp h
    exact hc (by simpa using (congrFun e 0).symm)
  have d₁₃ : R (![1, 0] : Fin 2 → K) ≠ R ![1, 1] := by
    intro h
    obtain ⟨c, hc, e⟩ := (R_inj one_ne one_one).mp h
    simpa using congrFun e 1
  have d₂₃ : R (![0, 1] : Fin 2 → K) ≠ R ![1, 1] := by
    intro h
    obtain ⟨c, hc, e⟩ := (R_inj ne_one one_one).mp h
    simpa using congrFun e 0
  have m₁₂ := R_disjoint one_ne ne_one d₁₂
  have m₁₃ := R_disjoint one_ne one_one d₁₃
  have m₂₃ := R_disjoint ne_one one_one d₂₃
  obtain ⟨m₁₄, m₂₄, m₃₄⟩ := fourth_disjoint (K := K)
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [isLine_R one_ne, isLine_R ne_one, isLine_R one_one, fourth_isLine]
  · intro i j ne
    fin_cases i <;> fin_cases j
    exacts [(ne rfl).elim, m₁₂, m₁₃, symm m₁₄, symm m₁₂, (ne rfl).elim, m₂₃, symm m₂₄,
      symm m₁₃, symm m₂₃, (ne rfl).elim, symm m₃₄, m₁₄, m₂₄, m₃₄, (ne rfl).elim]
  · ext M
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hM, m⟩
      obtain ⟨v, nv, rfl⟩ := (transversals hM).mp ⟨m 0, m 1, m 2⟩
      obtain ⟨_, n, ⟨a, e⟩, w, rfl⟩ := meets_iff.mp (m 3)
      change pt a v = fourthMap w at e
      -- on the fourth line the quadric is `2s²`
      have d := det_pt a v
      rw [e] at d
      have s2 : 2 * (w 1) ^ 2 = 0 := by
        rw [← d]; simp [det, fourthMap]; ring
      have s0 : w 1 = 0 := by simpa [two] using s2
      have na : a ≠ 0 := fun z => n (e.symm.trans (pt_eq_zero.mpr (.inl z)))
      have e1 : a 0 * v 1 = 0 := by simpa [pt, fourthMap, s0] using congrFun e 1
      have e3 : a 1 * v 1 = 0 := by simpa [pt, fourthMap, s0] using congrFun e 3
      have v1 : v 1 = 0 := by
        rcases nonzero na with z | z
        exacts [(mul_eq_zero.mp e1).resolve_left z, (mul_eq_zero.mp e3).resolve_left z]
      have v0 : v 0 ≠ 0 := (nonzero nv).resolve_right (not_not.mpr v1)
      refine ((C_inj one_ne nv).mpr ⟨v 0, v0, ?_⟩).symm
      ext i; fin_cases i <;> simp [v1]
    · rintro rfl
      refine ⟨isLine_C one_ne, fun i => ?_⟩
      fin_cases i
      · exact C_meets_R one_ne one_ne
      · exact C_meets_R ne_one one_ne
      · exact C_meets_R one_one one_ne
      · -- the common point `(1,0,2,0)`
        refine meets_iff.mpr ⟨pt ![1, 2] ![1, 0], ?_, ⟨_, rfl⟩, ![1, 0], ?_⟩
        · rw [Ne, pt_eq_zero, not_or]
          exact ⟨fun h => one_ne_zero (congrFun h 0), one_ne⟩
        · ext j; fin_cases j <;> simp [fourthMap, pt]

/-- `geo.classical-varieties.false-general.witness`. Over every algebraically closed field of
characteristic 0 the claim is false. Any four different lines of one family of the quadric have
infinitely many common transversals, and four explicit lines have exactly one. -/
theorem refuted (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ Claim K ∧
    (∃ a : Fin 4 → Fin 2 → K, (∀ i, a i ≠ 0) ∧ ∀ i j, i ≠ j → R (a i) ≠ R (a j)) ∧
    (∀ a : Fin 4 → Fin 2 → K, (∀ i, a i ≠ 0) → (∀ i j, i ≠ j → R (a i) ≠ R (a j)) →
      (∀ i, IsLine (R (a i))) ∧ (∀ i j, i ≠ j → ¬ Meets (R (a i)) (R (a j))) ∧
      (∀ v, v ≠ 0 → C v ∈ common fun i => R (a i)) ∧ (common fun i => R (a i)).Infinite) ∧
    (∀ i, IsLine (tangentLines (K := K) i)) ∧
    (∀ i j, i ≠ j → ¬ Meets (tangentLines (K := K) i) (tangentLines j)) ∧
    common (tangentLines (K := K)) = {C ![1, 0]} := by
  refine ⟨fun claim => ?_, four_parameters, infinitely_many, only_one⟩
  obtain ⟨a, ha, ne⟩ := four_parameters (K := K)
  obtain ⟨l, d, -, inf⟩ := infinitely_many a ha ne
  have := claim _ l d
  rw [inf.encard_eq] at this
  exact absurd this (by decide)

end Arche.Lessons.ClassicalVarieties.FalseGeneral
