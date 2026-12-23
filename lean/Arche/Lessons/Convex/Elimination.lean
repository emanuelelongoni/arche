import Mathlib

open Matrix
namespace Arche.Lessons.Convex.Elimination

variable {I J : Type} [Fintype I] [Fintype J]

private lemma betweenBounds (L U : Set ℝ) (hl : L.Finite) (hu : U.Finite)
    (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  by_cases hn : L.Nonempty
  · exact ⟨sSup L, fun _ a => le_csSup hl.bddAbove a,
      fun u b => csSup_le hn fun l a => h l a u b⟩
  obtain ⟨t, ht⟩ := hu.bddBelow
  exact ⟨t, fun l a => (hn ⟨l,a⟩).elim, fun _ a => ht a⟩

-- S stores the original multipliers. Only coordinates in D can still occur.
private lemma reduceRows (A : Matrix I J ℝ) (b : I → ℝ) (D : Finset J)
    (S : Set (I → ℝ)) (fin : S.Finite)
    (ok : ∀ y ∈ S, 0 ≤ y ∧ ∀ j ∉ D, (Aᵀ *ᵥ y) j = 0)
    (bad : ¬ ∃ x, ∀ y ∈ S, x ⬝ᵥ (Aᵀ *ᵥ y) ≤ y ⬝ᵥ b) :
    ∃ y, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ y ⬝ᵥ b < 0 := by
  classical
  induction D using Finset.induction_on generalizing S with
  | empty =>
    push Not at bad
    obtain ⟨y, hy, h⟩ := bad 0
    exact ⟨y, (ok y hy).1, funext fun j => (ok y hy).2 j (by simp), by simpa using h⟩
  | @insert j D hj ih =>
    let a := fun y => (Aᵀ *ᵥ y) j
    let normRow := fun y => (if a y = 0 then 1 else |a y|⁻¹) • y
    let T := normRow '' S
    have ft := fin.image normRow
    have nt : ∀ y ∈ T, (0 ≤ y ∧ ∀ i ∉ insert j D, (Aᵀ *ᵥ y) i = 0) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨smul_nonneg (by split <;> positivity) (ok y hy).1,
        fun i hi => by simp only [normRow, mulVec_smul, Pi.smul_apply, smul_zero, (ok y hy).2 i hi]⟩
    let L := {y ∈ T | a y = -1}
    let U := {y ∈ T | a y = 1}
    let Z := {y ∈ T | a y = 0}
    have fl : L.Finite := ft.subset fun _ h => h.1
    have fu : U.Finite := ft.subset fun _ h => h.1
    have fz : Z.Finite := ft.subset fun _ h => h.1
    let R := Z ∪ Set.image2 (· + ·) L U
    have valid : ∀ y ∈ R, 0 ≤ y ∧ ∀ i ∉ D, (Aᵀ *ᵥ y) i = 0 := by
      rintro y (h | ⟨l, hl, u, hu, rfl⟩)
      · refine ⟨(nt y h.1).1, fun i hi => ?_⟩
        by_cases e : i = j
        · subst i; exact h.2
        exact (nt y h.1).2 i (by simp [e, hi])
      · refine ⟨add_nonneg (nt l hl.1).1 (nt u hu.1).1, fun i hi => ?_⟩
        rw [mulVec_add, Pi.add_apply]
        by_cases e : i = j
        · subst i
          change a l + a u = 0
          rw [hl.2, hu.2]; norm_num
        have k : i ∉ insert j D := by simp [e, hi]
        rw [(nt l hl.1).2 i k, (nt u hu.1).2 i k, add_zero]
    apply ih R (fz.union (fl.image2 _ fu)) valid
    rintro ⟨x, hx⟩
    let d := fun y => y ⬝ᵥ b - x ⬝ᵥ (Aᵀ *ᵥ y)
    have pair : ∀ l ∈ L, ∀ u ∈ U, -d l ≤ d u := by
      intro l hl u hu
      have h := hx (l+u) (.inr ⟨l,hl,u,hu,rfl⟩)
      rw [mulVec_add, dotProduct_add, add_dotProduct] at h
      unfold d
      linarith
    obtain ⟨t, low, high⟩ := betweenBounds _ _ (fl.image fun l => -d l) (fu.image d)
      (by rintro _ ⟨l,hl,rfl⟩ _ ⟨u,hu,rfl⟩; exact pair l hl u hu)
    apply bad
    refine ⟨x + Pi.single j t, fun y hy => ?_⟩
    rw [add_dotProduct, single_dotProduct]
    have mem : normRow y ∈ T := ⟨y,hy,rfl⟩
    rcases lt_trichotomy (a y) 0 with h|h|h
    · have eq : a (normRow y) = -1 := by
        simp only [normRow, ite_eq_right h.ne, abs_of_neg h, a, mulVec_smul, Pi.smul_apply, smul_eq_mul]
        change (-a y)⁻¹ * a y = -1
        rw [inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
      have k := low _ ⟨_, ⟨mem,eq⟩, rfl⟩
      simp only [d, normRow, ite_eq_right h.ne, abs_of_neg h, smul_dotProduct, mulVec_smul,
        dotProduct_smul, smul_eq_mul] at k
      have z := mul_le_mul_of_nonneg_left k (neg_pos.mpr h).le
      rw [mul_neg, mul_sub, mul_inv_cancel_left₀ (neg_pos.mpr h).ne', mul_inv_cancel_left₀ (neg_pos.mpr h).ne'] at z
      change _ + t * a y ≤ _
      linarith
    · have m : y ∈ T := by simpa [normRow,h] using mem
      change _ + t * a y ≤ _
      rw [h, mul_zero, add_zero]
      exact hx y (.inl ⟨m,h⟩)
    · have eq : a (normRow y) = 1 := by
        simp only [normRow, ite_eq_right h.ne', abs_of_pos h, a, mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ h.ne'
      have k := high _ ⟨_, ⟨mem,eq⟩, rfl⟩
      simp only [d, normRow, ite_eq_right h.ne', abs_of_pos h, smul_dotProduct, mulVec_smul,
        dotProduct_smul, smul_eq_mul] at k
      have z := mul_le_mul_of_nonneg_left k h.le
      field_simp at z
      change _ + t * a y ≤ _
      linarith

/-- geo.convex.infeasible.proof -/
theorem infeasible (A : Matrix I J ℝ) (b : I → ℝ) :
    (¬ ∃ x, A *ᵥ x ≤ b) ↔ ∃ y, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ y ⬝ᵥ b < 0 := by
  classical
  have exclude : ∀ y, 0 ≤ y → Aᵀ *ᵥ y = 0 → y ⬝ᵥ b < 0 → ¬ ∃ x, A *ᵥ x ≤ b := by
    rintro y hy e h ⟨x,hx⟩
    have k := dotProduct_le_dotProduct_of_nonneg_left hx hy
    rw [← dotProduct_transpose_mulVec, e, dotProduct_zero] at k
    exact h.not_ge k
  refine ⟨fun h => ?_, by rintro ⟨y,p,e,k⟩; exact exclude y p e k⟩
  apply reduceRows A b Finset.univ _ (Set.finite_range fun i : I => Pi.single i (1 : ℝ))
  · rintro _ ⟨i,rfl⟩
    exact ⟨fun j => by simp [Pi.single_apply]; split <;> norm_num, by simp⟩
  rintro ⟨x,hx⟩
  apply h
  exact ⟨x, fun i => by simpa only [dotProduct_transpose_mulVec, single_dotProduct, one_mul] using hx _ ⟨i,rfl⟩⟩

/-- geo.convex.farkas.proof-by-elimination -/
theorem farkas (A : Matrix I J ℝ) (b : I → ℝ) :
    (¬ ∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∃ y, 0 ≤ Aᵀ *ᵥ y ∧ y ⬝ᵥ b < 0 := by
  classical
  have exclude : (∃ y, 0 ≤ Aᵀ *ᵥ y ∧ y ⬝ᵥ b < 0) → ¬ ∃ x, 0 ≤ x ∧ A *ᵥ x = b := by
    rintro ⟨y,hy,k⟩ ⟨x,hx,e⟩
    rw [← e, ← dotProduct_transpose_mulVec] at k
    exact k.not_ge (dotProduct_nonneg_of_nonneg hx hy)
  refine ⟨fun h => ?_, exclude⟩
  let B : Matrix (I ⊕ I ⊕ J) J ℝ := Matrix.of
    (Sum.elim (fun i => A i) (Sum.elim (fun i => -A i) (fun j => -Pi.single j 1)))
  let d : I ⊕ I ⊕ J → ℝ := Sum.elim b (Sum.elim (-b) 0)
  have bad : ¬ ∃ x, B *ᵥ x ≤ d := by
    rintro ⟨x,hx⟩
    apply h
    refine ⟨x, fun j => ?_, funext fun i => le_antisymm (hx (.inl i)) ?_⟩
    · have k : (-Pi.single j (1 : ℝ)) ⬝ᵥ x ≤ 0 := hx (.inr (.inr j))
      simpa using k
    · have k : (-A i) ⬝ᵥ x ≤ -b i := hx (.inr (.inl i))
      simpa [mulVec] using k
  obtain ⟨w,hw,e,k⟩ := (infeasible B d).mp bad
  let p := fun i => w (.inl i)
  let q := fun i => w (.inr (.inl i))
  refine ⟨p-q, fun j => ?_, ?_⟩
  · have z := congrFun e j
    simp [B, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] at z
    rw [mulVec_sub, Pi.sub_apply]
    change 0 ≤ (∑ i, A i j * p i) - ∑ i, A i j * q i
    unfold p q
    linarith [show 0 ≤ w (.inr (.inr j)) from hw _]
  · rw [sub_dotProduct, sub_neg]
    simpa [d, Fintype.sum_sum_type, dotProduct, p, q] using k

end Arche.Lessons.Convex.Elimination
