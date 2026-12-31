import Arche.Lessons.Convex.Duality

open Matrix Set

namespace Arche.Lessons.Astra.ClaimsDevLinInequalitiesBestTwoOffers1.Programs

open Arche.Lessons.Convex.Duality
variable {I J : Type} [Fintype I] [Fintype J]

theorem m1 (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    {x : J → ℝ} {y : I → ℝ} (hx : x ∈ X A b) (hy : y ∈ Y A c) :
    let slack := (∀ j, x j * (Aᵀ *ᵥ y - c) j = 0) ∧ (∀ i, y i * (b - A *ᵥ x) i = 0)
    let optimal := IsGreatest ((c ⬝ᵥ ·) '' X A b) (c ⬝ᵥ x) ∧
      IsLeast ((b ⬝ᵥ ·) '' Y A c) (b ⬝ᵥ y)
    (c ⬝ᵥ x = b ⬝ᵥ y ↔ slack) ∧ (slack ↔ optimal) := by
  intro slack optimal
  have hn j : 0 ≤ x j * (Aᵀ *ᵥ y - c) j := mul_nonneg (hx.1 j) (sub_nonneg.mpr (hy.2 j))
  have hm i : 0 ≤ y i * (b - A *ᵥ x) i := mul_nonneg (hy.1 i) (sub_nonneg.mpr (hx.2 i))
  have gap : b ⬝ᵥ y - c ⬝ᵥ x = x ⬝ᵥ (Aᵀ *ᵥ y - c) + y ⬝ᵥ (b - A *ᵥ x) := by
    rw [dotProduct_sub, dotProduct_sub, dotProduct_transpose_mulVec A x y]
    rw [dotProduct_comm b y, dotProduct_comm x c]
    ring
  have iffSlack : c ⬝ᵥ x = b ⬝ᵥ y ↔ slack := by
    change _ ↔ (_ ∧ _)
    constructor
    · intro he
      have hzero : (∑ j, x j * (Aᵀ *ᵥ y - c) j) + ∑ i, y i * (b - A *ᵥ x) i = 0 := by
        rw [he, sub_self] at gap
        exact gap.symm
      have h1 : (∑ j, x j * (Aᵀ *ᵥ y - c) j) = 0 := by
        have hleft : 0 ≤ ∑ j, x j * (Aᵀ *ᵥ y - c) j := Finset.sum_nonneg (fun j _ => hn j)
        have hright : 0 ≤ ∑ i, y i * (b - A *ᵥ x) i := Finset.sum_nonneg (fun i _ => hm i)
        linarith
      have h2 : (∑ i, y i * (b - A *ᵥ x) i) = 0 := by linarith
      exact ⟨congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hn).mp h1),
        congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hm).mp h2)⟩
    · rintro ⟨h1,h2⟩
      have h := gap
      simp only [dotProduct, h1, h2, Finset.sum_const_zero, add_zero, sub_eq_zero] at h
      exact h.symm
  refine ⟨iffSlack, ?_⟩
  constructor
  · intro h
    have e := iffSlack.mpr h
    change _ ∧ _
    constructor
    · refine ⟨⟨x,hx,rfl⟩, ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rw [e]
      exact weak A b c hz hy
    · refine ⟨⟨y,hy,rfl⟩, ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rw [← e]
      exact weak A b c hx hz
  · intro h
    have h' : IsGreatest ((c ⬝ᵥ ·) '' X A b) (c ⬝ᵥ x) ∧
        IsLeast ((b ⬝ᵥ ·) '' Y A c) (b ⬝ᵥ y) := h
    obtain ⟨M, hM, hN⟩ := (duality A b c).2 ⟨x,hx⟩ h'.1.bddAbove
    exact iffSlack.mp ((h'.1.unique hM).trans (hN.unique h'.2))

theorem m3 (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) :
    (((X A b).Nonempty → False) → (Y A c).Nonempty → ¬ BddBelow ((b ⬝ᵥ ·) '' Y A c)) ∧
    (¬ BddAbove ((c ⬝ᵥ ·) '' X A b) → Y A c = ∅) ∧
    X (![![1, -1], ![-1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) ![-1, 0] = ∅ ∧
    Y (![![1, -1], ![-1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hX hY hb
    let B := -Aᵀ
    have ex : X B (-c) = Y A c := by
      ext y
      simp [B, X, Y, neg_mulVec]
    have ey : Y B (-b) = X A b := by
      ext x
      simp [B, X, Y, transpose_neg, neg_mulVec]
    obtain ⟨k,hk⟩ := hb
    have bound : BddAbove (((-b) ⬝ᵥ ·) '' X B (-c)) := by
      refine ⟨-k, ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      rw [ex] at hy
      change (-b) ⬝ᵥ y ≤ -k
      rw [neg_dotProduct]
      exact neg_le_neg (hk ⟨y,hy,rfl⟩)
    obtain ⟨_,_,h⟩ := (duality B (-c) (-b)).2 (ex.symm ▸ hY) bound
    obtain ⟨x,hx,_⟩ := h.1
    exact hX ⟨x, ey ▸ hx⟩
  · intro hu
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    apply hu
    exact ⟨b ⬝ᵥ y, by rintro _ ⟨x,hx,rfl⟩; exact weak A b c hx hy⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have ha := hx.2 (0 : Fin 2)
    have hb := hx.2 (1 : Fin 2)
    norm_num [mulVec, dotProduct, Fin.sum_univ_two] at ha hb
    linarith
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have ha := hy.2 (0 : Fin 2)
    have hb := hy.2 (1 : Fin 2)
    simp only [mulVec, dotProduct, Fin.sum_univ_two] at ha hb
    change (1 : ℝ) ≤ 1*y 0 + (-1)*y 1 at ha
    change (0 : ℝ) ≤ (-1)*y 0 + 1*y 1 at hb
    linarith

theorem m5 {m n : ℕ} (_hm : 1 ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (d : ℝ)
    (h : ∃ x, A *ᵥ x ≤ b) (bound : ∀ x, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ d) :
    ∃ y, 0 ≤ y ∧ Aᵀ *ᵥ y = c ∧ b ⬝ᵥ y ≤ d := by
  let B : Matrix (Fin m) (Fin n ⊕ Fin n) ℝ :=
    Matrix.of fun i => Sum.elim (A i) (fun j => -A i j)
  let C : Fin n ⊕ Fin n → ℝ := Sum.elim c (fun j => -c j)
  let diff (z : Fin n ⊕ Fin n → ℝ) (j : Fin n) := z (.inl j) - z (.inr j)
  have he (z) : B *ᵥ z = A *ᵥ diff z := by
    funext i
    simp [B, diff, mulVec, dotProduct, Fintype.sum_sum_type, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    ring
  have hc (z) : C ⬝ᵥ z = c ⬝ᵥ diff z := by
    simp [C, diff, dotProduct, Fintype.sum_sum_type, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    ring
  obtain ⟨x,hx⟩ := h
  let z : Fin n ⊕ Fin n → ℝ := Sum.elim (fun j => max (x j) 0) (fun j => max (-x j) 0)
  have dz : diff z = x := by
    funext j
    by_cases hj : 0 ≤ x j
    · simp [diff, z, max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]
    · have hneg := le_of_lt (lt_of_not_ge hj)
      simp [diff, z, max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg)]
  have feas : z ∈ X B b := by
    refine ⟨?_, by rw [he, dz]; exact hx⟩
    rintro (j | j) <;> exact le_max_right _ _
  have hb : ∀ w ∈ X B b, C ⬝ᵥ w ≤ d := by
    intro w hw
    rw [hc]
    exact bound _ (by rw [← he]; exact hw.2)
  obtain ⟨M,hM,hN⟩ := (duality B b C).2 ⟨z,feas⟩
    ⟨d, by rintro _ ⟨w,hw,rfl⟩; exact hb w hw⟩
  obtain ⟨y,hy,hyM⟩ := hN.1
  obtain ⟨w,hw,hwM⟩ := hM.1
  refine ⟨y,hy.1, ?_, hyM.trans_le (hwM ▸ hb w hw)⟩
  funext j
  have h₁ := hy.2 (.inl j)
  have h₂ := hy.2 (.inr j)
  change c j ≤ (Bᵀ *ᵥ y) (.inl j) at h₁
  change -c j ≤ (Bᵀ *ᵥ y) (.inr j) at h₂
  have h₃ : (Bᵀ *ᵥ y) (.inr j) = - (Aᵀ *ᵥ y) j := by
    simp [B, mulVec, dotProduct, transpose_apply, Finset.sum_neg_distrib]
  exact le_antisymm (by linarith) h₁

end Arche.Lessons.Astra.ClaimsDevLinInequalitiesBestTwoOffers1.Programs
