import Mathlib
import Arche.Lessons.Convex.Elimination

open Matrix
namespace Arche.Lessons.Convex.Duality
variable {I J : Type} [Fintype I] [Fintype J]

-- Append the sign constraints and a single bound on the objective.
private lemma boundRows (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (M : ℝ)
    (h : ¬ ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ c ⬝ᵥ x ≤ M) :
    ∃ y : I → ℝ, ∃ t : ℝ, 0 ≤ y ∧ 0 ≤ t ∧
      0 ≤ Aᵀ *ᵥ y + t • c ∧ y ⬝ᵥ b + t*M < 0 := by
  classical
  let B : Matrix (I ⊕ J ⊕ Unit) J ℝ := Matrix.of
    (Sum.elim (fun i => A i) (Sum.elim (fun j => -Pi.single j 1) (fun _ => c)))
  let d : I ⊕ J ⊕ Unit → ℝ := Sum.elim b (Sum.elim 0 (fun _ => M))
  have bad : ¬ ∃ x, B *ᵥ x ≤ d := by
    rintro ⟨x,hx⟩
    apply h
    refine ⟨x, fun j => ?_, fun i => hx (.inl i), hx (.inr (.inr ()))⟩
    have k : (-Pi.single j (1 : ℝ)) ⬝ᵥ x ≤ 0 := hx (.inr (.inl j))
    simpa using k
  obtain ⟨w,hw,e,k⟩ := (Elimination.infeasible B d).mp bad
  refine ⟨fun i => w (.inl i), w (.inr (.inr ())), fun i => hw _, hw _, fun j => ?_, ?_⟩
  · have z := congrFun e j
    simp [B, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] at z
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      transpose_apply]
    linarith [show 0 ≤ w (.inr (.inl j)) from hw _]
  · simpa [d, Fintype.sum_sum_type, dotProduct] using k

def X (A : Matrix I J ℝ) (b : I → ℝ) := {x | 0 ≤ x ∧ A *ᵥ x ≤ b}
def Y (A : Matrix I J ℝ) (c : J → ℝ) := {y | 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y}

lemma weak (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    {x y} (hx : x ∈ X A b) (hy : y ∈ Y A c) : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  calc
    _ ≤ (Aᵀ *ᵥ y) ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hy.2 hx.1
    _ = y ⬝ᵥ (A *ᵥ x) := by rw [dotProduct_comm, dotProduct_transpose_mulVec]
    _ ≤ y ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx.2 hy.1
    _ = _ := dotProduct_comm _ _

/-- geo.convex.duality.proof -/
theorem duality (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) :
    (∀ x ∈ X A b, ∀ y ∈ Y A c, c ⬝ᵥ x ≤ b ⬝ᵥ y) ∧
    ((X A b).Nonempty → BddAbove ((c ⬝ᵥ ·) '' X A b) →
      ∃ M, IsGreatest ((c ⬝ᵥ ·) '' X A b) M ∧ IsLeast ((b ⬝ᵥ ·) '' Y A c) M) := by
  refine ⟨fun _ hx _ hy => weak A b c hx hy, fun hn hb => ?_⟩
  let M := sSup ((c ⬝ᵥ ·) '' X A b)
  have upper : ∀ x ∈ X A b, c ⬝ᵥ x ≤ M := fun x hx => le_csSup hb ⟨x,hx,rfl⟩
  have lower : ∀ y ∈ Y A c, M ≤ b ⬝ᵥ y := by
    intro y hy
    apply csSup_le (hn.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact weak A b c hx hy
  obtain ⟨x₀,h₀⟩ := hn
  have least : IsLeast ((b ⬝ᵥ ·) '' Y A c) M := by
    have sol : ∃ y, 0 ≤ y ∧ (-Aᵀ) *ᵥ y ≤ -c ∧ b ⬝ᵥ y ≤ M := by
      by_contra h
      obtain ⟨x,t,hx,ht,e,k⟩ := boundRows (-Aᵀ) (-c) b M h
      rw [transpose_neg, transpose_transpose, neg_mulVec, add_comm, ← sub_eq_add_neg, sub_nonneg] at e
      rw [dotProduct_neg, dotProduct_comm x c] at k
      rcases ht.eq_or_lt with rfl|hp
      · simp at e k
        obtain ⟨r,hr'⟩ := exists_gt (max 0 ((M - c ⬝ᵥ x₀) / (c ⬝ᵥ x)))
        obtain ⟨hr,hh⟩ := max_lt_iff.mp hr'
        have big := (div_lt_iff₀ k).mp hh
        have feas : x₀ + r • x ∈ X A b := by
          refine ⟨add_nonneg h₀.1 (smul_nonneg hr.le hx), ?_⟩
          rw [mulVec_add, mulVec_smul]
          exact add_le_of_le_of_nonpos h₀.2 (smul_nonpos_of_nonneg_of_nonpos hr.le e)
        have u := upper _ feas
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at u
        linarith
      · have feas : t⁻¹ • x ∈ X A b := by
          refine ⟨smul_nonneg (by positivity) hx, ?_⟩
          rw [mulVec_smul]
          exact (smul_le_smul_of_nonneg_left e (inv_pos.mpr hp).le).trans_eq
            (inv_smul_smul₀ hp.ne' b)
        have u := upper _ feas
        rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hp] at u
        linarith
    obtain ⟨y,hy,e,k⟩ := sol
    rw [neg_mulVec, neg_le_neg_iff] at e
    exact ⟨⟨y,⟨hy,e⟩,le_antisymm k (lower y ⟨hy,e⟩)⟩,
      by rintro _ ⟨z,hz,rfl⟩; exact lower z hz⟩
  have greatest : IsGreatest ((c ⬝ᵥ ·) '' X A b) M := by
    have sol : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ (-c) ⬝ᵥ x ≤ -M := by
      by_contra h
      obtain ⟨y,t,hy,ht,e,k⟩ := boundRows A b (-c) (-M) h
      rw [smul_neg, ← sub_eq_add_neg, sub_nonneg] at e
      rw [dotProduct_comm y b, mul_neg] at k
      rcases ht.eq_or_lt with rfl|hp
      · simp at e k
        have z := weak A b 0 h₀ (show y ∈ Y A 0 from ⟨hy,e⟩)
        rw [zero_dotProduct] at z
        exact k.not_ge z
      · have feas : t⁻¹ • y ∈ Y A c := by
          refine ⟨smul_nonneg (by positivity) hy, ?_⟩
          rw [mulVec_smul]
          exact (inv_smul_smul₀ hp.ne' c).symm.trans_le
            (smul_le_smul_of_nonneg_left e (inv_pos.mpr hp).le)
        have u := lower _ feas
        rw [dotProduct_smul, smul_eq_mul, le_inv_mul_iff₀ hp] at u
        linarith
    obtain ⟨x,hx,e,k⟩ := sol
    rw [neg_dotProduct, neg_le_neg_iff] at k
    exact ⟨⟨x,⟨hx,e⟩,le_antisymm (upper x ⟨hx,e⟩) k⟩,
      by rintro _ ⟨z,hz,rfl⟩; exact upper z hz⟩
  exact ⟨M,greatest,least⟩

end Arche.Lessons.Convex.Duality
