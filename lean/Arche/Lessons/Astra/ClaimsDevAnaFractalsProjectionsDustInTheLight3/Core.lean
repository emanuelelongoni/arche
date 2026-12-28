import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Core
open Set Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared 

lemma bounds {A B : Set ℝ} (ha : A ⊆ Icc 0 1) (hb : B ⊆ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : shadow A B t ⊆ Icc 0 (1+t) := by
  rintro z ⟨x,hx,y,hy,rfl⟩
  have a := ha hx
  have b := hb hy
  exact ⟨add_nonneg a.1 (mul_nonneg ht b.1),
    add_le_add a.2 (mul_le_of_le_one_right ht b.2)⟩

lemma one {t : ℝ} (ht : 0 < t) : Pieces (Icc 0 (1+t)) 1 := by
  refine ⟨fun _ => 0, fun _ => 1+t, fun _ => by linarith, ?_, ?_⟩
  · intro i j h
    exact (h (Subsingleton.elim i j)).elim
  · exact (iUnion_const (ι := Fin 1) _).symm

lemma split_shadow (A B : Set ℝ) (t : ℝ) :
    shadow (splitSet A) B t = splitSet (shadow A B (3*t)) := by
  ext z
  constructor
  · rintro ⟨x, (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩), b,hb,rfl⟩
    · exact Or.inl ⟨_, ⟨a,ha,b,hb,rfl⟩, by ring⟩
    · exact Or.inr ⟨_, ⟨a,ha,b,hb,rfl⟩, by ring⟩
  · rintro (⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩|⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩)
    · exact ⟨_,Or.inl ⟨a,ha,rfl⟩,b,hb,by ring⟩
    · exact ⟨_,Or.inr ⟨a,ha,rfl⟩,b,hb,by ring⟩

lemma shrink {k : ℕ} {t : ℝ} (lo : (1/3:ℝ)^(k+1+1) ≤ t) (hi : t < (1/3:ℝ)^(k+1)) :
    (1/3:ℝ)^(k+1) ≤ 3*t ∧ 3*t < (1/3:ℝ)^k ∧ 3*t < 1 := by
  rw [pow_succ] at lo
  rw [pow_succ] at hi
  have h : (1/3:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · linarith
  constructor <;> linarith

lemma first {B : Set ℝ} (hb : B ⊆ Icc 0 1) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) : shadow (Icc 0 1) B t = Icc 0 (1+t) := by
  refine Subset.antisymm (bounds Subset.rfl hb ht.le) ?_
  rintro z ⟨hz,hz'⟩
  rcases le_or_gt z 1 with h|h
  · exact ⟨z,⟨hz,h⟩,0,h0,by ring⟩
  · exact ⟨z-t,⟨by linarith,by linarith⟩,1,h1,by ring⟩

lemma endpoints (n : ℕ) : 1 ∈ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1,ih,by norm_num⟩

lemma swap (A : Set ℝ) {t : ℝ} (ht : 0 < t) :
    shadow A A t = (fun x => t*x) '' shadow A A t⁻¹ := by
  have e (x y : ℝ) : t*(y+t⁻¹*x) = x+t*y := by field_simp; ring
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,⟨b,hb,a,ha,rfl⟩,e a b⟩
  · rintro ⟨_,⟨b,hb,a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,e a b⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Core
