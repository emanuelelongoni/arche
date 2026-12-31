import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Fill
open Set Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared

private lemma digits (t z : ℝ) (lo : 1/3 ≤ t) (hi : t ≤ 3) (hz : z ∈ Icc 0 (1+t)) :
    ∃ a b : ℝ, (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧
      3*z - a - t*b ∈ Icc 0 (1+t) := by
  obtain ⟨hl, hu⟩ := hz
  by_cases h : 3*z ≤ 1+t
  · exact ⟨0, 0, .inl rfl, .inl rfl, by constructor <;> linarith⟩
  by_cases k : 2+2*t ≤ 3*z
  · exact ⟨2, 2, .inr rfl, .inr rfl, by constructor <;> linarith⟩
  rcases le_total t 1 with ht | ht
  · by_cases s : 3*z ≤ 1+3*t
    · exact ⟨0, 2, .inl rfl, .inr rfl, by constructor <;> linarith⟩
    · exact ⟨2, 0, .inr rfl, .inl rfl, by constructor <;> linarith⟩
  · by_cases s : 3*z ≤ 3+t
    · exact ⟨2, 0, .inr rfl, .inl rfl, by constructor <;> linarith⟩
    · exact ⟨0, 2, .inl rfl, .inr rfl, by constructor <;> linarith⟩

private lemma step {a y : ℝ} {n : ℕ} (ha : a = 0 ∨ a = 2) (hy : y ∈ preCantorSet n) :
    (a+y)/3 ∈ preCantorSet (n+1) := by
  rw [preCantorSet_succ]
  rcases ha with rfl | rfl
  · exact Or.inl ⟨y, hy, by simp⟩
  · exact Or.inr ⟨y, hy, rfl⟩

private lemma approximate (t : ℝ) (lo : 1/3 ≤ t) (hi : t ≤ 3) (n : ℕ) (z : ℝ)
    (hz : z ∈ Icc 0 (1+t)) : ∃ y ∈ preCantorSet n, z-t*y ∈ preCantorSet n := by
  induction n generalizing z with
  | zero =>
    obtain ⟨hl, hu⟩ := hz
    rw [preCantorSet_zero]
    by_cases h : z ≤ 1
    · exact ⟨0, by constructor <;> norm_num, by constructor <;> linarith⟩
    have ht : 0 < t := by linarith
    refine ⟨(z-1)/t, ⟨div_nonneg (by linarith) ht.le, (div_le_iff₀ ht).mpr (by linarith)⟩, ?_⟩
    rw [mul_div_cancel₀ _ ht.ne']
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := digits t z lo hi hz
    obtain ⟨y,hy,hx⟩ := ih _ h
    refine ⟨_, step hb hy, ?_⟩
    convert step ha hx using 1
    ring

theorem fill (t : ℝ) (lo : 1/3 ≤ t) (hi : t ≤ 3) :
    shadow cantorSet cantorSet t = Icc 0 (1+t) := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨xl,xu⟩ := cantorSet_subset_unitInterval hx
    obtain ⟨yl,yu⟩ := cantorSet_subset_unitInterval hy
    have ht : 0 ≤ t := by linarith
    exact ⟨add_nonneg xl (mul_nonneg ht yl), add_le_add xu (mul_le_of_le_one_right ht yu)⟩
  · intro hz
    let S (n : ℕ) := preCantorSet n ∩ (fun y => z-t*y) ⁻¹' preCantorSet n
    have cl (n : ℕ) : IsClosed (S n) :=
      (isClosed_preCantorSet n).inter ((isClosed_preCantorSet n).preimage (by fun_prop))
    have co : IsCompact (S 0) := isCompact_Icc.of_isClosed_subset (cl 0)
      (show S 0 ⊆ Icc (0:ℝ) 1 from fun _ h => h.1)
    have de (n : ℕ) : S (n+1) ⊆ S n := fun _ h =>
      ⟨preCantorSet_antitone (Nat.le_succ n) h.1, preCantorSet_antitone (Nat.le_succ n) h.2⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S de (fun n => approximate t lo hi n z hz) co cl
    exact ⟨z-t*y, mem_iInter.mpr fun n => (mem_iInter.mp hy n).2,
      y, mem_iInter.mpr fun n => (mem_iInter.mp hy n).1, by ring⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Fill
