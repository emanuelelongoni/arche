import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Core
import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Fill
import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Pieces

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Stages
open Set Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Core Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Fill Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Pieces

private lemma full (n m : ℕ) {t : ℝ} (lo : 1/3 ≤ t) (hi : t ≤ 3) :
    shadow (preCantorSet n) (preCantorSet m) t = Icc 0 (1+t) := by
  refine Subset.antisymm
    (bounds preCantorSet_subset_unitInterval preCantorSet_subset_unitInterval (by linarith)) ?_
  rw [← fill t lo hi]
  rintro z ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,mem_iInter.mp hx n,y,mem_iInter.mp hy m,rfl⟩

/-- Only the first factor is split, so the two stages may be unrelated. -/
private lemma count (n m k : ℕ) (t : ℝ) (lo : (1/3:ℝ)^(k+1) ≤ t) (hi : t < (1/3:ℝ)^k) :
    Pieces (shadow (preCantorSet n) (preCantorSet m) t) (2^min n k) := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) lo
  induction k generalizing n t with
  | zero =>
    norm_num at lo hi
    rw [full n m lo (by linarith), Nat.min_zero, pow_zero]
    exact one ht
  | succ k ih =>
    obtain ⟨hl,hu,hs⟩ := shrink lo hi
    cases n with
    | zero =>
      rw [preCantorSet_zero, first preCantorSet_subset_unitInterval
        (zero_mem_preCantorSet m) (endpoints m) ht (by linarith), Nat.zero_min, pow_zero]
      exact one ht
    | succ n =>
      change Pieces (shadow (splitSet (preCantorSet n)) (preCantorSet m) t) _
      rw [split_shadow, show min (n+1) (k+1) = min n k + 1 by omega, pow_succ']
      apply double (ih n _ hl hu (by positivity))
      intro z hz
      obtain ⟨a,b⟩ := bounds preCantorSet_subset_unitInterval preCantorSet_subset_unitInterval
        (by positivity : 0 ≤ 3*t) hz
      exact ⟨a,by linarith⟩

theorem certificate (n : ℕ) (t : ℝ) (_ht : 0 < t) :
    (∀ k : ℕ, (1/3:ℝ)^(k+1) ≤ t → t < (1/3:ℝ)^k →
      Pieces (shadow (preCantorSet n) (preCantorSet n) t) (2^min n k)) ∧
    (1/3 ≤ t → t ≤ 3 → shadow (preCantorSet n) (preCantorSet n) t = Icc 0 (1+t)) :=
  ⟨fun k => count n n k t, full n n⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Stages
