import Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Shared

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Descending
open Shared Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric
open Equiv

lemma full (n m : ℕ) : run n m m = 1 := by
  rw [run,dite_eq_right (lt_irrefl _)]

lemma prepend (n m k : ℕ) (hk : k ≤ m) :
    run n (m+1) k = s n m * run n m k := by
  rw [peel (show k < m+1 by omega)]
  rcases hk.eq_or_lt with rfl | lt
  · rw [full,full,mul_one,one_mul]
  · rw [prepend n m (k+1) lt,mul_assoc,← peel lt]
termination_by m-k

lemma noletters {w : List ℕ} (h : Low 0 w) : w = [] := by
  cases w with
  | nil => rfl
  | cons i w => exact False.elim (Nat.not_lt_zero i (h i (by simp)))

lemma joined {m : ℕ} {u v : List ℕ} (hu : Low m u) (hv : Low m v) :
    Low m (u ++ v) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (hu j) (hv j)

/-- The groups are indexed by the number of generators. Keep the ambient
presentation fixed throughout the successive normalizations. -/
def normal (n : ℕ) : (m : ℕ) → Code m → W n
  | 0, _ => 1
  | m+1, z => normal n m z.1 * run n (m+1) z.2

def OnceAt (n : ℕ) : Prop :=
  ∀ {m : ℕ}, m < n → ∀ w : List ℕ, Low (m+1) w →
    (∃ u, Low m u ∧ val n w = val n u) ∨
    (∃ u v, Low m u ∧ Low m v ∧ val n w = val n u * s n m * val n v)

/-- N: put the sole last letter at the start of a descending run. -/
lemma suffix {n : ℕ} (once : OnceAt n) {m : ℕ} (hm : m < n)
    (w : List ℕ) (hw : Low (m+1) w) :
    ∃ u, Low m u ∧ ∃ k : Fin (m+2), val n w = val n u * run n (m+1) k := by
  induction m generalizing w with
  | zero =>
    rcases once hm w hw with ⟨u,hu,h⟩ | ⟨u,v,hu,hv,h⟩
    · exact ⟨u,hu,1,by simpa [full] using h⟩
    · refine ⟨u,hu,0,?_⟩
      rw [h,noletters hv,nil,mul_one,Fin.val_zero,prepend _ _ _ le_rfl,full,mul_one]
  | succ m ih =>
    rcases once hm w hw with ⟨u,hu,h⟩ | ⟨u,v,hu,hv,h⟩
    · exact ⟨u,hu,Fin.last _,by rw [Fin.val_last,full,mul_one,h]⟩
    obtain ⟨p,hp,k,eq⟩ := ih (by omega) v hv
    refine ⟨u ++ p,joined hu (fun i hi => Nat.lt_succ_of_lt (hp i hi)),k.castSucc,?_⟩
    rw [Fin.val_castSucc,prepend n (m+1) k.val (by omega),h,eq,app]
    simp only [mul_assoc]
    rw [← mul_assoc (s n (m+1)),Shared.commute hp hm,mul_assoc]

lemma forms {n : ℕ} (once : OnceAt n) {m : ℕ} (hm : m ≤ n)
    (w : List ℕ) (hw : Low m w) :
    ∃ z : Code m, normal n m z = val n w := by
  induction m generalizing w with
  | zero => exact ⟨(),by rw [noletters hw]; rfl⟩
  | succ m ih =>
    obtain ⟨u,hu,k,h⟩ := suffix once hm w hw
    obtain ⟨z,hz⟩ := ih (by omega) u hu
    exact ⟨(z,k),by change normal n m z * run n (m+1) k = _; rw [h,hz]⟩

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Descending
