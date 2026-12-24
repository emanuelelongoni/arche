import Mathlib
import Arche.Lessons.Games.OpenGames

namespace Arche.Lessons.Games.ClosedGames
open OpenGames
variable {A : Type*} [Nonempty A]

def add (a : A) (x : Play A) : Play A
  | 0 => a
  | n+1 => x n

def shift (a : A) (s : Strategy A) : Strategy A :=
  fun n u => s (n+1) (Fin.cons a u)

omit [Nonempty A] in
lemma transfer (a : A) (s : Strategy A) (x : Play A) (p : ℕ) (hp : p ≤ 1)
    (start : p = 0 → a = s 0 (hist (add a x) 0))
    (h : follows (shift a s) (1-p) 0 x) : follows s p 0 (add a x) := by
  intro k _ t
  cases k with
  | zero => exact start t.symm
  | succ k =>
    have e : hist (add a x) (k+1) = Fin.cons a (hist x k) := by
      funext i
      cases i using Fin.cases <;> simp [hist,add]
    rw [e]
    exact h k (by omega) (by omega)

/-- logic.games.closed-games.proof -/
theorem cert (W : Set (Play A))
    (closed : ∀ x ∉ W, ∃ n, ∀ y, hist y n = hist x n → y ∉ W) :
    (∃ s, ∀ x, follows s 0 0 x → x ∈ W) ∨
    (∃ s, ∀ x, follows s 1 0 x → x ∉ W) := by
  let V : Set (Play A) := {x | (fun n => x (n+1)) ∉ W}
  have op : ∀ x ∈ V, ∃ n, ∀ y, hist y n = hist x n → y ∈ V := by
    intro x h
    obtain ⟨n,w⟩ := closed (fun k => x (k+1)) h
    refine ⟨n+1, fun y e => w (fun k => y (k+1)) ?_⟩
    funext i
    exact congrFun e i.succ
  rcases OpenGames.cert V op with ⟨s,w⟩|⟨s,w⟩
  · let a := s 0 Fin.elim0
    right
    refine ⟨shift a s, fun x h => w (add a x) (transfer a s x 0 (by decide) ?_ h)⟩
    exact fun _ => congrArg (s 0) (Subsingleton.elim _ _)
  · let a := Classical.arbitrary A
    left
    exact ⟨shift a s, fun x h => by
      by_contra hn
      exact w (add a x) (transfer a s x 1 le_rfl (by simp) h) hn⟩

end Arche.Lessons.Games.ClosedGames
