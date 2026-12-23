import Mathlib

namespace Arche.Lessons.Games.OpenGames

variable {A : Type*}
abbrev Play (A : Type*) := ℕ → A
abbrev Strategy (A : Type*) := ∀ n : ℕ, (Fin n → A) → A

def hist (x : Play A) (n : ℕ) : Fin n → A := fun i => x i.val

def follows (s : Strategy A) (p n : ℕ) (x : Play A) :=
  ∀ k ≥ n, k%2 = p → x k = s k (hist x k)

variable (W : Set (Play A))

def lost (n : ℕ) (u : Fin n → A) :=
  ∃ s : Strategy A, ∀ x, hist x n = u → follows s 0 n x → x ∈ W

lemma extend {n : ℕ} {x y : Play A} (e : hist x n = hist y n)
    (a : x n = y n) : hist x (n+1) = hist y (n+1) := by
  ext i
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with h|h
  · simpa [hist,h] using (show x i.val = y i.val by rw [h,a])
  · exact congrFun e ⟨_,h⟩

lemma first (n : ℕ) (turn : n%2 = 0) (x : Play A)
    (safe : ¬ lost W n (hist x n)) : ¬ lost W (n+1) (hist x (n+1)) := by
  rintro ⟨s,w⟩
  apply safe
  refine ⟨fun k u => if k = n then x n else s k u, ?_⟩
  intro y e h
  apply w y (extend e (by simpa using h n le_rfl turn))
  intro k hk t
  simpa [show k ≠ n by omega] using h k (by omega) t

variable [Nonempty A]

lemma second (n : ℕ) (turn : n%2 = 1) (u : Fin n → A)
    (safe : ¬ lost W n u) :
    ∃ a : A, ∀ x : Play A, hist x n = u → x n = a →
      ¬ lost W (n+1) (hist x (n+1)) := by
  classical
  by_contra! h
  unfold lost at h
  choose y hy ey s w using h
  apply safe
  refine ⟨fun k v => if t : n < k then s (v ⟨n,t⟩) k v else Classical.arbitrary A,?_⟩
  intro x e f
  apply w (x n) x (extend (e.trans (hy _).symm) (ey _).symm)
  intro k hk t
  simpa [show n < k by omega,hist] using f k (by omega) t

lemma policy : ∃ s : Strategy A, ∀ n (x : Play A), n%2 = 1 →
    ¬ lost W n (hist x n) → x n = s n (hist x n) →
    ¬ lost W (n+1) (hist x (n+1)) := by
  classical
  have aux (n : ℕ) (u : Fin n → A) :
      ∃ a : A, n%2 = 1 → ¬ lost W n u →
        ∀ x : Play A, hist x n = u → x n = a → ¬ lost W (n+1) (hist x (n+1)) := by
    by_cases h : n%2 = 1 ∧ ¬ lost W n u
    · obtain ⟨a,p⟩ := second W n h.1 u h.2
      exact ⟨a,fun _ _ => p⟩
    · exact ⟨Classical.arbitrary A,fun t e => (h ⟨t,e⟩).elim⟩
  choose s hs using aux
  exact ⟨s,fun n x t e => hs n _ t e x rfl⟩

/-- comb.games.open-games.proof -/
theorem cert (op : ∀ x ∈ W, ∃ n, ∀ y, hist y n = hist x n → y ∈ W) :
    (∃ s, ∀ x, follows s 0 0 x → x ∈ W) ∨
    (∃ s, ∀ x, follows s 1 0 x → x ∉ W) := by
  by_cases h : ∃ s, ∀ x, follows s 0 0 x → x ∈ W
  · exact .inl h
  obtain ⟨s,p⟩ := policy W
  right
  refine ⟨s,?_⟩
  intro x f mem
  have safe (n : ℕ) : ¬ lost W n (hist x n) := by
    induction n with
    | zero =>
      rintro ⟨t,w⟩
      exact h ⟨t,fun y => w y (Subsingleton.elim _ _)⟩
    | succ n ih =>
      by_cases t : n%2 = 0
      · exact first W n t x ih
      · exact p n x (by omega) ih (f n (by omega) (by omega))
  obtain ⟨n,w⟩ := op x mem
  exact safe n ⟨s,fun y e _ => w y e⟩

end Arche.Lessons.Games.OpenGames
