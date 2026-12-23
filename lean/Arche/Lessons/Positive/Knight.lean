import Mathlib
import Arche.Lessons.Positive.Balance

open Matrix Finset SimpleGraph Arche.Lessons.Positive.Balance
noncomputable section
namespace Arche.Lessons.Positive.Knight
abbrev Axis := Fin 8
abbrev Square := Axis × Axis

def jump (n : ℕ) (i j : Axis) := i.val + n = j.val ∨ j.val + n = i.val
instance (n : ℕ) (i j : Axis) : Decidable (jump n i j) := by unfold jump; infer_instance

def board : SimpleGraph Square where
  Adj x y := (jump 1 x.1 y.1 ∧ jump 2 x.2 y.2) ∨ (jump 2 x.1 y.1 ∧ jump 1 x.2 y.2)
  symm := by constructor; intros; unfold jump at *; tauto
  loopless := by constructor; intro x; unfold jump; omega

instance : DecidableRel board.Adj := by
  intro x y
  change Decidable ((_ ∧ _) ∨ (_ ∧ _))
  infer_instance

-- A tree rooted at the lower left corner, with a decreasing distance at each move.
def depth (x : Square) : ℕ :=
  (![![0,3,2,3,2,3,4,5],
    ![3,4,1,2,3,4,3,4],
    ![2,1,4,3,2,3,4,5],
    ![3,2,3,2,3,4,3,4],
    ![2,3,2,3,4,3,4,5],
    ![3,4,3,4,3,4,5,4],
    ![4,3,4,3,4,5,4,5],
    ![5,4,5,4,5,4,5,6]] : Axis → Axis → ℕ) x.1 x.2

def parent (x : Square) : Square :=
  (![![(0,0),(2,0),(2,1),(2,4),(1,2),(2,4),(2,5),(1,5)],
    ![(3,1),(2,3),(0,0),(2,1),(3,3),(2,3),(0,4),(2,5)],
    ![(1,2),(0,0),(0,1),(0,4),(1,2),(0,4),(0,5),(3,5)],
    ![(4,2),(1,2),(2,0),(1,2),(1,3),(1,6),(2,4),(1,6)],
    ![(2,1),(2,0),(2,1),(2,4),(2,3),(2,4),(2,5),(3,5)],
    ![(3,1),(3,2),(3,1),(3,2),(3,3),(3,6),(3,5),(3,6)],
    ![(4,1),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6)],
    ![(5,1),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6)]] : Axis → Axis → Square) x.1 x.2

lemma connected : board.Connected := by
  have check : ∀ i j : Axis, (i,j) = ((0,0) : Square) ∨
      (board.Adj (i,j) (parent (i,j)) ∧ depth (parent (i,j)) < depth (i,j)) := by
    decide +kernel
  have path (x : Square) : board.Reachable x (0,0) := by
    induction x using WellFounded.induction (measure depth).wf with
    | h x ih =>
      rcases check x.1 x.2 with he | ⟨ha,lt⟩
      · exact (show x = (0,0) from he) ▸ Reachable.rfl
      · exact ha.reachable.trans (ih (parent x) lt)
  exact ⟨fun x y => (path x).trans (path y).symm⟩

def ways (n : ℕ) (i : Axis) : ℕ := ∑ j : Axis, if jump n i j then 1 else 0

lemma degree (x : Square) : board.degree x =
    ways 1 x.1 * ways 2 x.2 + ways 2 x.1 * ways 1 x.2 := by
  have indicator (i j : Axis) :
      (if board.Adj x (i,j) then 1 else 0 : ℕ) =
      (if jump 1 x.1 i then 1 else 0) * (if jump 2 x.2 j then 1 else 0) +
      (if jump 2 x.1 i then 1 else 0) * (if jump 1 x.2 j then 1 else 0) := by
    simp only [board]
    grind [jump]
  have eq := board.degree_eq_sum_if_adj (R := ℕ) x
  rw [Nat.cast_id, Fintype.sum_prod_type] at eq
  rw [eq]
  simp only [indicator, sum_add_distrib, ← mul_sum, ← sum_mul, ways]

-- Count each sign separately. Reversing the ordered pair gives the other sign.
def forward (n : ℕ) : ℕ := ∑ i : Axis, ∑ j : Axis, if i.val + n = j.val then 1 else 0

lemma both (n : ℕ) (hn : 0 < n) : ∑ i, ways n i = 2 * forward n := by
  have splitJump (i j : Axis) : (if jump n i j then 1 else 0 : ℕ) =
      (if i.val + n = j.val then 1 else 0) + (if j.val + n = i.val then 1 else 0) := by
    unfold jump
    split_ifs <;> omega
  simp only [ways, splitJump, sum_add_distrib, two_mul, forward]
  congr 1
  exact sum_comm

def corner (x : Square) := (x.1 = 0 ∨ x.1 = 7) ∧ (x.2 = 0 ∨ x.2 = 7)
def prob (x : Square) : ℝ := board.degree x / (336 : ℝ)

/-- x.lin.positive.knight.solution -/
theorem knight :
    (∀ x, 0 ≤ prob x) ∧ (∑ x, prob x = 1) ∧ prob ᵥ* transition board = prob ∧
    (∀ μ : Square → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
      μ ᵥ* transition board = μ → μ = prob) ∧
    (∑ x, board.degree x = 336) ∧ (∀ x, corner x → prob x = 1/168) := by
  obtain ⟨hn,hs,hp,hu⟩ := graphWalk board (fun v => connected.preconnected.degree_pos_of_nontrivial v)
  have unique := hu connected
  have counts : forward 1 = 7 ∧ forward 2 = 6 := by decide +kernel
  have total : ∑ x, board.degree x = 336 := by
    rw [Fintype.sum_prod_type]
    simp only [degree, sum_add_distrib, ← mul_sum, ← sum_mul, both 1 (by decide),
      both 2 (by decide), counts.1, counts.2]
    rfl
  have edges : 2 * (board.edgeFinset.card : ℝ) = 336 := by
    exact_mod_cast board.sum_degrees_eq_twice_card_edges.symm.trans total
  have law : share board = prob := by ext x; simp [share, edges, prob]
  rw [law] at hn hs hp unique
  refine ⟨hn,hs,hp,unique,total,?_⟩
  have ends : ways 1 0 = 1 ∧ ways 1 7 = 1 ∧ ways 2 0 = 1 ∧ ways 2 7 = 1 := by decide +kernel
  rintro ⟨i,j⟩ ⟨hi,hj⟩
  change i = 0 ∨ i = 7 at hi
  change j = 0 ∨ j = 7 at hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [prob, degree, ends.1, ends.2.1, ends.2.2.1, ends.2.2.2]

end Arche.Lessons.Positive.Knight
