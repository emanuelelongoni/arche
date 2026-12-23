import Mathlib

open Matrix Finset SimpleGraph
noncomputable section
namespace Arche.Lessons.Positive.Balance
variable {V : Type} [Fintype V]

/-- lin.positive.detailed-balance.proof -/
theorem detailed (P : Matrix V V ℝ) (_hp : ∀ i j, 0 ≤ P i j)
    (rows : ∀ i, ∑ j, P i j = 1) (p : V → ℝ)
    (_hn : ∀ i, 0 ≤ p i) (_hs : ∑ i, p i = 1)
    (balance : ∀ i j, p i * P i j = p j * P j i) : p ᵥ* P = p := by
  funext y
  change ∑ x, p x * P x y = p y
  simp_rw [fun x => balance x y]
  rw [← mul_sum, rows, mul_one]

variable [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

def transition : Matrix V V ℝ :=
  of fun x y => if G.Adj x y then 1 / (G.degree x : ℝ) else 0

def share (x : V) : ℝ := G.degree x / (2 * (G.edgeFinset.card : ℝ))

omit [Fintype V] [Nonempty V] [DecidableRel G.Adj] in
private lemma propagate (h : V → ℝ) (M : ℝ)
    (step : ∀ x y, G.Adj x y → h x = M → h y = M)
    {x y : V} (w : G.Walk x y) : h x = M → h y = M := by
  induction w with
  | nil => exact id
  | cons a _ ih => exact fun hx => ih (step _ _ a hx)

/-- lin.positive.graph-walk.proof -/
theorem graphWalk (hd : ∀ x, 0 < G.degree x) :
    (∀ x, 0 ≤ share G x) ∧ (∑ x, share G x = 1) ∧
    share G ᵥ* transition G = share G ∧
    (G.Connected → ∀ μ : V → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
      μ ᵥ* transition G = μ → μ = share G) := by
  have pos (x : V) : 0 < (G.degree x : ℝ) := by exact_mod_cast hd x
  have total : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have et : 0 < 2 * (G.edgeFinset.card : ℝ) := by
    rw [← total]
    exact sum_pos (fun i _ => pos i) univ_nonempty
  have hn (x : V) : 0 ≤ share G x := div_nonneg (pos x).le et.le
  have hs : ∑ x, share G x = 1 := by
    unfold share
    rw [← sum_div, total, div_self et.ne']
  refine ⟨hn,hs,?_,?_⟩
  · apply detailed _ _ _ _ hn hs
    · intro x y
      by_cases a : G.Adj x y
      · simp only [share, transition, of_apply, ite_eq_left a, ite_eq_left a.symm]
        have := pos x
        have := pos y
        field_simp
      · simp [transition, a, mt Adj.symm a]
    · intro x y
      simp only [transition, of_apply]
      split <;> positivity
    · intro x
      simp only [transition, of_apply, ← sum_filter, ← neighborFinset_eq_filter,
        sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      field_simp [(pos x).ne']
  intro conn μ _ hμ stat
  let h (x : V) := μ x / (G.degree x : ℝ)
  have recover (x : V) : G.degree x * h x = μ x := mul_div_cancel₀ _ (pos x).ne'
  have avg (y : V) : G.degree y * h y = ∑ x ∈ G.neighborFinset y, h x := by
    rw [recover, neighborFinset_eq_filter, sum_filter, ← congrFun stat y]
    change ∑ x, μ x * transition G x y = _
    apply sum_congr rfl
    intro x _
    by_cases a : G.Adj x y
    · simp [transition, a, a.symm, h, div_eq_mul_inv]
    · simp [transition, a, mt Adj.symm a]
  obtain ⟨m,_,hm⟩ := exists_max_image univ h univ_nonempty
  have step (x y : V) (a : G.Adj x y) (hx : h x = h m) : h y = h m := by
    have eq : ∑ i ∈ G.neighborFinset x, h i = ∑ _i ∈ G.neighborFinset x, h m := by
      rw [← avg, hx, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    exact (sum_eq_sum_iff_of_le (fun i _ => hm i (mem_univ i))).mp eq y
      (by simpa [neighborFinset_eq_filter] using a)
  have constant (x : V) : h x = h m :=
    propagate G h _ step (conn.preconnected m x).some rfl
  have norm : (2 * (G.edgeFinset.card : ℝ)) * h m = 1 := by
    rw [← total, sum_mul, ← hμ]
    exact sum_congr rfl fun x _ => by rw [← constant x, recover]
  funext x
  rw [← recover, constant, share, ← mul_one_div, ← eq_div_of_mul_eq et.ne' (mul_comm _ _ |>.trans norm)]

end Arche.Lessons.Positive.Balance
