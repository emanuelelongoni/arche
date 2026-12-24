import Arche.Lessons.NetworkFlows.Network

/-!
# When is a flow cheapest? (comb.flows.min-cost.proof)

A free step carries its kind: `true` raises `f x y`, `false` lowers `f y x`.
-/

namespace Arche.Lessons.NetworkFlows.MinCost
open Finset
open Arche.Lessons.Matchings.Flow (net Bounds)
open Arche.Lessons.NetworkFlows.Network (Capacity)

variable {V : Type*}

/-- A free step of the given kind from `x` to `y`. -/
def Free (c f : V → V → ℝ) : Bool → V → V → Prop
  | true, x, y => f x y < c x y
  | false, x, y => 0 < f y x

/-- The cost of a free step of the given kind from `x` to `y`. -/
def price (a : V → V → ℝ) : Bool → V → V → ℝ
  | true, x, y => a x y
  | false, x, y => -a y x

/-- The points `x 0, …, x k = x 0` and the kinds of the steps of a free cycle. -/
def FreeCycle (c f : V → V → ℝ) (k : ℕ) (x : ℕ → V) (κ : ℕ → Bool) :=
  2 ≤ k ∧ x k = x 0 ∧ Set.InjOn x (Set.Icc 1 k) ∧ ∀ i < k, Free c f (κ i) (x i) (x (i + 1))

/-- The sum of the costs of the first `k` steps. -/
def wayCost (a : V → V → ℝ) (k : ℕ) (x : ℕ → V) (κ : ℕ → Bool) :=
  ∑ i ∈ range k, price a (κ i) (x i) (x (i + 1))

/-- A way to `y` with `n` steps: different points and free steps. -/
def Way (c f : V → V → ℝ) (y : V) (n : ℕ) (x : ℕ → V) (κ : ℕ → Bool) :=
  x n = y ∧ Set.InjOn x (Set.Iic n) ∧ ∀ i < n, Free c f (κ i) (x i) (x (i + 1))

variable {a c f : V → V → ℝ}

section Cycle
variable {k : ℕ} {x : ℕ → V} {κ : ℕ → Bool}

/-- The pair of points whose value the step `i` changes. -/
def pair (x : ℕ → V) (κ : ℕ → Bool) (i : ℕ) : V × V :=
  if κ i then (x i, x (i + 1)) else (x (i + 1), x i)

/-- The direction of the change. -/
def sign (κ : ℕ → Bool) (i : ℕ) : ℝ := if κ i then 1 else -1

/-- The steps of a cycle with a negative cost belong to different pairs. -/
lemma pair_inj (h : FreeCycle c f k x κ) (neg : wayCost a k x κ < 0) {i j : ℕ} (hi : i < k)
    (hj : j < k) (e : pair x κ i = pair x κ j) : i = j := by
  obtain ⟨-, close, inj, -⟩ := h
  have lt : ∀ i j, i < j → j < k → pair x κ i ≠ pair x κ j := by
    intro i j hij hj e
    have straight : x (i + 1) ≠ x (j + 1) := fun e => by
      have := inj (show i + 1 ∈ Set.Icc 1 k by simp; omega)
        (show j + 1 ∈ Set.Icc 1 k by simp; omega) e
      omega
    have crossed : x i = x (j + 1) → x (i + 1) = x j → k = 2 ∧ i = 0 ∧ j = 1 := by
      intro e1 e2
      have := inj (show i + 1 ∈ Set.Icc 1 k by simp; omega)
        (show j ∈ Set.Icc 1 k by simp; omega) e2
      rcases Nat.eq_zero_or_pos i with rfl | p
      · have := inj (show k ∈ Set.Icc 1 k by simp; omega)
          (show j + 1 ∈ Set.Icc 1 k by simp; omega) (close.trans e1)
        omega
      · have := inj (show i ∈ Set.Icc 1 k by simp; omega)
          (show j + 1 ∈ Set.Icc 1 k by simp; omega) e1
        omega
    unfold pair at e
    cases hi : κ i <;> cases hj' : κ j <;> simp only [hi, hj', ite_true, ite_false,
      Bool.false_eq_true, Prod.mk.injEq] at e
    · exact straight e.1
    · obtain ⟨rfl, rfl, rfl⟩ := crossed e.2 e.1
      simp [wayCost, sum_range_succ, price, hi, hj', e.2] at neg
    · obtain ⟨rfl, rfl, rfl⟩ := crossed e.1 e.2
      simp [wayCost, sum_range_succ, price, hi, hj', e.1] at neg
    · exact straight e.2
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e (lt i j l hj)
  · exact l
  · exact absurd e.symm (lt j i l hi)

variable [DecidableEq V]

/-- Raise by `d` for the steps of the first kind and lower by `d` for those of the second kind. -/
def change (f : V → V → ℝ) (k : ℕ) (x : ℕ → V) (κ : ℕ → Bool) (d : ℝ) (u v : V) : ℝ :=
  f u v + ∑ i ∈ range k, if pair x κ i = (u, v) then sign κ i * d else 0

/-- For a small amount the result is admissible. -/
lemma change_bounds (b : Bounds c f) (h : FreeCycle c f k x κ) (neg : wayCost a k x κ < 0) :
    ∃ d > 0, Bounds c (change f k x κ d) := by
  let slack : ℕ → ℝ := fun i =>
    if κ i then c (x i) (x (i + 1)) - f (x i) (x (i + 1)) else f (x (i + 1)) (x i)
  have pos : ∀ i < k, 0 < slack i := by
    intro i hi
    have := h.2.2.2 i hi
    dsimp only [slack]
    cases e : κ i <;> rw [e] at this <;> simp only [Free] at this <;> simp [this]
  obtain ⟨j, hj, min⟩ := exists_min_image (range k) slack ⟨0, mem_range.mpr (by have := h.1; omega)⟩
  refine ⟨slack j, pos j (mem_range.mp hj), fun u v => ?_⟩
  have d0 := pos j (mem_range.mp hj)
  have buv := b u v
  unfold change
  by_cases ex : ∃ i ∈ range k, pair x κ i = (u, v)
  · obtain ⟨i, hi, e⟩ := ex
    rw [sum_eq_single_of_mem i hi fun i' hi' ne => ite_eq_right fun e' =>
      ne (pair_inj h neg (mem_range.mp hi') (mem_range.mp hi) (e'.trans e.symm)), ite_eq_left e]
    have m := min i hi
    dsimp only [slack] at m d0 ⊢
    unfold pair at e
    unfold sign
    cases ki : κ i <;> simp only [ki, ite_true, ite_false, Bool.false_eq_true, Prod.mk.injEq] at e m ⊢
      <;> obtain ⟨rfl, rfl⟩ := e <;> constructor <;> linarith
  · rw [sum_eq_zero fun i hi => ite_eq_right fun e => ex ⟨i, hi, e⟩, add_zero]
    exact buv

variable [Fintype V]

/-- At each point of the cycle one step arrives and one leaves, so the balances stay the same. -/
lemma change_net (close : x k = x 0) (d : ℝ) (u : V) : net (change f k x κ d) u = net f u := by
  have one : ∀ i, ∑ v, ((if pair x κ i = (u, v) then sign κ i * d else 0)
      - if pair x κ i = (v, u) then sign κ i * d else 0)
      = (if x i = u then d else 0) - if x (i + 1) = u then d else 0 := by
    intro i
    rw [sum_sub_distrib]
    cases ki : κ i <;> simp [pair, sign, ki, ite_and]
    split_ifs <;> ring
  have : net (change f k x κ d) u = net f u + ∑ i ∈ range k,
      ((if x i = u then d else 0) - if x (i + 1) = u then d else 0) := by
    rw [← sum_congr rfl fun i _ => one i, sum_comm, net, net, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_sub_distrib]
    unfold change
    ring
  rw [this, sum_range_sub' (fun i => if x i = u then d else 0), close, sub_self, add_zero]

/-- The cost of a function. -/
def cost (a f : V → V → ℝ) := ∑ x, ∑ y, a x y * f x y

/-- The cost changes by `d` times the cost of the cycle. -/
lemma change_cost (d : ℝ) :
    cost a (change f k x κ d) = cost a f + d * wayCost a k x κ := by
  have one : ∀ i, ∑ u, ∑ v, a u v * (if pair x κ i = (u, v) then sign κ i * d else 0)
      = d * price a (κ i) (x i) (x (i + 1)) := by
    intro i
    cases ki : κ i <;> simp [pair, sign, ki, ite_and, price] <;> ring
  rw [wayCost, mul_sum, ← sum_congr rfl fun i _ => one i, sum_comm, cost, cost, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [change, mul_add, mul_sum]

/-- Step 1. A free cycle with a negative cost gives a cheaper function with the same balances. -/
lemma cheaper (b : Bounds c f) (h : FreeCycle c f k x κ) (neg : wayCost a k x κ < 0) :
    ∃ g, Bounds c g ∧ (∀ u, net g u = net f u) ∧ cost a g < cost a f := by
  obtain ⟨d, d0, hd⟩ := change_bounds b h neg
  refine ⟨_, hd, change_net h.2.1 d, ?_⟩
  rw [change_cost]
  have := mul_neg_of_pos_of_neg d0 neg
  linarith

end Cycle

section Prices
variable [Fintype V]

/-- There are finitely many ways, so there is a cheapest way to `y`. -/
lemma cheapest_way (a c f : V → V → ℝ) (y : V) : ∃ n x κ, Way c f y n x κ ∧
    ∀ n' x' κ', Way c f y n' x' κ' → wayCost a n x κ ≤ wayCost a n' x' κ' := by
  let costs : Set ℝ := {q | ∃ n x κ, Way c f y n x κ ∧ wayCost a n x κ = q}
  have fin : costs.Finite := by
    refine (Set.finite_range fun z : Σ n : Fin (Fintype.card V),
      (Fin (n + 1) → V) × (Fin n → Bool) =>
        ∑ i : Fin z.1, price a (z.2.2 i) (z.2.1 i.castSucc) (z.2.1 i.succ)).subset ?_
    rintro q ⟨n, x, κ, w, rfl⟩
    have short : n < Fintype.card V := by
      have := card_le_card_of_injOn x (s := range (n + 1)) (t := univ) (fun _ _ => mem_univ _)
        (w.2.1.mono fun i hi => by
          have := mem_range.mp (mem_coe.mp hi)
          simp
          omega)
      simpa using this
    refine ⟨⟨⟨n, short⟩, fun i => x i, fun i => κ i⟩, ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    exact Fin.sum_univ_eq_sum_range (fun i => price a (κ i) (x i) (x (i + 1))) n
  have alone : Way c f y 0 (fun _ => y) fun _ => true :=
    ⟨rfl, fun i hi j hj _ => by simp at hi hj; omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨q, ⟨n, x, κ, w, rfl⟩, min⟩ := Set.exists_min_image costs id fin ⟨_, 0, _, _, alone, rfl⟩
  exact ⟨n, x, κ, w, fun n' x' κ' w' => min _ ⟨n', x', κ', w', rfl⟩⟩

/-- Step 2. Without a free cycle of negative cost there are prices: no free step is worth more than
its cost. -/
lemma prices (no : ∀ k x κ, FreeCycle c f k x κ → 0 ≤ wayCost a k x κ) :
    ∃ p : V → ℝ, ∀ κ u v, u ≠ v → Free c f κ u v → p v ≤ p u + price a κ u v := by
  choose N X K way min using cheapest_way a c f
  refine ⟨fun y => wayCost a (N y) (X y) (K y), fun κ u v ne free => ?_⟩
  obtain ⟨xn, inj, steps⟩ := way u
  -- the cheapest way to `u`, followed by the step to `v`
  let x : ℕ → V := fun i => if i ≤ N u then X u i else v
  let κ' : ℕ → Bool := fun i => if i < N u then K u i else κ
  have xl : ∀ i ≤ N u, x i = X u i := fun i hi => ite_eq_left hi
  have xr : x (N u + 1) = v := ite_eq_right (by omega)
  have kl : ∀ i < N u, κ' i = K u i := fun i hi => ite_eq_left hi
  have kr : κ' (N u) = κ := ite_eq_right (by omega)
  have free' : ∀ i < N u + 1, Free c f (κ' i) (x i) (x (i + 1)) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
    · rw [kl i l, xl i l.le, xl (i + 1) l]
      exact steps i l
    · rw [kr, xl _ le_rfl, xr, xn]
      exact free
  have costs : wayCost a (N u + 1) x κ' = wayCost a (N u) (X u) (K u) + price a κ u v := by
    rw [wayCost, sum_range_succ, kr, xl _ le_rfl, xr, xn, wayCost]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [kl i hi, xl i hi.le, xl (i + 1) hi]
  by_cases on : ∃ j ≤ N u, X u j = v
  · -- `v` is on the way: cut there, and close the rest to a free cycle
    obtain ⟨j, hj, e⟩ := on
    have hj : j < N u := lt_of_le_of_ne hj fun h => ne (by rw [← xn, ← h, e])
    have first : Way c f v j (X u) (K u) :=
      ⟨e, inj.mono (Set.Iic_subset_Iic.mpr hj.le), fun i hi => steps i (by omega)⟩
    have cyc : FreeCycle c f (N u + 1 - j) (fun i => x (j + i)) (fun i => κ' (j + i)) := by
      refine ⟨by omega, ?_, ?_, fun i hi => free' (j + i) (by omega)⟩
      · dsimp only
        rw [show j + (N u + 1 - j) = N u + 1 by omega, xr, add_zero, xl j hj.le, e]
      · intro i hi i' hi' h
        simp only [Set.mem_Icc] at hi hi'
        dsimp only at h
        have old : ∀ i, 1 ≤ i → j + i ≤ N u → x (j + i) ≠ v := by
          intro i h1 h2 h
          rw [xl _ h2, ← e] at h
          have := inj h2 hj.le h
          omega
        by_cases p : j + i ≤ N u <;> by_cases p' : j + i' ≤ N u
        · rw [xl _ p, xl _ p'] at h
          have := inj p p' h
          omega
        · rw [show j + i' = N u + 1 by omega, xr] at h
          exact absurd h (old i hi.1 p)
        · rw [show j + i = N u + 1 by omega, xr] at h
          exact absurd h.symm (old i' hi'.1 p')
        · omega
    have nonneg := no _ _ _ cyc
    have split : wayCost a (N u + 1) x κ' = wayCost a j (X u) (K u)
        + wayCost a (N u + 1 - j) (fun i => x (j + i)) (fun i => κ' (j + i)) := by
      have := sum_range_add (fun i => price a (κ' i) (x i) (x (i + 1))) j (N u + 1 - j)
      rw [show j + (N u + 1 - j) = N u + 1 by omega] at this
      rw [wayCost, this, wayCost, wayCost]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [kl i (by omega), xl i (by omega), xl (i + 1) (by omega)]
    have := min v _ _ _ first
    linarith
  · -- otherwise the way and the step form a way to `v`
    rw [← costs]
    refine min v _ _ _ ⟨xr, ?_, free'⟩
    intro i hi i' hi' h
    simp only [Set.mem_Iic] at hi hi'
    by_cases p : i ≤ N u <;> by_cases p' : i' ≤ N u
    · rw [xl _ p, xl _ p'] at h
      exact inj p p' h
    · rw [show i' = N u + 1 by omega, xr, xl _ p] at h
      exact absurd ⟨i, p, h⟩ on
    · rw [show i = N u + 1 by omega, xr, xl _ p'] at h
      exact absurd ⟨i', p', h.symm⟩ on
    · omega

/-- Step 3. Prices prove that the flow is cheapest. -/
lemma optimal {g : V → V → ℝ} (b : Bounds c g) (e : ∀ x, net g x = net f x)
    (p : V → ℝ) (up : ∀ x y, f x y < c x y → 0 ≤ a x y + p x - p y)
    (down : ∀ x y, 0 < f x y → a x y + p x - p y ≤ 0) : cost a f ≤ cost a g := by
  let h : V → V → ℝ := fun x y => g x y - f x y
  have bal : ∀ x, net h x = 0 := by
    intro x
    have : net h x = net g x - net f x := by
      rw [net, net, net, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by simp only [h]; ring
    rw [this, e, sub_self]
  have zero : ∑ x, ∑ y, (p x - p y) * h x y = 0 := by
    calc ∑ x, ∑ y, (p x - p y) * h x y = ∑ x, ∑ y, p x * h x y - ∑ x, ∑ y, p y * h x y := by
          simp only [sub_mul, sum_sub_distrib]
      _ = ∑ x, ∑ y, p x * h x y - ∑ x, ∑ y, p x * h y x := by
          rw [show ∑ x, ∑ y, p y * h x y = ∑ x, ∑ y, p x * h y x from sum_comm]
      _ = ∑ x, p x * net h x := by
          simp only [net, mul_sum, mul_sub, sum_sub_distrib]
      _ = 0 := sum_eq_zero fun x _ => by rw [bal, mul_zero]
  have diff : cost a g - cost a f = ∑ x, ∑ y, (a x y + p x - p y) * h x y := by
    have : ∑ x, ∑ y, (a x y + p x - p y) * h x y
        = ∑ x, ∑ y, a x y * h x y + ∑ x, ∑ y, (p x - p y) * h x y := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [this, zero, add_zero, cost, cost, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by simp only [h]; ring
  have : 0 ≤ cost a g - cost a f := by
    rw [diff]
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    have := b x y
    rcases lt_trichotomy (h x y) 0 with l | l | l
    · exact mul_nonneg_of_nonpos_of_nonpos (down x y (by simp only [h] at l; linarith)) l.le
    · rw [l, mul_zero]
    · exact mul_nonneg (up x y (by simp only [h] at l; linarith)) l.le
  linarith

end Prices

/-- comb.flows.min-cost.proof. For an admissible `f` with the balances `b` these are equivalent:
(a) no admissible function with the balances `b` is cheaper; (b) no free cycle has a negative cost;
(c) there are prices. -/
theorem certificate [Fintype V] (hc : Capacity c) {b : V → ℝ} (hf : Bounds c f)
    (hb : ∀ x, net f x = b x) :
    List.TFAE [¬ ∃ g, Bounds c g ∧ (∀ x, net g x = b x) ∧ cost a g < cost a f,
      ¬ ∃ k x κ, FreeCycle c f k x κ ∧ wayCost a k x κ < 0,
      ∃ p : V → ℝ, (∀ x y, f x y < c x y → 0 ≤ a x y + p x - p y) ∧
        ∀ x y, 0 < f x y → a x y + p x - p y ≤ 0] := by
  classical
  tfae_have 1 → 2 := by
    rintro h ⟨k, x, κ, cyc, neg⟩
    obtain ⟨g, hg, e, l⟩ := cheaper hf cyc neg
    exact h ⟨g, hg, fun x => (e x).trans (hb x), l⟩
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨p, hp⟩ := prices (a := a) (c := c) (f := f) fun k x κ cyc =>
      not_lt.mp fun neg => h ⟨k, x, κ, cyc, neg⟩
    have diag : ∀ x, f x x = 0 := fun x => le_antisymm (hc.2 x ▸ (hf x x).2) (hf x x).1
    refine ⟨p, fun x y l => ?_, fun x y l => ?_⟩
    · have ne : x ≠ y := by
        rintro rfl
        rw [diag, hc.2] at l
        exact lt_irrefl _ l
      have := hp true x y ne l
      simp only [price] at this
      linarith
    · have ne : y ≠ x := by
        rintro rfl
        rw [diag] at l
        exact lt_irrefl _ l
      have := hp false y x ne l
      simp only [price] at this
      linarith
  tfae_have 3 → 1 := by
    rintro ⟨p, up, down⟩ ⟨g, hg, e, l⟩
    exact absurd (optimal hg (fun x => (e x).trans (hb x).symm) p up down) (not_le.mpr l)
  tfae_finish

end Arche.Lessons.NetworkFlows.MinCost
