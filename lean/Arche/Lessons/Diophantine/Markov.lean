import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Diophantine.Markov

/-- Positive integers with `x² + y² + z² = 3xyz`. -/
def Sol (x y z : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z

lemma Sol.swap {x y z : ℤ} (h : Sol x y z) : Sol y x z :=
  ⟨h.2.1, h.1, h.2.2.1, by linear_combination h.2.2.2⟩

lemma Sol.rot {x y z : ℤ} (h : Sol x y z) : Sol y z x :=
  ⟨h.2.1, h.2.2.1, h.1, by linear_combination h.2.2.2⟩

/-- Step 1: the second root is `(x² + y²) / z`, so it is positive, and it is a root. -/
lemma Sol.last {x y z : ℤ} (h : Sol x y z) :
    z * (3 * x * y - z) = x ^ 2 + y ^ 2 ∧ Sol x y (3 * x * y - z) := by
  obtain ⟨hx, hy, hz, e⟩ := h
  have p : z * (3 * x * y - z) = x ^ 2 + y ^ 2 := by linear_combination -e
  refine ⟨p, hx, hy, ?_, by linear_combination e⟩
  exact (mul_pos_iff_of_pos_left hz).mp (by rw [p]; positivity)

lemma Sol.first {x y z : ℤ} (h : Sol x y z) : Sol (3 * y * z - x) y z :=
  h.rot.last.2.rot.rot

/-- Step 2: the middle number lies strictly between the two roots. -/
lemma sorted {x y z : ℤ} (h : Sol x y z) (xy : x ≤ y) (yz : y ≤ z)
    (n1 : ¬ (x = 1 ∧ y = 1 ∧ z = 1)) (n2 : ¬ (x = 1 ∧ y = 1 ∧ z = 2)) :
    x < y ∧ y < z ∧ 3 * x * y - z < y := by
  obtain ⟨hx, hy, hz, e⟩ := h
  -- `f(y)` for `f(t) = t² - 3xyt + x² + y² = (t - z)(t - z')`
  have f1 : (y - z) * (y - (3 * x * y - z)) = 2 * y ^ 2 + x ^ 2 - 3 * x * y ^ 2 := by
    linear_combination -e
  have x2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le xy 2
  have y2 : 0 < y ^ 2 := by positivity
  have f2 : 2 * y ^ 2 + x ^ 2 - 3 * x * y ^ 2 ≤ 3 * y ^ 2 * (1 - x) := by linarith
  have f3 : 3 * y ^ 2 * (1 - x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have f4 : 2 * y ^ 2 + x ^ 2 - 3 * x * y ^ 2 ≠ 0 := by
    intro k
    have x1 : x = 1 := by
      have : 3 * y ^ 2 * (1 - x) = 0 := le_antisymm f3 (by linarith)
      rcases mul_eq_zero.mp this with q | q
      · linarith
      · linarith
    subst x1
    have y1 : y = 1 := by
      have : (y - 1) * (y + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with q | q <;> omega
    subst y1
    have : (z - 1) * (z - 2) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with q | q
    · exact n1 ⟨rfl, rfl, by omega⟩
    · exact n2 ⟨rfl, rfl, by omega⟩
  have neg : (y - z) * (y - (3 * x * y - z)) < 0 := by
    rw [f1]; exact lt_of_le_of_ne (f2.trans f3) f4
  have yz' : y < z := lt_of_le_of_ne yz (by rintro rfl; simp at neg)
  have up : 3 * x * y - z < y := by
    by_contra k
    have := mul_nonneg_of_nonpos_of_nonpos (a := y - z) (b := y - (3 * x * y - z))
      (by linarith) (by linarith)
    linarith
  refine ⟨lt_of_le_of_ne xy ?_, yz', up⟩
  rintro rfl
  -- `x = y`: then `x` divides `z`, and `2 + k² = 3kx`
  have d : x ^ 2 ∣ z ^ 2 := ⟨3 * z - 2, by linear_combination e⟩
  obtain ⟨k, rfl⟩ := (Int.pow_dvd_pow_iff (by norm_num)).mp d
  have k0 : 0 < k := (mul_pos_iff_of_pos_left hx).mp hz
  have e' : 2 + k ^ 2 = 3 * k * x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne'); linear_combination e
  have kd : k ∣ 2 := ⟨3 * x - k, by linear_combination e'⟩
  have := Int.le_of_dvd (by norm_num) kd
  interval_cases k
  · obtain rfl : x = 1 := by omega
    exact n1 ⟨rfl, rfl, rfl⟩
  · obtain rfl : x = 1 := by omega
    exact n2 ⟨rfl, rfl, rfl⟩

/-- Exchanging the largest number makes the largest number smaller, except for `(1,1,1)`. -/
lemma down {x y z : ℤ} (h : Sol x y z) (xz : x ≤ z) (yz : y ≤ z) (n : z ≠ 1) :
    x < z ∧ y < z ∧ 3 * x * y - z < z := by
  have key {x y : ℤ} (h : Sol x y z) (xy : x ≤ y) (yz : y ≤ z) :
      x < z ∧ y < z ∧ 3 * x * y - z < z := by
    by_cases n2 : x = 1 ∧ y = 1 ∧ z = 2
    · obtain ⟨rfl, rfl, rfl⟩ := n2; norm_num
    · obtain ⟨a, b, c⟩ := sorted h xy yz (fun k => n k.2.2) n2
      exact ⟨a.trans b, b, c.trans b⟩
  rcases le_total x y with k | k
  · exact key h k yz
  · obtain ⟨a, b, c⟩ := key h.swap k xz
    exact ⟨b, a, by linarith⟩

/-- Step 4: a number that is not the largest one is replaced by a number above the largest one. -/
lemma up {x y z : ℤ} (h : Sol x y z) (xz : x < z) : z < 3 * y * z - x := by
  obtain ⟨hx, hy, hz, -⟩ := h
  nlinarith [mul_nonneg (show 0 ≤ y - 1 by linarith) hz.le]

/-! ### Ordered triples -/

abbrev T := ℤ × ℤ × ℤ
def IsSol (t : T) : Prop := Sol t.1 t.2.1 t.2.2

/-- The three neighbours. -/
def nb (i : Fin 3) (t : T) : T :=
  match i with
  | 0 => (3 * t.2.1 * t.2.2 - t.1, t.2.1, t.2.2)
  | 1 => (t.1, 3 * t.1 * t.2.2 - t.2.1, t.2.2)
  | 2 => (t.1, t.2.1, 3 * t.1 * t.2.1 - t.2.2)

def mx (t : T) : ℤ := max t.1 (max t.2.1 t.2.2)

lemma nb_sol {t : T} (h : IsSol t) (i : Fin 3) : IsSol (nb i t) := by
  fin_cases i
  · exact Sol.first h
  · exact (Sol.first (Sol.swap h)).swap
  · exact (Sol.last h).2

/-- A step to a neighbour whose largest number is smaller. -/
def Down (t t' : T) : Prop := (∃ i, t' = nb i t) ∧ mx t' < mx t

lemma exists_down {t : T} (h : IsSol t) (n : t ≠ (1, 1, 1)) : ∃ i, mx (nb i t) < mx t := by
  obtain ⟨x, y, z⟩ := t
  have h : Sol x y z := h
  obtain ⟨hx, hy, hz, -⟩ := id h
  have big : ¬ (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1) := fun k => n (by
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 1 := by omega
    obtain rfl : z = 1 := by omega
    rfl)
  by_cases c1 : x ≤ z ∧ y ≤ z
  · obtain ⟨a, b, c⟩ := down h c1.1 c1.2 (by omega)
    exact ⟨2, by simp only [nb, mx]; rw [max_eq_right c1.2, max_eq_right c1.1]; simp [a, b, c]⟩
  by_cases c2 : x ≤ y ∧ z ≤ y
  · obtain ⟨a, b, c⟩ := down h.rot.swap.rot.rot c2.1 c2.2 (by omega)
    exact ⟨1, by simp only [nb, mx]; rw [max_eq_left c2.2, max_eq_right c2.1]; simp [a, b, c]⟩
  · have c3 : y ≤ x ∧ z ≤ x := by omega
    obtain ⟨a, b, c⟩ := down h.rot c3.1 c3.2 (by omega)
    exact ⟨0, by simp only [nb, mx]; rw [max_eq_left (max_le c3.1 c3.2)]; simp [a, b, c]⟩

/-- Step 3. -/
theorem descent (t : T) (h : IsSol t) : Relation.ReflTransGen Down t (1, 1, 1) := by
  induction hn : (mx t).toNat using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    by_cases n : t = (1, 1, 1)
    · rw [n]
    · obtain ⟨i, hi⟩ := exists_down h n
      have p : 0 < mx (nb i t) := lt_max_of_lt_left (nb_sol h i).1
      exact .head ⟨⟨i, rfl⟩, hi⟩ (ih _ (by omega) _ (nb_sol h i) rfl)

/-- The last step comes from a permutation of `(1,1,2)`. -/
lemma lastStep {t : T} (h : Down t (1, 1, 1)) :
    t = (2, 1, 1) ∨ t = (1, 2, 1) ∨ t = (1, 1, 2) := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨⟨i, e⟩, -⟩ := h
  fin_cases i <;> simp only [nb, Prod.mk.injEq] at e <;> obtain ⟨a, b, c⟩ := e
  · left; subst b c; ext <;> simp; linarith
  · right; left; subst a c; ext <;> simp; linarith
  · right; right; subst a b; ext <;> simp; linarith

lemma up_max {x y z : ℤ} (h : Sol x y z) (lt : x < max y z) : max y z < 3 * y * z - x := by
  rcases le_total y z with k | k
  · rw [max_eq_right k] at *; exact up h lt
  · rw [max_eq_left k] at *
    have := up h.rot.rot.swap lt
    linarith

/-- Step 4. -/
theorem oneWayDown (t : T) (h : IsSol t) (h1 : t.1 ≠ t.2.1) (h2 : t.1 ≠ t.2.2)
    (h3 : t.2.1 ≠ t.2.2) : ∃ i, mx (nb i t) < mx t ∧ ∀ j, j ≠ i → mx t < mx (nb j t) := by
  have n : t ≠ (1, 1, 1) := by rintro rfl; exact h1 rfl
  obtain ⟨i, hi⟩ := exists_down h n
  refine ⟨i, hi, ?_⟩
  obtain ⟨x, y, z⟩ := t
  have h : Sol x y z := h
  dsimp only at h1 h2 h3
  have u0 : x < max y z → max y z < 3 * y * z - x := up_max h
  have u1 : y < max x z → max x z < 3 * x * z - y := up_max h.swap
  have u2 : z < max x y → max x y < 3 * x * y - z := up_max h.rot.rot
  intro j hj
  fin_cases i <;> fin_cases j <;> simp only [nb, mx] at * <;> omega

/-- Step 5. -/
theorem coprime {x y z : ℤ} (h : Sol x y z) :
    IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z := by
  have all (ℓ : ℤ) (t : T) (path : Relation.ReflTransGen Down t (1, 1, 1)) :
      ℓ ∣ t.1 → ℓ ∣ t.2.1 → ℓ ∣ t.2.2 → ℓ ∣ 1 := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun a _ _ => a
    | head s _ ih =>
      obtain ⟨⟨i, rfl⟩, -⟩ := s
      intro a b c
      fin_cases i
      · exact ih (dvd_sub (c.mul_left _) a) b c
      · exact ih a (dvd_sub (c.mul_left _) b) c
      · exact ih a b (dvd_sub (b.mul_left _) c)
  have key {x y z : ℤ} (h : Sol x y z) : IsCoprime x y := by
    refine isCoprime_of_prime_dvd (fun e => h.1.ne' e.1) fun ℓ p a b => ?_
    have c : ℓ ∣ z := by
      apply p.dvd_of_dvd_pow (n := 2)
      have : z ^ 2 = y * (3 * x * z) - x * x - y * y := by linear_combination h.2.2.2
      rw [this]
      exact dvd_sub (dvd_sub (b.mul_right _) (a.mul_right _)) (b.mul_right _)
    exact p.not_isUnit (isUnit_of_dvd_one (all ℓ (x, y, z) (descent _ h) a b c))
  exact ⟨key h, (key h.rot.rot).symm, key h.rot⟩

/-! ### The graph of the solutions up to order -/

lemma pair {b c y z : ℤ} (h : ({b, c} : Multiset ℤ) = {y, z}) :
    (b = y ∧ c = z) ∨ (b = z ∧ c = y) := by
  have m : b ∈ ({y, z} : Multiset ℤ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with rfl | rfl
  · left; simpa [Multiset.insert_eq_cons] using h
  · right; rw [Multiset.pair_comm y] at h; simpa [Multiset.insert_eq_cons] using h

lemma triple {a b c x y z : ℤ} (h : ({a, b, c} : Multiset ℤ) = {x, y, z}) :
    (a = x ∧ ({b, c} : Multiset ℤ) = {y, z}) ∨ (a = y ∧ ({b, c} : Multiset ℤ) = {x, z}) ∨
      (a = z ∧ ({b, c} : Multiset ℤ) = {x, y}) := by
  have m : a ∈ ({x, y, z} : Multiset ℤ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m h ⊢
  rcases m with rfl | rfl | rfl
  · left; exact ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · right; left; exact ⟨rfl, (Multiset.cons_inj_right _).mp (h.trans (Multiset.cons_swap _ _ _))⟩
  · right; right
    refine ⟨rfl, (Multiset.cons_inj_right a).mp (h.trans ?_)⟩
    rw [← Multiset.insert_eq_cons y, Multiset.pair_comm y a, Multiset.insert_eq_cons,
      Multiset.cons_swap]

lemma Sol.perm {a b c x y z : ℤ} (s : Sol x y z) (h : ({a, b, c} : Multiset ℤ) = {x, y, z}) :
    Sol a b c := by
  rcases triple h with ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> rcases pair k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact s
  · exact s.swap.rot
  · exact s.swap
  · exact s.rot
  · exact s.rot.rot
  · exact s.swap.rot.rot

/-- Solutions up to order. -/
abbrev V := {M : Multiset ℤ // ∃ x y z, M = {x, y, z} ∧ Sol x y z}

/-- One number is exchanged for the other root. -/
def Exchange (M N : Multiset ℤ) : Prop :=
  ∃ x y z : ℤ, M = {x, y, z} ∧ N = {3 * y * z - x, y, z}

/-- The graph whose vertices are the solutions up to order and whose edges join neighbours. -/
def graph : SimpleGraph V where
  Adj M N := Exchange M.1 N.1
  symm := ⟨by
    rintro M N ⟨x, y, z, h, k⟩
    exact ⟨3 * y * z - x, y, z, k, by rw [h]; congr 1; ring⟩⟩
  loopless := ⟨by
    rintro ⟨M, a, b, c, e, s⟩ ⟨x, y, z, h, k⟩
    dsimp only at h k
    obtain ⟨hx, hy, hz, q⟩ := s.perm (h.symm.trans e)
    have := (Multiset.cons_inj_left _).mp (h.symm.trans k)
    have w : x ^ 2 = y ^ 2 + z ^ 2 := by linear_combination x * this - q
    have u : 4 * (y ^ 2 + z ^ 2) = 9 * (y ^ 2 * z ^ 2) := by
      rw [← w]; linear_combination (2 * x + 3 * y * z) * this
    have y1 : 1 ≤ y ^ 2 := one_le_pow₀ hy
    have z1 : 1 ≤ z ^ 2 := one_le_pow₀ hz
    nlinarith [mul_nonneg (sub_nonneg.mpr y1) (sub_nonneg.mpr z1)]⟩

def root : V := ⟨{1, 1, 1}, 1, 1, 1, rfl, by norm_num [Sol]⟩

lemma adjacent {x y z : ℤ} {N : Multiset ℤ} : Exchange {x, y, z} N ↔
    N = {3 * y * z - x, y, z} ∨ N = {3 * x * z - y, x, z} ∨ N = {3 * x * y - z, x, y} := by
  constructor
  · rintro ⟨a, b, c, h, rfl⟩
    rcases triple h.symm with ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩
    · left; rw [k]; congr 1
      have := congrArg Multiset.prod k; simp at this; linear_combination 3 * this
    · right; left; rw [k]; congr 1
      have := congrArg Multiset.prod k; simp at this; linear_combination 3 * this
    · right; right; rw [k]; congr 1
      have := congrArg Multiset.prod k; simp at this; linear_combination 3 * this
  · rintro (rfl | rfl | rfl)
    · exact ⟨x, y, z, rfl, rfl⟩
    · exact ⟨y, x, z, by simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap _ _ _, rfl⟩
    · refine ⟨z, x, y, ?_, rfl⟩
      rw [Multiset.pair_comm y z]
      simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap _ _ _

/-- There is at most one way down. -/
lemma parent {M N N' : V} (h : graph.Adj M N) (h' : graph.Adj M N') (l : N.1.sum ≤ M.1.sum)
    (l' : N'.1.sum ≤ M.1.sum) : N = N' := by
  obtain ⟨M, a, b, c, e, s⟩ := M
  obtain ⟨x, y, z, h, k⟩ := h
  obtain ⟨x', y', z', h', k'⟩ := h'
  dsimp only at h h' l l'
  rw [h, k] at l
  rw [h', k'] at l'
  simp at l l'
  have s1 := s.perm (h.symm.trans e)
  have s2 := s.perm (h'.symm.trans e)
  -- the exchanged number is the largest one
  have top {x y z : ℤ} (s : Sol x y z) (l : 3 * y * z ≤ x + x) : max y z ≤ x := by
    by_contra k
    have := up_max s (not_le.mp k)
    have := not_le.mp k
    omega
  have t1 := top s1 l
  have t2 := top s2 l'
  have eq := h.symm.trans h'
  have m1 : x ∈ ({x', y', z'} : Multiset ℤ) := by rw [← eq]; simp
  have m2 : x' ∈ ({x, y, z} : Multiset ℤ) := by rw [eq]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m1 m2
  obtain rfl : x = x' := by omega
  have p := (Multiset.cons_inj_right _).mp eq
  have := congrArg Multiset.prod p
  simp at this
  apply Subtype.ext
  rw [k, k', p]; congr 1; linear_combination 3 * this

/-- A graph with a height for which there is at most one way down has no cycles. -/
lemma acyclic {W : Type*} (G : SimpleGraph W) (f : W → ℤ)
    (h : ∀ v a b, G.Adj v a → G.Adj v b → f a ≤ f v → f b ≤ f v → a = b) : G.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu, top⟩ := c.support.toFinset.exists_max_image f ⟨v, by simp⟩
  have hu : u ∈ c.support := by simpa using hu
  have hr := (SimpleGraph.Walk.isCycle_rotate hu).mpr hc
  have mem {w : W} (k : w ∈ (c.rotate u hu).support) : f w ≤ f u :=
    top w (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu).mp k))
  exact hr.snd_ne_penultimate (h u _ _ (SimpleGraph.Walk.adj_snd hr.not_nil)
    (SimpleGraph.Walk.adj_penultimate hr.not_nil).symm
    (mem (SimpleGraph.Walk.getVert_mem_support _ _))
    (mem (SimpleGraph.Walk.getVert_mem_support _ _)))

def vertex (t : T) (h : IsSol t) : V := ⟨{t.1, t.2.1, t.2.2}, _, _, _, rfl, h⟩

lemma reach (t : T) (path : Relation.ReflTransGen Down t (1, 1, 1)) :
    ∀ h : IsSol t, graph.Reachable (vertex t h) root := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => .rfl
  | @head t t' s _ ih =>
    intro h
    obtain ⟨⟨i, rfl⟩, -⟩ := s
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (nb_sol h i))
    show Exchange {t.1, t.2.1, t.2.2} _
    rw [adjacent]
    fin_cases i
    · left; rfl
    · right; left; simp only [vertex, nb, Multiset.insert_eq_cons]; exact Multiset.cons_swap _ _ _
    · right; right; simp only [vertex, nb]
      rw [Multiset.pair_comm t.2.1]
      simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap _ _ _

theorem isTree : graph.IsTree := by
  have r (v : V) : graph.Reachable v root := by
    obtain ⟨M, x, y, z, rfl, s⟩ := v
    exact reach (x, y, z) (descent _ s) s
  have : Nonempty V := ⟨root⟩
  exact ⟨⟨fun u v => (r u).trans (r v).symm⟩, acyclic _ (fun v => v.1.sum) fun _ _ _ => parent⟩

/-- The beginning of the tree, and three different neighbours at every other place. -/
theorem shape :
    (∀ N, Exchange {1, 1, 1} N ↔ N = {1, 1, 2}) ∧
    (∀ N, Exchange {1, 1, 2} N ↔ N = {1, 1, 1} ∨ N = {1, 2, 5}) ∧
    ∀ v : V, v.1 = {1, 1, 1} ∨ v.1 = {1, 1, 2} ∨ ∃ x y z : ℤ, x < y ∧ y < z ∧ v.1 = {x, y, z} ∧
      (∀ N, Exchange v.1 N ↔
        N = {3 * y * z - x, y, z} ∨ N = {3 * x * z - y, x, z} ∨ N = {3 * x * y - z, x, y}) ∧
      ({3 * x * y - z, x, y} : Multiset ℤ).sum < v.1.sum ∧
      v.1.sum < ({3 * x * z - y, x, z} : Multiset ℤ).sum ∧
      ({3 * x * z - y, x, z} : Multiset ℤ).sum < ({3 * y * z - x, y, z} : Multiset ℤ).sum := by
  refine ⟨fun N => ?_, fun N => ?_, ?_⟩
  · rw [adjacent, show ({1, 1, 2} : Multiset ℤ) = {2, 1, 1} by decide]; norm_num
  · rw [adjacent, show ({1, 2, 5} : Multiset ℤ) = {5, 1, 2} by decide]; norm_num; tauto
  · rintro ⟨M, x, y, z, rfl, s⟩
    -- put the numbers in order
    obtain ⟨a, b, c, e, ab, bc⟩ : ∃ a b c : ℤ, ({x, y, z} : Multiset ℤ) = {a, b, c} ∧
        a ≤ b ∧ b ≤ c := by
      have p1 (x y z : ℤ) : ({x, y, z} : Multiset ℤ) = {y, x, z} := Multiset.cons_swap _ _ _
      have p2 (x y z : ℤ) : ({x, y, z} : Multiset ℤ) = {x, z, y} := by rw [Multiset.pair_comm]
      rcases le_total x y with k1 | k1 <;> rcases le_total y z with k2 | k2 <;>
        rcases le_total x z with k3 | k3
      · exact ⟨x, y, z, rfl, k1, k2⟩
      · exact ⟨x, y, z, rfl, k1, k2⟩
      · exact ⟨x, z, y, p2 .., k3, k2⟩
      · exact ⟨z, x, y, (p2 ..).trans (p1 ..), k3, k1⟩
      · exact ⟨y, x, z, p1 .., k1, k3⟩
      · exact ⟨y, z, x, (p1 ..).trans (p2 ..), k2, k3⟩
      · exact ⟨z, y, x, ((p1 ..).trans (p2 ..)).trans (p1 ..), k2, k1⟩
      · exact ⟨z, y, x, ((p1 ..).trans (p2 ..)).trans (p1 ..), k2, k1⟩
    dsimp only
    rw [e]
    have s := s.perm e.symm
    by_cases n1 : a = 1 ∧ b = 1 ∧ c = 1
    · obtain ⟨rfl, rfl, rfl⟩ := n1; simp
    by_cases n2 : a = 1 ∧ b = 1 ∧ c = 2
    · obtain ⟨rfl, rfl, rfl⟩ := n2; simp
    obtain ⟨l1, l2, l3⟩ := sorted s ab bc n1 n2
    have l4 := up s.swap l2
    refine Or.inr (Or.inr ⟨a, b, c, l1, l2, rfl, fun N => adjacent, ?_, ?_, ?_⟩) <;> simp
    · linarith
    · linarith
    · nlinarith [s.2.2.1]

/-- nt.diophantine.markov.proof -/
theorem markov :
    (∀ t, IsSol t → ∀ i, IsSol (nb i t)) ∧
    (∀ t, IsSol t → Relation.ReflTransGen Down t (1, 1, 1)) ∧
    (∀ t, Down t (1, 1, 1) → t = (2, 1, 1) ∨ t = (1, 2, 1) ∨ t = (1, 1, 2)) ∧
    (∀ t : T, IsSol t → t.1 ≠ t.2.1 → t.1 ≠ t.2.2 → t.2.1 ≠ t.2.2 →
      ∃ i, mx (nb i t) < mx t ∧ ∀ j, j ≠ i → mx t < mx (nb j t)) ∧
    graph.IsTree ∧
    (∀ x y z, Sol x y z → IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z) ∧
    (∀ N, Exchange {1, 1, 1} N ↔ N = {1, 1, 2}) ∧
    (∀ N, Exchange {1, 1, 2} N ↔ N = {1, 1, 1} ∨ N = {1, 2, 5}) ∧
    ∀ v : V, v.1 = {1, 1, 1} ∨ v.1 = {1, 1, 2} ∨ ∃ x y z : ℤ, x < y ∧ y < z ∧ v.1 = {x, y, z} ∧
      (∀ N, Exchange v.1 N ↔
        N = {3 * y * z - x, y, z} ∨ N = {3 * x * z - y, x, z} ∨ N = {3 * x * y - z, x, y}) ∧
      ({3 * x * y - z, x, y} : Multiset ℤ).sum < v.1.sum ∧
      v.1.sum < ({3 * x * z - y, x, z} : Multiset ℤ).sum ∧
      ({3 * x * z - y, x, z} : Multiset ℤ).sum < ({3 * y * z - x, y, z} : Multiset ℤ).sum :=
  ⟨fun _ => nb_sol, descent, fun _ => lastStep, oneWayDown, isTree, fun _ _ _ => coprime,
    shape⟩

end Arche.Lessons.Diophantine.Markov
