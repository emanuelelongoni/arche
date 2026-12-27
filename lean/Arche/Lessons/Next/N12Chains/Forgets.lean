import Arche.Lessons.Mixing.Coupling
import Arche.Lessons.MarkovChains.HittingFinite

/-!
# When a walk forgets where it began

Two walkers go independently until they meet, and together from then on. The chance that they have not
met decreases exponentially, and it bounds the difference of the chances for two starts.
-/

set_option autoImplicit false

open Matrix Finset Filter Topology
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Coupling
open Arche.Lessons.MarkovChains.Steps (paths endpoint scale)
noncomputable section
namespace Arche.Lessons.Next.N12Chains.Forgets
variable {S : Type} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- (a): the chances to be at `z` at the time `t`, for two starts, have differences that tend to `0`. -/
def Forgetful (P : Matrix S S ℝ) : Prop :=
  ∀ x y z, Tendsto (fun t => (P ^ t) x z - (P ^ t) y z) atTop (𝓝 0)

/-- (b): walkers from any two starts can be in one state at the same time. -/
def Meets (P : Matrix S S ℝ) : Prop :=
  ∀ x y, ∃ t z, 0 < (P ^ t) x z ∧ 0 < (P ^ t) y z

open Classical in
/-- `P_x(X_t ∈ B)`: the weight of the sequences of `t` steps from `x` whose last state is in `B`. -/
def inSet (P : Matrix S S ℝ) (t : ℕ) (x : S) (B : Set S) : ℝ :=
  paths P t x fun l => if ∃ z ∈ B, l[t]? = some z then 1 else 0

/-! ### Sums over paths -/

omit [DecidableEq S] in
lemma paths_add (t : ℕ) (x : S) (F G : List S → ℝ) :
    paths P t x (fun l => F l + G l) = paths P t x F + paths P t x G := by
  induction t generalizing x F G with
  | zero => rfl
  | succ t ih => simp only [paths, ih, mul_add, sum_add_distrib]

omit [DecidableEq S] in
lemma paths_mono (h : Chain P) (t : ℕ) (x : S) {F G : List S → ℝ} (le : ∀ l, F l ≤ G l) :
    paths P t x F ≤ paths P t x G := by
  induction t generalizing x F G with
  | zero => exact le _
  | succ t ih => exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y fun l => le _) (h.1 x y)

omit [DecidableEq S] in
lemma paths_sum {ι : Type*} (s : Finset ι) (t : ℕ) (x : S) (F : ι → List S → ℝ) :
    paths P t x (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, paths P t x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MarkovChains.Steps.vanish P t x
  | insert i s hi ih => simp only [sum_insert hi, paths_add, ih]

/-- Powers of the matrix give the chances at later times. -/
lemma inSet_eq (t : ℕ) (x : S) (B : Finset S) : inSet P t x B = event ((P ^ t) x) B := by
  have key : inSet P t x B = paths P t x fun l => ∑ z ∈ B, if l[t]? = some z then 1 else 0 := by
    refine congrArg _ (funext fun l => ?_)
    rcases l[t]? with _ | u <;> simp
  rw [key, paths_sum]
  exact sum_congr rfl fun z _ => endpoint P t x z

/-! ### Step 1 -/

/-- Step 1, for one pair of starts. -/
lemma meet_of_tendsto (h : Chain P) (x y : S)
    (a : ∀ z, Tendsto (fun t => (P ^ t) x z - (P ^ t) y z) atTop (𝓝 0)) :
    ∃ t z, 0 < (P ^ t) x z ∧ 0 < (P ^ t) y z := by
  have : Nonempty S := ⟨x⟩
  have card : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  -- a time at which all differences are small
  obtain ⟨t, ht⟩ := (eventually_all.2 fun z =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (a z)).eventually_lt_const
      (show (0 : ℝ) < 1 / Fintype.card S by positivity)).exists
  -- one of the numbers `(P ^ t) y z` is at least `1 / |S|`
  obtain ⟨z, hz⟩ : ∃ z, 1 / (Fintype.card S : ℝ) ≤ (P ^ t) y z := by
    by_contra! small
    have := sum_lt_sum_of_nonempty univ_nonempty fun z (_ : z ∈ univ) => small z
    rw [(powers h t).2 y] at this
    simp [card.ne'] at this
  have close := ht z
  rw [sub_zero, Real.norm_eq_abs, abs_lt] at close
  have : 0 < 1 / (Fintype.card S : ℝ) := by positivity
  exact ⟨t, z, by linarith [close.1], by linarith⟩

/-! ### Step 2 -/

/-- The walk of pairs: independent steps from `x ≠ y`, and a common step from `x = y`. -/
def pair (P : Matrix S S ℝ) : Matrix (S × S) (S × S) ℝ := fun u v =>
  if u.1 = u.2 then (if v.1 = v.2 then P u.1 v.1 else 0) else P u.1 v.1 * P u.2 v.2

/-- Step 2: this is a chain, and each walker, seen alone, goes with the chances of `P`. -/
lemma pair_coupled (h : Chain P) : Coupled P (pair P) := by
  have f (x y x' : S) : ∑ y', pair P (x, y) (x', y') = P x x' := by
    by_cases e : x = y
    · simp [pair, e]
    · simp [pair, e, ← mul_sum, h.2]
  have g (x y y' : S) : ∑ x', pair P (x, y) (x', y') = P y y' := by
    by_cases e : x = y
    · simp [pair, e]
    · simp [pair, e, ← sum_mul, h.2]
  refine ⟨⟨fun u v => ?_, fun u => ?_⟩, f, g⟩
  · unfold pair
    split_ifs
    exacts [h.1 _ _, le_rfl, mul_nonneg (h.1 _ _) (h.1 _ _)]
  · rw [Fintype.sum_prod_type]
    simp only [f u.1 u.2, h.2]

omit [Fintype S] in
/-- Walkers who have met stay together. -/
lemma pair_stay (z x' y' : S) (ne : x' ≠ y') : pair P (z, z) (x', y') = 0 := by
  simp [pair, ne]

/-- The first walker alone has, at every time, the chances of the chain `P`. -/
lemma pair_fst (h : Chain P) (t : ℕ) (x y : S) (B : Finset S) :
    inSet (pair P) t (x, y) {p | p.1 ∈ B} = inSet P t x B := by
  have e : ({p | p.1 ∈ B} : Set (S × S)) = ((univ.filter fun p : S × S => p.1 ∈ B : Finset _) :
      Set (S × S)) := by ext; simp
  rw [e, inSet_eq, inSet_eq, event, event, sum_filter, Fintype.sum_prod_type,
    show ∑ u ∈ B, (P ^ t) x u = ∑ u, if u ∈ B then (P ^ t) x u else 0 by simp]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · simpa [hu] using (joint_pow (pair_coupled h) t x y).2.1 u
  · simp

/-- The second walker alone has, at every time, the chances of the chain `P`. -/
lemma pair_snd (h : Chain P) (t : ℕ) (x y : S) (B : Finset S) :
    inSet (pair P) t (x, y) {p | p.2 ∈ B} = inSet P t y B := by
  have e : ({p | p.2 ∈ B} : Set (S × S)) = ((univ.filter fun p : S × S => p.2 ∈ B : Finset _) :
      Set (S × S)) := by ext; simp
  rw [e, inSet_eq, inSet_eq, event, event, sum_filter, Fintype.sum_prod_type_right,
    show ∑ u ∈ B, (P ^ t) y u = ∑ u, if u ∈ B then (P ^ t) y u else 0 by simp]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · simpa [hu] using (joint_pow (pair_coupled h) t x y).2.2 u
  · simp

/-! ### Step 3 -/

/-- The walk of pairs, in the form of the certificate of prob.chains.hitting-finite. -/
def pairs (h : Chain P) : MarkovChains.HittingFinite.Chain (S × S) :=
  ⟨pair P, (pair_coupled h).chain.1, (pair_coupled h).chain.2⟩

/-- The pairs `(z, z)`. -/
def diag (S : Type) [Fintype S] [DecidableEq S] : Finset (S × S) := univ.filter fun p => p.1 = p.2

/-- Follow the two courses of `t` steps to `z`. Either they are in one state before, or the pair goes
along both. -/
lemma reach_diag (h : Chain P) (t : ℕ) (x y z : S) (hx : 0 < (P ^ t) x z) (hy : 0 < (P ^ t) y z) :
    ∃ p ∈ diag S, MarkovChains.HittingFinite.Reach (pairs h) (x, y) p := by
  induction t generalizing x y with
  | zero =>
    have ex : x = z := by by_contra e; simp [e] at hx
    have ey : y = z := by by_contra e; simp [e] at hy
    exact ⟨(x, y), by simp [diag, ex, ey], .refl⟩
  | succ t ih =>
    by_cases e : x = y
    · exact ⟨(x, y), by simp [diag, e], .refl⟩
    have first (u : S) (hu : 0 < (P ^ (t + 1)) u z) : ∃ v, 0 < P u v ∧ 0 < (P ^ t) v z := by
      rw [pow_succ', Matrix.mul_apply] at hu
      obtain ⟨v, -, hv⟩ := exists_lt_of_sum_lt (s := univ)
        (f := fun _ => (0 : ℝ)) (g := fun v => P u v * (P ^ t) v z) (by simpa using hu)
      exact ⟨v, pos_of_mul_pos_left hv ((powers h t).1 v z), pos_of_mul_pos_right hv (h.1 u v)⟩
    obtain ⟨x', px, qx⟩ := first x hx
    obtain ⟨y', py, qy⟩ := first y hy
    obtain ⟨p, hp, r⟩ := ih x' y' qx qy
    refine ⟨p, hp, .head ?_ r⟩
    change 0 < pair P (x, y) (x', y')
    simpa [pair, e] using mul_pos px py

/-- `P(T > t)` is the sum over the paths that avoid the pairs `(z, z)`. -/
lemma notMet_eq (h : Chain P) (t : ℕ) (p : S × S) :
    notMet (pair P) t p = MarkovChains.HittingFinite.q (pairs h) (diag S) t p := by
  induction t generalizing p with
  | zero => simp [notMet, paths, MarkovChains.HittingFinite.q, diag]
  | succ t ih =>
    unfold notMet at ih ⊢
    by_cases e : p.1 = p.2
    · simp [paths, MarkovChains.HittingFinite.q, diag, e, MarkovChains.Steps.vanish]
    · simp only [paths, List.forall_mem_cons, MarkovChains.HittingFinite.q, ne_eq, e,
        not_false_eq_true, true_and, diag, mem_filter, mem_univ, ite_false]
      exact sum_congr rfl fun u _ => congrArg _ (ih u)

/-- Step 3: the chance not to have met decreases exponentially. -/
lemma not_met (h : Chain P) [Nonempty S] (b : Meets P) : ∃ c θ : ℝ, 0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ x y t, notMet (pair P) t (x, y) ≤ c * θ ^ t := by
  obtain ⟨⟨c, θ, hc, h0, h1, bound, -⟩, -⟩ :=
    MarkovChains.HittingFinite.geometric (pairs h) (diag S) fun p => by
      obtain ⟨t, z, hx, hy⟩ := b p.1 p.2
      exact reach_diag h t p.1 p.2 z hx hy
  exact ⟨c, θ, hc, h0, h1, fun x y t => notMet_eq h t (x, y) ▸ bound t (x, y)⟩

/-! ### Step 4 -/

/-- Step 4: the events `X_t ∈ B` and `Y_t ∈ B` differ only if the walkers have not met. -/
lemma difference (h : Chain P) (t : ℕ) (x y : S) (B : Finset S) :
    |inSet P t x B - inSet P t y B| ≤ notMet (pair P) t (x, y) := by
  classical
  have W := (pair_coupled h).chain
  rw [← differ_eq_notMet pair_stay, ← pair_fst h t x y B, ← pair_snd h t x y B, abs_sub_le_iff,
    sub_le_iff_le_add', sub_le_iff_le_add']
  unfold inSet differ
  rw [← paths_add, ← paths_add]
  constructor <;> refine paths_mono W t _ fun l => ?_ <;> rcases l[t]? with _ | ⟨u, v⟩
  · simp
  · by_cases e : u = v
    · simp [e]
    · by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [e, hu, hv]
  · simp
  · by_cases e : u = v
    · simp [e]
    · by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [e, hu, hv]

/-- (b) implies (a). -/
lemma forgetful_of_bound {c θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (bound : ∀ x y t (B : Finset S), |inSet P t x B - inSet P t y B| ≤ c * θ ^ t) :
    Forgetful P := by
  intro x y z
  have lim : Tendsto (fun t => c * θ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul c
  refine squeeze_zero_norm (fun t => ?_) lim
  have := bound x y t {z}
  rwa [inSet_eq, inSet_eq, event, event, sum_singleton, sum_singleton] at this

/-! ### Step 5 -/

/-- `π(B)` is the mean of the chances `P_y(X_t ∈ B)` with the weights `π_y`. -/
lemma equilibrium {π : S → ℝ} (st : π ᵥ* P = π) (t : ℕ) (B : Finset S) :
    event π B = ∑ y, π y * inSet P t y B := by
  simp only [inSet_eq, event, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => (congrFun (invariant st t) z).symm

/-- Step 5: the distance from the equilibrium is a mean of the differences in Step 4. -/
lemma to_equilibrium {π : S → ℝ} (hπ : π ∈ simplex S) (st : π ᵥ* P = π) {t : ℕ} {ε : ℝ} (x : S)
    (B : Finset S) (bound : ∀ y, |inSet P t x B - inSet P t y B| ≤ ε) :
    |inSet P t x B - event π B| ≤ ε := by
  have e : inSet P t x B - event π B = ∑ y, π y * (inSet P t x B - inSet P t y B) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ.2, one_mul, ← equilibrium st t B]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y, |π y * (inSet P t x B - inSet P t y B)| ≤ ∑ y, π y * ε := sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hπ.1 y)]
        exact mul_le_mul_of_nonneg_left (bound y) (hπ.1 y)
    _ = ε := by rw [← sum_mul, hπ.2, one_mul]

/-- prob.mixing.forgets.proof. The two statements are equivalent, and if they hold, there is exactly
one stationary distribution `π`, and the chance of every event tends to `π(B)` exponentially fast,
uniformly in the start. -/
theorem forgets [Nonempty S] (h : Chain P) :
    (Forgetful P ↔ Meets P) ∧
    (Forgetful P ∨ Meets P → ∃ π ∈ simplex S, π ᵥ* P = π ∧
      (∀ μ ∈ simplex S, μ ᵥ* P = μ → μ = π) ∧
      ∃ c θ : ℝ, 0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
        ∀ (x : S) (B : Finset S) (t : ℕ), |inSet P t x B - event π B| ≤ c * θ ^ t) := by
  have ab : Forgetful P → Meets P := fun a x y => meet_of_tendsto h x y (a x y)
  have fast (b : Meets P) : ∃ c θ : ℝ, 0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ x y t (B : Finset S), |inSet P t x B - inSet P t y B| ≤ c * θ ^ t := by
    obtain ⟨c, θ, hc, h0, h1, bound⟩ := not_met h b
    exact ⟨c, θ, hc, h0, h1, fun x y t B => (difference h t x y B).trans (bound x y t)⟩
  refine ⟨⟨ab, fun b => ?_⟩, fun ob => ?_⟩
  · obtain ⟨c, θ, -, h0, h1, bound⟩ := fast b
    exact forgetful_of_bound h0 h1 bound
  obtain ⟨c, θ, hc, h0, h1, bound⟩ := fast (ob.elim ab id)
  obtain ⟨π, hπ, st⟩ := absolute h
  have near {μ : S → ℝ} (hμ : μ ∈ simplex S) (sμ : μ ᵥ* P = μ) (x : S) (B : Finset S) (t : ℕ) :
      |inSet P t x B - event μ B| ≤ c * θ ^ t :=
    to_equilibrium hμ sμ x B fun y => bound x y t B
  refine ⟨π, hπ, st, fun μ hμ sμ => ?_, c, θ, hc, h0, h1, near hπ st⟩
  -- the limit determines `π(B)`
  have lim : Tendsto (fun t => c * θ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul c
  have tends {ν : S → ℝ} (hν : ν ∈ simplex S) (sν : ν ᵥ* P = ν) (z : S) :
      Tendsto (fun t => inSet P t z ({z} : Finset S)) atTop (𝓝 (ν z)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) lim)
    simpa [event] using near hν sν z {z} t
  funext z
  exact tendsto_nhds_unique (tends hμ sμ z) (tends hπ st z)

end Arche.Lessons.Next.N12Chains.Forgets
