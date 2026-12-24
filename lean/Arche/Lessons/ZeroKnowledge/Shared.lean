import Arche.Lessons.ZeroKnowledge.Repetition
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Common tools for the files on zero knowledge

Shuffled graphs, expected values, a round that is repeated (the transcript of `t` rounds that
depend on the past), and the loop "try again until an attempt succeeds" with its number of attempts.
-/

namespace Arche.Lessons.ZeroKnowledge.Shared

open scoped ENNReal
open Repetition

/-! ### Shuffled graphs -/

section graphs
variable {n : ℕ}

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- `σ(G)`: the graph with the edges `{σ x, σ y}` for all edges `{x, y}` of `G`. -/
def shuffle (σ : Perm n) (G : Graph n) : Graph n := G.map σ

/-- Two graphs are isomorphic if one is a shuffled copy of the other. -/
def Isomorphic (G G' : Graph n) : Prop := ∃ σ, shuffle σ G = G'

@[simp] lemma shuffle_adj (σ : Perm n) (G : Graph n) (x y : Fin n) :
    (shuffle σ G).Adj (σ x) (σ y) ↔ G.Adj x y := by
  rw [shuffle, SimpleGraph.map_adj']
  constructor
  · rintro ⟨-, u, v, h, hu, hv⟩
    rwa [σ.injective hu, σ.injective hv] at h
  · exact fun h => ⟨σ.injective.ne h.ne, x, y, h, rfl, rfl⟩

lemma shuffle_mul (σ τ : Perm n) (G : Graph n) : shuffle (σ * τ) G = shuffle σ (shuffle τ G) := by
  ext x y
  obtain ⟨x, rfl⟩ := (σ * τ).surjective x
  obtain ⟨y, rfl⟩ := (σ * τ).surjective y
  rw [shuffle_adj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shuffle_adj, shuffle_adj]

@[simp] lemma shuffle_one (G : Graph n) : shuffle 1 G = G := by
  ext x y; exact shuffle_adj 1 G x y

lemma shuffle_inv {σ : Perm n} {G G' : Graph n} (h : shuffle σ G = G') : shuffle σ⁻¹ G' = G := by
  rw [← h, ← shuffle_mul]; simp

lemma Isomorphic.symm {G G' : Graph n} : Isomorphic G G' → Isomorphic G' G
  | ⟨σ, h⟩ => ⟨σ⁻¹, shuffle_inv h⟩

lemma Isomorphic.trans {G G' G'' : Graph n} : Isomorphic G G' → Isomorphic G' G'' → Isomorphic G G''
  | ⟨σ, h⟩, ⟨τ, h'⟩ => ⟨τ * σ, by rw [shuffle_mul, h, h']⟩

open Classical in
/-- The number of the permutations `σ` with `σ(G) = H`. -/
noncomputable def copies (G H : Graph n) : ℕ := (Finset.univ.filter fun σ => shuffle σ G = H).card

/-- `σ ↦ σ φ` is a bijection of the permutations with `σ(φ(G)) = H` onto those with `σ(G) = H`. -/
lemma copies_shuffle (φ : Perm n) (G H : Graph n) : copies (shuffle φ G) H = copies G H := by
  classical
  unfold copies
  refine Finset.card_bij (fun σ _ => σ * φ) (fun σ h => ?_) (fun σ _ τ _ h => ?_) fun τ h => ?_
  · simpa [shuffle_mul] using h
  · exact mul_right_cancel h
  · exact ⟨τ * φ⁻¹, by simpa [← shuffle_mul] using h, by simp⟩

/-- `G_b`, where `false` stands for `0` and `true` for `1`. -/
def side (G₀ G₁ : Graph n) (b : Bool) : Graph n := if b then G₁ else G₀

end graphs

/-! ### Uniform choices and expected values -/

section expected
variable {Ω Ω' α : Type*}

/-- Each element of the finite set `Ω` has the same probability. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ => (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

@[simp] lemma uniform_apply [Fintype Ω] [Nonempty Ω] (w : Ω) :
    uniform Ω w = (Fintype.card Ω : ℝ≥0∞)⁻¹ := rfl

lemma uniform_map [Fintype Ω] [Nonempty Ω] [DecidableEq Ω'] (f : Ω → Ω') (a : Ω') :
    ((uniform Ω).map f) a =
      (Finset.univ.filter fun w => f w = a).card * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniform_apply, eq_comm (a := a)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma uniform_prob [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) [DecidablePred A] :
    prob (uniform Ω) A =
      (Finset.univ.filter A).card * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  classical
  rw [prob_eq_tsum, tsum_fintype]
  simp only [uniform_apply, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

/-- The expected value of `f`. -/
noncomputable def expected (μ : PMF Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ := ∑' w, μ w * f w

lemma expected_pure (w : Ω) (f : Ω → ℝ≥0∞) : expected (PMF.pure w) f = f w := by
  classical
  unfold expected
  rw [tsum_eq_single w fun v hv => by simp [hv]]
  simp

lemma expected_const (μ : PMF Ω) (c : ℝ≥0∞) : expected μ (fun _ => c) = c := by
  rw [expected, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

lemma expected_add (μ : PMF Ω) (f g : Ω → ℝ≥0∞) :
    expected μ (fun w => f w + g w) = expected μ f + expected μ g := by
  simp only [expected, mul_add, tsum_add]

lemma expected_bind (μ : PMF Ω) (q : Ω → PMF Ω') (f : Ω' → ℝ≥0∞) :
    expected (μ.bind q) f = expected μ fun w => expected (q w) f := by
  simp only [expected, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_assoc _ _ _

lemma expected_map (μ : PMF Ω) (g : Ω → Ω') (f : Ω' → ℝ≥0∞) :
    expected (μ.map g) f = expected μ fun w => f (g w) := by
  rw [← PMF.bind_pure_comp, expected_bind]
  exact tsum_congr fun w => by simp only [Function.comp_apply, expected_pure]

/-! ### Rounds one after the other -/

/-- What is received in `t` rounds, if `round h` is the distribution of what is received in the next
round after `h` has been received in the earlier ones. -/
noncomputable def rounds (round : List α → PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | t + 1 => (rounds round t).bind fun h => (round h).map fun a => h ++ [a]

/-- The same for rounds that also count something, for example attempts: the numbers are added. -/
noncomputable def countedRounds (round : List α → PMF (ℕ × α)) : ℕ → PMF (ℕ × List α)
  | 0 => PMF.pure (0, [])
  | t + 1 => (countedRounds round t).bind fun s =>
      (round s.2).map fun a => (s.1 + a.1, s.2 ++ [a.2])

/-- If one forgets the numbers, only the distribution of each single round matters. -/
lemma countedRounds_snd {round : List α → PMF (ℕ × α)} {round' : List α → PMF α}
    (h : ∀ l, (round l).map Prod.snd = round' l) (t : ℕ) :
    (countedRounds round t).map Prod.snd = rounds round' t := by
  induction t with
  | zero => simp [countedRounds, rounds, PMF.pure_map]
  | succ t ih =>
    rw [countedRounds, rounds, ← ih, PMF.map_bind, PMF.bind_map]
    congr 1; funext s
    simp only [Function.comp_apply, ← h, PMF.map_comp]
    rfl

/-- If each round needs `c` attempts on average, then `t` rounds need `t c`. -/
lemma countedRounds_expected {round : List α → PMF (ℕ × α)} {c : ℝ≥0∞}
    (h : ∀ l, expected (round l) (fun a => a.1) = c) (t : ℕ) :
    expected (countedRounds round t) (fun s => s.1) = t * c := by
  induction t with
  | zero => simp [countedRounds, expected_pure]
  | succ t ih =>
    rw [countedRounds, expected_bind]
    simp only [expected_map, Nat.cast_add, expected_add, expected_const, h]
    rw [ih]; push_cast; ring

end expected

/-! ### Try again until an attempt succeeds -/

section loop
variable {α : Type*}

lemma tsum_option (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' x, f (some x) := by
  classical
  have h (o : Option α) : f o = (if o = none then f none else 0) + o.elim 0 fun x => f (some x) := by
    cases o <;> simp
  rw [tsum_congr h, tsum_add, tsum_ite_eq,
    ← (Option.some_injective α).tsum_eq (f := fun o : Option α => o.elim 0 fun x => f (some x))]
  · rfl
  · rintro (_ | x) hx
    · simp at hx
    · exact ⟨x, rfl⟩

lemma sum_some (p : PMF (Option α)) : ∑' x, p (some x) = 1 - p none := by
  have h := p.tsum_coe
  rw [tsum_option] at h
  rw [← h, ENNReal.add_sub_cancel_left (p.apply_ne_top _)]

lemma fail_lt {p : PMF (Option α)} (h : p none ≠ 1) : p none < 1 := lt_of_le_of_ne (p.coe_le_one _) h

/-- `y.1` failures and then the result `y.2`. -/
noncomputable def failures (p : PMF (Option α)) (h : p none ≠ 1) : PMF (ℕ × α) :=
  ⟨fun y => p none ^ y.1 * p (some y.2), by
    rw [CompleteLattice.summable.hasSum_iff, tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_some, ENNReal.tsum_geometric]
    exact ENNReal.inv_mul_cancel (tsub_pos_of_lt (fail_lt h)).ne' (by simp)⟩

lemma failures_apply (p : PMF (Option α)) (h : p none ≠ 1) (y : ℕ × α) :
    failures p h y = p none ^ y.1 * p (some y.2) := rfl

/-- `p` is one attempt, which gives a result or fails (`none`). The attempt is repeated with new
random choices until it succeeds. The result is written down together with the number of attempts:
`k + 1` attempts with the result `x` have the probability `p(none) ^ k * p(x)`. By `loop_eq` and
`loop_unique` this is the only distribution that satisfies the equation of the loop. If each
attempt fails with certainty, the loop never ends, and the value `(0, default)` is a convention. -/
noncomputable def loop [Inhabited α] (p : PMF (Option α)) : PMF (ℕ × α) :=
  open Classical in
  if h : p none ≠ 1 then
    (failures p h).map fun y => (y.1 + 1, y.2)
  else PMF.pure (0, default)

variable [Inhabited α] {p : PMF (Option α)}

lemma loop_succ (h : p none ≠ 1) (k : ℕ) (x : α) :
    loop p (k + 1, x) = p none ^ k * p (some x) := by
  classical
  rw [loop, dite_eq_left h, PMF.map_apply, tsum_eq_single (k, x)]
  · simp [failures_apply]
  · rintro ⟨j, y⟩ hy
    rw [ite_eq_right]
    intro e; apply hy; simpa [eq_comm] using e

lemma loop_zero (h : p none ≠ 1) (x : α) : loop p (0, x) = 0 := by
  classical
  rw [loop, dite_eq_left h, PMF.map_apply]
  simp

/-- One attempt, and then the loop `L` again if it has failed. -/
noncomputable def tryThen (p : PMF (Option α)) (L : PMF (ℕ × α)) : PMF (ℕ × α) :=
  p.bind fun o => o.elim (L.map fun y => (y.1 + 1, y.2)) fun x => PMF.pure (1, x)

omit [Inhabited α] in
lemma tryThen_zero (L : PMF (ℕ × α)) (x : α) : tryThen p L (0, x) = 0 := by
  classical
  rw [tryThen, PMF.bind_apply, tsum_option]
  simp [PMF.map_apply, PMF.pure_apply]

omit [Inhabited α] in
lemma tryThen_succ (L : PMF (ℕ × α)) (k : ℕ) (x : α) :
    tryThen p L (k + 1, x) = p none * L (k, x) + if k = 0 then p (some x) else 0 := by
  classical
  rw [tryThen, PMF.bind_apply, tsum_option]
  congr 1
  · simp only [Option.elim_none]
    rw [PMF.map_apply, tsum_eq_single (k, x)]
    · simp
    · rintro ⟨j, y⟩ hy
      rw [ite_eq_right]
      intro e; apply hy; simpa [eq_comm] using e
  · simp only [Option.elim_some, PMF.pure_apply, Prod.mk.injEq, add_eq_right]
    rw [tsum_eq_single x fun y hy => by simp [hy.symm]]
    simp

/-- The equation of the loop: attempt once, stop after a success, begin again after a failure. -/
theorem loop_eq (h : p none ≠ 1) : loop p = tryThen p (loop p) := by
  ext ⟨k, x⟩
  match k with
  | 0 => rw [loop_zero h, tryThen_zero]
  | 1 => rw [tryThen_succ, loop_succ h, loop_zero h]; simp
  | k + 2 => rw [tryThen_succ, loop_succ h, loop_succ h, pow_succ]; simp; ring

/-- No other distribution satisfies this equation. -/
theorem loop_unique (h : p none ≠ 1) {L : PMF (ℕ × α)} (hL : L = tryThen p L) : L = loop p := by
  have h₀ (x : α) : L (0, x) = 0 := by rw [hL, tryThen_zero]
  have h₁ (k : ℕ) (x : α) : L (k + 1, x) = p none ^ k * p (some x) := by
    induction k with
    | zero => rw [hL, tryThen_succ, h₀]; simp
    | succ k ih => rw [hL, tryThen_succ, ih, pow_succ]; simp; ring
  ext ⟨k, x⟩
  cases k with
  | zero => rw [h₀, loop_zero h]
  | succ k => rw [h₁, loop_succ h]

lemma tsum_loop (h : p none ≠ 1) (f : ℕ × α → ℝ≥0∞) :
    ∑' y, loop p y * f y = ∑' k, ∑' x, p none ^ k * p (some x) * f (k + 1, x) := by
  rw [tsum_prod', tsum_eq_zero_add' CompleteLattice.summable]
  simp only [loop_zero h, loop_succ h, zero_mul, tsum_zero, zero_add]

/-- The result of the loop has the distribution of an attempt under the condition of success. -/
theorem loop_result (h : p none ≠ 1) (x : α) :
    (loop p).map Prod.snd x = p (some x) / (1 - p none) := by
  classical
  have : (loop p).map Prod.snd x = ∑' y, loop p y * if x = y.2 then 1 else 0 := by
    rw [PMF.map_apply]; exact tsum_congr fun y => by simp
  rw [this, tsum_loop h]
  have (k : ℕ) : ∑' y, p none ^ k * p (some y) * (if x = y then 1 else 0) =
      p none ^ k * p (some x) := by
    rw [tsum_eq_single x fun y hy => by simp [hy.symm]]; simp
  simp only [this]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.div_eq_inv_mul]

lemma tsum_succ_mul_pow (q : ℝ≥0∞) : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * q ^ k = ((1 - q)⁻¹) ^ 2 := by
  have h (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0∞) * q ^ k = ∑' j, if j ≤ k then q ^ k else 0 := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj => by
      rw [ite_eq_right]; simpa [Nat.lt_succ_iff] using hj]
    rw [Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp
  simp only [h]
  rw [tsum_comm]
  have h' (j : ℕ) : (∑' k, if j ≤ k then q ^ k else 0) = q ^ j * (1 - q)⁻¹ := by
    rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := j), Finset.sum_eq_zero, zero_add]
    · simp only [Nat.le_add_left, ite_true, pow_add, ENNReal.tsum_mul_right,
        ENNReal.tsum_geometric]
      exact mul_comm _ _
    · intro i hi; rw [ite_eq_right]; simpa using hi
  simp only [h', ENNReal.tsum_mul_right, ENNReal.tsum_geometric, sq]

/-- If an attempt succeeds with probability `1 - q`, there are `1 / (1 - q)` attempts on average. -/
theorem loop_attempts (h : p none ≠ 1) :
    expected (loop p) (fun y => y.1) = (1 - p none)⁻¹ := by
  rw [expected, tsum_loop h]
  have (k : ℕ) : ∑' x, p none ^ k * p (some x) * ((k + 1 : ℕ) : ℝ≥0∞) =
      (1 - p none) * (((k + 1 : ℕ) : ℝ≥0∞) * p none ^ k) := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, sum_some]; ring
  simp only [this]
  rw [ENNReal.tsum_mul_left, tsum_succ_mul_pow, sq, ← mul_assoc,
    ENNReal.mul_inv_cancel (tsub_pos_of_lt (fail_lt h)).ne' (by simp), one_mul]

end loop

end Arche.Lessons.ZeroKnowledge.Shared
