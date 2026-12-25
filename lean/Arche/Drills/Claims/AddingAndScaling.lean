import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/adding-scaling.yaml` assert. -/

namespace Arche.Drills.Claims.AddingAndScaling

/-! ### Every lamp has a button -/

section Lamps

variable {L : Type*} [Fintype L] [DecidableEq L] (G : SimpleGraph L) [DecidableRel G.Adj]

/-- The pattern that is reached from the dark one when the buttons `j` with `x j = 1` are pressed. A lamp is
lit (`1`) if an odd number of buttons was pressed among its own and those of the lamps joined to it. The
wires are the edges of the graph `G`. -/
def press : (L → ZMod 2) →ₗ[ZMod 2] (L → ZMod 2) where
  toFun x i := ∑ j, if j = i ∨ G.Adj j i then x j else 0
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- One press of the button `j`, as the rules say: the lamp `j` and every lamp joined to it change between
dark (`0`) and lit (`1`), and the others stay as they are. -/
def switch (s : L → ZMod 2) (j : L) : L → ZMod 2 :=
  fun i => if j = i ∨ G.Adj j i then s i + 1 else s i

/-- Pressing buttons one after another, beginning with a pattern `s`, adds to `s` the pattern of the linear
map for the numbers of presses. So the order does not matter, and two presses of a button cancel. -/
theorem switch_all (l : List L) (s : L → ZMod 2) :
    l.foldl (switch G) s = s + press G (fun j => (l.count j : ZMod 2)) := by
  induction l generalizing s with
  | nil =>
    have h : (fun j : L => ((([] : List L).count j : ℕ) : ZMod 2)) = 0 := by ext; simp
    rw [h, map_zero, add_zero, List.foldl_nil]
  | cons a l ih =>
    have h : (fun j => (((a :: l).count j : ℕ) : ZMod 2)) =
        (fun j => ((l.count j : ℕ) : ZMod 2)) + Pi.single a 1 := by
      ext j
      by_cases hj : j = a
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have h1 : switch G s a = s + press G (Pi.single a 1) := by
      ext i
      have : press G (Pi.single a 1) i = if a = i ∨ G.Adj a i then 1 else 0 := by
        change (∑ j, if j = i ∨ G.Adj j i then (Pi.single a 1 : L → ZMod 2) j else 0) = _
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      rw [Pi.add_apply, this]
      unfold switch
      split_ifs <;> simp
    rw [List.foldl_cons, ih, h, map_add, h1]
    abel

end Lamps

/-- The network of `n` lamps in a row, each joined to its neighbours. -/
abbrev row (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.pathGraph n

instance (n : ℕ) : DecidableRel (row n).Adj := fun _ _ =>
  decidable_of_iff _ SimpleGraph.pathGraph_adj.symm

/-- The buttons `x` of a row of `n` lamps, written at the places `1, …, n`, with `0` at all others. -/
def spread {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) : ZMod 2 :=
  ∑ j : Fin n, if (j : ℕ) + 1 = k then x j else 0

theorem spread_succ {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) : spread x (i + 1) = x i := by
  rw [spread, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Fin.val_inj, hj]
  · simp

theorem spread_zero {n : ℕ} (x : Fin n → ZMod 2) : spread x 0 = 0 := by simp [spread]

theorem spread_last {n : ℕ} (x : Fin n → ZMod 2) : spread x (n + 1) = 0 :=
  Finset.sum_eq_zero fun j _ => by simp [j.2.ne]

theorem press_row {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    press (row n) x i = spread x i + spread x (i + 1) + spread x (i + 2) := by
  change (∑ j, if j = i ∨ (row n).Adj j i then x j else 0) = _
  simp only [spread, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [SimpleGraph.pathGraph_adj, Fin.ext_iff]
  split_ifs <;> first | omega | simp

/-- A row of `n` lamps: the map is injective exactly if `n` does not leave the remainder `2` by `3`. -/
theorem row_injective (n : ℕ) : Function.Injective (press (row n)) ↔ n % 3 ≠ 2 := by
  have two : ∀ a b : ZMod 2, a + b + 0 = 0 → a = b := by decide
  have rec' : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide
  constructor
  · intro h hn
    let x : Fin n → ZMod 2 := fun j => if (j : ℕ) % 3 = 2 then 0 else 1
    have hs : ∀ k, k ≤ n + 1 → spread x k = if k % 3 = 0 then 0 else 1 := by
      intro k hk
      rcases k with _ | k
      · simp [spread_zero]
      · rcases Nat.lt_or_ge k n with h' | h'
        · rw [spread_succ x ⟨k, h'⟩]
          change (if k % 3 = 2 then (0 : ZMod 2) else 1) = _
          split_ifs <;> first | rfl | omega
        · obtain rfl : k = n := by omega
          rw [spread_last, ite_eq_left (by omega)]
    have h0 : press (row n) x = 0 := by
      ext i
      rw [press_row, hs _ (by omega), hs _ (by omega), hs _ (by omega)]
      have : (i : ℕ) % 3 = 0 ∨ (i : ℕ) % 3 = 1 ∨ (i : ℕ) % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [Nat.add_mod, h] <;> decide
    have h1 := congrFun (h (h0.trans (map_zero _).symm)) ⟨0, by omega⟩
    simp [x] at h1
  · intro hn
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have step : ∀ k < n, spread x (k + 2) = spread x k + spread x (k + 1) := fun k hk =>
      rec' _ _ _ ((press_row x ⟨k, hk⟩).symm.trans (congrFun hx ⟨k, hk⟩))
    have form : ∀ k ≤ n + 1, spread x k = if k % 3 = 0 then 0 else spread x 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k with
        | 0 => simp [spread_zero]
        | 1 => simp
        | k + 2 =>
          rw [step k (by omega), ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
          have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases this with h | h | h <;> simp [Nat.add_mod, h, CharTwo.add_self_eq_zero]
    have h1 : spread x 1 = 0 := by
      have h := form (n + 1) le_rfl
      rw [spread_last, ite_eq_right (by omega)] at h
      exact h.symm
    ext i
    rw [← spread_succ x i, form _ (by omega), h1]
    simp

/-- Assignment `lamps`, its note. For lamps in a row, pressing a set of buttons is a linear map over the
field with two elements: whoever presses buttons one after another, beginning in the dark, reaches the
pattern that `press` gives. Every pattern can be reached with `3` and with `4` lamps, and not with `2` and
with `5`. In general every pattern can be reached with `n` lamps if and only if `n` does not leave the
remainder `2` when it is divided by `3`, and exactly then different sets of buttons give different
patterns. -/
theorem lamps_in_a_row :
    Function.Surjective (press (row 3)) ∧ Function.Surjective (press (row 4)) ∧
    ¬ Function.Surjective (press (row 2)) ∧ ¬ Function.Surjective (press (row 5)) ∧
    (∀ n : ℕ, Function.Surjective (press (row n)) ↔ n % 3 ≠ 2) ∧
    (∀ n : ℕ, Function.Bijective (press (row n)) ↔ n % 3 ≠ 2) ∧
    (∀ (n : ℕ) (l : List (Fin n)),
      l.foldl (switch (row n)) 0 = press (row n) (fun j => (l.count j : ZMod 2))) := by
  have sur : ∀ n : ℕ, Function.Surjective (press (row n)) ↔ n % 3 ≠ 2 := fun n =>
    Finite.injective_iff_surjective.symm.trans (row_injective n)
  refine ⟨(sur 3).2 (by decide), (sur 4).2 (by decide), fun h => (sur 2).1 h rfl,
    fun h => (sur 5).1 h rfl, sur, fun n => ?_, fun n l => ?_⟩
  · exact ⟨fun h => (sur n).1 h.2, fun h => ⟨(row_injective n).2 h, (sur n).2 h⟩⟩
  · rw [switch_all, zero_add]

/-! ### Up to what? -/

/-- The relation `r` is respected by sums and by multiples, so that classes can be added and scaled. -/
def Respected (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (r : Setoid V) : Prop :=
  (∀ v v' w w' : V, r v v' → r w w' → r (v + w) (v' + w')) ∧
    ∀ (c : K) (v v' : V), r v v' → r (c • v) (c • v')

/-- Assignment `up-to`, its fourth part and its note. For every vector space and every equivalence relation
`~` on it: `~` is respected by sums and by multiples if and only if there is a subspace `W` such that
`v ~ w` holds exactly when `v - w` is in `W`. Then `W` is the class of `0`, so there is only one such `W`.
The angles: the integer multiples of a real number `t ≠ 0` (a full turn) are not a subspace of the real
line. "Equal up to a multiple of `t`" is respected by sums, but it is not respected by multiples. -/
theorem up_to :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (r : Setoid V),
      (Respected K r ↔ ∃ W : Submodule K V, ∀ v w, r v w ↔ v - w ∈ W) ∧
      ∀ W : Submodule K V, (∀ v w, r v w ↔ v - w ∈ W) → (W : Set V) = {v | r v 0}) ∧
    (∀ t : ℝ, t ≠ 0 →
      (¬ ∃ W : Submodule ℝ ℝ, (W : Set ℝ) = {x | ∃ k : ℤ, x = k * t}) ∧
      (∀ x x' y y' : ℝ, (∃ k : ℤ, x - x' = k * t) → (∃ k : ℤ, y - y' = k * t) →
        ∃ k : ℤ, (x + y) - (x' + y') = k * t) ∧
      ¬ ∀ c x x' : ℝ, (∃ k : ℤ, x - x' = k * t) → ∃ k : ℤ, c * x - c * x' = k * t) := by
  have half : ∀ t : ℝ, t ≠ 0 → ¬ ∃ k : ℤ, 1 / 2 * t = k * t := by
    rintro t ht ⟨k, hk⟩
    have h : (1 : ℝ) = 2 * k := by
      have := mul_right_cancel₀ ht hk
      linarith
    have h' : (1 : ℤ) = 2 * k := by exact_mod_cast h
    omega
  refine ⟨fun K V _ _ _ r => ⟨⟨fun ⟨ha, hs⟩ => ?_, ?_⟩, fun W hW => ?_⟩, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · refine ⟨{ carrier := {v | r v 0}
              zero_mem' := r.refl 0
              add_mem' := fun {v w} hv hw => by simpa using ha v 0 w 0 hv hw
              smul_mem' := fun c v hv => by simpa using hs c v 0 hv }, fun v w => ?_⟩
    change r v w ↔ r (v - w) 0
    constructor
    · intro h
      simpa [sub_eq_add_neg] using ha v w (-w) (-w) h (r.refl _)
    · intro h
      simpa using ha (v - w) 0 w w h (r.refl _)
  · rintro ⟨W, hW⟩
    refine ⟨fun v v' w w' hv hw => ?_, fun c v v' hv => ?_⟩
    · rw [hW] at *
      rw [add_sub_add_comm]
      exact W.add_mem hv hw
    · rw [hW] at *
      rw [← smul_sub]
      exact W.smul_mem c hv
  · ext v
    change v ∈ W ↔ r v 0
    rw [hW, sub_zero]
  · rintro ⟨W, hW⟩
    have h1 : t ∈ (W : Set ℝ) := hW ▸ ⟨1, by simp⟩
    have h2 : (1 / 2 : ℝ) • t ∈ (W : Set ℝ) := W.smul_mem _ h1
    rw [hW] at h2
    exact half t ht h2
  · rintro x x' y y' ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k + m, by push_cast; linarith⟩
  · intro h
    obtain ⟨k, hk⟩ := h (1 / 2) t 0 ⟨1, by simp⟩
    exact half t ht ⟨k, by simpa using hk⟩

/-- The plane, with its usual distance. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Two triangles, given by their three corners, count as one if a map of the plane to itself that keeps all
distances takes the corners of the first to those of the second. These maps are the results of moving,
turning and reflecting. -/
def Congruent (T T' : Fin 3 → Plane) : Prop := ∃ g : Plane ≃ᵢ Plane, ∀ i, T' i = g (T i)

/-- Assignment `up-to`, the six examples of its first part. Four of them are of the kind "a subspace made
zero", in this sense. Two differentiable functions on the real line have the same derivative exactly if they
differ by a constant. Two lists of heights have the same differences exactly if they differ by a constant.
Two real polynomials have the same values at `0`, `1` and `2` exactly if they differ by a multiple of
`x(x - 1)(x - 2)`. Two sequences have the same `a (n + 1) - 2 * a n` for all `n` exactly if they differ by a
multiple of `1, 2, 4, 8, …`; and if one sequence has the rule `a (n + 1) = 2 * a n + 3`, then the others with
this rule are the ones that differ from it by such a multiple. But the sequences with this rule are not
themselves a subspace. The two others are not of this kind. For the angles this is in `up_to`. For triangles,
"equal up to moving, turning and reflecting" is not respected by adding corner by corner. -/
theorem up_to_six :
    (∀ F G : ℝ → ℝ, Differentiable ℝ F → Differentiable ℝ G →
      (deriv F = deriv G ↔ ∃ c : ℝ, ∀ x, F x = G x + c)) ∧
    (∀ (S : Type*) (h h' : S → ℝ), (∀ i j, h i - h j = h' i - h' j) ↔ ∃ c : ℝ, ∀ i, h i = h' i + c) ∧
    (∀ p q : Polynomial ℝ, (p.eval 0 = q.eval 0 ∧ p.eval 1 = q.eval 1 ∧ p.eval 2 = q.eval 2) ↔
      ∃ m : Polynomial ℝ, p - q = m * (.X * (.X - 1) * (.X - 2))) ∧
    (∀ a b : ℕ → ℝ, (∀ n, b (n + 1) - 2 * b n = a (n + 1) - 2 * a n) ↔
      ∃ c : ℝ, ∀ n, b n = a n + c * 2 ^ n) ∧
    (∀ a b : ℕ → ℝ, (∀ n, a (n + 1) = 2 * a n + 3) →
      ((∀ n, b (n + 1) = 2 * b n + 3) ↔ ∃ c : ℝ, ∀ n, b n = a n + c * 2 ^ n)) ∧
    (¬ ∃ W : Submodule ℝ (ℕ → ℝ), (W : Set (ℕ → ℝ)) = {a | ∀ n, a (n + 1) = 2 * a n + 3}) ∧
    (¬ ∀ T T' U U' : Fin 3 → Plane, Congruent T T' → Congruent U U' →
      Congruent (T + U) (T' + U')) := by
  have seq : ∀ a b : ℕ → ℝ, (∀ n, b (n + 1) - 2 * b n = a (n + 1) - 2 * a n) ↔
      ∃ c : ℝ, ∀ n, b n = a n + c * 2 ^ n := by
    refine fun a b => ⟨fun h => ⟨b 0 - a 0, fun n => ?_⟩, ?_⟩
    · induction n with
      | zero => simp
      | succ n ih => linear_combination h n + 2 * ih
    · rintro ⟨c, hc⟩ n
      rw [hc, hc]
      ring
  refine ⟨fun F G hF hG => ⟨fun h => ⟨F 0 - G 0, fun x => ?_⟩, ?_⟩, fun S h h' => ⟨fun H => ?_, ?_⟩,
    fun p q => ⟨?_, ?_⟩, seq, fun a b ha => ?_, ?_, ?_⟩
  · have := is_const_of_deriv_eq_zero (f := F - G) (hF.sub hG) (fun x => by
      rw [deriv_sub (hF x) (hG x), h, sub_self]) x 0
    simp only [Pi.sub_apply] at this
    linarith
  · rintro ⟨c, hc⟩
    rw [funext hc]
    ext x
    simp
  · rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
    · exact ⟨0, fun i => hS.elim i⟩
    · exact ⟨h s - h' s, fun i => by linarith [H i s]⟩
  · rintro ⟨c, hc⟩ i j
    rw [hc, hc]
    ring
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.2
      (show (p - q).IsRoot 0 by simp [Polynomial.IsRoot, h0])
    have hu1 : u.IsRoot 1 := by
      have h := congrArg (Polynomial.eval 1) hu
      simp [h1] at h
      exact h.symm
    obtain ⟨v, hv⟩ := Polynomial.dvd_iff_isRoot.2 hu1
    have hv2 : v.IsRoot 2 := by
      have h := congrArg (Polynomial.eval 2) hu
      rw [hv] at h
      norm_num [h2] at h
      exact h
    obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.2 hv2
    refine ⟨w, ?_⟩
    rw [hu, hv, hw]
    have e2 : (Polynomial.C 2 : Polynomial ℝ) = 2 := rfl
    rw [Polynomial.C_0, Polynomial.C_1, e2]
    ring
  · rintro ⟨m, hm⟩
    have h := fun t => congrArg (Polynomial.eval t) hm
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [← seq]
    exact forall_congr' fun n => by rw [ha n]; constructor <;> intro h <;> linarith
  · rintro ⟨W, hW⟩
    have h : (0 : ℕ → ℝ) ∈ {a : ℕ → ℝ | ∀ n, a (n + 1) = 2 * a n + 3} := hW ▸ W.zero_mem
    have := h 0
    norm_num at this
  · intro h
    let T : Fin 3 → Plane := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    obtain ⟨g, hg⟩ := h T T T (-T) ⟨IsometryEquiv.refl _, fun _ => rfl⟩
      ⟨(LinearIsometryEquiv.neg ℝ).toIsometryEquiv, fun _ => rfl⟩
    have e : g ((T + T) 0) = g ((T + T) 1) := by rw [← hg, ← hg]; simp
    have e' := congrFun (congrArg WithLp.ofLp (g.injective e)) 0
    norm_num [T] at e'

/-! ### Magic squares as a space -/

/-- A square of `3 × 3` cells with an entry in each. The entry `M i j` stands in the row `i` and the column
`j`. -/
abbrev Square (R : Type*) : Type _ := Fin 3 → Fin 3 → R

/-- The three rows, the three columns and the two diagonals of `M` all have the sum `s`. -/
def IsMagic {R : Type*} [Add R] (M : Square R) (s : R) : Prop :=
  (∀ i, M i 0 + M i 1 + M i 2 = s) ∧ (∀ j, M 0 j + M 1 j + M 2 j = s) ∧
    M 0 0 + M 1 1 + M 2 2 = s ∧ M 0 2 + M 1 1 + M 2 0 = s

instance (N : Square ℕ) (s : ℕ) : Decidable (IsMagic N s) := by unfold IsMagic; infer_instance

/-- The space of all magic squares of real numbers. -/
def Magic : Submodule ℝ (Square ℝ) where
  carrier := {M | ∃ s, IsMagic M s}
  zero_mem' := ⟨0, by simp [IsMagic]⟩
  add_mem' := by
    rintro M N ⟨s, h1, h2, h3, h4⟩ ⟨t, k1, k2, k3, k4⟩
    refine ⟨s + t, fun i => ?_, fun j => ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply]
    · linarith [h1 i, k1 i]
    · linarith [h2 j, k2 j]
    · linarith
    · linarith
  smul_mem' := by
    rintro r M ⟨s, h1, h2, h3, h4⟩
    refine ⟨r * s, fun i => ?_, fun j => ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · rw [← h1 i]; ring
    · rw [← h2 j]; ring
    · rw [← h3]; ring
    · rw [← h4]; ring

/-- Three magic squares: one with the sum `3` and two with the sum `0`. -/
def three : Fin 3 → Square ℝ :=
  ![![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]],
    ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]],
    ![![-1, 1, 0], ![1, 0, -1], ![0, -1, 1]]]

/-- The combination with the coefficients `c`, cell by cell. -/
theorem three_sum (c : Fin 3 → ℝ) : ∑ i, c i • three i =
    ![![c 0 - c 2, c 0 + c 1 + c 2, c 0 - c 1], ![c 0 - c 1 + c 2, c 0, c 0 + c 1 - c 2],
      ![c 0 + c 1, c 0 - c 1 - c 2, c 0 + c 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [three, Fin.sum_univ_three] <;> ring

/-- The square after a quarter turn (clockwise). -/
def turn {R : Type*} (M : Square R) : Square R := fun i j => M (Fin.rev j) i

/-- The square after a reflection that exchanges left and right. -/
def flip {R : Type*} (M : Square R) : Square R := fun i j => M i (Fin.rev j)

/-- The images of `M` under the eight turns and reflections of the square: no, one, two or three quarter
turns, and the same after the reflection. -/
def images {R : Type*} (M : Square R) : Set (Square R) :=
  {N | ∃ k : Fin 4, N = turn^[k] M ∨ N = turn^[k] (flip M)}

/-- The square with the rows `2 7 6`, `9 5 1`, `4 3 8`. -/
def loShu : Square ℕ := ![![2, 7, 6], ![9, 5, 1], ![4, 3, 8]]

/-- The same square of natural numbers, read as a square of real numbers. -/
def real (N : Square ℕ) : Square ℝ := fun i j => N i j

/-- The images of a square of natural numbers, as a finite set. -/
def imagesNat (N : Square ℕ) : Finset (Square ℕ) :=
  Finset.univ.image (fun k : Fin 4 => turn^[k] N) ∪
    Finset.univ.image (fun k : Fin 4 => turn^[k] (flip N))

theorem images_real (N : Square ℕ) : images (real N) = real '' (imagesNat N : Set (Square ℕ)) := by
  have e : ∀ (k : ℕ) (N : Square ℕ), turn^[k] (real N) = real (turn^[k] N) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun N => ih (turn N)
  ext M
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨turn^[k] N, by simp [imagesNat], (e k N).symm⟩
    · exact ⟨turn^[k] (flip N), by simp [imagesNat], (e k (flip N)).symm⟩
  · rintro ⟨N', h, rfl⟩
    simp only [imagesNat, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, Or.inl (e k N).symm⟩
    · exact ⟨k, Or.inr (e k (flip N)).symm⟩

theorem real_injective : Function.Injective real := fun M N h => by
  ext i j
  exact Nat.cast_injective (R := ℝ) (congrFun (congrFun h i) j)

/-- The number in the middle is a third of the sum. -/
theorem middle {M : Square ℝ} {s : ℝ} (h : IsMagic M s) : M 1 1 = s / 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  linarith [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]

/-- `M` is magic and contains each of the numbers `1, …, 9` in exactly one cell. -/
def OneToNine (M : Square ℝ) : Prop :=
  (∃ s, IsMagic M s) ∧ ∀ k ∈ Finset.Icc 1 9, ∃! c : Fin 3 × Fin 3, M c.1 c.2 = ((k : ℕ) : ℝ)

/-- With the corners `p` and `q` of the first row and the middle `5` all other numbers are known, and of all
the choices of `p` and `q` only eight give nine different numbers from `1` to `9`. -/
theorem few_cases : ∀ p q : Fin 10,
    let N : Square ℕ := ![![p, 15 - p - q, q], ![5 + q - p, 5, 5 + p - q], ![10 - q, p + q - 5, 10 - p]]
    (∀ c c' : Fin 3 × Fin 3, N c.1 c.2 = N c'.1 c'.2 → c = c') → (∀ i j, 1 ≤ N i j ∧ N i j ≤ 9) →
      N ∈ imagesNat loShu := by
  decide +kernel

theorem oneToNine_iff (M : Square ℝ) : OneToNine M ↔ M ∈ images (real loShu) := by
  rw [images_real]
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    have h' : ∀ k : Fin 9, ∃ c : Fin 3 × Fin 3, M c.1 c.2 = (((k : ℕ) + 1 : ℕ) : ℝ) := fun k =>
      (h (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).exists
    choose f hf using h'
    have inj : Function.Injective f := fun a b hab => by
      have h1 := (hf a).symm.trans ((congrArg (fun c => M c.1 c.2) hab).trans (hf b))
      have h2 : (a : ℕ) + 1 = b + 1 := by exact_mod_cast h1
      exact Fin.ext (by omega)
    have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simp⟩
    have total : ∑ c : Fin 3 × Fin 3, M c.1 c.2 = 45 := by
      rw [← (Equiv.ofBijective f bij).sum_comp]
      simp only [Equiv.ofBijective_apply, hf, Fin.sum_univ_succ]
      norm_num
    rw [Fintype.sum_prod_type] at total
    simp only [Fin.sum_univ_three] at total
    have hm := middle hs
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have s15 : s = 15 := by linarith [h1 0, h1 1, h1 2]
    subst s15
    have cell : ∀ i j, ∃ n : ℕ, M i j = n ∧ 1 ≤ n ∧ n ≤ 9 := fun i j => by
      obtain ⟨k, hk⟩ := bij.2 (i, j)
      exact ⟨k + 1, by rw [← hf k, hk], by omega, by omega⟩
    choose N hN hN1 hN9 using cell
    have MN : M = real N := by ext i j; exact hN i j
    have injN : ∀ c c' : Fin 3 × Fin 3, N c.1 c.2 = N c'.1 c'.2 → c = c' := fun c c' e => by
      refine (h (N c.1 c.2) (Finset.mem_Icc.2 ⟨hN1 _ _, hN9 _ _⟩)).unique (hN _ _) ?_
      rw [e, hN]
    have g1 : ∀ i, N i 0 + N i 1 + N i 2 = 15 := fun i => by
      have := h1 i; simp only [hN] at this; exact_mod_cast this
    have g2 : ∀ j, N 0 j + N 1 j + N 2 j = 15 := fun j => by
      have := h2 j; simp only [hN] at this; exact_mod_cast this
    have g3 : N 0 0 + N 1 1 + N 2 2 = 15 := by simp only [hN] at h3; exact_mod_cast h3
    have g4 : N 0 2 + N 1 1 + N 2 0 = 15 := by simp only [hN] at h4; exact_mod_cast h4
    have r0 := g1 0
    have r1 := g1 1
    have r2 := g1 2
    have c0 := g2 0
    have c1 := g2 1
    have c2 := g2 2
    have form : N = ![![N 0 0, 15 - N 0 0 - N 0 2, N 0 2],
        ![5 + N 0 2 - N 0 0, 5, 5 + N 0 0 - N 0 2], ![10 - N 0 2, N 0 0 + N 0 2 - 5, 10 - N 0 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> omega
    have key := few_cases ⟨N 0 0, by have := hN9 0 0; omega⟩ ⟨N 0 2, by have := hN9 0 2; omega⟩
    simp only [← form] at key
    exact ⟨N, key injN fun i j => ⟨hN1 i j, hN9 i j⟩, MN.symm⟩
  · rintro ⟨N, hN, rfl⟩
    have all : ∀ N ∈ imagesNat loShu, IsMagic N 15 ∧ ∀ k ∈ Finset.Icc 1 9,
        ∃ c : Fin 3 × Fin 3, N c.1 c.2 = k ∧ ∀ c' : Fin 3 × Fin 3, N c'.1 c'.2 = k → c' = c := by
      decide +kernel
    obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := all N hN
    refine ⟨⟨15, fun i => ?_, fun j => ?_, ?_, ?_⟩, fun k hk => ?_⟩
    · simp only [real]
      exact_mod_cast h1 i
    · simp only [real]
      exact_mod_cast h2 j
    · simp only [real]
      exact_mod_cast h3
    · simp only [real]
      exact_mod_cast h4
    · obtain ⟨c, hc, hu⟩ := h k hk
      exact ⟨c, congrArg Nat.cast hc, fun c' hc' => hu c' (Nat.cast_injective hc')⟩

/-- Assignment `magic`, its note. For real numbers: the number in the middle of a magic square is a third of
the sum. The magic squares are a subspace, the three squares of `three` are independent and reach exactly
this subspace, each magic square is a combination of them in exactly one way, and the dimension is `3`, so
that no fewer than three will do. Exactly `8` magic squares contain each of the numbers `1, …, 9` once. One
of them is `2 7 6 / 9 5 1 / 4 3 8`, and whichever of them one takes, its images under the eight turns and
reflections of the square are all of them. -/
theorem magic_squares :
    (∀ (M : Square ℝ) (s : ℝ), IsMagic M s → M 1 1 = s / 3) ∧
    (LinearIndependent ℝ three ∧ Submodule.span ℝ (Set.range three) = Magic ∧
      (∀ M : Square ℝ, (∃ s, IsMagic M s) ↔ ∃! c : Fin 3 → ℝ, M = ∑ i, c i • three i) ∧
      Module.finrank ℝ Magic = 3) ∧
    {M | OneToNine M}.ncard = 8 ∧ OneToNine (real loShu) ∧
    (∀ M, OneToNine M → {N | OneToNine N} = images M) := by
  have uniq : ∀ c d : Fin 3 → ℝ, ∑ i, c i • three i = ∑ i, d i • three i → c = d := by
    intro c d h
    rw [three_sum, three_sum] at h
    have h0 := congrFun (congrFun h 1) 1
    have h1 := congrFun (congrFun h 2) 0
    have h2 := congrFun (congrFun h 2) 2
    simp at h0 h1 h2
    ext i
    fin_cases i <;> simp <;> linarith
  have comb : ∀ c : Fin 3 → ℝ, IsMagic (∑ i, c i • three i) (3 * c 0) := by
    intro c
    rw [three_sum]
    refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> ring
    · fin_cases j <;> simp <;> ring
    · simp; ring
    · simp; ring
  have reach : ∀ (M : Square ℝ) (s : ℝ), IsMagic M s →
      M = ∑ i, (![M 1 1, M 1 1 - M 0 2, M 1 1 - M 0 0] : Fin 3 → ℝ) i • three i := by
    intro M s h
    have hm := middle h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have r0 := h1 0
    have r1 := h1 1
    have r2 := h1 2
    have c0 := h2 0
    have c1 := h2 1
    have c2 := h2 2
    rw [three_sum]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have ind : LinearIndependent ℝ three := Fintype.linearIndependent_iff.2 fun c hc i =>
    congrFun (uniq c 0 (by rw [hc]; simp)) i
  have sp : Submodule.span ℝ (Set.range three) = Magic := by
    ext M
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, comb c⟩
    · rintro ⟨s, h⟩
      exact ⟨_, (reach M s h).symm⟩
  have set : {M | OneToNine M} = images (real loShu) := Set.ext oneToNine_iff
  refine ⟨fun M s h => middle h, ⟨ind, sp, fun M => ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨s, h⟩
    exact ⟨_, reach M s h, fun d hd => uniq _ _ (hd.symm.trans (reach M s h))⟩
  · rintro ⟨c, rfl, -⟩
    exact ⟨_, comb c⟩
  · rw [← sp, finrank_span_eq_card ind, Fintype.card_fin]
  · rw [set, images_real, Set.ncard_image_of_injective _ real_injective, Set.ncard_coe_finset]
    decide +kernel
  · exact (oneToNine_iff _).2 ⟨0, Or.inl rfl⟩
  · intro M hM
    rw [oneToNine_iff, images_real] at hM
    obtain ⟨N, hN, rfl⟩ := hM
    have same : ∀ N ∈ imagesNat loShu, imagesNat N = imagesNat loShu := by decide +kernel
    rw [set, images_real, images_real, same N hN]

end Arche.Drills.Claims.AddingAndScaling
