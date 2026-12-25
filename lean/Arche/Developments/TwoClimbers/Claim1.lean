import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoClimbers.Claim1

/-!
Certificate for the claim `m1` of `dev.top.limits.pushout.factor.two-climbers`, stated in the opening,
in the section "One point for two climbers" and in its pause.

`way [h₀, h₁, …, hₙ]` is the function that has the value `hᵢ` at `i` and is linear between: this is
`way_nat` and `way_piece`.
-/

open Set Topology

/-- The entry of a list with the number `i`, counted from `0`. -/
def entry (L : List ℝ) (i : ℕ) : ℝ := L.getD i 0

/-- The function with the values `h₀, …, hₙ` of the list `L` at `0, …, n` that is linear between. Its
summand number `i` is `0` up to `i`, grows linearly by `hᵢ₊₁ - hᵢ` up to `i + 1`, and is constant from
there on. -/
noncomputable def way (L : List ℝ) (x : ℝ) : ℝ :=
  entry L 0 + ∑ i ∈ Finset.range (L.length - 1), (entry L (i + 1) - entry L i) * max 0 (min 1 (x - i))

theorem continuous_way (L : List ℝ) : Continuous (way L) := by
  unfold way
  fun_prop

/-- Between `i` and `i + 1` the function is linear. -/
theorem way_piece (L : List ℝ) {i : ℕ} (hi : i + 1 < L.length) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    way L (i + u) = (1 - u) * entry L i + u * entry L (i + 1) := by
  have before (m : ℕ) (hm : m ≤ i) : ∑ j ∈ Finset.range m,
      (entry L (j + 1) - entry L j) * max 0 (min 1 (i + u - j)) = entry L m - entry L 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : (m : ℝ) + 1 ≤ i := by exact_mod_cast hm
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), min_eq_left (by linarith [hu.1]),
        max_eq_right zero_le_one]
      ring
  have after (m : ℕ) (hm : i + 1 ≤ m) : ∑ j ∈ Finset.range m,
      (entry L (j + 1) - entry L j) * max 0 (min 1 (i + u - j)) =
        (1 - u) * entry L i + u * entry L (i + 1) - entry L 0 := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ, before i le_rfl, add_sub_cancel_left, min_eq_right hu.2,
        max_eq_right hu.1]
      ring
    | succ m hm ih =>
      have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast hm
      rw [Finset.sum_range_succ, ih, max_eq_left ((min_le_right _ _).trans (by linarith [hu.2]))]
      ring
  rw [way, after _ (by omega)]
  ring

/-- The same with the point itself. -/
theorem way_on (L : List ℝ) {i : ℕ} (hi : i + 1 < L.length) {x : ℝ}
    (hx : x ∈ Icc (i : ℝ) (i + 1)) :
    way L x = entry L i + (x - i) * (entry L (i + 1) - entry L i) := by
  have := way_piece L hi (u := x - i) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [add_sub_cancel] at this
  rw [this]
  ring

/-- Its values at the whole numbers. -/
theorem way_nat (L : List ℝ) {i : ℕ} (hi : i < L.length) : way L i = entry L i := by
  rcases i with _ | i
  · rcases Nat.lt_or_ge 1 L.length with h | h
    · have := way_piece L (i := 0) h (u := 0) ⟨le_rfl, zero_le_one⟩
      simpa using this
    · have h0 : L.length - 1 = 0 := by omega
      simp [way, h0]
  · have := way_piece L hi (u := 1) ⟨zero_le_one, le_rfl⟩
    push_cast
    rw [this]
    ring

/-- Every point of `[0, n]` lies on one of the pieces. -/
theorem exists_piece {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) n) :
    ∃ i < n, x ∈ Icc (i : ℝ) (i + 1) := by
  rcases hx.2.eq_or_lt with h | h
  · refine ⟨n - 1, by omega, ?_⟩
    have : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [this, h]
    constructor <;> linarith
  · exact ⟨⌊x⌋₊, (Nat.floor_lt hx.1).2 h, Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩

/-- A piece that goes up. -/
theorem way_up (L : List ℝ) {i : ℕ} (hi : i + 1 < L.length) (h : entry L i < entry L (i + 1)) :
    StrictMonoOn (way L) (Icc (i : ℝ) (i + 1)) := fun x hx y hy hxy => by
  rw [way_on L hi hx, way_on L hi hy]
  nlinarith

/-- A piece that goes down. -/
theorem way_down (L : List ℝ) {i : ℕ} (hi : i + 1 < L.length) (h : entry L (i + 1) < entry L i) :
    StrictAntiOn (way L) (Icc (i : ℝ) (i + 1)) := fun x hx y hy hxy => by
  rw [way_on L hi hx, way_on L hi hy]
  nlinarith

/-- Several pieces in a row that go up. -/
theorem way_up_run (L : List ℝ) {i j : ℕ} (hij : i < j) (hj : j < L.length)
    (h : ∀ k, i ≤ k → k < j → entry L k < entry L (k + 1)) :
    StrictMonoOn (way L) (Icc (i : ℝ) j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    push_cast
    exact way_up L hj (h i le_rfl (Nat.lt_succ_self i))
  | succ j hij ih =>
    have h1 : (i : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_succ_le hij)
    have h2 : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have := (ih (by omega) fun k hk hk' => h k hk (by omega)).union
      (way_up L hj (h j (by omega) (by omega))) (isGreatest_Icc h1) (isLeast_Icc h2)
    rw [Icc_union_Icc_eq_Icc h1 h2] at this
    push_cast
    exact this

/-! ### Two climbers -/

/-- Two climbers on the ways with the heights `F` and `G` can go from the first to the last point and
be at the same height at every moment: there are two continuous maps `a`, `b` from `[0, 1]` to the two
ways, with the right beginnings and ends, and with equal heights throughout. A point of a way is given
by its number in `[0, n]`, where `n` is the number of the straight pieces. -/
def CanClimb (F G : List ℝ) : Prop :=
  ∃ a b : Icc (0 : ℝ) 1 → ℝ, Continuous a ∧ Continuous b ∧
    (∀ t, a t ∈ Icc (0 : ℝ) (F.length - 1)) ∧ (∀ t, b t ∈ Icc (0 : ℝ) (G.length - 1)) ∧
    a 0 = 0 ∧ b 0 = 0 ∧ a 1 = F.length - 1 ∧ b 1 = G.length - 1 ∧
    ∀ t, way F (a t) = way G (b t)

/-- On the leg number `k` the first climber goes straight from the entry `k` of `S` to the next one and
the second one from the entry `k` of `T` to the next one. Each of them stays on one piece of the way,
and the heights agree at the beginning and at the end of the leg. -/
def Leg (F G S T : List ℝ) (k : ℕ) : Prop :=
  ∃ i j : ℕ, i + 1 < F.length ∧ j + 1 < G.length ∧
    entry S k ∈ Icc (i : ℝ) (i + 1) ∧ entry S (k + 1) ∈ Icc (i : ℝ) (i + 1) ∧
    entry T k ∈ Icc (j : ℝ) (j + 1) ∧ entry T (k + 1) ∈ Icc (j : ℝ) (j + 1) ∧
    entry F i + (entry S k - i) * (entry F (i + 1) - entry F i) =
      entry G j + (entry T k - j) * (entry G (j + 1) - entry G j) ∧
    entry F i + (entry S (k + 1) - i) * (entry F (i + 1) - entry F i) =
      entry G j + (entry T (k + 1) - j) * (entry G (j + 1) - entry G j)

theorem between {c d x y u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc c d) (hy : y ∈ Icc c d) :
    (1 - u) * x + u * y ∈ Icc c d := by
  obtain ⟨h0, h1⟩ := hu
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- During a leg the heights agree, because on both sides the height changes linearly. -/
theorem leg_heights {F G S T : List ℝ} {k : ℕ} (hS : k + 1 < S.length) (hT : k + 1 < T.length)
    (h : Leg F G S T k) {x : ℝ} (hx : x ∈ Icc (k : ℝ) (k + 1)) :
    way S x ∈ Icc (0 : ℝ) (F.length - 1) ∧ way T x ∈ Icc (0 : ℝ) (G.length - 1) ∧
      way F (way S x) = way G (way T x) := by
  obtain ⟨i, j, hi, hj, s1, s2, t1, t2, e1, e2⟩ := h
  have hu : x - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs := way_piece S hS hu
  have ht := way_piece T hT hu
  rw [add_sub_cancel] at hs ht
  have hs' := between hu s1 s2
  have ht' := between hu t1 t2
  rw [← hs] at hs'
  rw [← ht] at ht'
  have hi' : (i : ℝ) + 1 + 1 ≤ F.length := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 + 1 ≤ G.length := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  refine ⟨⟨by linarith [hs'.1], by linarith [hs'.2]⟩, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, ?_⟩
  rw [way_on F hi hs', way_on G hj ht', hs, ht]
  linear_combination (1 - (x - k)) * e1 + (x - k) * e2

/-- A walk made of legs. -/
theorem legs_heights {F G S T : List ℝ} {n : ℕ} (hn : 0 < n) (hS : S.length = n + 1)
    (hT : T.length = n + 1) (h : ∀ k < n, Leg F G S T k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) n) :
    way S x ∈ Icc (0 : ℝ) (F.length - 1) ∧ way T x ∈ Icc (0 : ℝ) (G.length - 1) ∧
      way F (way S x) = way G (way T x) := by
  obtain ⟨k, hk, hx⟩ := exists_piece hn hx
  exact leg_heights (by omega) (by omega) (h k hk) hx

theorem canClimb_of_legs {F G : List ℝ} (S T : List ℝ) {n : ℕ} (hn : 0 < n) (hS : S.length = n + 1)
    (hT : T.length = n + 1) (h : ∀ k < n, Leg F G S T k) (s0 : entry S 0 = 0) (t0 : entry T 0 = 0)
    (s1 : entry S n = F.length - 1) (t1 : entry T n = G.length - 1) : CanClimb F G := by
  have hx (t : Icc (0 : ℝ) 1) : (n : ℝ) * t ∈ Icc (0 : ℝ) n :=
    ⟨mul_nonneg n.cast_nonneg t.2.1, mul_le_of_le_one_right n.cast_nonneg t.2.2⟩
  have hc : Continuous fun t : Icc (0 : ℝ) 1 => (n : ℝ) * t := by fun_prop
  have key (t : Icc (0 : ℝ) 1) := legs_heights hn hS hT h (hx t)
  have z (L : List ℝ) (hL : L.length = n + 1) : way L ((n : ℝ) * (0 : Icc (0 : ℝ) 1)) = entry L 0 := by
    have := way_nat L (i := 0) (by omega)
    rw [Nat.cast_zero] at this
    rw [Icc.coe_zero, mul_zero, this]
  have o (L : List ℝ) (hL : L.length = n + 1) : way L ((n : ℝ) * (1 : Icc (0 : ℝ) 1)) = entry L n := by
    rw [Icc.coe_one, mul_one, way_nat L (by omega)]
  exact ⟨fun t => way S (n * t), fun t => way T (n * t), (continuous_way S).comp hc,
    (continuous_way T).comp hc, fun t => (key t).1, fun t => (key t).2.1, (z S hS).trans s0,
    (z T hT).trans t0, (o S hS).trans s1, (o T hT).trans t1, fun t => (key t).2.2⟩

/-! ### The two ways of the reading -/

/-- The height of the first way. -/
noncomputable def f : ℝ → ℝ := way [0, 2, 1, 3]
/-- The height of the second way. -/
noncomputable def g : ℝ → ℝ := way [0, 3 / 2, 1 / 2, 3]

/-- All pairs of points of the two ways at the same height. -/
def P : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 3 ∧ p.2 ∈ Icc (0 : ℝ) 3 ∧ f p.1 = g p.2}

/-- The broken line of the walk: first coordinates. -/
noncomputable def a : ℝ → ℝ := way [0, 3 / 4, 1 / 4, 1, 2, 3]
/-- The broken line of the walk: second coordinates. -/
noncomputable def b : ℝ → ℝ := way [0, 1, 2, 13 / 5, 11 / 5, 3]

theorem f_on : (∀ x ∈ Icc (0 : ℝ) 1, f x = 2 * x) ∧ (∀ x ∈ Icc (1 : ℝ) 2, f x = 3 - x) ∧
    ∀ x ∈ Icc (2 : ℝ) 3, f x = 2 * x - 3 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [f, way_on _ (i := 0) (by simp) (by norm_num; exact hx)]
    norm_num [entry]; ring
  · rw [f, way_on _ (i := 1) (by simp) (by norm_num; exact hx)]
    norm_num [entry]; ring
  · rw [f, way_on _ (i := 2) (by simp) (by norm_num; exact hx)]
    norm_num [entry]; ring

theorem g_on : (∀ x ∈ Icc (0 : ℝ) 1, g x = 3 / 2 * x) ∧ (∀ x ∈ Icc (1 : ℝ) 2, g x = 5 / 2 - x) ∧
    ∀ x ∈ Icc (2 : ℝ) 3, g x = 5 / 2 * x - 9 / 2 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [g, way_on _ (i := 0) (by simp) (by norm_num; exact hx)]
    norm_num [entry]; ring
  · rw [g, way_on _ (i := 1) (by simp) (by norm_num; exact hx)]
    norm_num [entry]; ring
  · rw [g, way_on _ (i := 2) (by simp) (by norm_num; exact hx)]
    norm_num [entry]; ring

theorem legs : ∀ k < 5, Leg [0, 2, 1, 3] [0, 3 / 2, 1 / 2, 3] [0, 3 / 4, 1 / 4, 1, 2, 3]
    [0, 1, 2, 13 / 5, 11 / 5, 3] k := by
  intro k hk
  interval_cases k
  · exact ⟨0, 0, by norm_num [entry]⟩
  · exact ⟨0, 1, by norm_num [entry]⟩
  · exact ⟨0, 2, by norm_num [entry]⟩
  · exact ⟨1, 2, by norm_num [entry]⟩
  · exact ⟨2, 2, by norm_num [entry]⟩

theorem walk_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 5) : (a t, b t) ∈ P := by
  have := legs_heights (n := 5) (by norm_num) rfl rfl legs (by exact_mod_cast ht)
  norm_num at this
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem walk_at (i : ℕ) (hi : i < 6) : (a i, b i) = (entry [0, 3 / 4, 1 / 4, 1, 2, 3] i,
    entry [0, 1, 2, 13 / 5, 11 / 5, 3] i) :=
  Prod.ext (way_nat _ hi) (way_nat _ hi)

/-- The part of the square in which the island lies. No pair at the same height lies on its boundary. -/
def Around : Set (ℝ × ℝ) := {p | 5 / 4 < p.1 ∧ p.2 < 7 / 4}

theorem outside {p : ℝ × ℝ} (hp : p ∈ P) (h : p ∉ Around) : p.1 < 5 / 4 ∨ 7 / 4 < p.2 := by
  obtain ⟨⟨s0, s3⟩, ⟨t0, t3⟩, e⟩ := hp
  by_contra hn
  obtain ⟨h1, h2⟩ := not_or.1 hn
  have h1 := not_lt.1 h1
  have h2 := not_lt.1 h2
  have hg : g p.2 ≤ 3 / 2 := by
    rcases le_total p.2 1 with h | h
    · rw [g_on.1 _ ⟨t0, h⟩]; linarith
    · rw [g_on.2.1 _ ⟨h, by linarith⟩]; linarith
  have hf : 1 ≤ f p.1 := by
    rcases le_total p.1 2 with h | h
    · rw [f_on.2.1 _ ⟨by linarith, h⟩]; linarith
    · rw [f_on.2.2 _ ⟨h, s3⟩]; linarith
  rcases h1.eq_or_lt with h1 | h1
  · rw [f_on.2.1 _ ⟨by linarith, by linarith⟩] at e
    linarith
  · have h2 : p.2 = 7 / 4 := le_antisymm h2 (not_lt.1 fun h2 => h ⟨h1, h2⟩)
    rw [g_on.2.1 _ ⟨by linarith, by linarith⟩] at e
    linarith

/-- Nobody comes from the foot to the island. -/
theorem island {p : ℝ × ℝ} (hp : p ∈ Around) : ¬ JoinedIn P (0, 0) p := by
  rintro ⟨γ, hγ⟩
  have u1 : IsOpen {p : ℝ × ℝ | 5 / 4 < p.1} := isOpen_lt continuous_const continuous_fst
  have u2 : IsOpen {p : ℝ × ℝ | p.2 < 7 / 4} := isOpen_lt continuous_snd continuous_const
  have u3 : IsOpen {p : ℝ × ℝ | p.1 < 5 / 4} := isOpen_lt continuous_fst continuous_const
  have u4 : IsOpen {p : ℝ × ℝ | 7 / 4 < p.2} := isOpen_lt continuous_const continuous_snd
  have h0 : IsOpen Around := u1.inter u2
  have h0' : IsOpen {p : ℝ × ℝ | p.1 < 5 / 4 ∨ 7 / 4 < p.2} := u3.union u4
  have h1 : IsOpen (γ ⁻¹' Around) := h0.preimage γ.continuous
  have h2 : IsClosed (γ ⁻¹' Around) := by
    rw [← isOpen_compl_iff]
    have : (γ ⁻¹' Around)ᶜ = γ ⁻¹' {p | p.1 < 5 / 4 ∨ 7 / 4 < p.2} := by
      ext t
      refine ⟨fun h => outside (hγ t) h, fun h h' => ?_⟩
      rcases h with h | h
      exacts [lt_asymm h h'.1, lt_asymm h h'.2]
    rw [this]
    exact h0'.preimage γ.continuous
  have h3 := IsClopen.eq_univ ⟨h2, h1⟩ ⟨1, by rw [mem_preimage, γ.target]; exact hp⟩
  have h4 : γ 0 ∈ Around := eq_univ_iff_forall.1 h3 0
  rw [γ.source] at h4
  have : (5 / 4 : ℝ) < 0 := h4.1
  linarith

theorem walk_joined : JoinedIn P (0, 0) (3, 3) := by
  have h0 := walk_at 0 (by norm_num)
  have h5 := walk_at 5 (by norm_num)
  norm_num [entry] at h0 h5
  refine ⟨⟨⟨fun t => (a (5 * t), b (5 * t)), ?_⟩, ?_, ?_⟩, fun t => walk_mem ⟨?_, ?_⟩⟩
  · exact ((continuous_way _).comp (by fun_prop)).prodMk ((continuous_way _).comp (by fun_prop))
  · simpa using h0
  · simpa using h5
  · linarith [t.2.1]
  · linarith [t.2.2]

/-- `m1`. -/
theorem certificate :
    -- the two functions
    (((f 0, f 1, f 2, f 3) = (0, 2, 1, 3) ∧ (g 0, g 1, g 2, g 3) = (0, 3 / 2, 1 / 2, 3)) ∧
      (∀ i : ℕ, i < 3 → ∀ u ∈ Icc (0 : ℝ) 1, f (i + u) = (1 - u) * f i + u * f (i + 1) ∧
        g (i + u) = (1 - u) * g i + u * g (i + 1)) ∧ Continuous f ∧ Continuous g) ∧
    -- the broken line lies in `P` and leads from the foot to the summit
    ((a 0, b 0) = (0, 0) ∧ (a 1, b 1) = (3 / 4, 1) ∧ (a 2, b 2) = (1 / 4, 2) ∧
      (a 3, b 3) = (1, 13 / 5) ∧ (a 4, b 4) = (2, 11 / 5) ∧ (a 5, b 5) = (3, 3) ∧
      (∀ i : ℕ, i < 5 → ∀ u ∈ Icc (0 : ℝ) 1, a (i + u) = (1 - u) * a i + u * a (i + 1) ∧
        b (i + u) = (1 - u) * b i + u * b (i + 1)) ∧
      Continuous a ∧ Continuous b ∧ ∀ t ∈ Icc (0 : ℝ) 5, (a t, b t) ∈ P) ∧
    JoinedIn P (0, 0) (3, 3) ∧ CanClimb [0, 2, 1, 3] [0, 3 / 2, 1 / 2, 3] ∧
    -- the pause: each climber turns round twice, and the heights at which this happens
    ((StrictMonoOn a (Icc 0 1) ∧ StrictAntiOn a (Icc 1 2) ∧ StrictMonoOn a (Icc 2 5)) ∧
      (StrictMonoOn b (Icc 0 3) ∧ StrictAntiOn b (Icc 3 4) ∧ StrictMonoOn b (Icc 4 5)) ∧
      (f (a 1) = 3 / 2 ∧ f (a 2) = 1 / 2) ∧ g (b 3) = 2 ∧ g (b 4) = 1) ∧
    -- the island: the point `(3/2, 1)`, and all pairs of the region around it
    ((3 / 2, 1) ∈ P ∧ f (3 / 2) = 3 / 2 ∧ g 1 = 3 / 2 ∧ ¬ JoinedIn P (0, 0) (3 / 2, 1) ∧
      ∀ p : ℝ × ℝ, 5 / 4 < p.1 → p.2 < 7 / 4 → ¬ JoinedIn P (0, 0) p) := by
  have w0 := walk_at 0 (by norm_num)
  have w1 := walk_at 1 (by norm_num)
  have w2 := walk_at 2 (by norm_num)
  have w3 := walk_at 3 (by norm_num)
  have w4 := walk_at 4 (by norm_num)
  have w5 := walk_at 5 (by norm_num)
  norm_num [entry] at w0 w1 w2 w3 w4 w5
  have lin (L : List ℝ) (i : ℕ) (hi : i + 1 < L.length) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      way L (i + u) = (1 - u) * way L i + u * way L (i + 1) := by
    have h := way_nat L hi
    push_cast at h
    rw [way_piece L hi hu, way_nat L (by omega), h]
  have hf := f_on.2.1 (3 / 2) ⟨by norm_num, by norm_num⟩
  have hg := g_on.1 1 ⟨by norm_num, by norm_num⟩
  norm_num at hf hg
  refine ⟨⟨⟨?_, ?_⟩, fun i hi u hu => ⟨lin _ i (by simp; omega) u hu, lin _ i (by simp; omega) u hu⟩,
      continuous_way _, continuous_way _⟩,
    ⟨by simp [w0], by simp [w1], by simp [w2], by simp [w3], by simp [w4], by simp [w5],
      fun i hi u hu => ⟨lin _ i (by simp; omega) u hu, lin _ i (by simp; omega) u hu⟩,
      continuous_way _, continuous_way _, fun t => walk_mem⟩, walk_joined, ?_,
    ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, hf, hg, island ?_, fun p h1 h2 => island ⟨h1, h2⟩⟩⟩
  · rw [f_on.1 0 (by norm_num), f_on.1 1 (by norm_num), f_on.2.1 2 (by norm_num),
      f_on.2.2 3 (by norm_num)]
    norm_num
  · rw [g_on.1 0 (by norm_num), g_on.1 1 (by norm_num), g_on.2.1 2 (by norm_num),
      g_on.2.2 3 (by norm_num)]
    norm_num
  · exact canClimb_of_legs [0, 3 / 4, 1 / 4, 1, 2, 3] [0, 1, 2, 13 / 5, 11 / 5, 3] (n := 5)
      (by norm_num) rfl rfl legs rfl rfl (by norm_num [entry]) (by norm_num [entry])
  · have := way_up [0, 3 / 4, 1 / 4, 1, 2, 3] (i := 0) (by simp) (by norm_num [entry])
    norm_num at this; exact this
  · have := way_down [0, 3 / 4, 1 / 4, 1, 2, 3] (i := 1) (by simp) (by norm_num [entry])
    norm_num at this; exact this
  · have := way_up_run [0, 3 / 4, 1 / 4, 1, 2, 3] (i := 2) (j := 5) (by simp) (by simp)
      (by intro k h1 h2; interval_cases k <;> norm_num [entry])
    exact_mod_cast this
  · have := way_up_run [0, 1, 2, 13 / 5, 11 / 5, 3] (i := 0) (j := 3) (by simp) (by simp)
      (by intro k h1 h2; interval_cases k <;> norm_num [entry])
    exact_mod_cast this
  · have := way_down [0, 1, 2, 13 / 5, 11 / 5, 3] (i := 3) (by simp) (by norm_num [entry])
    norm_num at this; exact this
  · have := way_up [0, 1, 2, 13 / 5, 11 / 5, 3] (i := 4) (by simp) (by norm_num [entry])
    norm_num at this; exact this
  · rw [w1.1, f_on.1 _ (by norm_num)]; norm_num
  · rw [w2.1, f_on.1 _ (by norm_num)]; norm_num
  · rw [w3.2, g_on.2.2 _ (by norm_num)]; norm_num
  · rw [w4.2, g_on.2.2 _ (by norm_num)]; norm_num
  · exact ⟨by norm_num, by norm_num, hf.trans hg.symm⟩
  · constructor <;> norm_num

end Arche.Developments.TwoClimbers.Claim1
