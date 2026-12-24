import Arche.Lessons.HyperbolicGroups.Space

namespace Arche.Lessons.HyperbolicGroups.Chains

open Arche.Lessons.HyperbolicGroups

variable {X : Type*} [MetricSpace X]

section
variable {T : Set ℝ} {γ : ℝ → X} {x y : X}

lemma dist_start (h : Geodesic T γ x y) {t : ℝ} (ht : t ∈ T) : dist x (γ t) = t := by
  have := h.iso 0 h.par.zero t ht
  rwa [h.start, zero_sub, abs_neg, abs_of_nonneg (h.par.sub ht).1] at this

lemma dist_finish (h : Geodesic T γ x y) {t : ℝ} (ht : t ∈ T) :
    dist (γ t) y = dist x y - t := by
  have := h.iso t ht _ h.par.last
  rwa [h.finish, abs_sub_comm, abs_of_nonneg (by linarith [(h.par.sub ht).2])] at this

/-- Step 1, first statement. -/
lemma gp_on (h : Geodesic T γ x y) {t : ℝ} (ht : t ∈ T) : gp x y (γ t) = 0 := by
  unfold gp
  rw [dist_comm y, dist_start h ht, dist_finish h ht]
  ring

/-- Step 1, second statement. It needs no hyperbolicity. -/
lemma gp_le_dist (h : Geodesic T γ x y) {t : ℝ} (ht : t ∈ T) (w : X) :
    gp x y w ≤ dist w (γ t) := by
  have a := dist_triangle x (γ t) w
  have b := dist_triangle y (γ t) w
  have c := gp_on h ht
  unfold gp at c ⊢
  rw [dist_comm w]
  linarith

/-- A parameter at a distance of at most `1` from a given number of `[0,L]`. -/
lemma near_parameter {L s : ℝ} (h : Parameters T L) (h0 : 0 ≤ s) (hL : s ≤ L) :
    ∃ t ∈ T, |s - t| ≤ 1 := by
  by_cases one : 1 ≤ L
  · obtain ⟨t, ht, a, b⟩ := h.meets (min s (L - 1)) (le_min h0 (by linarith))
      (by linarith [min_le_right s (L - 1)])
    refine ⟨t, ht, abs_le.mpr ?_⟩
    rcases min_cases s (L - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at a b <;>
      constructor <;> linarith
  · exact ⟨0, h.zero, by rw [sub_zero, abs_of_nonneg h0]; linarith⟩

/-- Step 1, third statement. -/
lemma near_point {δ e : ℝ} (hX : Hyp X δ) (h : Geodesic T γ x y) {w : X}
    (he : gp x y w ≤ e) : ∃ t ∈ T, dist w (γ t) ≤ 2 * e + 2 * δ + 1 := by
  have hδ := hX.1
  have sum : dist x w + dist y w ≤ dist x y + 2 * e := by unfold gp at he; linarith
  by_cases far : dist x y < dist x w
  · refine ⟨_, h.par.last, ?_⟩
    rw [h.finish, dist_comm]
    linarith
  · obtain ⟨t, ht, st⟩ := near_parameter h.par (dist_nonneg (x := x) (y := w)) (not_lt.mp far)
    refine ⟨t, ht, ?_⟩
    have four := hX.four w (γ t) x y
    rw [dist_comm w x, dist_finish h ht, dist_comm (γ t) x, dist_start h ht,
      dist_comm w y] at four
    obtain ⟨a, b⟩ := abs_le.mp st
    have : max (dist x w + (dist x y - t)) (t + dist y w) ≤ dist x y + 2 * e + 1 :=
      max_le (by linarith [(gp_nonneg x y w).trans he]) (by linarith)
    linarith
end

/-- Step 2: halving a chain. -/
lemma chain {δ : ℝ} (hX : Hyp X δ) (w : X) (m : ℝ) (k : ℕ) :
    ∀ (N : ℕ) (x : ℕ → X), 1 ≤ N → N ≤ 2 ^ k →
      (∀ i < N, m ≤ gp (x i) (x (i + 1)) w) → m - k * δ ≤ gp (x 0) (x N) w := by
  have hδ := hX.1
  induction k with
  | zero =>
    intro N x h1 h2 h
    obtain rfl : N = 1 := by simpa using le_antisymm h2 h1
    simpa using h 0 one_pos
  | succ k ih =>
    intro N x h1 h2 h
    by_cases small : N ≤ 2 ^ k
    · have := ih N x h1 small h
      push_cast
      linarith
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp small)
      rw [pow_succ] at h2
      have a := ih (2 ^ k) x Nat.one_le_two_pow le_rfl fun i hi => h i (by omega)
      have b := ih (r + 1) (fun i => x (2 ^ k + i)) (by omega) (by omega)
        fun i hi => h (2 ^ k + i) (by omega)
      have c := hX.2 (x 0) (x (2 ^ k + r + 1)) (x (2 ^ k)) w
      have d := le_min a b
      simp only [Nat.add_zero, ← Nat.add_assoc] at d
      push_cast
      linarith

/-- A chain with three links. -/
lemma three {δ m : ℝ} (hX : Hyp X δ) {a b c d w : X} (h1 : m ≤ gp a b w) (h2 : m ≤ gp b c w)
    (h3 : m ≤ gp c d w) : m - 2 * δ ≤ gp a d w := by
  have := chain hX w m 2 3 (fun i => if i = 0 then a else if i = 1 then b else
    if i = 2 then c else d) (by norm_num) (by norm_num) (by
      intro i hi
      interval_cases i <;> simpa)
  simpa using this

/-- Step 3: moving the end points. -/
lemma move {δ e : ℝ} (hX : Hyp X δ) {x y x' y' w : X} (h : gp x y w ≤ e)
    (hx : e + 2 * δ < dist w x - dist x x') (hy : e + 2 * δ < dist w y - dist y y') :
    gp x' y' w ≤ e + 2 * δ := by
  have near (a a' : X) : dist w a - dist a a' ≤ gp a a' w := by
    unfold gp
    linarith [dist_triangle_right a w a', dist_comm w a, dist_comm w a',
      dist_triangle w a' a, dist_comm a' a]
  by_contra! c
  let m := min (gp x' y' w) (min (gp x x' w) (gp y' y w))
  have hm : e + 2 * δ < m := lt_min c (lt_min (hx.trans_le (near _ _))
    (by rw [gp_comm]; exact hy.trans_le (near _ _)))
  have := three hX (m := m) (a := x) (b := x') (c := y') (d := y)
    ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_right _ _))
  linarith

/-- Step 4: two sets that cover the parameters come close to each other. -/
lemma cover {T T₁ T₂ : Set ℝ} {L : ℝ} (h : Parameters T L) (hT : T = T₁ ∪ T₂)
    (h0 : 0 ∈ T₁) (hL : L ∈ T₂) : ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, |t₁ - t₂| ≤ 2 := by
  have sub : ∀ t ∈ T₁, t ∈ Set.Icc 0 L := fun t ht => h.sub (hT ▸ Or.inl ht)
  have bdd : BddAbove T₁ := ⟨L, fun t ht => (sub t ht).2⟩
  obtain ⟨t₁, m₁, lt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self (sSup T₁) (half_pos one_pos))
  have le := le_csSup bdd m₁
  have u0 := le_csSup bdd h0
  refine ⟨t₁, m₁, ?_⟩
  by_cases last : L ≤ sSup T₁ + 3 / 2
  · refine ⟨L, hL, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [(sub _ m₁).2]
  · obtain ⟨t, ht, a, b⟩ := h.meets (sSup T₁ + 1 / 2) (by linarith) (by linarith)
    have mem : t ∈ T₂ := by
      rw [hT] at ht
      refine ht.resolve_left fun k => ?_
      linarith [le_csSup bdd k]
    refine ⟨t, mem, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- `grp.hyperbolic.chains.proof` -/
theorem certificate {δ : ℝ} (hX : Hyp X δ) :
    (∀ (T : Set ℝ) (γ : ℝ → X) (x y w : X), Geodesic T γ x y →
      (∀ t ∈ T, gp x y (γ t) = 0 ∧ gp x y w ≤ dist w (γ t)) ∧
      ∀ e, gp x y w ≤ e → ∃ t ∈ T, dist w (γ t) ≤ 2 * e + 2 * δ + 1) ∧
    (∀ (k N : ℕ) (h1 : 1 ≤ N) (_ : N ≤ 2 ^ k) (x : ℕ → X) (w : X),
      (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr h1) (fun i => gp (x (i - 1)) (x i) w)
        - k * δ ≤ gp (x 0) (x N) w) ∧
    (∀ (x y w x' y' : X) (e : ℝ), gp x y w ≤ e → e + 2 * δ < dist w x - dist x x' →
      e + 2 * δ < dist w y - dist y y' → gp x' y' w ≤ e + 2 * δ) ∧
    ∀ (T T₁ T₂ : Set ℝ) (L : ℝ), Parameters T L → T = T₁ ∪ T₂ → 0 ∈ T₁ → L ∈ T₂ →
      ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, |t₁ - t₂| ≤ 2 := by
  refine ⟨fun T γ x y w h => ⟨fun t ht => ⟨gp_on h ht, gp_le_dist h ht w⟩,
    fun e he => near_point hX h he⟩, fun k N h1 h2 x w => chain hX w _ k N x h1 h2 ?_,
    fun x y w x' y' e => move hX, fun T T₁ T₂ L => cover⟩
  intro i hi
  exact Finset.inf'_le (fun i => gp (x (i - 1)) (x i) w) (Finset.mem_Icc.mpr ⟨by omega, hi⟩)

end Arche.Lessons.HyperbolicGroups.Chains
