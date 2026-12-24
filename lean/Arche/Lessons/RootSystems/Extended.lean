import Arche.Lessons.RootSystems.Diagrams
import Mathlib.Basic.Real.Basic

/-!
`grp.root-systems.extended.proof`: the connected graphs with positive numbers `d` for which twice
each number is the sum of its neighbours.
-/

namespace Arche.Lessons.RootSystems.Extended
open Dynkin

variable {V : Type*} [Fintype V] {m : V → V → ℕ}

/-- Twice the quadratic form `q`. The sum runs over ordered pairs, so it counts each edge twice. -/
def Q (m : V → V → ℕ) (x : V → ℝ) : ℝ := 2 * ∑ i, x i ^ 2 - ∑ i, ∑ j, m i j * x i * x j

/-- Step 1: the form is a sum of squares. -/
lemma sum_of_squares (hs : ∀ i j, m i j = m j i) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (h : ∀ i, 2 * d i = ∑ j, m i j * d j) (x : V → ℝ) :
    Q m x = ∑ i, ∑ j, 1/2 * (m i j * (d i * d j) * (x i / d i - x j / d j) ^ 2) := by
  have e : ∀ i j, 1/2 * (m i j * (d i * d j) * (x i / d i - x j / d j) ^ 2) =
      1/2 * (x i ^ 2 / d i * (m i j * d j)) + 1/2 * (x j ^ 2 / d j * (m j i * d i))
        - m i j * x i * x j := by
    intro i j
    have := (hd i).ne'
    have := (hd j).ne'
    rw [hs j i]
    field_simp
    ring
  have k : ∀ i, ∑ j, 1/2 * (x i ^ 2 / d i * (m i j * d j)) = x i ^ 2 := by
    intro i
    have := (hd i).ne'
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← h]
    field_simp
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => 1/2 * (x j ^ 2 / d j * (m j i * d i)))]
  simp only [k, Q]
  ring

/-- Step 1: the form is not negative, and it is `0` only at the multiples of `d`. -/
lemma form (hs : ∀ i j, m i j = m j i) (hc : Conn m) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (h : ∀ i, 2 * d i = ∑ j, m i j * d j) (x : V → ℝ) :
    0 ≤ Q m x ∧ (Q m x = 0 → ∃ c, ∀ i, x i = c * d i) := by
  have p : ∀ i j, 0 ≤ 1/2 * (m i j * (d i * d j) * (x i / d i - x j / d j) ^ 2) := by
    intro i j
    have := hd i
    have := hd j
    positivity
  rw [sum_of_squares hs hd h]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => p i j, fun h0 => ?_⟩
  have e : ∀ i j, m i j ≠ 0 → x i / d i = x j / d j := by
    intro i j hij
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => p i j)).mp h0 i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p i j)).mp h1 j (Finset.mem_univ _)
    have := (hd i).ne'
    have := (hd j).ne'
    have : (m i j : ℝ) ≠ 0 := by exact_mod_cast hij
    have h3 : (x i / d i - x j / d j) ^ 2 = 0 := by
      simpa [*] using h2
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h3)
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact ⟨0, fun i => hV.elim i⟩
  refine ⟨x o / d o, fun i => ?_⟩
  have : x o / d o = x i / d i := by
    induction hc o i with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (e _ _ hbc)
  rw [this, div_mul_cancel₀ _ (hd i).ne']

/-- Numbers for which twice each one is the sum of its two neighbours grow evenly. -/
lemma even_growth (F : ℕ → ℝ) (l : ℕ) (h : ∀ k < l, 2 * F (k+1) = F k + F (k+2)) :
    ∀ k ≤ l, F k = F 0 + k * (F 1 - F 0) ∧ F (k+1) = F 0 + (k+1) * (F 1 - F 0) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨by rw [h2]; push_cast; ring, ?_⟩
    have := h k (by omega)
    push_cast
    linarith

/-- Step 2: on a path there are no such numbers. -/
lemma no_path (k : ℕ) (d : Fin (k+1) → ℝ) (hd : ∀ i, 0 < d i) :
    ¬ ∀ i, 2 * d i = ∑ j, (path (k+1) i j : ℝ) * d j := by
  intro h
  let F : ℕ → ℝ := fun n => if h : 1 ≤ n ∧ n ≤ k+1 then d ⟨n-1, by omega⟩ else 0
  have hF : ∀ i : Fin (k+1), F (i.val+1) = d i := fun i => by simp [F]; omega
  have key : ∀ n < k+1, 2 * F (n+1) = F n + F (n+2) := by
    intro n hn
    have h1 := h ⟨n, hn⟩
    have h2 := path_sum (⟨n, hn⟩ : Fin (k+1)) (fun j => F (j+1))
    simp only [hF] at h2
    rw [h2] at h1
    rw [← hF] at h1
    simp only at h1
    rw [h1, add_comm]
    congr 1
    · split_ifs with h3
      · rw [show n-1+1 = n by omega]
      · obtain rfl : n = 0 := by omega
        simp [F]
    · split_ifs with h3
      · rfl
      · simp [F]; omega
  have h3 := (even_growth F (k+1) key (k+1) le_rfl).2
  have h0 : F 0 = 0 := by simp [F]
  have h4 : F (k+1+1) = 0 := by simp [F]
  rw [h4, h0] at h3
  have h5 : 0 < F 1 := by rw [show F 1 = d 0 from hF 0]; exact hd 0
  have : 0 < ((k+1 : ℕ) + 1 : ℝ) * (F 1 - 0) := by rw [sub_zero]; positivity
  linarith

/-- Step 2: on paths with a common end, having `l i + 1` vertices, such numbers exist only if
`∑ (1 - 1 / (l i + 1)) = 2`. For three paths this is `1/p + 1/q + 1/r = 1`. -/
lemma star_numbers (l : Fin 3 → ℕ) (hl : ∀ i, 1 ≤ l i) (d : S l → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ i, 2 * d i = ∑ j, (arms l i j : ℝ) * d j) :
    ∑ i, (1 - 1 / ((l i : ℝ) + 1)) = 2 := by
  set z := d none with hz
  have arm : ∀ i, d (some ⟨i, ⟨0, hl i⟩⟩) = (1 - 1 / ((l i : ℝ) + 1)) * z := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, l i = k+1 := ⟨l i - 1, by have := hl i; omega⟩
    let F : ℕ → ℝ := fun n => if n = 0 then z else
      if h : n ≤ l i then d (some ⟨i, ⟨n-1, by have := hl i; omega⟩⟩) else 0
    have hF : ∀ n (hn : n < l i), F (n+1) = d (some ⟨i, ⟨n, hn⟩⟩) := fun n hn => by
      have : n + 1 ≤ l i := hn
      simp [F, this]
    have key : ∀ n < l i, 2 * F (n+1) = F n + F (n+2) := by
      intro n hn
      have h1 := h (some ⟨i, ⟨n, hn⟩⟩)
      rw [Fintype.sum_option, Fintype.sum_sigma, Finset.sum_eq_single i] at h1
      rotate_left
      · intro j _ hj
        exact Finset.sum_eq_zero fun x _ => by simp [arms, hj.symm]
      · simp
      have h2 : ∑ x : Fin (l i), (arms l (some ⟨i, ⟨n, hn⟩⟩) (some ⟨i, x⟩) : ℝ) * d (some ⟨i, x⟩) =
          (if n + 1 ≤ k then F (n+2) else 0) + (if 1 ≤ n then F n else 0) := by
        have h3 := path_sum (⟨n, by omega⟩ : Fin (k+1)) (fun j => F (j+1))
        simp only at h3
        have : (if 1 ≤ n then F n else 0) = if 1 ≤ n then F (n-1+1) else 0 := by
          split_ifs with h4
          · rw [Nat.sub_add_cancel h4]
          · rfl
        rw [this]
        refine Eq.trans ?_ h3
        refine Fintype.sum_equiv (finCongr hk) _ _ fun x => ?_
        rw [finCongr_apply, Fin.val_cast, hF x.val x.2]
        simp [arms, path]
      rw [h2, ← hF n hn] at h1
      rw [h1]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have : ¬ (1 ≤ 0) := by omega
        simp only [arms, this, ite_true, ite_false]
        have f0 : F 0 = z := by simp [F]
        rw [f0]
        split_ifs with h5
        · push_cast; ring
        · have : F (0+2) = 0 := by simp [F]; omega
          rw [this]; push_cast; ring
      · have h6 : (arms l (some ⟨i, ⟨n, hn⟩⟩) none : ℝ) = 0 := by simp [arms]; omega
        rw [h6, ite_eq_left (show 1 ≤ n from hn0)]
        split_ifs with h5
        · ring
        · have : F (n+2) = 0 := by simp [F]; omega
          rw [this]; ring
    have h3 := (even_growth F (l i) key (l i) le_rfl).2
    have f0 : F 0 = z := by simp [F]
    have f1 : F (l i + 1) = 0 := by simp [F]
    rw [f0, f1] at h3
    rw [← hF 0 (hl i)]
    have : ((l i : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    linarith
  have h0 := h none
  rw [Fintype.sum_option, Fintype.sum_sigma] at h0
  have h1 : ∀ i, ∑ x : Fin (l i), (arms l none (some ⟨i, x⟩) : ℝ) * d (some ⟨i, x⟩) =
      (1 - 1 / ((l i : ℝ) + 1)) * z := by
    intro i
    rw [← arm i, Finset.sum_eq_single ⟨0, hl i⟩]
    · simp [arms]
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [arms, this]
    · simp
  simp only [h1, ← Finset.sum_mul] at h0
  have h2 : (arms l none none : ℝ) = 0 := by simp [arms]
  rw [h2, zero_mul, zero_add] at h0
  exact (mul_right_cancel₀ (hd none).ne' h0).symm

/-- Step 2: the diagrams `A`, `D`, `E` do not have such numbers. -/
lemma no_dyn : ∀ (g : Dyn) (d : g.V → ℝ), (∀ i, 0 < d i) →
    ¬ ∀ i, 2 * d i = ∑ j, (g.m i j : ℝ) * d j
  | .A k, d, hd => no_path k d hd
  | .D k, d, hd => fun h => by
      have := star_numbers ![1,1,k+1] (by intro i; fin_cases i <;> simp) d hd h
      simp [Fin.sum_univ_three] at this
      have h1 : 0 < ((k : ℝ) + 1 + 1)⁻¹ := by positivity
      norm_num at this
      linarith
  | .E6, d, hd => fun h => by
      have := star_numbers ![1,2,2] (by decide) d hd h
      norm_num [Fin.sum_univ_three] at this
  | .E7, d, hd => fun h => by
      have := star_numbers ![1,2,3] (by decide) d hd h
      norm_num [Fin.sum_univ_three] at this
  | .E8, d, hd => fun h => by
      have := star_numbers ![1,2,4] (by decide) d hd h
      norm_num [Fin.sum_univ_three] at this

/-- Step 2: one of the graphs of the list is contained in the graph. -/
lemma contains_ext [Nonempty V] (hs : ∀ i j, m i j = m j i) (hz : ∀ i, m i i = 0) (hc : Conn m)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) (h : ∀ i, 2 * d i = ∑ j, m i j * d j) :
    ∃ g : Ext, Contains g.m m := by
  rcases dichotomy hs hz hc with hg | ⟨g, e, he⟩
  · exact hg
  · exfalso
    refine no_dyn g (fun i => d (e i)) (fun i => hd _) fun i => ?_
    rw [h (e i), ← e.sum_comp]
    simp only [he]

/-- `2 q'(δ) = 0` on the graphs of the list. -/
lemma Q_ext (g : Ext) : Q g.m (fun i => (g.δ i : ℝ)) = 0 := by
  have h : ∀ i, 2 * (g.δ i : ℝ) = ∑ j, (g.m i j : ℝ) * g.δ j := fun i => by
    exact_mod_cast g.balance i
  unfold Q
  rw [sub_eq_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∑ j, (g.m i j : ℝ) * g.δ i * g.δ j = g.δ i * ∑ j, (g.m i j : ℝ) * g.δ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, ← h]
  ring

/-- The vector `δ`, extended by `0`. The value of the form of the large graph is that of the small
graph minus the contribution of the additional edges. -/
lemma Q_extend {W : Type*} [Fintype W] {m' : W → W → ℕ} {e : W → V} (hi : Function.Injective e)
    (x : W → ℝ) : Q m (Function.extend e x 0) =
      Q m' x - ∑ i, ∑ j, ((m (e i) (e j) : ℝ) - m' i j) * x i * x j := by
  classical
  have sum : ∀ f : V → ℝ, (∀ v, v ∉ Set.range e → f v = 0) → ∑ v, f v = ∑ i, f (e i) := by
    intro f hf
    exact (Fintype.sum_of_injective e hi (fun i => f (e i)) f hf fun _ => rfl).symm
  have ex : ∀ i, Function.extend e x 0 (e i) = x i := fun i => hi.extend_apply _ _ _
  have e0 : ∀ v, v ∉ Set.range e → Function.extend e x 0 v = 0 := fun v hv =>
    Function.extend_apply' _ _ _ hv
  unfold Q
  rw [sum _ (fun v hv => by simp [e0 v hv]), sum _ (fun v hv => by simp [e0 v hv])]
  simp only [ex]
  have : ∀ i, ∑ v, (m (e i) v : ℝ) * x i * Function.extend e x 0 v =
      ∑ j, (m (e i) (e j) : ℝ) * x i * x j := fun i => by
    rw [sum _ (fun v hv => by simp [e0 v hv])]
    simp only [ex]
  simp only [this, sub_mul, Finset.sum_sub_distrib]
  ring

/-- `grp.root-systems.extended.proof`. A connected graph with at least two vertices and with
numbers `d > 0` for which twice each number is the sum of its neighbours is one of the extended
diagrams, and `d` is a multiple of `δ`. -/
theorem extended [Nontrivial V] (hs : ∀ i j, m i j = m j i) (hz : ∀ i, m i i = 0) (hc : Conn m)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) (h : ∀ i, 2 * d i = ∑ j, m i j * d j) :
    ∃ (g : Ext) (e : g.V ≃ V), (∀ i j, m (e i) (e j) = g.m i j) ∧
      ∃ c : ℝ, ∀ i, d (e i) = c * g.δ i := by
  obtain ⟨g, e, hi, he⟩ := contains_ext hs hz hc hd h
  -- extend `δ` by `0`
  let x : V → ℝ := Function.extend e (fun i => (g.δ i : ℝ)) 0
  have ex : ∀ i, x (e i) = g.δ i := fun i => hi.extend_apply _ _ _
  have hδ : ∀ i, (0 : ℝ) < g.δ i := fun i => by exact_mod_cast g.δ_pos i
  have t : ∀ i j, 0 ≤ ((m (e i) (e j) : ℝ) - g.m i j) * g.δ i * g.δ j := fun i j => by
    have h1 : (g.m i j : ℝ) ≤ m (e i) (e j) := by exact_mod_cast he i j
    exact mul_nonneg (mul_nonneg (by linarith) (hδ i).le) (hδ j).le
  have q := Q_extend (m := m) (m' := g.m) hi (fun i => (g.δ i : ℝ))
  rw [Q_ext, zero_sub] at q
  obtain ⟨h0, h1⟩ := form hs hc hd h x
  have t0 : 0 ≤ ∑ i, ∑ j, ((m (e i) (e j) : ℝ) - g.m i j) * g.δ i * g.δ j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => t i j
  change Q m x = _ at q
  -- so `δ` is a multiple of `d`, and there are no other vertices
  obtain ⟨c, hx⟩ := h1 (by linarith)
  obtain ⟨o, ho⟩ := g.exists_one
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := hx (e o)
    rw [ex, ho] at this
    norm_num at this
  have hsur : Function.Surjective e := by
    intro v
    by_contra hv
    have h2 : x v = 0 := Function.extend_apply' _ _ _ hv
    rw [hx] at h2
    exact (mul_ne_zero hc0 (hd v).ne') h2
  -- there are no additional edges
  have edges : ∀ i j, m (e i) (e j) = g.m i j := by
    have h2 : ∑ i, ∑ j, ((m (e i) (e j) : ℝ) - g.m i j) * g.δ i * g.δ j = 0 := by linarith
    intro i j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => t i j)).mp h2 i (Finset.mem_univ _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => t i j)).mp h3 j (Finset.mem_univ _)
    have h5 := (mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (hδ j).ne')).resolve_right
      (hδ i).ne'
    exact_mod_cast sub_eq_zero.mp h5
  refine ⟨g, Equiv.ofBijective e ⟨hi, hsur⟩, edges, c⁻¹, fun i => ?_⟩
  change d (e i) = _
  rw [← ex, hx]
  field_simp

/-- Each graph of the list has the property: it is a connected graph with at least two vertices, and
twice each number `δ` is the sum of its neighbours. -/
theorem listed (g : Ext) : Nontrivial g.V ∧ (∀ i j, g.m i j = g.m j i) ∧ (∀ i, g.m i i = 0) ∧
    Conn g.m ∧ (∀ i, 0 < g.δ i) ∧ ∀ i, 2 * g.δ i = ∑ j, g.m i j * g.δ j :=
  ⟨g.nontrivial, g.symm, g.diag, g.conn, g.δ_pos, g.balance⟩

/-- The graph that remains after removing a vertex. -/
def remove {V : Type*} (m : V → V → ℕ) (v : V) (i j : {x // x ≠ v}) : ℕ := m i j

/-- The diagram that belongs to an extended diagram. -/
def small : Ext → Dyn
  | .A k => .A k | .D k => .D k | .E6 => .E6 | .E7 => .E7 | .E8 => .E8

omit [Fintype V] in
lemma iso_remove {W : Type*} {m' : W → W → ℕ} {v : V} (e : W → V) (hi : Function.Injective e)
    (hv : ∀ i, e i ≠ v) (hs : ∀ w, w ≠ v → ∃ i, e i = w) (h : ∀ i j, m (e i) (e j) = m' i j) :
    IsIso m' (remove m v) :=
  ⟨Equiv.ofBijective (fun i => ⟨e i, hv i⟩)
    ⟨fun i j hij => hi (congrArg Subtype.val hij), fun w => by
      obtain ⟨i, hi⟩ := hs w.1 w.2
      exact ⟨i, Subtype.ext hi⟩⟩, h⟩

/-- Removing the free end of one of three paths, and numbering the paths by `σ`. -/
lemma remove_end (l l' : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (p : Σ i, Fin (l i))
    (hp : p.2.val + 1 = l p.1) (hl : ∀ i, l' i = if σ i = p.1 then l (σ i) - 1 else l (σ i)) :
    IsIso (arms l') (remove (arms l) (some p)) := by
  obtain ⟨a, n⟩ := p
  simp only at hp hl
  have le : ∀ i, l' i ≤ l (σ i) := fun i => by rw [hl]; split_ifs <;> omega
  refine iso_remove (Option.map fun p => ⟨σ p.1, p.2.castLE (le p.1)⟩) ?_ ?_ ?_ ?_
  · apply Option.map_injective
    rintro ⟨i, k⟩ ⟨j, n⟩ e
    have h1 : i = j := σ.injective (congrArg Sigma.fst e)
    subst h1
    simpa [Fin.ext_iff] using e
  · rintro (_ | ⟨i, k⟩) h
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      subst h1
      have h3 := congrArg Fin.val (eq_of_heq h2)
      have h4 := hl i
      simp only [ite_true] at h4
      simp only [Fin.val_castLE] at h3
      omega
  · rintro (_ | ⟨j, k⟩) h
    · exact ⟨none, rfl⟩
    · obtain ⟨i, rfl⟩ := σ.surjective j
      refine ⟨some ⟨i, ⟨k.val, ?_⟩⟩, rfl⟩
      rw [hl]
      split_ifs with h1
      · subst h1
        have : k.val ≠ n.val := fun h2 => h (by rw [Fin.ext h2])
        omega
      · exact k.2
  · rintro (_ | i) (_ | j) <;> simp [arms]

/-- The symmetry of the extended diagram of `D_{k+4}` that exchanges the ends of the path. -/
def flip (k : ℕ) : Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2) → Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2)
  | .inl i => .inl ⟨k - i.val, by omega⟩
  | .inr (.inl a) => .inr (.inr a)
  | .inr (.inr a) => .inr (.inl a)

lemma flip_flip (k : ℕ) (x) : flip k (flip k x) = x := by
  rcases x with x | x | x <;> simp only [flip]
  congr 1; apply Fin.ext; simp only; omega

lemma flip_dt (k : ℕ) (x y) : dt k (flip k x) (flip k y) = dt k x y := by
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp only [flip, dt, path] <;>
    congr 1 <;> apply propext <;> omega

lemma remove_dt (k : ℕ) (a : Fin 2) : IsIso (arms ![1,1,k+1]) (remove (dt k) (.inr (.inl a))) := by
  let e : S ![1,1,k+1] → Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2) := fun o => o.elim (.inl (Fin.last k))
    fun p => if p.1 = 0 then .inr (.inr 0) else if p.1 = 1 then .inr (.inr 1) else
      if p.2.val < k then .inl ⟨k-1-p.2.val, by omega⟩ else .inr (.inl (1-a))
  have e0 : e none = .inl (Fin.last k) := rfl
  have e1 : ∀ t, e (some ⟨0, t⟩) = .inr (.inr 0) := fun t => rfl
  have e2 : ∀ t, e (some ⟨1, t⟩) = .inr (.inr 1) := fun t => rfl
  have e3 : ∀ t, e (some ⟨2, t⟩) =
    if t.val < k then .inl ⟨k-1-t.val, by omega⟩ else .inr (.inl (1-a)) := fun t => rfl
  have t0 : ∀ t : Fin (![1,1,k+1] 0), t.val = 0 := fun t => Nat.lt_one_iff.mp t.2
  have t1 : ∀ t : Fin (![1,1,k+1] 1), t.val = 0 := fun t => Nat.lt_one_iff.mp t.2
  have t2 : ∀ t : Fin (![1,1,k+1] 2), t.val < k+1 := fun t => t.2
  have ha : 1 - a ≠ a := by clear e e0 e1 e2 e3; revert a; decide
  have ha' : ∀ b, b ≠ a → 1 - a = b := by clear e e0 e1 e2 e3 ha; revert a; decide
  refine iso_remove e ?_ ?_ ?_ ?_
  · rintro (_ | ⟨i, t⟩) (_ | ⟨j, u⟩) h
    · rfl
    · exfalso
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3] at h
      · simp at h
      · simp at h
      · split_ifs at h
        have := congrArg Fin.val (Sum.inl.inj h); simp at this; omega
    · exfalso
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3] at h
      · simp at h
      · simp at h
      · split_ifs at h
        have := congrArg Fin.val (Sum.inl.inj h); simp at this; omega
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e1, e2, e3] at h ⊢
      · rw [Fin.ext ((t0 t).trans (t0 u).symm)]
      · simp at h
      · split_ifs at h <;> simp at h
      · simp at h
      · rw [Fin.ext ((t1 t).trans (t1 u).symm)]
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · have := t2 t
        have := t2 u
        have : t.val = u.val := by
          split_ifs at h
          · have := congrArg Fin.val (Sum.inl.inj h); simp at this; omega
          · omega
        rw [Fin.ext this]
  · rintro (_ | ⟨i, t⟩) h
    · simp [e0] at h
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e1, e2, e3] at h
      · simp at h
      · simp at h
      · split_ifs at h
        exact ha (Sum.inl.inj (Sum.inr.inj h))
  · rintro (w | w | w) hw
    · by_cases h : w.val = k
      · exact ⟨none, by rw [e0]; congr 1; exact Fin.ext h.symm⟩
      · refine ⟨some ⟨2, ⟨k-1-w.val, ?_⟩⟩, ?_⟩
        · change _ < k+1; omega
        · rw [e3, ite_eq_left (by simp only; omega)]
          congr 1; apply Fin.ext; simp only; omega
    · refine ⟨some ⟨2, ⟨k, Nat.lt_succ_self k⟩⟩, ?_⟩
      rw [e3, ite_eq_right (by simp), ha' w fun h => hw (by rw [h])]
    · fin_cases w
      · exact ⟨some ⟨0, ⟨0, Nat.one_pos⟩⟩, rfl⟩
      · exact ⟨some ⟨1, ⟨0, Nat.one_pos⟩⟩, rfl⟩
  · rintro (_ | ⟨i, t⟩) (_ | ⟨j, u⟩)
    · simp [e0, dt, path, arms]
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3, arms]
      · simp [dt, t0]
      · simp [dt, t1]
      · have := t2 u
        split_ifs <;> simp [dt, path] <;> omega
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3, arms]
      · simp [dt, t0]
      · simp [dt, t1]
      · have := t2 t
        split_ifs <;> simp [dt, path] <;> omega
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e1, e2, e3, arms]
      · simp [dt, t0]
      · simp [dt]
      · by_cases h : u.val < k <;> simp [h, dt] <;> omega
      · simp [dt]
      · simp [dt, t1]
      · by_cases h : u.val < k <;> simp [h, dt] <;> omega
      · by_cases h : t.val < k <;> simp [h, dt] <;> omega
      · by_cases h : t.val < k <;> simp [h, dt] <;> omega
      · have := t2 t
        have := t2 u
        by_cases h : t.val < k <;> by_cases h' : u.val < k <;> simp [h, h', dt, path]
        all_goals first | omega | (congr 1; apply propext; omega)

/-- If a vertex with `δ = 1` is removed from an extended diagram, the diagram `A_n`, `D_n`, `E_6`,
`E_7` or `E_8` with the same name remains. -/
theorem remove_one : ∀ (g : Ext) (v : g.V), g.δ v = 1 → IsIso (small g).m (remove g.m v)
  | .A k, v, _ => by
      let e : Fin (k+1) → Fin (k+1+1) := fun i =>
        ⟨if v.val+1+i.val ≤ k+1 then v.val+1+i.val else v.val+1+i.val-(k+2), by split_ifs <;> omega⟩
      have ev : ∀ i, (e i).val =
        if v.val+1+i.val ≤ k+1 then v.val+1+i.val else v.val+1+i.val-(k+2) := fun _ => rfl
      refine iso_remove (V := Fin (k+1+1)) (m := cyc (k+1)) (m' := path (k+1)) e ?_ ?_ ?_ ?_
      · intro i j h
        have h := congrArg Fin.val h
        rw [ev, ev] at h
        apply Fin.ext
        split_ifs at h <;> omega
      · intro i h
        have h := congrArg Fin.val h
        rw [ev] at h
        split_ifs at h <;> omega
      · intro w hw
        have hw : w.val ≠ v.val := fun h => hw (Fin.ext h)
        refine ⟨⟨if v.val < w.val then w.val-v.val-1 else w.val+(k+2)-v.val-1, ?_⟩, ?_⟩
        · split_ifs <;> omega
        · apply Fin.ext
          rw [ev]
          simp only
          split_ifs <;> omega
      · intro i j
        simp only [cyc, path, Next, ev]
        split_ifs <;> omega
  | .D k, .inl i, h => by simp [Ext.δ] at h
  | .D k, .inr (.inl a), _ => remove_dt k a
  | .D k, .inr (.inr a), _ => by
      obtain ⟨e, he⟩ := remove_dt k a
      have ne : ∀ i, (e i).1 ≠ .inr (.inl a) := fun i => (e i).2
      refine iso_remove (fun i => flip k (e i).1) ?_ ?_ ?_ ?_
      · intro i j h
        have := congrArg (flip k) h
        simp only [flip_flip] at this
        exact e.injective (Subtype.ext this)
      · intro i h
        have := congrArg (flip k) h
        rw [flip_flip] at this
        exact ne i this
      · intro w hw
        have hw' : flip k w ≠ .inr (.inl a) := fun h => hw (by
          have := congrArg (flip k) h
          rwa [flip_flip] at this)
        refine ⟨e.symm ⟨flip k w, hw'⟩, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact flip_flip k w
      · intro i j
        exact (flip_dt k _ _).trans (he i j)
  | .E6, v, hv => by
      have h : ∀ v : S ![2,2,2], Ext.δ .E6 v = 1 → ∃ p, v = some p ∧ p.2.val + 1 = ![2,2,2] p.1 := by
        decide
      obtain ⟨p, rfl, hp⟩ := h v hv
      refine remove_end ![2,2,2] ![1,2,2] (Equiv.addRight p.1) p hp ?_
      generalize p.1 = a
      revert a; decide
  | .E7, v, hv => by
      have h : ∀ v : S ![1,3,3], Ext.δ .E7 v = 1 →
          ∃ p, v = some p ∧ p.2.val + 1 = ![1,3,3] p.1 ∧ p.1 ≠ 0 := by
        decide
      obtain ⟨p, rfl, hp, h0⟩ := h v hv
      refine remove_end ![1,3,3] ![1,2,3] (if p.1 = 1 then 1 else Equiv.swap 1 2) p hp ?_
      revert h0
      generalize p.1 = a
      revert a; decide
  | .E8, v, hv => by
      have h : ∀ v : S ![1,2,5], Ext.δ .E8 v = 1 →
          ∃ p, v = some p ∧ p.2.val + 1 = ![1,2,5] p.1 ∧ p.1 = 2 := by
        decide
      obtain ⟨p, rfl, hp, h0⟩ := h v hv
      refine remove_end ![1,2,5] ![1,2,4] 1 p hp ?_
      revert h0
      generalize p.1 = a
      revert a; decide

end Arche.Lessons.RootSystems.Extended
