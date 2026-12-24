import Mathlib

/-! Step 2 of nt.padic-analysis.newton-polygon.proof without the roots: the function that is linear
between consecutive integers with the slopes `m 0 ≤ m 1 ≤ ⋯` is the largest convex function below
the values `V`, if it lies below them, with equality at the ends and where the slope changes. -/

open Finset
namespace Arche.Lessons.PadicAnalysis.NewtonShape

/-- `φ` is the largest convex function on `[0,n]` with `φ i ≤ V i` for all integers `i`. -/
def Largest (n : ℕ) (V : ℕ → WithTop ℝ) (φ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Icc (0:ℝ) n) φ ∧ (∀ i : ℕ, i ≤ n → (φ i : WithTop ℝ) ≤ V i) ∧
  ∀ χ : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0:ℝ) n) χ → (∀ i : ℕ, i ≤ n → (χ i : WithTop ℝ) ≤ V i) →
    ∀ t ∈ Set.Icc (0:ℝ) n, χ t ≤ φ t

/-- `φ` is linear with the slope `μ` on `[s,t]`. -/
def Slope (φ : ℝ → ℝ) (μ s t : ℝ) : Prop := ∀ r ∈ Set.Icc s t, φ r = φ s + μ * (r - s)

/-- The value at the integer `j`. -/
def corner (c : ℝ) (m : ℕ → ℝ) (j : ℕ) : ℝ := c + ∑ i ∈ range j, m i

/-- The function `ψ` with the slopes `m`. -/
def psi (n : ℕ) (c : ℝ) (m : ℕ → ℝ) (t : ℝ) : ℝ :=
  c + m 0 * t + ∑ i ∈ range n, (m (i+1) - m i) * max (t - (i+1)) 0

variable {n : ℕ} {c : ℝ} {m : ℕ → ℝ}

lemma psi_eq {j : ℕ} (hj : j ≤ n) {t : ℝ} (h : (j:ℝ) ≤ t) (h' : t ≤ j+1) :
    psi n c m t = corner c m j + m j * (t - j) := by
  have cut : ∑ i ∈ range n, (m (i+1) - m i) * max (t - (i+1)) 0 =
      ∑ i ∈ range j, (m (i+1) - m i) * (t - (i+1)) := by
    rw [← sum_subset (range_mono hj)]
    · refine sum_congr rfl fun i hi => ?_
      have : ((i+1 : ℕ):ℝ) ≤ j := by exact_mod_cast mem_range.mp hi
      push_cast at this
      rw [max_eq_left (by linarith)]
    · intro i _ hi
      have : (j:ℝ) ≤ i := by exact_mod_cast not_lt.mp (mt mem_range.mpr hi)
      rw [max_eq_right (by linarith), mul_zero]
  rw [psi, cut, corner]
  clear cut h h' hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, sum_range_succ]
    push_cast
    linear_combination ih

lemma psi_nat {j : ℕ} (hj : j ≤ n) : psi n c m j = corner c m j := by
  rw [psi_eq hj le_rfl (by linarith), sub_self, mul_zero, add_zero]

/-- The slopes increase, so `ψ` is convex. -/
lemma psi_convex (hm : Monotone m) : ConvexOn ℝ Set.univ (psi n c m) := by
  have lin (a b : ℝ) : ConvexOn ℝ Set.univ fun t : ℝ => a + b * t := by
    refine ⟨convex_univ, fun x _ y _ p q _ _ h => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination -a * h
  refine (lin c (m 0)).add ?_
  have : ∀ s : Finset ℕ, ConvexOn ℝ Set.univ
      fun t : ℝ => ∑ i ∈ s, (m (i+1) - m i) * max (t - (i+1)) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (0:ℝ) convex_univ
    | insert i s hi ih =>
      simp only [sum_insert hi]
      refine ConvexOn.add ?_ ih
      have a := ((lin (-(i+1)) 1).sup (convexOn_const (0:ℝ) convex_univ)).smul
        (sub_nonneg.mpr (hm (Nat.le_succ i)))
      convert a using 3 with t
      simp only [Pi.sup_apply]
      rw [show t - ((i:ℝ)+1) = -(i+1) + 1*t by ring]
      rfl
  exact this _

/-- The unit interval in which a point lies. -/
lemma cell (hn : 0 < n) {t : ℝ} (h : 0 ≤ t) (h' : t ≤ n) :
    ∃ j < n, (j:ℝ) ≤ t ∧ t ≤ j+1 := by
  by_cases e : t = n
  · refine ⟨n-1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hn, Nat.cast_one] <;> linarith
  · exact ⟨⌊t⌋₊, (Nat.floor_lt h).mpr (lt_of_le_of_ne h' e), Nat.floor_le h,
      (Nat.lt_floor_add_one t).le⟩

/-- Where a condition holds for an initial part of `0, …, n-1`, there is a last place. -/
lemma initial (P : ℕ → Prop) [DecidablePred P] (h : ∀ i j, i ≤ j → P j → P i) (n : ℕ) :
    ∃ k ≤ n, ∀ i < n, P i ↔ i < k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    by_cases q : P n
    · exact ⟨n+1, le_rfl, fun i hi => ⟨fun _ => hi, fun _ => h i n (by omega) q⟩⟩
    obtain ⟨k, hk, g⟩ := ih
    refine ⟨k, by omega, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a | rfl
    · exact g i a
    · exact ⟨fun a => (q a).elim, fun a => by omega⟩

/-- The unit intervals with the slope `μ` are the ones between two integers `u` and `w`. -/
lemma run (hm : Monotone m) (n : ℕ) (μ : ℝ) : ∃ u w : ℕ, u ≤ w ∧ w ≤ n ∧
    (∀ i < n, m i < μ ↔ i < u) ∧ (∀ i < n, m i ≤ μ ↔ i < w) := by
  classical
  obtain ⟨u, hu, a⟩ := initial (fun i => m i < μ) (fun i j h g => (hm h).trans_lt g) n
  obtain ⟨w, hw, b⟩ := initial (fun i => m i ≤ μ) (fun i j h g => (hm h).trans g) n
  refine ⟨u, w, ?_, hw, a, b⟩
  by_contra! h
  exact lt_irrefl w ((b w (by omega)).mp ((a w (by omega)).mpr h).le)

lemma run_card {μ : ℝ} {u w : ℕ} (hw : w ≤ n)
    (a : ∀ i < n, m i < μ ↔ i < u) (b : ∀ i < n, m i ≤ μ ↔ i < w) :
    #{i ∈ range n | m i = μ} = w - u := by
  rw [← Nat.card_Ico]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hi, e⟩
    exact ⟨not_lt.mp fun h => ((a i hi).mpr h).ne e, (b i hi).mp e.le⟩
  · rintro ⟨h, g⟩
    have hi : i < n := by omega
    exact ⟨hi, ((b i hi).mpr g).antisymm (not_lt.mp fun l => h.not_gt ((a i hi).mp l))⟩

/-- On `[u,w]` the function `ψ` is linear with the slope `μ`. -/
lemma run_slope {μ : ℝ} {u w : ℕ} (hw : w ≤ n)
    (e : ∀ i, u ≤ i → i < w → m i = μ) {t : ℝ} (h : (u:ℝ) ≤ t) (h' : t ≤ w) :
    psi n c m t = corner c m u + μ * (t - u) := by
  have corners (j : ℕ) (uj : u ≤ j) (jw : j ≤ w) : corner c m j = corner c m u + μ * (j - u) := by
    induction j, uj using Nat.le_induction with
    | base => ring
    | succ j uj ih =>
      have := ih (by omega)
      unfold corner at *
      rw [sum_range_succ, e j uj (by omega)]
      push_cast
      linarith
  have uw : u ≤ w := by exact_mod_cast h.trans h'
  rcases uw.eq_or_lt with rfl | lt
  · rw [h'.antisymm h, psi_nat hw]
    ring
  obtain ⟨j, hj, j1, j2⟩ := cell (n := w) (by omega) ((Nat.cast_nonneg u).trans h) h'
  by_cases q : u ≤ j
  · rw [psi_eq (by omega) j1 j2, corners j q hj.le, e j q hj]
    ring
  · have : ((j+1 : ℕ):ℝ) ≤ u := by exact_mod_cast not_le.mp q
    push_cast at this
    rw [show t = u by linarith, psi_nat (by omega)]
    ring

/-- The slope `μ` occurs exactly between `u` and `w`. -/
lemma run_iff {μ : ℝ} {u w : ℕ} (hw : w ≤ n)
    (a : ∀ i < n, m i < μ ↔ i < u) (b : ∀ i < n, m i ≤ μ ↔ i < w) {s t : ℝ}
    (hs : 0 ≤ s) (st : s < t) (ht : t ≤ n) :
    Slope (psi n c m) μ s t ↔ (u:ℝ) ≤ s ∧ t ≤ w := by
  have np : 0 < n := by exact_mod_cast (hs.trans_lt st).trans_le ht
  have eq (i : ℕ) (h : u ≤ i) (g : i < w) : m i = μ :=
    ((b i (by omega)).mpr g).antisymm
      (not_lt.mp fun l => h.not_gt ((a i (by omega)).mp l))
  constructor
  · intro h
    constructor
    · by_contra! lt
      let j := ⌊s⌋₊
      have j1 : (j:ℝ) ≤ s := Nat.floor_le hs
      have j2 : s < j+1 := Nat.lt_floor_add_one s
      have jn : j < n := (Nat.floor_lt hs).mpr (st.trans_le ht)
      have ju : j < u := (Nat.floor_lt hs).mpr lt
      have r1 : s < min t (j+1) := lt_min st j2
      have := h _ ⟨r1.le, min_le_left _ _⟩
      rw [psi_eq jn.le (j1.trans r1.le) (min_le_right _ _), psi_eq jn.le j1 j2.le] at this
      have : m j = μ := mul_right_cancel₀ (sub_pos.mpr r1).ne' (by linarith)
      exact ((a j jn).mpr ju).ne this
    · by_contra! lt
      -- the unit interval that ends at `t` or contains it
      let k := ⌈t⌉₊ - 1
      have tp : 0 < t := hs.trans_lt st
      have cp : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr tp
      have k0 : ((k+1 : ℕ):ℝ) = ⌈t⌉₊ := by rw [Nat.sub_add_cancel cp]
      push_cast at k0
      have k1 : (k:ℝ) < t := by linarith [Nat.ceil_lt_add_one tp.le]
      have k2 : t ≤ k+1 := k0 ▸ Nat.le_ceil t
      have kn : k < n := by exact_mod_cast k1.trans_le ht
      have kw : w ≤ k := by
        have : (w:ℝ) < k+1 := lt.trans_le k2
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have r1 : max s k < t := max_lt st k1
      have x := h _ ⟨le_max_left s k, r1.le⟩
      have y := h t ⟨st.le, le_rfl⟩
      rw [psi_eq kn.le (le_max_right _ _) (r1.le.trans k2)] at x
      rw [psi_eq kn.le k1.le k2] at y
      have : m k = μ := mul_right_cancel₀ (sub_pos.mpr r1).ne' (by linarith)
      exact kw.not_gt ((b k kn).mp this.le)
  · rintro ⟨h, g⟩ r ⟨r1, r2⟩
    rw [run_slope hw eq (h.trans r1) (r2.trans g), run_slope hw eq h (st.le.trans g)]
    ring

/-- `ψ` is the largest convex function below `V`. -/
theorem largest (hm : Monotone m) (V : ℕ → WithTop ℝ)
    (below : ∀ j ≤ n, (corner c m j : WithTop ℝ) ≤ V j)
    (start : V 0 = corner c m 0) (stop : V n = corner c m n)
    (change : ∀ j, j + 1 < n → m j < m (j+1) → V (j+1) = corner c m (j+1)) :
    Largest n V (psi n c m) := by
  refine ⟨(psi_convex hm).subset (Set.subset_univ _) (convex_Icc _ _),
    fun i hi => psi_nat (c := c) (m := m) hi ▸ below i hi, fun χ hχ hV t ⟨t0, tn⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | np
  · have : t = (0:ℕ) := by simpa using le_antisymm tn (by simpa using t0)
    rw [this, psi_nat le_rfl]
    exact WithTop.coe_le_coe.mp (start ▸ hV 0 le_rfl)
  obtain ⟨j, hj, j1, j2⟩ := cell np t0 tn
  obtain ⟨u, w, uw, wn, a, b⟩ := run hm n (m j)
  have uj : u ≤ j := not_lt.mp fun h => lt_irrefl _ ((a j hj).mpr h)
  have jw : j < w := (b j hj).mp le_rfl
  have eq (i : ℕ) (h : u ≤ i) (g : i < w) : m i = m j :=
    ((b i (by omega)).mpr g).antisymm
      (not_lt.mp fun l => h.not_gt ((a i (by omega)).mp l))
  have Vu : V u = corner c m u := by
    rcases u with _ | u
    · exact start
    · exact change u (by omega) (((a u (by omega)).mpr (by omega)).trans_le
        (not_lt.mp fun l => lt_irrefl _ ((a _ (by omega)).mp l)))
  have Vw : V w = corner c m w := by
    rcases wn.eq_or_lt with rfl | lt
    · exact stop
    obtain ⟨v, rfl⟩ : ∃ v, w = v+1 := ⟨w-1, by omega⟩
    exact change v lt (((b v (by omega)).mpr (by omega)).trans_lt
      (not_le.mp fun l => lt_irrefl _ ((b _ lt).mp l)))
  have cu : χ u ≤ corner c m u := WithTop.coe_le_coe.mp (Vu ▸ hV u (by omega))
  have cw : χ w ≤ corner c m w := WithTop.coe_le_coe.mp (Vw ▸ hV w wn)
  have ut : (u:ℝ) ≤ t := le_trans (by exact_mod_cast uj) j1
  have tw : t ≤ w := j2.trans (by exact_mod_cast jw)
  have d : (0:ℝ) < w - u := by
    rw [sub_pos]
    exact_mod_cast uj.trans_lt jw
  have mu : (u:ℝ) ∈ Set.Icc (0:ℝ) n := ⟨by positivity, by exact_mod_cast uw.trans wn⟩
  have mw : (w:ℝ) ∈ Set.Icc (0:ℝ) n := ⟨by positivity, by exact_mod_cast wn⟩
  have conv : χ (((w:ℝ)-t)/(w-u) * u + (t-u)/((w:ℝ)-u) * w) ≤
      ((w:ℝ)-t)/(w-u) * χ u + (t-u)/((w:ℝ)-u) * χ w :=
    hχ.2 mu mw (div_nonneg (by linarith) d.le) (div_nonneg (by linarith) d.le)
      (by field_simp; ring)
  rw [show ((w:ℝ)-t)/(w-u) * u + (t-u)/((w:ℝ)-u) * w = t by field_simp; ring] at conv
  have ew := run_slope (c := c) wn eq (t := w) (by exact_mod_cast uw) le_rfl
  rw [psi_nat wn] at ew
  rw [run_slope wn eq ut tw]
  calc χ t ≤ _ := conv
    _ ≤ ((w:ℝ)-t)/(w-u) * corner c m u + (t-u)/((w:ℝ)-u) * corner c m w := by
      gcongr
    _ = corner c m u + m j * (t - u) := by
      rw [ew]
      field_simp
      ring

/-- The largest convex function is unique on `[0,n]`. -/
lemma Largest.eqOn {V : ℕ → WithTop ℝ} {φ ψ : ℝ → ℝ} (h : Largest n V φ) (g : Largest n V ψ) :
    Set.EqOn φ ψ (Set.Icc (0:ℝ) n) := fun t ht =>
  (g.2.2 φ h.1 h.2.1 t ht).antisymm (h.2.2 ψ g.1 g.2.1 t ht)

end Arche.Lessons.PadicAnalysis.NewtonShape
