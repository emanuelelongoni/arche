import Arche.Lessons.Next.N10Roads.Summits
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-! Certificate for `geo.roads.knot.proof`. -/

namespace Arche.Lessons.Next.N10Roads.Knot
open Set Real SharedC Summits
open scoped RealInnerProductSpace
noncomputable section

/-! ### Step 1: an arm on which the height increases -/

/-- The point of the arm `q 0, …, q a` at the height `t`, where `h k` is the height of `q k`. Each
summand is the part of a side below the height `t`. -/
def arm (q : ℕ → E3) (h : ℕ → ℝ) (a : ℕ) (t : ℝ) : E3 :=
  q 0 + ∑ k ∈ Finset.range a, ((max (h k) (min t (h (k+1))) - h k) / (h (k+1) - h k)) • (q (k+1) - q k)

variable {q : ℕ → E3} {h : ℕ → ℝ} {a : ℕ}

lemma arm_cont : Continuous (arm q h a) := by unfold arm; fun_prop

lemma up (H : ∀ k < a, h k < h (k+1)) {i j : ℕ} (ij : i ≤ j) (ja : j ≤ a) : h i ≤ h j := by
  induction j, ij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (H j (by omega)).le

lemma arm_top (H : ∀ k < a, h k < h (k+1)) {t : ℝ} (ht : h a ≤ t) : arm q h a t = q a := by
  induction a with
  | zero => simp [arm]
  | succ a ih =>
    have l := H a (by omega)
    have := ih (fun k hk => H k (by omega)) (l.le.trans ht)
    rw [arm, Finset.sum_range_succ, ← add_assoc]
    rw [arm] at this
    rw [this, min_eq_right ht, max_eq_right l.le, div_self (sub_pos.mpr l).ne', one_smul]
    abel

/-- At the heights of the side from `q j` to `q (j+1)` the arm runs through this side. -/
lemma arm_mid (H : ∀ k < a, h k < h (k+1)) {j : ℕ} (ja : j < a) {t : ℝ} (ht : t ∈ Icc (h j) (h (j+1))) :
    arm q h a t = q j + ((t - h j) / (h (j+1) - h j)) • (q (j+1) - q j) := by
  induction a with
  | zero => omega
  | succ a ih =>
    have H' : ∀ k < a, h k < h (k+1) := fun k hk => H k (by omega)
    rw [arm, Finset.sum_range_succ, ← add_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ja with l | rfl
    · have := ih H' l
      rw [arm] at this
      have k : t ≤ h a := ht.2.trans (up H' l le_rfl)
      rw [this, min_eq_left (k.trans (H a (by omega)).le), max_eq_left k]
      simp
    · have := arm_top (q := q) H' ht.1
      rw [arm] at this
      rw [this, min_eq_left ht.2, max_eq_right ht.1]

lemma cover (H : ∀ k < a, h k < h (k+1)) (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (h 0) (h a)) :
    ∃ j < a, t ∈ Icc (h j) (h (j+1)) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases k : h a ≤ t
    · exact ⟨a, by omega, k, ht.2⟩
    · push Not at k
      rcases Nat.eq_zero_or_pos a with rfl | pa
      · exact absurd ht.1 (not_le.mpr k)
      · obtain ⟨j, hj, m⟩ := ih (fun k hk => H k (by omega)) pa ⟨ht.1, k.le⟩
        exact ⟨j, by omega, m⟩

variable {e : E3}

/-- The arm is the union of its sides, and it has one point at each height. -/
lemma arm_side (hh : ∀ k, h k = ⟪q k, e⟫) (H : ∀ k < a, h k < h (k+1)) {j : ℕ} (ja : j < a) :
    (∀ t ∈ Icc (h j) (h (j+1)), arm q h a t ∈ segment ℝ (q j) (q (j+1)) ∧ ⟪arm q h a t, e⟫ = t) ∧
    ∀ x ∈ segment ℝ (q j) (q (j+1)), ⟪x, e⟫ ∈ Icc (h j) (h (j+1)) ∧ arm q h a ⟪x, e⟫ = x := by
  have d := sub_pos.mpr (H j ja)
  have ht : ∀ s : ℝ, ⟪q j + s • (q (j+1) - q j), e⟫ = h j + s * (h (j+1) - h j) := by
    intro s; rw [inner_add_left, real_inner_smul_left, inner_sub_left, hh, hh]
  constructor
  · intro t mt
    rw [arm_mid H ja mt, ht, segment_eq_image']
    refine ⟨⟨_, ⟨div_nonneg (by linarith [mt.1]) d.le, (div_le_one d).mpr (by linarith [mt.2])⟩, rfl⟩, ?_⟩
    field_simp; ring
  · intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hx
    dsimp only
    have m : h j + s * (h (j+1) - h j) ∈ Icc (h j) (h (j+1)) := ⟨by nlinarith, by nlinarith⟩
    rw [ht, arm_mid H ja m]
    refine ⟨m, ?_⟩
    congr 2
    field_simp; ring

/-! ### Step 1: the two arms -/

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma cast_inj {k l : ℕ} (hk : k < n) (hl : l < n) (hkl : (k : ZMod n) = l) : k = l := by
  rw [ZMod.natCast_eq_natCast_iff'] at hkl
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at hkl

/-- If only one corner is lower than both neighbours, the height rises along the first `a` sides that
begin there, and falls along the other sides. -/
lemma rise_then_fall (p : ZMod n → E3) (he : Generic p e) (one : Nat.card {i // Low p e i} = 1) :
    ∃ (j : ZMod n) (a : ℕ), 0 < a ∧ a < n ∧
      (∀ k < a, ⟪p (j+k), e⟫ < ⟪p (j+k+1), e⟫) ∧ ∀ k, a ≤ k → k < n → ⟪p (j+k+1), e⟫ < ⟪p (j+k), e⟫ := by
  obtain ⟨un, ⟨j, hj⟩⟩ := Nat.card_eq_one_iff_unique.mp one
  have ne : ∀ i, ⟪p i, e⟫ ≠ ⟪p (i+1), e⟫ := fun i k => he i (by rw [inner_sub_left, k, sub_self])
  have n0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have last : ¬ ⟪p (j+(n-1 : ℕ)), e⟫ < ⟪p (j+(n-1 : ℕ)+1), e⟫ := by
    have : (j + (n-1 : ℕ) : ZMod n) = j - 1 := by
      rw [Nat.cast_sub n0]; simp [sub_eq_add_neg]
    rw [this, sub_add_cancel]; exact hj.1.not_gt
  classical
  have ex : ∃ k : ℕ, ¬ ⟪p (j+k), e⟫ < ⟪p (j+k+1), e⟫ := ⟨n-1, last⟩
  have fa := Nat.find_spec ex
  have le : Nat.find ex ≤ n-1 := Nat.find_min' ex last
  refine ⟨j, Nat.find ex, ?_, by omega, fun k hk => not_not.mp (Nat.find_min ex hk), ?_⟩
  · refine Nat.pos_of_ne_zero fun z => ?_
    rw [z] at fa
    exact fa (by simpa using hj.2)
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact lt_of_le_of_ne (not_lt.mp fa) (ne _).symm
    | succ k hk ih =>
      intro kn
      have ih := ih (by omega)
      by_contra! up
      have up := lt_of_le_of_ne up (ne _)
      push_cast at up
      rw [← add_assoc] at up
      have l : Low p e (j+k+1) := ⟨by rw [add_sub_cancel_right]; exact ih, up⟩
      have : j+k+1 = j := congrArg Subtype.val (un.elim (⟨_, l⟩ : {i // Low p e i}) ⟨j, hj⟩)
      have : ((k+1 : ℕ) : ZMod n) = (0 : ℕ) := by
        push_cast; rw [add_assoc] at this; exact add_eq_left.mp this
      have := cast_inj kn n0 this
      omega

/-- Step 1, with what Step 2 needs about the ends. The polygon consists of two arms, each with one
point at each height, that meet only at the ends. Near the ends their difference is a multiple of a
fixed vector. -/
lemma two_arms {p : ZMod n → E3} (P : Simple p) (he : Generic p e)
    (one : Nat.card {i // Low p e i} = 1) :
    ∃ (A B : ℝ → E3) (h0 h1 : ℝ), h0 < h1 ∧ Continuous A ∧ Continuous B ∧
      (∀ t ∈ Icc h0 h1, ⟪A t, e⟫ = t ∧ ⟪B t, e⟫ = t) ∧
      poly p = A '' Icc h0 h1 ∪ B '' Icc h0 h1 ∧ A h0 = B h0 ∧ A h1 = B h1 ∧
      (∀ t ∈ Ioo h0 h1, A t ≠ B t) ∧
      (∃ s > h0, ∃ c, ∀ t ∈ Icc h0 s, A t - B t = (t - h0) • c) ∧
      (∃ s < h1, ∃ c, ∀ t ∈ Icc s h1, A t - B t = (h1 - t) • c) := by
  obtain ⟨j, a, a0, an, rise, fall⟩ := rise_then_fall p he one
  let b := n - a
  have b0 : 0 < b := by omega
  let q : ℕ → E3 := fun k => p (j+k)
  let r : ℕ → E3 := fun k => p (j-k)
  let h : ℕ → ℝ := fun k => ⟪q k, e⟫
  let g : ℕ → ℝ := fun k => ⟪r k, e⟫
  have Hq : ∀ k < a, h k < h (k+1) := by
    intro k hk; simp only [h, q]; push_cast; rw [← add_assoc]; exact rise k hk
  -- the index `j-k-1` is `j+l` with `l = n-1-k`
  have idx : ∀ k < b, ((j - (k+1 : ℕ) : ZMod n) = j + (n-1-k : ℕ)) := by
    intro k hk
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; simp; ring
  have idx' : ∀ k < b, ((j - k : ZMod n) = j + (n-1-k : ℕ) + 1) := by
    intro k hk; rw [← idx k hk]; push_cast; ring
  have Hr : ∀ k < b, g k < g (k+1) := by
    intro k hk; simp only [g, r]; rw [idx k hk, idx' k hk]; exact fall _ (by omega) (by omega)
  have e0 : q 0 = r 0 := by simp [q, r]
  have e1 : q a = r b := by
    simp only [q, r, b]; congr 1; rw [Nat.cast_sub an.le]; simp
  have h0 : h 0 = g 0 := by simp only [h, g, e0]
  have h1 : h a = g b := by simp only [h, g, e1]
  have lt : h 0 < h a := (Hq 0 a0).trans_le (up Hq a0 le_rfl)
  let A := arm q h a
  let B := arm r g b
  have sq : ∀ k, segment ℝ (q k) (q (k+1)) = side p (j+k) := by
    intro k; simp only [q, side]; push_cast; rw [add_assoc]
  have sr : ∀ k < b, segment ℝ (r k) (r (k+1)) = side p (j+(n-1-k : ℕ)) := by
    intro k hk; simp only [r, side]; rw [idx k hk, idx' k hk, segment_symm]
  have mA : ∀ t ∈ Icc (h 0) (h a), ∃ k < a, A t ∈ side p (j+k) ∧ ⟪A t, e⟫ = t := by
    intro t ht
    obtain ⟨k, ka, m⟩ := cover Hq a0 ht
    exact ⟨k, ka, by rw [← sq]; exact ((arm_side (fun _ => rfl) Hq ka).1 t m)⟩
  have mB : ∀ t ∈ Icc (h 0) (h a), ∃ k < b, B t ∈ side p (j+(n-1-k : ℕ)) ∧ ⟪B t, e⟫ = t := by
    intro t ht
    rw [h0, h1] at ht
    obtain ⟨k, kb, m⟩ := cover Hr b0 ht
    exact ⟨k, kb, by rw [← sr k kb]; exact ((arm_side (fun _ => rfl) Hr kb).1 t m)⟩
  refine ⟨A, B, h 0, h a, lt, arm_cont, arm_cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, _, _, x⟩ := mA t ht
    obtain ⟨_, _, _, y⟩ := mB t ht
    exact ⟨x, y⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have ei : i = j + ((i-j).val : ℕ) := by rw [ZMod.natCast_zmod_val]; ring
      have li := ZMod.val_lt (i-j)
      set k := (i-j).val
      rw [ei] at hi
      by_cases c : k < a
      · rw [← sq] at hi
        obtain ⟨m, y⟩ := (arm_side (fun _ => rfl) Hq c).2 x hi
        exact Or.inl ⟨_, ⟨(up Hq (Nat.zero_le _) c.le).trans m.1, m.2.trans (up Hq c le_rfl)⟩, y⟩
      · have c' : n-1-k < b := by omega
        rw [show k = n-1-(n-1-k) by omega, ← sr _ c'] at hi
        obtain ⟨m, y⟩ := (arm_side (fun _ => rfl) Hr c').2 x hi
        rw [h0, h1]
        exact Or.inr ⟨_, ⟨(up Hr (Nat.zero_le _) c'.le).trans m.1, m.2.trans (up Hr c' le_rfl)⟩, y⟩
    · rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · obtain ⟨k, _, y, _⟩ := mA t ht; exact mem_iUnion.mpr ⟨_, y⟩
      · obtain ⟨k, _, y, _⟩ := mB t ht; exact mem_iUnion.mpr ⟨_, y⟩
  · have x := arm_mid (q := q) Hq a0 (left_mem_Icc.mpr (Hq 0 a0).le)
    have y := arm_mid (q := r) Hr b0 (left_mem_Icc.mpr (Hr 0 b0).le)
    simp only [sub_self, zero_div, zero_smul, add_zero] at x y
    change arm q h a (h 0) = arm r g b (h 0)
    rw [x, h0, y, e0]
  · change arm q h a (h a) = arm r g b (h a)
    rw [arm_top Hq le_rfl, arm_top Hr h1.ge, e1]
  · -- the polygon has no crossings
    intro t ht eq
    obtain ⟨k, ka, x, x'⟩ := mA t (Ioo_subset_Icc_self ht)
    obtain ⟨l, lb, y, y'⟩ := mB t (Ioo_subset_Icc_self ht)
    rw [← eq] at y
    have ne : (j + k : ZMod n) ≠ j + (n-1-l : ℕ) := fun z => by
      have := cast_inj (by omega) (by omega) (add_left_cancel z); omega
    rcases P.meet _ _ ne _ x y with ⟨z, w⟩ | ⟨z, w⟩
    · have : ((n-1-l : ℕ) : ZMod n) = (k+1 : ℕ) := by
        rw [add_assoc] at z; push_cast; exact add_left_cancel z
      have := cast_inj (by omega) (by omega) this
      have ka : k+1 = a := by omega
      have : A t = q a := by rw [w, ← ka]; simp only [q]; push_cast; rw [add_assoc]
      rw [this] at x'
      exact ht.2.ne x'.symm
    · by_cases c : n-1-l+1 = n
      · have : (j + (n-1-l : ℕ) + 1 : ZMod n) = j := by
          rw [add_assoc, ← Nat.cast_add_one, c]; simp
        rw [this] at w
        rw [w] at x'
        have : h 0 = t := by rw [← x']; simp [h, q]
        exact ht.1.ne this
      · have : (k : ZMod n) = (n-1-l+1 : ℕ) := by
          rw [add_assoc] at z; push_cast; exact add_left_cancel z
        have := cast_inj (by omega) (by omega) this
        omega
  · refine ⟨min (h 1) (g 1), lt_min (Hq 0 a0) (h0 ▸ Hr 0 b0),
      (1/(h 1 - h 0)) • (q 1 - q 0) - (1/(g 1 - g 0)) • (r 1 - r 0), fun t ht => ?_⟩
    have x := arm_mid (q := q) Hq a0 (t := t) ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have y := arm_mid (q := r) Hr b0 (t := t) ⟨h0 ▸ ht.1, ht.2.trans (min_le_right _ _)⟩
    change arm q h a t - arm r g b t = _
    rw [x, y, e0, h0]
    module
  · obtain ⟨a', rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
    obtain ⟨b', hb⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
    have d1 := Hq a' (by omega)
    have d2 := Hr b' (by omega)
    rw [hb] at h1 e1
    refine ⟨max (h a') (g b'), max_lt d1 (h1 ▸ d2),
      (1/(g (b'+1) - g b')) • (r (b'+1) - r b') - (1/(h (a'+1) - h a')) • (q (a'+1) - q a'),
      fun t ht => ?_⟩
    have x := arm_mid (q := q) Hq (j := a') (by omega) (t := t) ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have y := arm_mid (q := r) Hr (j := b') (by omega) (t := t)
      ⟨(le_max_right _ _).trans ht.1, h1 ▸ ht.2⟩
    have f1 : (t - h a') / (h (a'+1) - h a') = 1 - (h (a'+1) - t) * (1/(h (a'+1) - h a')) := by
      have := (sub_pos.mpr d1).ne'; field_simp; ring
    have f2 : (t - g b') / (g (b'+1) - g b') = 1 - (h (a'+1) - t) * (1/(g (b'+1) - g b')) := by
      have := (sub_pos.mpr d2).ne'; rw [h1]; field_simp; ring
    change arm q h (a'+1) t - arm r g b t = _
    rw [x, y, f1, f2, ← e1]
    module

/-! ### Step 2: a continuous angle -/

/-- A continuous function without zeros on the line has a continuous logarithm. -/
lemma log_lift {D : ℝ → ℂ} (cD : Continuous D) (nz : ∀ t, D t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = D t := by
  let f : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨D t, nz t⟩, by fun_prop⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.log (D 0)) (Subtype.ext (Complex.exp_log (nz 0)))
  exact ⟨F, F.continuous, fun t => congrArg Subtype.val (congrFun hF t)⟩

/-- Half the side of the square at the height `t`. -/
def half (h0 h1 t : ℝ) : ℝ := min (t - h0) (h1 - t)

/-- Step 2, in the plane `ℂ` of the levels. The function `exp L = (a-b)/(2 half)` is
`λ⁻¹ (cos φ + i sin φ)` in the notation of the text, so `L = -ln λ + iφ`. It is continuous on the whole
line, since the quotient is constant near the ends and is continued by constants. -/
lemma angle {d : ℝ → ℂ} {h0 h1 : ℝ} (lt : h0 < h1) (cd : Continuous d) (nz : ∀ t ∈ Ioo h0 h1, d t ≠ 0)
    (low : ∃ s > h0, ∃ c : ℂ, ∀ t ∈ Icc h0 s, d t = (t - h0 : ℝ) * c)
    (high : ∃ s < h1, ∃ c : ℂ, ∀ t ∈ Icc s h1, d t = (h1 - t : ℝ) * c) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t ∈ Icc h0 h1, d t = 2 * half h0 h1 t * Complex.exp (L t) := by
  obtain ⟨s, hs, c, hc⟩ := low
  obtain ⟨s', hs', c', hc'⟩ := high
  let m := (h0+h1)/2
  let l := min s m
  let u := max s' m
  have hl : h0 < l := lt_min hs (by simp only [m]; linarith)
  have hu : u < h1 := max_lt hs' (by simp only [m]; linarith)
  have lm : l ≤ m := min_le_right _ _
  have mu : m ≤ u := le_max_right _ _
  have pos : ∀ t ∈ Ioo h0 h1, 0 < half h0 h1 t := fun t ht =>
    lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  let Q : ℝ → ℂ := fun t => d t / (2 * half h0 h1 t : ℝ)
  let D : ℝ → ℂ := fun t => Q (projIcc l u (lm.trans mu) t)
  have sub : ∀ t ∈ Icc l u, t ∈ Ioo h0 h1 := fun t ht => ⟨hl.trans_le ht.1, ht.2.trans_lt hu⟩
  have cQ : ContinuousOn Q (Icc l u) := by
    refine cd.continuousOn.div (by unfold half; fun_prop) fun t ht => ?_
    have := pos t (sub t ht)
    exact_mod_cast (by positivity : (2 * half h0 h1 t) ≠ 0)
  have cD : Continuous D := cQ.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun t => (projIcc l u (lm.trans mu) t).2
  have Dnz : ∀ t, D t ≠ 0 := fun t => by
    have k := sub _ (projIcc l u (lm.trans mu) t).2
    have := pos _ k
    exact div_ne_zero (nz _ k) (Complex.ofReal_ne_zero.mpr (mul_pos two_pos this).ne')
  obtain ⟨L, cL, hL⟩ := log_lift cD Dnz
  refine ⟨L, cL, fun t ht => ?_⟩
  rw [hL]
  rcases lt_or_ge t l with k | k
  · have p : D t = d l / (2 * half h0 h1 l : ℝ) := by
      simp only [D, Q, projIcc_of_le_left _ k.le]
    have e : ∀ x ∈ Icc h0 l, d x = (x - h0 : ℝ) * c ∧ half h0 h1 x = x - h0 := fun x hx =>
      ⟨hc x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩, min_eq_left (by
        have := hx.2.trans lm; simp only [m] at this; linarith)⟩
    rw [p, (e t ⟨ht.1, k.le⟩).1, (e t ⟨ht.1, k.le⟩).2, (e l ⟨hl.le, le_rfl⟩).1, (e l ⟨hl.le, le_rfl⟩).2]
    have : ((l - h0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hl).ne'
    push_cast at this ⊢
    field_simp
  rcases le_or_gt t u with k' | k'
  · have p : D t = d t / (2 * half h0 h1 t : ℝ) := by
      simp only [D, Q, projIcc_of_mem _ (⟨k, k'⟩ : t ∈ Icc l u)]
    have := pos t (sub t ⟨k, k'⟩)
    have : ((half h0 h1 t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
    rw [p]; push_cast; field_simp
  · have p : D t = d u / (2 * half h0 h1 u : ℝ) := by
      simp only [D, Q, projIcc_of_right_le _ k'.le]
    have e : ∀ x ∈ Icc u h1, d x = (h1 - x : ℝ) * c' ∧ half h0 h1 x = h1 - x := fun x hx =>
      ⟨hc' x ⟨(le_max_left _ _).trans hx.1, hx.2⟩, min_eq_right (by
        have := mu.trans hx.1; simp only [m] at this; linarith)⟩
    rw [p, (e t ⟨k'.le, ht.2⟩).1, (e t ⟨k'.le, ht.2⟩).2, (e u ⟨le_rfl, hu.le⟩).1, (e u ⟨le_rfl, hu.le⟩).2]
    have : ((h1 - u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hu).ne'
    push_cast at this ⊢
    field_simp

/-! ### Step 3: the map -/

variable (b : OrthonormalBasis (Fin 3) ℝ E3)

/-- The point with the coordinates `(z,h)`, where `h` is the height in the direction `b 2`. -/
def pt (y : ℂ × ℝ) : E3 := y.1.re • b 0 + y.1.im • b 1 + y.2 • b 2
/-- The coordinates `(z,h)` of a point. -/
def co (x : E3) : ℂ × ℝ := (⟨⟪b 0, x⟫, ⟪b 1, x⟫⟩, ⟪b 2, x⟫)

lemma pt_co (x : E3) : pt b (co b x) = x := by
  have := b.sum_repr' x
  rw [Fin.sum_univ_three] at this
  exact this

lemma co_pt (y : ℂ × ℝ) : co b (pt b y) = y := by
  have n : ∀ i, ⟪b i, b i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
  have z : ∀ {i j}, i ≠ j → ⟪b i, b j⟫ = 0 := fun h => b.orthonormal.2 h
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp only [co, pt, inner_add_right, real_inner_smul_right, n,
      z (show (0:Fin 3) ≠ 1 by decide), z (show (1:Fin 3) ≠ 0 by decide),
      z (show (0:Fin 3) ≠ 2 by decide), z (show (2:Fin 3) ≠ 0 by decide),
      z (show (1:Fin 3) ≠ 2 by decide), z (show (2:Fin 3) ≠ 1 by decide)] <;> ring

lemma pt_cont : Continuous (pt b) := by unfold pt; fun_prop
lemma co_cont : Continuous (co b) := by
  have : co b = fun x => ((⟪b 0, x⟫ : ℂ) + (⟪b 1, x⟫ : ℂ) * Complex.I, ⟪b 2, x⟫) := by
    funext x; exact Prod.ext (Complex.mk_eq_add_mul_I _ _) rfl
  rw [this]; fun_prop

variable (L m : ℝ → ℂ)

/-- The map `H_t(z,h) = (λ(h)^t R_{-tφ(h)}(z - t m(h)), h)`. Since `L = -ln λ + iφ`, the factor
`λ^t R_{-tφ}` is the product with `exp (-tL)`. -/
def move (t : ℝ) (y : ℂ × ℝ) : ℂ × ℝ := (Complex.exp (-(t * L y.2)) * (y.1 - t * m y.2), y.2)
/-- Its inverse, on each level. -/
def back (t : ℝ) (y : ℂ × ℝ) : ℂ × ℝ := (Complex.exp (t * L y.2) * y.1 + t * m y.2, y.2)

lemma back_move (t : ℝ) (y : ℂ × ℝ) : back L m t (move L m t y) = y := by
  refine Prod.ext ?_ rfl
  simp only [back, move]
  rw [← mul_assoc, ← Complex.exp_add]; simp
lemma move_back (t : ℝ) (y : ℂ × ℝ) : move L m t (back L m t y) = y := by
  refine Prod.ext ?_ rfl
  simp only [back, move]
  rw [add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]; simp

lemma family_cont (cL : Continuous L) (cm : Continuous m) :
    Continuous fun x : E3 × unitInterval => pt b (move L m x.2 (co b x.1)) := by
  have cM : Continuous fun y : (ℂ × ℝ) × ℝ => move L m y.2 y.1 := by unfold move; fun_prop
  have g : Continuous fun x : E3 × unitInterval => (co b x.1, (x.2 : ℝ)) :=
    ((co_cont b).comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  have := (pt_cont b).comp (Continuous.comp cM g)
  simpa only [Function.comp_def] using this

/-- Each `H_t` is a homeomorphism of the space. -/
lemma level (cL : Continuous L) (cm : Continuous m) (t : unitInterval) :
    ∃ φ : E3 ≃ₜ E3, ∀ x, pt b (move L m t (co b x)) = φ x := by
  have c1 : Continuous fun y => move L m t y := by unfold move; fun_prop
  have c2 : Continuous fun y => back L m t y := by unfold back; fun_prop
  let φ : E3 ≃ₜ E3 :=
    { toFun := fun x => pt b (move L m t (co b x))
      invFun := fun x => pt b (back L m t (co b x))
      left_inv := fun x => by dsimp only; rw [co_pt, back_move, pt_co]
      right_inv := fun x => by dsimp only; rw [co_pt, move_back, pt_co]
      continuous_toFun := (pt_cont b).comp (c1.comp (co_cont b))
      continuous_invFun := (pt_cont b).comp (c2.comp (co_cont b)) }
  exact ⟨φ, fun _ => rfl⟩

lemma start (x : E3) : pt b (move L m ((0 : unitInterval) : ℝ) (co b x)) = x := by
  have : move L m ((0 : unitInterval) : ℝ) (co b x) = co b x := by simp [move]
  rw [this, pt_co]

/-- `H_1` carries the points `α` and `β` of the level `t` to `(± half, 0)`. -/
lemma finish {h0 h1 : ℝ} (t : ℝ) :
    (∀ α β : ℂ, m t = (α + β)/2 → α - β = 2 * half h0 h1 t * Complex.exp (L t) →
      pt b (move L m 1 (α, t)) = pt b ((half h0 h1 t : ℂ), t)) ∧
    (∀ α β : ℂ, m t = (α + β)/2 → α - β = 2 * half h0 h1 t * Complex.exp (L t) →
      pt b (move L m 1 (β, t)) = pt b (-(half h0 h1 t : ℂ), t)) := by
  have ex : Complex.exp (-L t) * Complex.exp (L t) = 1 := by rw [← Complex.exp_add]; simp
  constructor <;> intro α β hm d <;> congr 1 <;> refine Prod.ext ?_ rfl <;>
    simp only [move, hm, Complex.ofReal_one, one_mul]
  · linear_combination (Complex.exp (-L t)/2)*d + half h0 h1 t * ex
  · linear_combination -(Complex.exp (-L t)/2)*d - half h0 h1 t * ex

/-- The two curves `(± half, 0)` over the heights are the border of a square. -/
lemma square {h0 h1 : ℝ} (lt : h0 < h1) :
    SquareBorder ((fun t => pt b ((half h0 h1 t : ℂ), t)) '' Icc h0 h1 ∪
      (fun t => pt b (-(half h0 h1 t : ℂ), t)) '' Icc h0 h1) := by
  let r := (h1-h0)/2
  have hr : 0 < r := by simp only [r]; linarith
  have n : ∀ i, ⟪b i, b i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
  have z02 : ⟪b 0, b 2⟫ = 0 := b.orthonormal.2 (by decide)
  have z20 : ⟪b 2, b 0⟫ = 0 := b.orthonormal.2 (by decide)
  have ip : ∀ x y x' y' : ℝ, ⟪x • b 0 + y • b 2, x' • b 0 + y' • b 2⟫ = x*x' + y*y' := by
    intro x y x' y'
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, n, z02, z20]; ring
  have R : ∀ t, pt b ((half h0 h1 t : ℂ), t) = half h0 h1 t • b 0 + t • b 2 := by intro t; simp [pt]
  have S : ∀ t, pt b (-(half h0 h1 t : ℂ), t) = (-half h0 h1 t) • b 0 + t • b 2 := by
    intro t; simp [pt]
  refine ⟨h0 • b 2, r • b 0 + r • b 2, (-r) • b 0 + r • b 2, ?_, ?_, ?_, ?_⟩
  · intro k
    have := ip r r r r
    rw [k, inner_zero_left] at this; nlinarith
  · have x := ip r r r r
    have y := ip (-r) r (-r) r
    rw [real_inner_self_eq_norm_sq] at x y
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [x, y]; ring)
  · rw [ip]; ring
  simp only [R, S, segment_eq_image']
  have hh : h1 = h0 + 2*r := by simp only [r]; ring
  have lo : ∀ t, t ≤ h0 + r → half h0 h1 t = t - h0 := fun t k => min_eq_left (by linarith)
  have hi : ∀ t, h0 + r ≤ t → half h0 h1 t = h1 - t := fun t k => min_eq_right (by linarith)
  ext x
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> dsimp only <;> rcases le_total t (h0+r) with k | k
    · refine Or.inl (Or.inl (Or.inl ⟨(t-h0)/r, ⟨div_nonneg (by linarith [ht.1]) hr.le,
        (div_le_one hr).mpr (by linarith)⟩, ?_⟩))
      dsimp only
      rw [lo t k]
      have : t = h0 + (t-h0)/r*r := by field_simp; ring
      nth_rw 3 [this]; nth_rw 2 [this]; module
    · refine Or.inl (Or.inl (Or.inr ⟨(t-h0-r)/r, ⟨div_nonneg (by linarith) hr.le,
        (div_le_one hr).mpr (by linarith [ht.2])⟩, ?_⟩))
      dsimp only
      rw [hi t k, hh]
      have : t = h0 + r + (t-h0-r)/r*r := by field_simp; ring
      nth_rw 3 [this]; nth_rw 2 [this]; module
    · refine Or.inr ⟨1-(t-h0)/r, ⟨sub_nonneg.mpr ((div_le_one hr).mpr (by linarith)),
        sub_le_self _ (div_nonneg (by linarith [ht.1]) hr.le)⟩, ?_⟩
      dsimp only
      rw [lo t k]
      have : t = h0 + (t-h0)/r*r := by field_simp; ring
      nth_rw 3 [this]; nth_rw 2 [this]; module
    · refine Or.inl (Or.inr ⟨1-(t-h0-r)/r, ⟨sub_nonneg.mpr ((div_le_one hr).mpr (by linarith [ht.2])),
        sub_le_self _ (div_nonneg (by linarith) hr.le)⟩, ?_⟩)
      dsimp only
      rw [hi t k, hh]
      have : t = h0 + r + (t-h0-r)/r*r := by field_simp; ring
      nth_rw 3 [this]; nth_rw 2 [this]; module
  · rintro (((⟨s, ⟨s0, s1⟩, rfl⟩ | ⟨s, ⟨s0, s1⟩, rfl⟩) | ⟨s, ⟨s0, s1⟩, rfl⟩) | ⟨s, ⟨s0, s1⟩, rfl⟩) <;>
      dsimp only
    · refine Or.inl ⟨h0+s*r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      dsimp only
      rw [lo _ (by nlinarith)]; module
    · refine Or.inl ⟨h0+r+s*r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      dsimp only
      rw [hi _ (by nlinarith), hh]; module
    · refine Or.inr ⟨h0+r+(1-s)*r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      dsimp only
      rw [hi _ (by nlinarith), hh]; module
    · refine Or.inr ⟨h0+(1-s)*r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      dsimp only
      rw [lo _ (by nlinarith)]; module

/-- geo.roads.knot.proof. A closed polygon without crossings and with a sum of outer angles less than
`4π` is not knotted; so a knotted one has `K ≥ 4π`, twice the bound `2π` that holds for all. -/
theorem knot {p : ZMod n → E3} (P : Simple p) :
    (K p < 4*π → Unknotted (poly p)) ∧ (¬ Unknotted (poly p) → 4*π ≤ K p) ∧ 2*π ≤ K p := by
  obtain ⟨-, -, -, -, two, pos⟩ := summits p P.ne
  have main : K p < 4*π → Unknotted (poly p) := by
    intro hK
    -- Step 1.
    obtain ⟨e, he, one⟩ : {e : S | Generic p e ∧ mu p e = 1}.Nonempty := by
      by_contra! k; have := pos hK; rw [k, MeasureTheory.measure_empty] at this; exact lt_irrefl _ this
    have he1 : ‖(e : E3)‖ = 1 := by simp
    obtain ⟨A, B, h0, h1, lt, cA, cB, ht, un, -, -, ne, low, high⟩ :=
      two_arms P he ((rise_fall p he).1.trans one)
    -- Step 2.
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E3)
      (ι := Fin 3) (by simp) (v := fun _ => (e : E3)) (s := {2}) (by
        constructor
        · intro i; exact he1
        · intro i j h; exact absurd (Subsingleton.elim i j) h)
    have b2 : b 2 = e := hb 2 rfl
    let α : ℝ → ℂ := fun t => (co b (A t)).1
    let β : ℝ → ℂ := fun t => (co b (B t)).1
    have cα : Continuous α := continuous_fst.comp ((co_cont b).comp cA)
    have cβ : Continuous β := continuous_fst.comp ((co_cont b).comp cB)
    have hA : ∀ t ∈ Icc h0 h1, co b (A t) = (α t, t) := fun t k =>
      Prod.ext rfl (by simp only [co, b2]; rw [real_inner_comm]; exact (ht t k).1)
    have hB : ∀ t ∈ Icc h0 h1, co b (B t) = (β t, t) := fun t k =>
      Prod.ext rfl (by simp only [co, b2]; rw [real_inner_comm]; exact (ht t k).2)
    have lin : ∀ t (r : ℝ) c, A t - B t = r • c → α t - β t = r * (co b c).1 := by
      intro t r c k
      have : ∀ i, ⟪b i, A t⟫ - ⟪b i, B t⟫ = r * ⟪b i, c⟫ := fun i => by
        rw [← inner_sub_right, k, real_inner_smul_right]
      apply Complex.ext
      · simpa [α, β, co] using this 0
      · simpa [α, β, co] using this 1
    obtain ⟨L, cL, hL⟩ := angle (d := fun t => α t - β t) lt (cα.sub cβ)
      (fun t k z => ne t k (by
        rw [← pt_co b (A t), ← pt_co b (B t), hA t (Ioo_subset_Icc_self k),
          hB t (Ioo_subset_Icc_self k), sub_eq_zero.mp z]))
      (by obtain ⟨s, hs, c, hc⟩ := low
          exact ⟨s, hs, (co b c).1, fun t k => lin t _ c (hc t k)⟩)
      (by obtain ⟨s, hs, c, hc⟩ := high
          exact ⟨s, hs, (co b c).1, fun t k => lin t _ c (hc t k)⟩)
    -- Step 3.
    let m : ℝ → ℂ := fun t => (α t + β t)/2
    have cm : Continuous m := (cα.add cβ).div_const _
    refine ⟨fun x => pt b (move L m x.2 (co b x.1)), family_cont b L m cL cm, level b L m cL cm,
      start b L m, ?_⟩
    rw [un, image_union, image_image, image_image]
    have fA := EqOn.image_eq fun t k => (finish b L m t).1 (α t) (β t) rfl (hL t k)
    have fB := EqOn.image_eq fun t k => (finish b L m t).2 (α t) (β t) rfl (hL t k)
    have gA : EqOn (fun t => pt b (move L m ((1 : unitInterval) : ℝ) (co b (A t))))
        (fun t => pt b (move L m 1 (α t, t))) (Icc h0 h1) := fun t k => by
      dsimp only; rw [hA t k, Set.Icc.coe_one]
    have gB : EqOn (fun t => pt b (move L m ((1 : unitInterval) : ℝ) (co b (B t))))
        (fun t => pt b (move L m 1 (β t, t))) (Icc h0 h1) := fun t k => by
      dsimp only; rw [hB t k, Set.Icc.coe_one]
    rw [gA.image_eq, gB.image_eq, fA, fB]
    exact square b lt
  exact ⟨main, fun k => not_lt.mp fun l => k (main l), two⟩

end
end Arche.Lessons.Next.N10Roads.Knot
