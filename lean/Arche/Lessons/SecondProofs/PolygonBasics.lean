import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic

/-! Simple polygons in the plane, their cyclic order, and the shape of the plane near one of their
points. The corners are indexed by `ZMod n`, so `i + 1` is the next corner and the last side joins
the last corner to the first one. -/

namespace Arche.Lessons.SecondProofs.PolygonBasics
open Set Topology Filter Bornology

abbrev Pt := ℝ × ℝ

variable {n : ℕ}

/-- The side from the corner `v i` to the next corner. -/
def side (v : ZMod n → Pt) (i : ZMod n) : Set Pt := segment ℝ (v i) (v (i + 1))

/-- The union of the sides. -/
def poly (v : ZMod n → Pt) : Set Pt := ⋃ i, side v i

/-- `n ≥ 3` different corners; two different sides have a common point only if they are
consecutive, and then only their common corner. -/
structure IsSimple (v : ZMod n → Pt) : Prop where
  three_le : 3 ≤ n
  inj : Function.Injective v
  meet : ∀ i j x, i ≠ j → x ∈ side v i → x ∈ side v j →
    (j = i + 1 ∧ x = v j) ∨ (i = j + 1 ∧ x = v i)

/-- The points off the polygon whose component is bounded. -/
def inside (v : ZMod n → Pt) : Set Pt :=
  {x | x ∉ poly v ∧ IsBounded (connectedComponentIn (poly v)ᶜ x)}

/-- The points off the polygon whose component is unbounded. -/
def outside (v : ZMod n → Pt) : Set Pt :=
  {x | x ∉ poly v ∧ ¬ IsBounded (connectedComponentIn (poly v)ᶜ x)}

/-! ### Cyclic order -/

lemma left_mem (v : ZMod n → Pt) (i) : v i ∈ side v i := left_mem_segment ℝ _ _
lemma right_mem (v : ZMod n → Pt) (i) : v (i + 1) ∈ side v i := right_mem_segment ℝ _ _
lemma side_sub (v : ZMod n → Pt) (i) : side v i ⊆ poly v := subset_iUnion (side v) i
lemma corner_mem (v : ZMod n → Pt) (i) : v i ∈ poly v := side_sub v i (left_mem v i)

lemma cast_ne {k : ℕ} (h0 : 0 < k) (hk : k < n) : (k : ZMod n) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

lemma one_ne (h : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have := cast_ne (n := n) (k := 1) (by omega) (by omega); simpa using this

lemma two_ne (h : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have := cast_ne (n := n) (k := 2) (by omega) (by omega); exact_mod_cast this

lemma succ_ne (h : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro e; exact one_ne h (by simpa using e)

/-- A corner lies on the two sides that end there and on no other. -/
lemma corner_side {v : ZMod n → Pt} (h : IsSimple v) {k i} (hk : v k ∈ side v i) :
    k = i ∨ k = i + 1 := by
  by_contra! hc
  rcases h.meet i k (v k) (Ne.symm hc.1) hk (left_mem v k) with ⟨e, -⟩ | ⟨-, e⟩
  · exact hc.2 e
  · exact hc.1 (h.inj e)

lemma IsSimple.neZero {v : ZMod n → Pt} (h : IsSimple v) : NeZero n :=
  ⟨by have := h.three_le; omega⟩

lemma compact_segment (p q : Pt) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma closed_side (v : ZMod n → Pt) (i) : IsClosed (side v i) := (compact_segment _ _).isClosed

lemma compact_poly {v : ZMod n → Pt} (h : IsSimple v) : IsCompact (poly v) := by
  have := h.neZero
  exact isCompact_iUnion fun i => compact_segment _ _

lemma closed_poly {v : ZMod n → Pt} (h : IsSimple v) : IsClosed (poly v) := (compact_poly h).isClosed

lemma poly_preconnected {v : ZMod n → Pt} (h : IsSimple v) : IsPreconnected (poly v) := by
  have := h.neZero
  refine IsPreconnected.iUnion_of_reflTransGen (fun i => (convex_segment _ _).isPreconnected) ?_
  intro i j
  have key : ∀ k : ℕ, Relation.ReflTransGen (fun i j => (side v i ∩ side v j).Nonempty) i
      (i + (k : ZMod n)) := by
    intro k
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ⟨v (i + k + 1), right_mem v _, ?_⟩
      have := left_mem v (i + k + 1)
      simpa [add_assoc] using this
  have := key (j - i).val
  simpa using this

/-! ### Coordinates at a corner -/

def det (u w : Pt) : ℝ := u.1 * w.2 - u.2 * w.1

/-- `z = b + cs • (a - b) + cr • (c - b)`. -/
noncomputable def cs (b a c z : Pt) : ℝ := det (z - b) (c - b) / det (a - b) (c - b)
noncomputable def cr (b a c z : Pt) : ℝ := det (a - b) (z - b) / det (a - b) (c - b)

lemma coord {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) (z : Pt) :
    z = b + cs b a c z • (a - b) + cr b a c z • (c - b) := by
  unfold cs cr
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
    field_simp
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
    field_simp
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

lemma cs_eq {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) (x y : ℝ) :
    cs b a c (b + x • (a - b) + y • (c - b)) = x := by
  unfold cs
  rw [div_eq_iff hd]
  simp [det]; ring

lemma cr_eq {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) (x y : ℝ) :
    cr b a c (b + x • (a - b) + y • (c - b)) = y := by
  unfold cr
  rw [div_eq_iff hd]
  simp [det]; ring

lemma cs_comb (b a c p q : Pt) {x y : ℝ} (h : x + y = 1) :
    cs b a c (x • p + y • q) = x * cs b a c p + y * cs b a c q := by
  obtain rfl : y = 1 - x := by linarith
  simp [cs, det]; ring

lemma cr_comb (b a c p q : Pt) {x y : ℝ} (h : x + y = 1) :
    cr b a c (x • p + y • q) = x * cr b a c p + y * cr b a c q := by
  obtain rfl : y = 1 - x := by linarith
  simp [cr, det]; ring

@[fun_prop] lemma cs_cont (b a c : Pt) : Continuous (cs b a c) := by unfold cs det; fun_prop
@[fun_prop] lemma cr_cont (b a c : Pt) : Continuous (cr b a c) := by unfold cr det; fun_prop

section corners
variable {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0)
include hd
lemma cs_b : cs b a c b = 0 := by simpa using cs_eq hd 0 0
lemma cr_b : cr b a c b = 0 := by simpa using cr_eq hd 0 0
lemma cs_a : cs b a c a = 1 := by simpa using cs_eq hd 1 0
lemma cr_a : cr b a c a = 0 := by simpa using cr_eq hd 1 0
lemma cs_c : cs b a c c = 0 := by simpa using cs_eq hd 0 1
lemma cr_c : cr b a c c = 1 := by simpa using cr_eq hd 0 1

lemma ext_coord {p q : Pt} (h1 : cs b a c p = cs b a c q) (h2 : cr b a c p = cr b a c q) : p = q := by
  rw [coord hd p, coord hd q, h1, h2]

lemma mem_ba {z : Pt} : z ∈ segment ℝ b a ↔ cr b a c z = 0 ∧ 0 ≤ cs b a c z ∧ cs b a c z ≤ 1 := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    rw [cs_comb _ _ _ _ _ hxy, cr_comb _ _ _ _ _ hxy, cs_b hd, cr_b hd, cs_a hd, cr_a hd]
    refine ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨1 - cs b a c z, cs b a c z, by linarith, h1, by ring, ?_⟩
    conv_rhs => rw [coord hd z, h0]
    module

lemma mem_bc {z : Pt} : z ∈ segment ℝ b c ↔ cs b a c z = 0 ∧ 0 ≤ cr b a c z ∧ cr b a c z ≤ 1 := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    rw [cs_comb _ _ _ _ _ hxy, cr_comb _ _ _ _ _ hxy, cs_b hd, cr_b hd, cs_c hd, cr_c hd]
    refine ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨1 - cr b a c z, cr b a c z, by linarith, h1, by ring, ?_⟩
    conv_rhs => rw [coord hd z, h0]
    module
end corners

/-! ### Two sectors -/

lemma mem_closure_dir {S : Set Pt} {c : Pt} (e : Pt)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), c + t • e ∈ S) : c ∈ closure S := by
  have lim : Tendsto (fun t : ℝ => c + t • e) (𝓝[>] 0) (𝓝 c) := by
    have : Continuous fun t : ℝ => c + t • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto lim h

lemma dir_mem {D : Set Pt} (hD : IsOpen D) {c : Pt} (hc : c ∈ D) (e : Pt) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c + t • e ∈ D := by
  have lim : Tendsto (fun t : ℝ => c + t • e) (𝓝[>] 0) (𝓝 c) := by
    have : Continuous fun t : ℝ => c + t • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact lim (hD.mem_nhds hc)

lemma convex_of_affine (f : Pt → ℝ)
    (hf : ∀ p q : Pt, ∀ x y : ℝ, x + y = 1 → f (x • p + y • q) = x * f p + y * f q) :
    Convex ℝ {z | 0 < f z} ∧ Convex ℝ {z | f z < 0} := by
  constructor
  · intro p hp q hq x y hx hy hxy
    simp only [mem_ofPred_eq] at *
    rw [hf _ _ _ _ hxy]
    exact convex_Ioi (0 : ℝ) hp hq hx hy hxy
  · intro p hp q hq x y hx hy hxy
    simp only [mem_ofPred_eq] at *
    rw [hf _ _ _ _ hxy]
    exact convex_Iio (0 : ℝ) hp hq hx hy hxy

/-- Every small neighbourhood of `c` contains an open one that `Q` cuts into two connected pieces,
and each point of `Q` in it is a boundary point of both pieces. -/
def TwoSided (Q : Set Pt) (c : Pt) : Prop :=
  ∀ O ∈ 𝓝 c, ∃ D ⊆ O, IsOpen D ∧ c ∈ D ∧ ∃ S₁ S₂ : Set Pt, IsPreconnected S₁ ∧ IsPreconnected S₂ ∧
    D \ Q = S₁ ∪ S₂ ∧ ∀ c' ∈ D ∩ Q, c' ∈ closure S₁ ∧ c' ∈ closure S₂

lemma TwoSided.congr {Q Q' : Set Pt} {c : Pt} (h : TwoSided Q c) (e : ∀ᶠ z in 𝓝 c, z ∈ Q ↔ z ∈ Q') :
    TwoSided Q' c := by
  intro O hO
  obtain ⟨D, hDO, hD, hc, S₁, S₂, h1, h2, h3, h4⟩ := h _ (inter_mem hO e)
  have e' : ∀ z ∈ D, (z ∈ Q ↔ z ∈ Q') := fun z hz => (hDO hz).2
  refine ⟨D, fun z hz => (hDO hz).1, hD, hc, S₁, S₂, h1, h2, ?_, ?_⟩
  · rw [← h3]; ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ((e' z h.1).1 h')⟩, fun h => ⟨h.1, fun h' => h.2 ((e' z h.1).2 h')⟩⟩
  · exact fun c' hc' => h4 c' ⟨hc'.1, (e' c' hc'.1).2 hc'.2⟩

/-- A disc around a corner with two sides that are not on one line: the two open sectors. -/
lemma sectors {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) {r : ℝ} (ha : r ≤ ‖a - b‖)
    (hc : r ≤ ‖c - b‖) :
    let D := Metric.ball b r
    let Q := segment ℝ b a ∪ segment ℝ b c
    let S₁ := D ∩ {z | 0 < cs b a c z ∧ 0 < cr b a c z}
    let S₂ := D ∩ {z | cs b a c z < 0 ∨ cr b a c z < 0}
    IsPreconnected S₁ ∧ IsPreconnected S₂ ∧ D \ Q = S₁ ∪ S₂ ∧
      ∀ c' ∈ D ∩ Q, c' ∈ closure S₁ ∧ c' ∈ closure S₂ := by
  intro D Q S₁ S₂
  have cD : Convex ℝ D := convex_ball b r
  obtain ⟨s1, s2⟩ := convex_of_affine (cs b a c) (fun p q x y h => cs_comb b a c p q h)
  obtain ⟨r1, r2⟩ := convex_of_affine (cr b a c) (fun p q x y h => cr_comb b a c p q h)
  have shift : ∀ (z : Pt) (x y t : ℝ), cs b a c (z + t • (x • (a - b) + y • (c - b))) =
      cs b a c z + t * x ∧ cr b a c (z + t • (x • (a - b) + y • (c - b))) = cr b a c z + t * y := by
    intro z x y t
    have : z + t • (x • (a - b) + y • (c - b)) =
        b + (cs b a c z + t * x) • (a - b) + (cr b a c z + t * y) • (c - b) := by
      conv_lhs => rw [coord hd z]
      module
    rw [this]; exact ⟨cs_eq hd _ _, cr_eq hd _ _⟩
  have inQ : ∀ z ∈ D, z ∈ Q ↔ (cr b a c z = 0 ∧ 0 ≤ cs b a c z) ∨ (cs b a c z = 0 ∧ 0 ≤ cr b a c z) := by
    intro z hz
    have hz' : ‖z - b‖ < r := by simpa [D, dist_eq_norm] using hz
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨((mem_ba hd).1 h).1, ((mem_ba hd).1 h).2.1⟩
      · exact Or.inr ⟨((mem_bc hd).1 h).1, ((mem_bc hd).1 h).2.1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · refine Or.inl ((mem_ba hd).2 ⟨h0, h1, ?_⟩)
        have e : z - b = cs b a c z • (a - b) := by
          conv_lhs => rw [coord hd z, h0]
          module
        rw [e, norm_smul, Real.norm_of_nonneg h1] at hz'
        by_contra! hh
        nlinarith [norm_nonneg (a - b)]
      · refine Or.inr ((mem_bc hd).2 ⟨h0, h1, ?_⟩)
        have e : z - b = cr b a c z • (c - b) := by
          conv_lhs => rw [coord hd z, h0]
          module
        rw [e, norm_smul, Real.norm_of_nonneg h1] at hz'
        by_contra! hh
        nlinarith [norm_nonneg (c - b)]
  refine ⟨(cD.inter (s1.inter r1)).isPreconnected, ?_, ?_, ?_⟩
  · by_cases hr : 0 < r
    · have hbD : b ∈ D := Metric.mem_ball_self hr
      obtain ⟨t, ht, ht0⟩ := ((dir_mem Metric.isOpen_ball hbD
        ((-1 : ℝ) • (a - b) + (-1 : ℝ) • (c - b))).and self_mem_nhdsWithin).exists
      have ht0 : 0 < t := ht0
      obtain ⟨e1, e2⟩ := shift b (-1) (-1) t
      rw [cs_b hd] at e1; rw [cr_b hd] at e2
      have : S₂ = (D ∩ {z | cs b a c z < 0}) ∪ (D ∩ {z | cr b a c z < 0}) := by
        rw [← inter_union_distrib_left]; rfl
      rw [this]
      exact (cD.inter s2).isPreconnected.union _ ⟨ht, by simp only [mem_ofPred_eq]; rw [e1]; linarith⟩
        ⟨ht, by simp only [mem_ofPred_eq]; rw [e2]; linarith⟩ (cD.inter r2).isPreconnected
    · have : D = ∅ := Metric.ball_eq_empty.2 (not_lt.1 hr)
      simp [S₂, this, isPreconnected_empty]
  · ext z
    constructor
    · rintro ⟨hz, hQ⟩
      rw [inQ z hz] at hQ
      push Not at hQ
      by_cases h : cs b a c z < 0 ∨ cr b a c z < 0
      · exact Or.inr ⟨hz, h⟩
      · push Not at h
        refine Or.inl ⟨hz, lt_of_le_of_ne h.1 fun e => ?_, lt_of_le_of_ne h.2 fun e => ?_⟩
        · exact absurd h.2 (not_le.2 (hQ.2 e.symm))
        · exact absurd h.1 (not_le.2 (hQ.1 e.symm))
    · rintro (⟨hz, h1, h2⟩ | ⟨hz, h⟩)
      · refine ⟨hz, fun hQ => ?_⟩
        rcases (inQ z hz).1 hQ with h | h <;> linarith [h.1]
      · refine ⟨hz, fun hQ => ?_⟩
        rcases (inQ z hz).1 hQ with h' | h' <;> rcases h with h | h <;> linarith [h'.1, h'.2]
  · rintro z ⟨hz, hQ⟩
    have hQ' := (inQ z hz).1 hQ
    have go : ∀ x y : ℝ, ∀ T : Set Pt, (∀ t : ℝ, 0 < t → ∀ p : Pt, cs b a c p = cs b a c z + t * x →
        cr b a c p = cr b a c z + t * y → p ∈ T) → z ∈ closure (D ∩ T) := by
      intro x y T hT
      refine mem_closure_dir (x • (a - b) + y • (c - b)) ?_
      filter_upwards [dir_mem Metric.isOpen_ball hz (x • (a - b) + y • (c - b)),
        self_mem_nhdsWithin] with t ht ht0
      exact ⟨ht, hT t ht0 _ (shift z x y t).1 (shift z x y t).2⟩
    constructor
    · refine go 1 1 _ fun t ht p h1 h2 => ?_
      simp only [mem_ofPred_eq]
      rw [h1, h2]
      rcases hQ' with h | h <;> constructor <;> linarith [h.1, h.2]
    · rcases hQ' with h | h
      · refine go 0 (-1) _ fun t ht p h1 h2 => Or.inr ?_
        rw [h2]; linarith [h.1]
      · refine go (-1) 0 _ fun t ht p h1 h2 => Or.inl ?_
        rw [h1]; linarith [h.1]

lemma twoSided_corner {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) :
    TwoSided (segment ℝ b a ∪ segment ℝ b c) b := by
  intro O hO
  obtain ⟨ρ, hρ, hO⟩ := Metric.mem_nhds_iff.1 hO
  have h1 : a - b ≠ 0 := by rintro e; simp [e, det] at hd
  have h2 : c - b ≠ 0 := by rintro e; simp [e, det] at hd
  have hr : 0 < min ρ (min ‖a - b‖ ‖c - b‖) := by positivity
  exact ⟨Metric.ball b _, (Metric.ball_subset_ball (min_le_left _ _)).trans hO, Metric.isOpen_ball,
    Metric.mem_ball_self hr, _, _,
    sectors hd ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- A disc around a point strictly between `p` and `q` is cut by the segment into two halves. -/
lemma twoSided_straight {p q c : Pt} (hpq : p ≠ q) (hc : c ∈ openSegment ℝ p q) :
    TwoSided (segment ℝ p q) c := by
  intro O hO
  obtain ⟨ρ, hρ, hO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hc
  set c := x • p + y • q with hcdef
  have hu : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hu' : 0 < ‖q - p‖ := norm_pos_iff.2 hu
  let r := min ρ (min (x * ‖q - p‖) (y * ‖q - p‖))
  have hr : 0 < r := by positivity
  let A : Pt → ℝ := fun z => det (q - p) (z - c)
  have Aaff : ∀ p' q' : Pt, ∀ x y : ℝ, x + y = 1 → A (x • p' + y • q') = x * A p' + y * A q' := by
    intro p' q' x y h
    obtain rfl : y = 1 - x := by linarith
    simp [A, det]; ring
  obtain ⟨c1, c2⟩ := convex_of_affine A Aaff
  have cD : Convex ℝ (Metric.ball c r) := convex_ball c r
  have inQ : ∀ z ∈ Metric.ball c r, z ∈ segment ℝ p q ↔ A z = 0 := by
    intro z hz
    have hz' : ‖z - c‖ < r := by simpa [dist_eq_norm] using hz
    constructor
    · rintro ⟨x', y', hx', hy', hxy', rfl⟩
      obtain rfl : y' = 1 - x' := by linarith
      obtain rfl : y = 1 - x := by linarith
      simp [A, det, hcdef]; ring
    · intro h
      obtain ⟨m, hm⟩ : ∃ m : ℝ, z - c = m • (q - p) := by
        simp only [A, det] at h
        by_cases h1 : (q - p).1 = 0
        · have h2 : (q - p).2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
          refine ⟨(z - c).2 / (q - p).2, Prod.ext ?_ ?_⟩
          · rw [h1] at h
            have : (z - c).1 = 0 := by
              have : (q - p).2 * (z - c).1 = 0 := by linarith
              exact (mul_eq_zero.1 this).resolve_left h2
            rw [this, Prod.smul_fst, h1, smul_zero]
          · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ h2]
        · refine ⟨(z - c).1 / (q - p).1, Prod.ext ?_ ?_⟩
          · rw [Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ h1]
          · rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]; linarith
      rw [hm, norm_smul, Real.norm_eq_abs] at hz'
      have hx1 : |m| < x := by
        have : |m| * ‖q - p‖ < x * ‖q - p‖ :=
          hz'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        exact lt_of_mul_lt_mul_right this hu'.le
      have hy1 : |m| < y := by
        have : |m| * ‖q - p‖ < y * ‖q - p‖ :=
          hz'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        exact lt_of_mul_lt_mul_right this hu'.le
      rw [abs_lt] at hx1 hy1
      refine ⟨x - m, y + m, by linarith, by linarith, by linarith, ?_⟩
      have : z = c + m • (q - p) := by rw [← hm]; abel
      rw [this, hcdef]; module
  have move : ∀ (z : Pt) (t s : ℝ), A (z + t • (s • (-(q - p).2, (q - p).1))) =
      A z + t * (s * ((q - p).1 ^ 2 + (q - p).2 ^ 2)) := by
    intro z t s; simp [A, det]; ring
  have pos : 0 < (q - p).1 ^ 2 + (q - p).2 ^ 2 := by
    by_contra! h
    have h1 : (q - p).1 = 0 := by nlinarith [sq_nonneg (q - p).1, sq_nonneg (q - p).2]
    have h2 : (q - p).2 = 0 := by nlinarith [sq_nonneg (q - p).1, sq_nonneg (q - p).2]
    exact hu (Prod.ext h1 h2)
  refine ⟨Metric.ball c r, (Metric.ball_subset_ball (min_le_left _ _)).trans hO, Metric.isOpen_ball,
    Metric.mem_ball_self hr, Metric.ball c r ∩ {z | 0 < A z}, Metric.ball c r ∩ {z | A z < 0},
    (cD.inter c1).isPreconnected, (cD.inter c2).isPreconnected, ?_, ?_⟩
  · rw [← inter_union_distrib_left]
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_union, mem_ofPred_eq]
    refine and_congr_right fun hz => ?_
    rw [inQ z hz, ← ne_eq, ne_iff_lt_or_gt, or_comm]
  · rintro z ⟨hz, hQ⟩
    have h0 := (inQ z hz).1 hQ
    constructor
    · refine mem_closure_dir ((1 : ℝ) • (-(q - p).2, (q - p).1)) ?_
      filter_upwards [dir_mem Metric.isOpen_ball hz _, self_mem_nhdsWithin] with t ht ht0
      refine ⟨ht, ?_⟩
      have ht0 : 0 < t := ht0
      simp only [mem_ofPred_eq]; rw [move, h0]; positivity
    · refine mem_closure_dir ((-1 : ℝ) • (-(q - p).2, (q - p).1)) ?_
      filter_upwards [dir_mem Metric.isOpen_ball hz _, self_mem_nhdsWithin] with t ht ht0
      refine ⟨ht, ?_⟩
      have ht0 : 0 < t := ht0
      simp only [mem_ofPred_eq]; rw [move, h0]; nlinarith [mul_pos ht0 pos]

lemma segment_split {p q c : Pt} (hc : c ∈ segment ℝ p q) :
    segment ℝ c q ∪ segment ℝ c p = segment ℝ p q := by
  apply subset_antisymm
  · exact union_subset ((convex_segment p q).segment_subset hc (right_mem_segment ℝ _ _))
      ((convex_segment p q).segment_subset hc (left_mem_segment ℝ _ _))
  · obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hc
    obtain rfl : x = 1 - y := by linarith
    rintro z ⟨x', y', hx', hy', hxy', rfl⟩
    obtain rfl : x' = 1 - y' := by linarith
    rcases le_total y y' with h | h
    · left
      rcases eq_or_lt_of_le (show y ≤ 1 by linarith) with rfl | h1
      · obtain rfl : y' = 1 := by linarith
        simp
      · have h2 : 0 < 1 - y := by linarith
        refine ⟨(1 - y') / (1 - y), (y' - y) / (1 - y), by positivity, div_nonneg (by linarith) h2.le,
          by field_simp; ring, ?_⟩
        ext <;> simp <;> field_simp <;> ring
    · right
      rcases eq_or_lt_of_le hy with rfl | h1
      · obtain rfl : y' = 0 := by linarith
        simp
      · refine ⟨y' / y, (y - y') / y, by positivity, div_nonneg (by linarith) h1.le,
          by field_simp; ring, ?_⟩
        ext <;> simp <;> field_simp <;> ring

/-- Two segments from `b` that have only `b` in common are not on one line, or `b` is strictly
between the other ends. -/
lemma not_folded {a b c : Pt} (ha : a ≠ b) (hc : c ≠ b)
    (h : ∀ x ∈ segment ℝ b a, x ∈ segment ℝ b c → x = b) :
    det (a - b) (c - b) ≠ 0 ∨ b ∈ openSegment ℝ c a := by
  by_contra! hcon
  obtain ⟨h0, hb⟩ := hcon
  have hu : a - b ≠ 0 := sub_ne_zero.2 ha
  have hw : c - b ≠ 0 := sub_ne_zero.2 hc
  obtain ⟨m, hm⟩ : ∃ m : ℝ, c - b = m • (a - b) := by
    simp only [det] at h0
    by_cases h1 : (a - b).1 = 0
    · have h2 : (a - b).2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
      refine ⟨(c - b).2 / (a - b).2, Prod.ext ?_ ?_⟩
      · rw [h1] at h0
        have : (a - b).2 * (c - b).1 = 0 := by linarith
        rw [(mul_eq_zero.1 this).resolve_left h2, Prod.smul_fst, h1, smul_zero]
      · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ h2]
    · refine ⟨(c - b).1 / (a - b).1, Prod.ext ?_ ?_⟩
      · rw [Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ h1]
      · rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]; linarith
  have hc' : c = b + m • (a - b) := by rw [← hm]; abel
  rcases lt_trichotomy m 0 with h1 | h1 | h1
  · apply hb
    have h2 : 0 < 1 - m := by linarith
    refine ⟨1 / (1 - m), -m / (1 - m), by positivity, div_pos (by linarith) h2, by field_simp; ring, ?_⟩
    rw [hc']
    ext <;> simp <;> field_simp <;> ring
  · rw [h1, zero_smul] at hm; exact hw hm
  · set t := 1 / (1 + m)
    have ht : 0 < t := by positivity
    have ht1 : t ≤ 1 := by simp only [t]; rw [div_le_one (by linarith)]; linarith
    have htm : t * m ≤ 1 := by
      simp only [t]; rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
    have := h (b + (t * m) • (a - b)) ⟨1 - t * m, t * m, by linarith, by positivity, by ring, by module⟩
      ⟨1 - t, t, by linarith, ht.le, by ring, by rw [hc']; module⟩
    rw [add_eq_left, smul_eq_zero] at this
    rcases this with h3 | h3
    · exact absurd h3 (by positivity)
    · exact hu h3

/-- Near a point the polygon consists of the sides through it. -/
lemma near_sides {v : ZMod n → Pt} (h : IsSimple v) {c : Pt} (J : Set (ZMod n))
    (hJ : ∀ i ∉ J, c ∉ side v i) : ∀ᶠ z in 𝓝 c, z ∈ (⋃ i ∈ J, side v i) ↔ z ∈ poly v := by
  have := h.neZero
  have : ∀ᶠ z in 𝓝 c, ∀ i, i ∉ J → z ∉ side v i := by
    rw [eventually_all]; intro i
    by_cases hi : i ∈ J
    · exact Eventually.of_forall fun z hz => absurd hi hz
    · filter_upwards [(closed_side v i).isOpen_compl.mem_nhds (hJ i hi)] with z hz _ using hz
  filter_upwards [this] with z hz
  simp only [poly, mem_iUnion]
  refine ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, ?_, h⟩⟩
  by_contra hi; exact hz i hi h

/-- Near a corner the polygon consists of the two sides at that corner. -/
lemma near_corner {v : ZMod n → Pt} (h : IsSimple v) (j : ZMod n) :
    ∀ᶠ z in 𝓝 (v j), z ∈ segment ℝ (v j) (v (j + 1)) ∪ segment ℝ (v j) (v (j - 1)) ↔ z ∈ poly v := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  have e : (⋃ k ∈ ({i, i + 1} : Set (ZMod n)), side v k) =
      segment ℝ (v (i + 1)) (v (i + 1 + 1)) ∪ segment ℝ (v (i + 1)) (v (i + 1 - 1)) := by
    rw [biUnion_pair, union_comm, segment_symm ℝ (v (i + 1)) (v (i + 1 - 1)), add_sub_cancel_right]; rfl
  rw [← e]
  refine near_sides h _ ?_
  intro k hk hk'
  rcases corner_side h hk' with e | e
  · exact hk (Or.inr e.symm)
  · exact hk (Or.inl (add_right_cancel e).symm)

/-- The two sides at a corner are not on one line, or the corner is strictly between its
neighbours. -/
lemma corner_shape {v : ZMod n → Pt} (h : IsSimple v) (j : ZMod n) :
    det (v (j + 1) - v j) (v (j - 1) - v j) ≠ 0 ∨ v j ∈ openSegment ℝ (v (j - 1)) (v (j + 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  rw [add_sub_cancel_right]
  refine not_folded (h.inj.ne (succ_ne h.three_le _)) (h.inj.ne (succ_ne h.three_le _).symm) ?_
  intro x hx hx'
  rw [segment_symm] at hx'
  rcases h.meet i (i + 1) x (succ_ne h.three_le _).symm hx' hx with ⟨_, e⟩ | ⟨e, _⟩
  · exact e
  · exact absurd (show (2 : ZMod n) = 0 by linear_combination -e) (two_ne h.three_le)

/-- Near every point of a simple polygon the polygon cuts the plane into two connected pieces. -/
lemma twoSided_poly {v : ZMod n → Pt} (h : IsSimple v) {c : Pt} (hc : c ∈ poly v) :
    TwoSided (poly v) c := by
  by_cases hcor : ∃ j, c = v j
  · obtain ⟨j, rfl⟩ := hcor
    refine TwoSided.congr ?_ (near_corner h j)
    rcases corner_shape h j with hd | hb
    · exact twoSided_corner hd
    · rw [segment_split (openSegment_subset_segment ℝ _ _ hb)]
      refine twoSided_straight ?_ hb
      refine h.inj.ne fun e => two_ne h.three_le ?_
      linear_combination -e
  · push Not at hcor
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    have hf := near_sides h {i} (c := c) (by
      intro k hk hk'
      rcases h.meet i k c (Ne.symm hk) hi hk' with ⟨-, e⟩ | ⟨-, e⟩ <;> exact hcor _ e)
    rw [biUnion_singleton] at hf
    refine TwoSided.congr (twoSided_straight (h.inj.ne (succ_ne h.three_le _).symm) ?_) hf
    have := hi
    rw [side, ← insert_endpoints_openSegment] at this
    exact (this.resolve_left (hcor _)).resolve_left (hcor _)

end Arche.Lessons.SecondProofs.PolygonBasics
