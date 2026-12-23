import Arche.Lessons.Fibrations.Normalise
import Arche.Lessons.Fibrations.AffineApproximation
import Arche.Lessons.Fibrations.Sequence

/-! Maps of a cube to a sphere that are `e` outside of finitely many disjoint small sets, for
top.fibrations.pi-n.proof. The sphere without `e` is identified with `ℝⁿ` by the projection from `e`,
and each piece is a map `b` that is enlarged as `r₁` in the prose: `b / (1 - |b|)` for `|b| < 1`. -/

namespace Arche.Lessons.Fibrations.Pieces
open Set Topology Shared Boundary Sequence Normalise AffineApproximation
open scoped unitInterval Topology.Homotopy
noncomputable section

/-- The space `ℝⁿ` that is identified with the sphere without the point `e`. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Linear coordinates of `ℝ^(n+1)` in which `e` is the vector `(0, 1)`. -/
abbrev Frame {n : ℕ} (e : Std n) :=
  {J : (V n × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) // J (0, 1) = e}

lemma frame_exists {n : ℕ} (e : Std n) : Nonempty (Frame e) := by
  let J₀ : (V n × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := J₀ (0, 1)) (y := (e : EuclideanSpace ℝ (Fin (n + 1))))
    (fun h => by simpa using (Prod.ext_iff.1 ((map_eq_zero_iff J₀ J₀.injective).1 h)).2) (std_ne e)
  exact ⟨⟨J₀.trans A, hA⟩⟩

variable {n : ℕ} {e : Std n} (J : Frame e) {ι : Type*}

/-- The point of the sphere in the direction of a vector. -/
def dir (z : V n × ℝ) : Std n := nor e (J.1 z)

lemma dir_up {c : ℝ} (hc : 0 < c) : dir J (0, c) = e := by
  have : ((0, c) : V n × ℝ) = c • (0, 1) := by simp
  rw [dir, this, map_smul, J.2, nor_smul e hc, nor_self]

/-- A homotopy in the coordinates. On the border the vectors have the direction of `e`. -/
lemma through {k : ℕ} {f g : Ω^ (Fin k) (Std n) e} (H : I × (Fin k → I) → V n × ℝ)
    (cH : Continuous H) (h : ∀ z, H z ≠ 0)
    (bd : ∀ t, ∀ x ∈ Cube.boundary (Fin k), (H (t, x)).1 = 0 ∧ 0 < (H (t, x)).2)
    (hf : ∀ x, f x = dir J (H (0, x))) (hg : ∀ x, g x = dir J (H (1, x))) : cl f = cl g := by
  refine cl_eq.2 (Normalise.homotopic e (fun z => J.1 (H z)) (J.1.continuous.comp cH)
    (fun z hz => h z ((map_eq_zero_iff _ J.1.injective).1 hz)) (fun t x hx => ?_) hf hg)
  obtain ⟨h1, h2⟩ := bd t x hx
  have h3 : H (t, x) = (0, (H (t, x)).2) := Prod.ext h1 rfl
  exact (congrArg (dir J) h3).trans (dir_up J h2)

/-- The weight of a piece. -/
def wt (v : V n) : ℝ := max (1 - ‖v‖) 0

lemma wt_nonneg (v : V n) : 0 ≤ wt v := le_max_right _ _
lemma wt_pos {v : V n} (h : ‖v‖ < 1) : wt v = 1 - ‖v‖ := max_eq_left (by linarith)
lemma wt_zero {v : V n} (h : 1 ≤ ‖v‖) : wt v = 0 := max_eq_right (by linarith)

/-- The sum of the pieces, as a vector. In a piece `v` this is `2 (1 - |v|) v` with the height
`2 |v| - 1`, which has the direction of the point with the projection `v / (1 - |v|)`. -/
def vec (s : Finset ι) (v : ι → V n) : V n × ℝ :=
  (∑ i ∈ s, (2 * wt (v i)) • v i, 1 - ∑ i ∈ s, 2 * wt (v i))

/-- At most one piece is active. -/
def Alone (s : Finset ι) (v : ι → V n) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ‖v i‖ < 1 → ‖v j‖ < 1 → i = j

lemma vec_none {s : Finset ι} {v : ι → V n} (h : ∀ i ∈ s, 1 ≤ ‖v i‖) : vec s v = (0, 1) := by
  refine Prod.ext (Finset.sum_eq_zero fun i hi => ?_) ?_
  · rw [wt_zero (h i hi), mul_zero, zero_smul]
  · change 1 - ∑ i ∈ s, 2 * wt (v i) = 1
    rw [Finset.sum_eq_zero fun i hi => by rw [wt_zero (h i hi), mul_zero], sub_zero]

lemma vec_one {s : Finset ι} {v : ι → V n} (h : Alone s v) {i : ι} (hi : i ∈ s) (h1 : ‖v i‖ < 1) :
    vec s v = ((2 * wt (v i)) • v i, 1 - 2 * wt (v i)) := by
  have z (j) (hj : j ∈ s) (hne : j ≠ i) : wt (v j) = 0 := by
    refine wt_zero ?_
    by_contra! h2
    exact hne (h j hj i hi h2 h1)
  refine Prod.ext (Finset.sum_eq_single_of_mem i hi fun j hj hne => ?_)
    (congrArg (1 - ·) (Finset.sum_eq_single_of_mem i hi fun j hj hne => ?_))
  · rw [z j hj hne, mul_zero, zero_smul]
  · rw [z j hj hne, mul_zero]

lemma vec_ne {s : Finset ι} {v : ι → V n} (h : Alone s v) : vec s v ≠ 0 := by
  intro h0
  by_cases a : ∃ i ∈ s, ‖v i‖ < 1
  · obtain ⟨i, hi, h1⟩ := a
    rw [vec_one h hi h1, wt_pos h1] at h0
    have h2 : 1 - 2 * (1 - ‖v i‖) = 0 := congrArg Prod.snd h0
    have h3 : (2 * (1 - ‖v i‖)) • v i = 0 := congrArg Prod.fst h0
    rcases smul_eq_zero.1 h3 with h3 | h3
    · linarith
    · rw [h3, norm_zero] at h2
      norm_num at h2
  · push Not at a
    rw [vec_none a] at h0
    exact one_ne_zero (congrArg Prod.snd h0)

lemma vec_continuous {Y : Type*} [TopologicalSpace Y] (s : Finset ι) {b : ι → Y → V n}
    (hb : ∀ i, Continuous (b i)) : Continuous fun y => vec s fun i => b i y := by
  unfold vec wt
  fun_prop

/-- A family of pieces: they are disjoint and do not meet the border. -/
structure Ok (s : Finset ι) (b : ι → (Fin n → I) → V n) : Prop where
  cont : ∀ i, Continuous (b i)
  alone : ∀ x, Alone s fun i => b i x
  off : ∀ x ∈ Cube.boundary (Fin n), ∀ i ∈ s, 1 ≤ ‖b i x‖

/-- The map of a cube that belongs to a family of pieces. -/
def loop {s : Finset ι} {b : ι → (Fin n → I) → V n} (h : Ok s b) : Ω^ (Fin n) (Std n) e :=
  ⟨⟨fun x => dir J (vec s fun i => b i x), nor_continuous e
    (J.1.continuous.comp (vec_continuous s h.cont))
    fun x hx => vec_ne (h.alone x) ((map_eq_zero_iff _ J.1.injective).1 hx)⟩, fun x hx => by
      change dir J (vec s fun i => b i x) = e
      rw [vec_none (h.off x hx), dir_up J one_pos]⟩

/-- Families that depend continuously on a parameter give homotopic maps. -/
theorem move {s : Finset ι} {b : ι → I × (Fin n → I) → V n} (cb : ∀ i, Continuous (b i))
    (h : ∀ t, Ok s fun i x => b i (t, x)) : cl (loop J (h 0)) = cl (loop J (h 1)) :=
  through J (fun z => vec s fun i => b i z) (vec_continuous s cb)
    (fun z => vec_ne ((h z.1).alone z.2)) (fun t x hx => by
      rw [vec_none ((h t).off x hx)]
      exact ⟨rfl, one_pos⟩) (fun _ => rfl) fun _ => rfl

lemma loop_congr {s : Finset ι} {b c : ι → (Fin n → I) → V n} (hb : Ok s b) (hc : Ok s c)
    (h : ∀ i x, b i x = c i x) : loop J hb = loop J hc := by
  obtain rfl : b = c := funext fun i => funext (h i)
  rfl

lemma Ok.scale {s : Finset ι} {b : ι → (Fin n → I) → V n} (h : Ok s b) {c : ℝ} (hc : 1 ≤ c) :
    Ok s fun i x => c • b i x := by
  have le (i x) : ‖b i x‖ ≤ ‖c • b i x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) hc
  exact ⟨fun i => (h.cont i).const_smul c, fun x i hi j hj h1 h2 =>
    h.alone x i hi j hj ((le i x).trans_lt h1) ((le j x).trans_lt h2),
    fun x hx i hi => (h.off x hx i hi).trans (le i x)⟩

/-- Smaller pieces give the same class. -/
lemma scale_cl {s : Finset ι} {b : ι → (Fin n → I) → V n} (h : Ok s b) {c : ℝ} (hc : 1 ≤ c) :
    cl (loop J h) = cl (loop J (h.scale hc)) := by
  have hc' (t : I) : 1 ≤ 1 + (t : ℝ) * (c - 1) :=
    le_add_of_nonneg_right (mul_nonneg t.2.1 (by linarith))
  have := move J (b := fun i z => (1 + (z.1 : ℝ) * (c - 1)) • b i z.2)
    (fun i => by have := h.cont i; fun_prop) fun t => h.scale (hc' t)
  refine Eq.trans (congrArg cl (loop_congr J h _ fun i x => ?_))
    (this.trans (congrArg cl (loop_congr J _ (h.scale hc) fun i x => ?_))) <;> simp

/-- If continuous maps have no common zeros, and no zeros on some closed sets, then their multiples
with a large factor are pieces that are disjoint and do not meet these sets. -/
lemma large {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (s : Finset ι) {b : ι → Y → V n}
    (cb : ∀ i, Continuous (b i)) (Z : ι → Set Y) (hZ : ∀ i, IsClosed (Z i))
    (h1 : ∀ y, ∀ i ∈ s, ∀ j ∈ s, b i y = 0 → b j y = 0 → i = j)
    (h2 : ∀ i ∈ s, ∀ y ∈ Z i, b i y ≠ 0) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c, c₀ ≤ c →
      (∀ y, Alone s fun i => c • b i y) ∧ ∀ i ∈ s, ∀ y ∈ Z i, 1 ≤ ‖c • b i y‖ := by
  classical
  have key {A : Set Y} (hA : IsClosed A) {f : Y → ℝ} (cf : Continuous f) (h : ∀ y ∈ A, 0 < f y) :
      ∃ m > 0, ∀ y ∈ A, m ≤ f y :=
    hA.isCompact.exists_forall_le' cf.continuousOn h
  choose m hm hm' using fun i : s => key (hZ i) (cb i).norm fun y hy =>
    norm_pos_iff.2 (h2 i i.2 y hy)
  choose l hl hl' using fun p : {p : s × s // p.1 ≠ p.2} => key (A := univ) isClosed_univ
    ((cb p.1.1).norm.max (cb p.1.2).norm) fun y _ => by
      by_contra! h
      have a := norm_le_zero_iff.1 ((le_max_left _ _).trans h)
      have b := norm_le_zero_iff.1 ((le_max_right _ _).trans h)
      exact p.2 (Subtype.ext (h1 y _ p.1.1.2 _ p.1.2.2 a b))
  refine ⟨1 + ∑ i, (m i)⁻¹ + ∑ p, (l p)⁻¹, ?_, fun c hc => ?_⟩
  · have a := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (inv_pos.2 (hm i)).le
    have b := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (inv_pos.2 (hl i)).le
    linarith
  · have a := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (inv_pos.2 (hm i)).le
    have b := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (inv_pos.2 (hl i)).le
    have c0 : 0 < c := by linarith
    have hn (v : V n) : ‖c • v‖ = c * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg c0.le]
    have big {u r : ℝ} (hu : 0 < u) (h : u⁻¹ ≤ c) (h' : u ≤ r) : 1 ≤ c * r := by
      have := mul_le_mul h h' hu.le c0.le
      rwa [inv_mul_cancel₀ hu.ne'] at this
    refine ⟨fun y i hi j hj hi1 hj1 => ?_, fun i hi y hy => ?_⟩
    · by_contra hne
      let p : {p : s × s // p.1 ≠ p.2} := ⟨(⟨i, hi⟩, ⟨j, hj⟩), fun h => hne (congrArg Subtype.val h)⟩
      have h3 := Finset.single_le_sum (fun i _ => (inv_pos.2 (hl i)).le) (Finset.mem_univ p)
      have h4 := big (hl p) (by linarith) (hl' p y (mem_univ y))
      rw [mul_max_of_nonneg _ _ c0.le, ← hn, ← hn] at h4
      exact (max_lt hi1 hj1).not_ge h4
    · have h3 := Finset.single_le_sum (fun i _ => (inv_pos.2 (hm i)).le) (Finset.mem_univ ⟨i, hi⟩)
      rw [hn]
      exact big (hm ⟨i, hi⟩) (by linarith) (hm' ⟨i, hi⟩ y hy)

end
end Arche.Lessons.Fibrations.Pieces
