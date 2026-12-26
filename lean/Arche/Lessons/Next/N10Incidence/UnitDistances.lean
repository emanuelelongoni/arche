import Arche.Lessons.Next.N10Incidence.Crossing
import Arche.Lessons.Next.N10Incidence.Shared
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The bound of Spencer, Szemerédi and Trotter for equal distances, by Székely's drawing. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.UnitDistances
open Shared

section Circle
/-! ### Angles on the circle with the radius `1` around `p` -/

/-- The angle in `[0, 2π)` by which one turns around `p` from `a` to `b`. -/
def ang (p a b : ℂ) : ℝ :=
  if 0 ≤ ((b - p) / (a - p)).arg then ((b - p) / (a - p)).arg
  else ((b - p) / (a - p)).arg + 2 * Real.pi

lemma ang_nonneg (p a b : ℂ) : 0 ≤ ang p a b := by
  unfold ang; split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg ((b - p) / (a - p)), Real.pi_pos]

lemma ang_lt (p a b : ℂ) : ang p a b < 2 * Real.pi := by
  unfold ang; split_ifs with h
  · linarith [Complex.arg_le_pi ((b - p) / (a - p)), Real.pi_pos]
  · linarith

lemma off {p a : ℂ} (ha : dist a p = 1) : a - p ≠ 0 := by
  rw [← norm_ne_zero_iff, ← dist_eq_norm, ha]; exact one_ne_zero

lemma turn {p a b : ℂ} (ha : dist a p = 1) (hb : dist b p = 1) :
    b - p = (a - p) * Complex.exp (ang p a b * Complex.I) := by
  have n : ‖(b - p) / (a - p)‖ = 1 := by
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, ha, hb, div_one]
  have e : Complex.exp (((b - p) / (a - p)).arg * Complex.I) = (b - p) / (a - p) := by
    have := Complex.norm_mul_exp_arg_mul_I ((b - p) / (a - p))
    rwa [n, Complex.ofReal_one, one_mul] at this
  have : Complex.exp (ang p a b * Complex.I) = (b - p) / (a - p) := by
    unfold ang; split_ifs
    · exact e
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, e]
  rw [this, mul_div_cancel₀ _ (off ha)]

lemma uniq {s t : ℝ} (s0 : 0 ≤ s) (s1 : s < 2 * Real.pi) (t0 : 0 ≤ t) (t1 : t < 2 * Real.pi)
    (h : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I)) : s = t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hr : s = t + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have pi := Real.pi_pos
  have a : (n : ℝ) < 1 := by nlinarith
  have b : (-1 : ℝ) < n := by nlinarith
  have : n = 0 := by
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    omega
  simpa [this] using hr

lemma ang_eq {p a b : ℂ} (ha : dist a p = 1) (hb : dist b p = 1) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t < 2 * Real.pi) (h : b - p = (a - p) * Complex.exp (t * Complex.I)) :
    ang p a b = t :=
  uniq (ang_nonneg _ _ _) (ang_lt _ _ _) t0 t1
    (mul_left_cancel₀ (off ha) ((turn ha hb).symm.trans h))

lemma ang_self {p a : ℂ} (ha : dist a p = 1) : ang p a a = 0 :=
  ang_eq ha ha le_rfl (by linarith [Real.pi_pos]) (by simp)

lemma eq_of_ang {p a b : ℂ} (ha : dist a p = 1) (hb : dist b p = 1) (h : ang p a b = 0) :
    b = a := by
  have := turn ha hb
  rw [h] at this
  simpa using this

/-- Angles add up, once around the circle at most. -/
lemma ang_add {p a b c : ℂ} (ha : dist a p = 1) (hb : dist b p = 1) (hc : dist c p = 1) :
    ang p a b + ang p b c = ang p a c ∨ ang p a b + ang p b c = ang p a c + 2 * Real.pi := by
  have e : c - p = (a - p) * Complex.exp ((ang p a b + ang p b c : ℝ) * Complex.I) := by
    rw [turn hb hc, turn ha hb]; push_cast; rw [add_mul, Complex.exp_add, mul_assoc]
  have h1 := ang_nonneg p a b
  have h2 := ang_nonneg p b c
  have h3 := ang_lt p a b
  have h4 := ang_lt p b c
  rcases lt_or_ge (ang p a b + ang p b c) (2 * Real.pi) with h | h
  · exact Or.inl (ang_eq ha hc (by linarith) h e).symm
  · right
    have := ang_eq ha hc (t := ang p a b + ang p b c - 2 * Real.pi) (by linarith) (by linarith)
      (by
        rw [e, Complex.ofReal_sub, sub_mul (_ : ℂ) _ Complex.I, Complex.exp_sub]; push_cast
        rw [Complex.exp_two_pi_mul_I, div_one])
    linarith

/-- The arc of the circle around `p` that one passes by turning from `a` to `b`. -/
def arcSet (p a b : ℂ) : Set ℂ := {z | dist z p = 1 ∧ ang p a z ≤ ang p a b}

lemma isArc {p a b : ℂ} (ha : dist a p = 1) (hb : dist b p = 1) (hab : a ≠ b) :
    IsArc (arcSet p a b) a b := by
  set α := ang p a b with hα
  have α0 : 0 < α := lt_of_le_of_ne (ang_nonneg _ _ _) fun h => hab (eq_of_ang ha hb h.symm).symm
  have α1 : α < 2 * Real.pi := ang_lt _ _ _
  let γ : ℝ → ℂ := fun t => p + (a - p) * Complex.exp ((t * α : ℝ) * Complex.I)
  have on (t : ℝ) : dist (γ t) p = 1 := by
    simp only [γ, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    rw [← dist_eq_norm, ha]
  have an {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ang p a (γ t) = t * α :=
    ang_eq ha (on t) (mul_nonneg ht.1 α0.le) (by nlinarith [ht.2]) (by simp [γ])
  refine ⟨γ, by fun_prop, fun s hs t ht h => ?_, by simp [γ], ?_, ?_⟩
  · have := an hs
    rw [h, an ht] at this
    exact (mul_right_cancel₀ α0.ne' this).symm
  · have := turn ha hb
    simp only [γ, one_mul]
    rw [← this]; ring
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨on t, by rw [an ht]; nlinarith [ht.2]⟩
    · rintro ⟨hz, h⟩
      refine ⟨ang p a z / α, ⟨div_nonneg (ang_nonneg _ _ _) α0.le, (div_le_one α0).mpr h⟩, ?_⟩
      simp only [γ, div_mul_cancel₀ _ α0.ne']
      rw [← turn ha hz]; ring

variable (M : Finset ℂ)

/-- `b` is the first point of `M` on the circle around `p` that one meets after `a`. -/
def IsNext (p a b : ℂ) : Prop :=
  b ∈ M ∧ dist b p = 1 ∧ b ≠ a ∧ ∀ c ∈ M, dist c p = 1 → c ≠ a → ang p a b ≤ ang p a c

variable {M}

/-- Step 1. An arc contains no points of `M` but its ends. -/
lemma onlyEnds {p a b c : ℂ} (ha : dist a p = 1) (h : IsNext M p a b) (hc : c ∈ M)
    (hz : c ∈ arcSet p a b) : c = a ∨ c = b := by
  by_contra! hne
  have e := le_antisymm hz.2 (h.2.2.2 c hc hz.1 hne.1)
  have l := ang_lt p b c
  have l0 := ang_nonneg p b c
  refine hne.2 (eq_of_ang h.2.1 hz.1 ?_)
  rcases ang_add ha h.2.1 hz.1 with h | h <;> linarith

/-- Step 3. Two different arcs of one circle meet at most in points of `M`. -/
lemma oneCircle {p a a' b b' z : ℂ} (ha : dist a p = 1) (ha' : dist a' p = 1) (hM : a ∈ M)
    (hM' : a' ∈ M) (h : IsNext M p a b) (h' : IsNext M p a' b') (hne : a ≠ a')
    (hz : z ∈ arcSet p a b) (hz' : z ∈ arcSet p a' b') : z ∈ M := by
  have h1 := hz.2.trans (h.2.2.2 a' hM' ha' hne.symm)
  have h2 := hz'.2.trans (h'.2.2.2 a hM ha hne)
  have p1 := ang_nonneg p a z
  have p2 := ang_nonneg p a' z
  have p3 := ang_nonneg p a a'
  have p4 := ang_nonneg p a' a
  have s := ang_self ha
  rcases ang_add ha ha' hz.1 with h | h
  · rwa [eq_of_ang ha' hz.1 (by linarith)]
  · have : ang p a z = 0 := by
      rcases ang_add ha ha' ha with k | k <;> linarith
    rwa [eq_of_ang ha hz.1 this]

/-- Step 2. If a circle contains a third point of `M`, two of its arcs do not have the same ends. -/
lemma noDouble {p a b c : ℂ} (ha : dist a p = 1) (h : IsNext M p a b) (h' : IsNext M p b a)
    (hc : c ∈ M) (hp : dist c p = 1) (ca : c ≠ a) (cb : c ≠ b) : False := by
  have hb := h.2.1
  have h1 := h.2.2.2 c hc hp ca
  have h2 := h'.2.2.2 c hc hp cb
  have p1 := ang_nonneg p a b
  have p2 := ang_nonneg p b a
  have p3 := ang_lt p a c
  have p4 := ang_lt p b c
  have s := ang_self ha
  rcases ang_add ha hb ha with k | k
  · exact h.2.2.1 (eq_of_ang ha hb (by linarith))
  · rcases ang_add ha hb hp with l | l <;> linarith

end Circle

section Graph
variable (M : Finset ℂ)

/-- The number `d_p` of the points of `M` at the distance `1` from `p`. -/
def deg (p : M) : ℕ := #(univ.filter fun q : M => dist q.1 p.1 = 1)

/-- The arcs: the pair `(p, a)` stands for the arc of the circle around `p` that begins in `a`.
Only the circles with at least three points of `M` are used. -/
def arcs : Finset (M × M) := univ.filter fun x => dist x.2.1 x.1.1 = 1 ∧ 3 ≤ deg M x.1

/-- The end of the arc of the circle around `p` that begins in `a`. -/
def nxt (p a : M) : M := if h : ∃ b : M, IsNext M p.1 a.1 b.1 then h.choose else a

/-- The two ends of an arc. -/
def ends (x : M × M) : Sym2 M := s(x.2, nxt M x.1 x.2)

/-- The arc as a set of points. -/
def drawn (x : M × M) : Set ℂ := arcSet x.1.1 x.2.1 (nxt M x.1 x.2).1

variable {M}

lemma isNext {x : M × M} (hx : x ∈ arcs M) : IsNext M x.1.1 x.2.1 (nxt M x.1 x.2).1 := by
  have ex : ∃ b : M, IsNext M x.1.1 x.2.1 b.1 := by
    have h3 := (mem_filter.mp hx).2.2
    have ne : ((univ.filter fun q : M => dist q.1 x.1.1 = 1).erase x.2).Nonempty := by
      rw [← card_pos]
      have := pred_card_le_card_erase (s := univ.filter fun q : M => dist q.1 x.1.1 = 1) (a := x.2)
      unfold deg at h3; omega
    obtain ⟨b, hb, hmin⟩ := exists_min_image _ (fun b : M => ang x.1.1 x.2.1 b.1) ne
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hb hmin
    exact ⟨b, b.2, hb.2, fun h => hb.1 (Subtype.ext h), fun c hc h1 h2 =>
      hmin ⟨c, hc⟩ ⟨fun h => h2 (congrArg Subtype.val h), h1⟩⟩
  unfold nxt; rw [dite_eq_left ex]; exact ex.choose_spec

lemma start {x : M × M} (hx : x ∈ arcs M) : dist x.2.1 x.1.1 = 1 := (mem_filter.mp hx).2.1

lemma ends_ne {x : M × M} (hx : x ∈ arcs M) : x.2 ≠ nxt M x.1 x.2 := fun h =>
  (isNext hx).2.2.1 (congrArg Subtype.val h).symm

lemma ends_dist {x : M × M} (hx : x ∈ arcs M) {v : M} (hv : v ∈ ends M x) :
    dist v.1 x.1.1 = 1 := by
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact start hx
  · exact (isNext hx).2.1

/-- Step 1. There are at least `2 u - 2 n` arcs. -/
lemma step1 : 2 * #(apart M 1) ≤ #(arcs M) + 2 * #M := by
  -- the circles with at most two points have at most `2 n` points
  have small : #(univ.filter fun x : M × M => dist x.2.1 x.1.1 = 1 ∧ ¬ 3 ≤ deg M x.1) ≤
      2 * #M := by
    rw [← Fintype.card_coe M, ← card_univ]
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _) 2 fun p _ => ?_
    by_cases hp : 3 ≤ deg M p
    · rw [card_eq_zero.mpr]
      · omega
      · refine filter_eq_empty_iff.mpr fun x hx h => (mem_filter.mp hx).2.2 (h ▸ hp)
    · refine le_trans ?_ (show deg M p ≤ 2 by omega)
      refine card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy h => ?_
      · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        rw [← hx.2]; exact hx.1.1
      · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        exact Prod.ext (hx.2.trans hy.2.symm) h
  have all : #(M.offDiag.filter fun x => dist x.1 x.2 = 1) ≤
      #(univ.filter fun x : M × M => dist x.2.1 x.1.1 = 1) := by
    refine card_le_card_of_surjOn (fun x => (x.1.1, x.2.1)) ?_
    rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq] at h
    exact ⟨(⟨a, h.1.1⟩, ⟨b, h.1.2.1⟩), by simpa [dist_comm] using h.2, rfl⟩
  have split := card_filter_add_card_filter_not (s := univ.filter fun x : M × M =>
    dist x.2.1 x.1.1 = 1) fun x => 3 ≤ deg M x.1
  rw [filter_filter, filter_filter] at split
  rw [ordered] at all
  unfold arcs
  omega

/-- Step 2. Two different arcs of one circle do not have the same ends. -/
lemma sameCircle {x y : M × M} (hx : x ∈ arcs M) (hy : y ∈ arcs M) (h1 : x.1 = y.1)
    (h2 : ends M x = ends M y) : x = y := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  obtain rfl : p = q := h1
  rcases Sym2.eq_iff.mp h2 with ⟨h, -⟩ | ⟨h, h'⟩
  · exact Prod.ext rfl h
  · exfalso
    simp only at h h'
    have nx := isNext hx
    have ny := isNext hy
    simp only at nx ny
    rw [h'] at nx
    rw [← h] at ny
    -- a third point on the circle
    obtain ⟨c, hc, hn⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b})
      (t := univ.filter fun q : M => dist q.1 p.1 = 1)
      (lt_of_le_of_lt card_le_two (mem_filter.mp hx).2.2)
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact noDouble (start hx) nx ny c.2 (mem_filter.mp hc).2
      (fun h => hn.1 (Subtype.ext h)) (fun h => hn.2 (Subtype.ext h))

/-- Step 2. At most two arcs join the same two points. So one arc for each pair of ends leaves
at least half of the arcs. -/
lemma step2 : #(arcs M) ≤ 2 * #((arcs M).image (ends M)) := by
  refine card_le_mul_card_image _ 2 fun e _ => ?_
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp h
  simp only [mem_filter] at hx hy hz
  have c1 : x.1 ≠ y.1 := fun h => xy (sameCircle hx.1 hy.1 h (hx.2.trans hy.2.symm))
  have c2 : x.1 ≠ z.1 := fun h => xz (sameCircle hx.1 hz.1 h (hx.2.trans hz.2.symm))
  have c3 : y.1 ≠ z.1 := fun h => yz (sameCircle hy.1 hz.1 h (hy.2.trans hz.2.symm))
  have d {w : M × M} (hw : w ∈ arcs M ∧ ends M w = e) {v : M} (hv : v ∈ e) :
      dist w.1.1 v.1 = 1 := by rw [dist_comm]; exact ends_dist hw.1 (hw.2 ▸ hv)
  have q1 : x.2 ∈ e := hx.2 ▸ Sym2.mem_mk_left _ _
  have q2 : nxt M x.1 x.2 ∈ e := hx.2 ▸ Sym2.mem_mk_right _ _
  rcases circles (fun h => ends_ne hx.1 (Subtype.ext h)) (fun h => c1 (Subtype.ext h))
    (d hx q1) (d hy q1) (d hz q1) (d hx q2) (d hy q2) (d hz q2) with h | h
  · exact c2 (Subtype.ext h).symm
  · exact c3 (Subtype.ext h).symm

variable (rep : Sym2 M → M × M)
  (hrep : ∀ e ∈ (arcs M).image (ends M), rep e ∈ arcs M ∧ ends M (rep e) = e)

variable (M) in
/-- The graph with the vertex set `M` and one edge for each pair of ends of arcs. -/
def graph : SimpleGraph M := SimpleGraph.fromEdgeSet ((arcs M).image (ends M) : Set (Sym2 M))

lemma edges (e : Sym2 M) : e ∈ (graph M).edgeSet ↔ e ∈ (arcs M).image (ends M) := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe, and_iff_left_iff_imp]
  intro h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h
  exact fun h => ends_ne hx (Sym2.mk_isDiag_iff.mp h)

/-- The pairs of edges that have no common end and meet, if the edge `e` is drawn as the arc
`rep e`. -/
def meeting : Finset (Sym2 (Sym2 M)) := univ.filter fun x => ∃ e f, x = s(e, f) ∧
  e ∈ (graph M).edgeSet ∧ f ∈ (graph M).edgeSet ∧ (∀ v, ¬ (v ∈ e ∧ v ∈ f)) ∧
  ∃ z, z ∈ drawn M (rep e) ∧ z ∈ drawn M (rep f)

include hrep

/-- A point of `M` on a drawn edge is an end of it. -/
lemma vertex {e : Sym2 M} (he : e ∈ (graph M).edgeSet) {v : M} (hv : v.1 ∈ drawn M (rep e)) :
    v ∈ e := by
  obtain ⟨h1, h2⟩ := hrep e ((edges e).mp he)
  rw [← h2]
  rcases onlyEnds (start h1) (isNext h1) v.2 hv with h | h
  · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext h))
  · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext h))

/-- A point outside `M` lies on only one arc of a circle. -/
lemma determined {e f : Sym2 M} (he : e ∈ (graph M).edgeSet) (hf : f ∈ (graph M).edgeSet)
    (h : (rep e).1 = (rep f).1) {z : ℂ} (hz : z ∉ M) (z1 : z ∈ drawn M (rep e))
    (z2 : z ∈ drawn M (rep f)) : e = f := by
  obtain ⟨e1, e2⟩ := hrep e ((edges e).mp he)
  obtain ⟨f1, f2⟩ := hrep f ((edges f).mp hf)
  by_cases k : (rep e).2 = (rep f).2
  · rw [← e2, ← f2, Prod.ext h k]
  · have s := start f1
    have n := isNext f1
    unfold drawn at z2
    rw [← h] at s n z2
    exact absurd (oneCircle (start e1) s (rep e).2.2 (rep f).2.2 (isNext e1) n
      (fun q => k (Subtype.ext q)) z1 z2) hz

/-- Step 3. `|X| ≤ n (n - 1)`: a common point and the two centres determine the pair of edges, and
two circles have at most two common points. -/
lemma step3 : #(meeting rep) ≤ #M * (#M - 1) := by
  have outside {e f : Sym2 M} (he : e ∈ (graph M).edgeSet) (hf : f ∈ (graph M).edgeSet)
      (no : ∀ v, ¬ (v ∈ e ∧ v ∈ f)) {z : ℂ} (z1 : z ∈ drawn M (rep e))
      (z2 : z ∈ drawn M (rep f)) : z ∉ M := fun h =>
    no ⟨z, h⟩ ⟨vertex rep hrep he (v := ⟨z, h⟩) z1, vertex rep hrep hf (v := ⟨z, h⟩) z2⟩
  let centres : Sym2 (Sym2 M) → Sym2 M := Sym2.map fun e => (rep e).1
  have count : #(univ.filter fun c : Sym2 M => ¬ c.IsDiag) = (#M).choose 2 := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_coe]
  have two : 2 * (#M).choose 2 = #M * (#M - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  rw [← two, ← count]
  refine card_le_mul_card_image_of_maps_to (f := centres) (fun x hx => ?_) 2 fun c hc => ?_
  · -- the two circles are different
    obtain ⟨e, f, rfl, he, hf, no, z, z1, z2⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
    obtain rfl := determined rep hrep he hf (Sym2.mk_isDiag_iff.mp h) (outside he hf no z1 z2) z1 z2
    exact no (rep e).2 (by
      have := (hrep e ((edges e).mp he)).2
      have m : (rep e).2 ∈ ends M (rep e) := Sym2.mem_mk_left _ _
      rw [this] at m; exact ⟨m, m⟩)
  · induction c using Sym2.ind with | _ p q => ?_
    have pq : p.1 ≠ q.1 := fun h => (mem_filter.mp hc).2 (Sym2.mk_isDiag_iff.mpr (Subtype.ext h))
    -- the pair of edges in the order of the centres `p`, `q`, with a common point
    have ord : ∀ x ∈ (meeting rep).filter (centres · = s(p, q)), ∃ (e f : Sym2 M) (z : ℂ),
        x = s(e, f) ∧ e ∈ (graph M).edgeSet ∧ f ∈ (graph M).edgeSet ∧ (rep e).1 = p ∧
        (rep f).1 = q ∧ z ∉ M ∧ z ∈ drawn M (rep e) ∧ z ∈ drawn M (rep f) := by
      intro x hx
      obtain ⟨hx, hc⟩ := mem_filter.mp hx
      obtain ⟨e, f, rfl, he, hf, no, z, z1, z2⟩ := (mem_filter.mp hx).2
      have hz := outside he hf no z1 z2
      rcases Sym2.eq_iff.mp hc with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨e, f, z, rfl, he, hf, h, h', hz, z1, z2⟩
      · exact ⟨f, e, z, Sym2.eq_swap, hf, he, h', h, hz, z2, z1⟩
    by_contra! h
    obtain ⟨x, hx, y, hy, w, hw, xy, xw, yw⟩ := two_lt_card.mp h
    obtain ⟨e, f, z, rfl, a1, a2, a3, a4, a5, a6, a7⟩ := ord x hx
    obtain ⟨e', f', z', rfl, b1, b2, b3, b4, b5, b6, b7⟩ := ord y hy
    obtain ⟨e'', f'', z'', rfl, c1, c2, c3, c4, c5, c6, c7⟩ := ord w hw
    have onp {e : Sym2 M} {z : ℂ} {p : M} (h : (rep e).1 = p) (hz : z ∈ drawn M (rep e)) :
        dist z p.1 = 1 := h ▸ hz.1
    have n1 : z ≠ z' := by
      rintro rfl
      exact xy (by rw [determined rep hrep a1 b1 (a3.trans b3.symm) a5 a6 b6,
        determined rep hrep a2 b2 (a4.trans b4.symm) a5 a7 b7])
    have n2 : z'' ≠ z := by
      rintro rfl
      exact xw (by rw [determined rep hrep a1 c1 (a3.trans c3.symm) a5 a6 c6,
        determined rep hrep a2 c2 (a4.trans c4.symm) a5 a7 c7])
    have n3 : z'' ≠ z' := by
      rintro rfl
      exact yw (by rw [determined rep hrep b1 c1 (b3.trans c3.symm) b5 b6 c6,
        determined rep hrep b2 c2 (b4.trans c4.symm) b5 b7 c7])
    rcases circles pq n1 (onp a3 a6) (onp b3 b6) (onp c3 c6) (onp a4 a7) (onp b4 b7) (onp c4 c7)
      with h | h
    · exact n2 h
    · exact n3 h

/-- Step 4. The arcs are a drawing, so the fact on drawings gives the hypothesis of the crossing
lemma for every part of the graph. -/
lemma planar (fact : DrawingFact) (U : Finset M) (F : Finset (Sym2 M))
    (hF : ∀ e ∈ F, e ∈ (graph M).edgeSet ∧ ∀ v ∈ e, v ∈ U)
    (hX : ∀ e ∈ F, ∀ f ∈ F, s(e, f) ∉ meeting rep) : #F ≤ 3 * #U := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have : F = ∅ := eq_empty_of_forall_notMem fun e he => by
      induction e using Sym2.ind with | _ a b => ?_
      exact absurd ((hF _ he).2 a (Sym2.mem_mk_left _ _)) (notMem_empty _)
    simp [this]
  let up : Sym2 U → Sym2 M := Sym2.map Subtype.val
  let H : SimpleGraph U := SimpleGraph.fromEdgeSet {e | up e ∈ F}
  have mem (e) (h : e ∈ H.edgeSet) : up e ∈ F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h; exact h.1
  have memup {v : U} {e : Sym2 U} : v.1 ∈ up e ↔ v ∈ e := by
    simp only [up, Sym2.mem_map]
    exact ⟨fun ⟨w, hw, h⟩ => Subtype.ext h ▸ hw, fun h => ⟨v, h, rfl⟩⟩
  have drawing : IsDrawing H (fun v => v.1.1) fun e => drawn M (rep (up e)) := by
    refine ⟨fun v w h => Subtype.ext (Subtype.ext h), fun v w h => ?_, fun e he v hv => ?_⟩
    · have he := (hF _ (mem _ ((SimpleGraph.mem_edgeSet H).mpr h))).1
      obtain ⟨h1, h2⟩ := hrep _ ((edges _).mp he)
      have arc : IsArc (drawn M (rep (up s(v, w)))) _ _ :=
        isArc (start h1) (isNext h1).2.1 fun h => ends_ne h1 (Subtype.ext h)
      rcases Sym2.eq_iff.mp (show s(_, _) = s(v.1, w.1) from h2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rwa [h4, h3] at arc
      · rw [h4, h3] at arc; exact arc.reverse
    · exact memup.mp (vertex rep hrep (hF _ (mem e he)).1 hv)
  have bound := fact U H _ _ drawing (fun e he f hf no => by
    rw [Set.disjoint_left]
    intro z z1 z2
    refine hX _ (mem e he) _ (mem f hf) (mem_filter.mpr ⟨mem_univ _, up e, up f, rfl,
      (hF _ (mem e he)).1, (hF _ (mem f hf)).1, ?_, z, z1, z2⟩)
    rintro v ⟨v1, v2⟩
    have vU := (hF _ (mem e he)).2 v v1
    exact no ⟨v, vU⟩ ⟨memup.mp v1, memup.mp v2⟩) (by
    rw [Fintype.card_coe]; exact card_pos.mpr hU)
  rw [Fintype.card_coe] at bound
  refine le_trans ?_ bound
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  refine card_le_card_of_surjOn up fun e he => ?_
  have hE := hF e he
  induction e using Sym2.ind with | _ a b => ?_
  refine ⟨s(⟨a, hE.2 a (Sym2.mem_mk_left _ _)⟩, ⟨b, hE.2 b (Sym2.mem_mk_right _ _)⟩), ?_, rfl⟩
  rw [Set.coe_toFinset, SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨he, fun h => (graph M).not_isDiag_of_mem_edgeSet hE.1 ?_⟩
  exact Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h))

end Graph

/-- geo.incidence.unit-distances.proof. The fact on drawings `DrawingFact` is the assumption that
the atom states. Then a set of `n ≥ 1` points of the plane has at most `4 n^(4/3) + 5 n` pairs of
points at the distance `1`. -/
theorem unit_distances (fact : DrawingFact) (M : Finset ℂ) (hn : 1 ≤ #M) :
    (#(apart M 1) : ℝ) ≤ 4 * (#M : ℝ) ^ ((4 : ℝ) / 3) + 5 * #M := by
  have : Nonempty M := (card_pos.mp hn).to_subtype
  have ex : ∀ e : Sym2 M, ∃ x : M × M,
      e ∈ (arcs M).image (ends M) → x ∈ arcs M ∧ ends M x = e := fun e => by
    by_cases h : e ∈ (arcs M).image (ends M)
    · obtain ⟨x, hx⟩ := mem_image.mp h; exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  choose rep hrep using ex
  have cardE : #(graph M).edgeFinset = #((arcs M).image (ends M)) := by
    congr 1; ext e; rw [SimpleGraph.mem_edgeFinset, edges]
  -- `u ≤ e + n`
  have h1 : #(apart M 1) ≤ #(graph M).edgeFinset + #M := by
    have a := step1 (M := M)
    have b := step2 (M := M)
    omega
  have h1' : (#(apart M 1) : ℝ) ≤ #(graph M).edgeFinset + #M := by exact_mod_cast h1
  have n0 : (1 : ℝ) ≤ #M := by exact_mod_cast hn
  rcases lt_or_ge #(graph M).edgeFinset (4 * #M) with small | large
  · have : (#(graph M).edgeFinset : ℝ) < 4 * #M := by exact_mod_cast small
    have : (0 : ℝ) ≤ (#M : ℝ) ^ ((4 : ℝ) / 3) := by positivity
    linarith
  have cr := (Crossing.crossing (graph M) (by rwa [Fintype.card_coe]) (meeting rep)
    (fun e f h => by
      obtain ⟨e', f', h', he, hf, no, -⟩ := (mem_filter.mp h).2
      rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he, hf, no⟩
      · exact ⟨hf, he, fun v h => no v h.symm⟩)
    (planar rep hrep fact)).2 (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe] at cr
  have h3 : (#(meeting rep) : ℝ) < (#M : ℝ) ^ 2 := by
    have : #(meeting rep) < #M ^ 2 := lt_of_le_of_lt (step3 rep hrep) (by
      rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    exact_mod_cast this
  have h4 : (#(graph M).edgeFinset : ℝ) < 4 * (#M : ℝ) ^ ((4 : ℝ) / 3) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    have : ((#M : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 = (#M : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [mul_pow, this]
    have := (div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt cr h3)
    nlinarith
  linarith

end Arche.Lessons.Next.N10Incidence.UnitDistances
