import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Arche.Lessons.SecondProofs.Routes

namespace Arche.Lessons.SecondProofs.EvenCrossings
open Routes Set Filter Topology

section Line
/-! The part of a segment in a triangle. The three functions `α i + β i * t` are the barycentric
coordinates of the point with the parameter `t`. -/
variable {α β : Fin 3 → ℝ}

/-- The parameters of the points in the closed triangle. -/
def Part (α β : Fin 3 → ℝ) : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ ∀ i, 0 ≤ α i + β i * t}

lemma part_compact : IsCompact (Part α β) := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => h.1)
  simp only [Part, ofPred_and, ofPred_forall]
  exact isClosed_Icc.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop))

/-- Near a point of the part whose coordinates are positive, apart from those that increase
in the direction `d`, there are further points of the part in this direction. -/
lemma further {t d : ℝ} (h0 : 0 < t ∨ 0 < d) (h1 : t < 1 ∨ d < 0)
    (ht : t ∈ Part α β) (h : ∀ i, 0 < α i + β i * t ∨ 0 ≤ β i * d) :
    ∃ e > 0, t + e * d ∈ Part α β := by
  have key : ∀ c : ℝ → ℝ, Continuous c → 0 < c 0 → ∀ᶠ e in 𝓝[>] (0:ℝ), 0 ≤ c e :=
    fun c hc h => (((hc.tendsto 0).eventually (lt_mem_nhds h)).filter_mono
      nhdsWithin_le_nhds).mono fun _ => le_of_lt
  have pos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have a : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 ≤ t + e * d := by
    rcases h0 with h | h
    · exact key _ (by fun_prop) (by simpa using h)
    · filter_upwards [pos] with e he
      have := mul_pos he h; linarith [ht.1.1]
  have b : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 ≤ 1 - (t + e * d) := by
    rcases h1 with h | h
    · exact key _ (by fun_prop) (by simpa using h)
    · filter_upwards [pos] with e he
      have := mul_neg_of_pos_of_neg he h; linarith [ht.1.2]
  have c : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ α i + β i * (t + e * d) := by
    refine eventually_all.2 fun i => ?_
    rcases h i with h | h
    · exact key _ (by fun_prop) (by simpa using h)
    · filter_upwards [pos] with e he
      have := mul_nonneg he.le h; have := ht.2 i; linarith
  obtain ⟨e, he, ha, hb, hc⟩ := (pos.and (a.and (b.and c))).exists
  exact ⟨e, he, ⟨ha, by linarith⟩, hc⟩

/-- Step 1 on the line: the number of sides that are met has the parity of the number of
ends that lie inside. -/
lemma line (h0 : ∀ i, α i + β i * 0 ≠ 0) (h1 : ∀ i, α i + β i * 1 ≠ 0)
    (two : ∀ t, ∀ i j, i ≠ j → α i + β i * t = 0 → α j + β j * t ≠ 0) :
    ∑ i, bit (∃ t ∈ Part α β, α i + β i * t = 0) =
      bit (∀ i, 0 < α i + β i * 0) + bit (∀ i, 0 < α i + β i * 1) := by
  have mem0 (h : ∀ i, 0 < α i + β i * 0) : (0:ℝ) ∈ Part α β := ⟨by simp, fun i => (h i).le⟩
  have mem1 (h : ∀ i, 0 < α i + β i * 1) : (1:ℝ) ∈ Part α β := ⟨by simp, fun i => (h i).le⟩
  have slope (i) (t : ℝ) (h : α i + β i * t = 0) : β i ≠ 0 := by
    intro b; apply h0 i; rw [b] at h ⊢; linarith
  rcases (Part α β).eq_empty_or_nonempty with em | ne
  · -- the part is empty
    rw [bit_false (fun h => by simpa [em] using mem0 h),
      bit_false (fun h => by simpa [em] using mem1 h)]
    simp [em, bit]
  obtain ⟨m, hm, least⟩ := part_compact.exists_isLeast ne
  obtain ⟨M, hM, greatest⟩ := part_compact.exists_isGreatest ne
  have le : m ≤ M := least hM
  -- an end that is not an end of the segment lies on the boundary
  have low (h : m ≠ 0) : ∃ i, α i + β i * m = 0 := by
    by_contra! c
    obtain ⟨e, he, h⟩ := further (d := -1) (.inl (hm.1.1.lt_of_ne' h)) (.inr (by simp)) hm
      (fun i => .inl ((hm.2 i).lt_of_ne' (c i)))
    have := least h; linarith
  have high (h : M ≠ 1) : ∃ i, α i + β i * M = 0 := by
    by_contra! c
    obtain ⟨e, he, h⟩ := further (d := 1) (.inr (by simp)) (.inl (hM.1.2.lt_of_ne h)) hM
      (fun i => .inl ((hM.2 i).lt_of_ne' (c i)))
    have := greatest h; linarith
  -- the part is not a single point
  have lt : m < M := by
    refine le.lt_of_ne fun eq => ?_
    subst eq
    have n0 : m ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := high (by simp)
      exact h0 i hi
    have n1 : m ≠ 1 := by
      rintro rfl
      obtain ⟨i, hi⟩ := low (by simp)
      exact h1 i hi
    obtain ⟨i, hi⟩ := low n0
    have sl := slope i m hi
    obtain ⟨e, he, h⟩ := further (d := β i) (.inl (hm.1.1.lt_of_ne' n0))
      (.inl (hm.1.2.lt_of_ne n1)) hm (fun j => by
        rcases eq_or_ne i j with rfl | hj
        · exact .inr (mul_self_nonneg _)
        · exact .inl ((hm.2 j).lt_of_ne' (two m i j hj hi)))
    have a := least h
    have b := greatest h
    exact mul_ne_zero he.ne' sl (by linarith)
  -- the points between the two ends lie inside, so a side is met only at an end of the part
  have meets (i) : (∃ t ∈ Part α β, α i + β i * t = 0) ↔
      (α i + β i * m = 0 ∨ α i + β i * M = 0) := by
    refine ⟨?_, fun h => h.elim (fun h => ⟨m, hm, h⟩) fun h => ⟨M, hM, h⟩⟩
    rintro ⟨t, ht, h⟩
    by_contra! c
    have a := (hm.2 i).lt_of_ne' c.1
    have b := (hM.2 i).lt_of_ne' c.2
    have p : 0 ≤ t - m := by linarith [least ht]
    have q : 0 ≤ M - t := by linarith [greatest ht]
    rcases le_total 0 (β i) with s | s
    · have := mul_nonneg s p; linarith
    · have := mul_nonneg (neg_nonneg.2 s) q; linarith
  have once (i) (a : α i + β i * m = 0) (b : α i + β i * M = 0) : False := by
    have : β i * (M - m) = 0 := by linarith
    exact mul_ne_zero (slope i m a) (sub_pos.2 lt).ne' this
  have split (i) : bit (∃ t ∈ Part α β, α i + β i * t = 0) =
      bit (α i + β i * m = 0) + bit (α i + β i * M = 0) := by
    rw [bit_congr (meets i)]
    by_cases a : α i + β i * m = 0 <;> by_cases b : α i + β i * M = 0
    · exact (once i a b).elim
    all_goals simp [bit, a, b]
  -- one side for each end of the part that is not an end of the segment
  have one (t : ℝ) (h : ∃ i, α i + β i * t = 0) : ∑ i, bit (α i + β i * t = 0) = 1 := by
    obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => bit_false (two t i j hj.symm hi)) (by simp)]
    exact bit_true hi
  have first : ∑ i, bit (α i + β i * m = 0) = 1 + bit (∀ i, 0 < α i + β i * 0) := by
    by_cases h : m = 0
    · subst h
      rw [bit_true (fun i => (hm.2 i).lt_of_ne' (h0 i)), twice]
      exact Finset.sum_eq_zero fun i _ => bit_false (h0 i)
    · rw [one m (low h), bit_false fun c => h (le_antisymm (least (mem0 c)) hm.1.1), add_zero]
  have last : ∑ i, bit (α i + β i * M = 0) = 1 + bit (∀ i, 0 < α i + β i * 1) := by
    by_cases h : M = 1
    · subst h
      rw [bit_true (fun i => (hM.2 i).lt_of_ne' (h1 i)), twice]
      exact Finset.sum_eq_zero fun i _ => bit_false (h1 i)
    · rw [one M (high h), bit_false fun c => h (le_antisymm hM.1.2 (greatest (mem1 c))), add_zero]
  rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, first, last]
  linear_combination twice 1
end Line

/-- The barycentric coordinate of `p` that vanishes on the line through `x` and `y`. -/
noncomputable def coord (x y z p : Plane) : ℝ := det x y p / det x y z

lemma cyc (x y z : Plane) : det y z x = det x y z := by unfold det; ring

/-- `p` lies inside the triangle `x y z`. -/
def Inside (x y z p : Plane) : Prop :=
  0 < coord x y z p ∧ 0 < coord y z x p ∧ 0 < coord z x y p

/-- A side consists of the points of the closed triangle where one coordinate vanishes. -/
lemma side {x y z : Plane} (D : det x y z ≠ 0) (p : Plane) :
    p ∈ segment ℝ x y ↔ coord x y z p = 0 ∧ 0 ≤ coord y z x p ∧ 0 ≤ coord z x y p := by
  have D' : det y z x ≠ 0 := by rwa [cyc]
  have D'' : det z x y ≠ 0 := by rwa [cyc]
  constructor
  · rintro ⟨a, b, ha, hb, ab, rfl⟩
    have e1 : det x y (a • x + b • y) = 0 := by
      obtain rfl : b = 1 - a := by linarith
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have e2 : det y z (a • x + b • y) = a * det y z x := by
      obtain rfl : b = 1 - a := by linarith
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have e3 : det z x (a • x + b • y) = b * det z x y := by
      obtain rfl : b = 1 - a := by linarith
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    refine ⟨by simp [coord, e1], ?_, ?_⟩
    · rw [coord, e2, mul_div_cancel_right₀ _ D']; exact ha
    · rw [coord, e3, mul_div_cancel_right₀ _ D'']; exact hb
  · rintro ⟨h, ha, hb⟩
    have h : det x y p = 0 := (div_eq_zero_iff.mp h).resolve_right D
    refine ⟨_, _, ha, hb, ?_, ?_⟩
    · unfold coord
      rw [← cyc z x y, cyc x y z, ← add_div, div_eq_one_iff_eq D]
      unfold det at h ⊢; linarith
    · unfold coord
      rw [← cyc z x y, cyc x y z]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        unfold det at h ⊢; linear_combination (-z.1) * h
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        unfold det at h ⊢; linear_combination (-z.2) * h

/-- Step 1. A segment and a triangle in general position. -/
lemma segment_triangle {x y z u w : Plane} (D : det x y z ≠ 0)
    (u1 : det x y u ≠ 0) (u2 : det y z u ≠ 0) (u3 : det z x u ≠ 0)
    (w1 : det x y w ≠ 0) (w2 : det y z w ≠ 0) (w3 : det z x w ≠ 0)
    (lx : det u w x ≠ 0) (ly : det u w y ≠ 0) (lz : det u w z ≠ 0) :
    bit (Meet (u, w) (x, y)) + bit (Meet (u, w) (y, z)) + bit (Meet (u, w) (z, x)) =
      bit (Inside x y z u) + bit (Inside x y z w) := by
  have D' : det y z x ≠ 0 := by rwa [cyc]
  have D'' : det z x y ≠ 0 := by rwa [cyc]
  let c : Fin 3 → Plane → ℝ := ![coord x y z, coord y z x, coord z x y]
  let α : Fin 3 → ℝ := fun i => c i u
  let β : Fin 3 → ℝ := fun i => c i w - c i u
  have aff (a b d : Plane) (t : ℝ) : coord a b d (u + t • (w - u)) =
      coord a b d u + (coord a b d w - coord a b d u) * t := by
    simp only [coord, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    ring
  have on (t : ℝ) : det u w (u + t • (w - u)) = 0 := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    ring
  -- a point on two sides is a corner of the triangle, and no corner lies on the line `u w`
  have corner {a b d p : Plane} (D : det a b d ≠ 0) (hb : det u w b ≠ 0) (hp : det u w p = 0)
      (h1 : coord a b d p = 0) (h2 : coord b d a p = 0) : False := by
    have h1 : det a b p = 0 := (div_eq_zero_iff.mp h1).resolve_right D
    have h2 : det b d p = 0 := (div_eq_zero_iff.mp h2).resolve_right (by rwa [cyc])
    have e : p = b := by
      ext
      · apply mul_left_cancel₀ D
        unfold det at h1 h2 ⊢; linear_combination (d.1 - b.1) * h1 - (b.1 - a.1) * h2
      · apply mul_left_cancel₀ D
        unfold det at h1 h2 ⊢; linear_combination (d.2 - b.2) * h1 - (b.2 - a.2) * h2
    exact hb (e ▸ hp)
  have val (i t) : α i + β i * t = c i (u + t • (w - u)) := by
    fin_cases i <;> exact (aff _ _ _ t).symm
  have L := line (α := α) (β := β)
    (by intro i; rw [val]; fin_cases i <;> simp [c, coord, *])
    (by intro i; rw [val]; fin_cases i <;> simp [c, coord, *])
    (by
      intro t i j ij h h'
      rw [val] at h h'
      have o := on t
      fin_cases i <;> fin_cases j <;> first
        | exact ij rfl
        | exact corner D ly o h h'
        | exact corner D ly o h' h
        | exact corner D' lz o h h'
        | exact corner D' lz o h' h
        | exact corner D'' lx o h h'
        | exact corner D'' lx o h' h)
  have M (a b : Plane) (i) (hs : ∀ p, p ∈ segment ℝ a b ↔ c i p = 0 ∧ ∀ j, 0 ≤ c j p) :
      bit (∃ t ∈ Part α β, α i + β i * t = 0) = bit (Meet (u, w) (a, b)) := by
    apply bit_congr
    simp only [Part, mem_ofPred_eq, val, Meet, segment_eq_image' ℝ u w]
    constructor
    · rintro ⟨t, ⟨h, k⟩, l⟩
      exact ⟨_, ⟨t, h, rfl⟩, (hs _).2 ⟨l, k⟩⟩
    · rintro ⟨_, ⟨t, h, rfl⟩, k⟩
      exact ⟨t, ⟨h, ((hs _).1 k).2⟩, ((hs _).1 k).1⟩
  have I (p) : (∀ i, 0 < c i p) ↔ Inside x y z p := by simp [Fin.forall_fin_succ, c, Inside]
  rw [Fin.sum_univ_three, M x y 0 fun p => ?_, M y z 1 fun p => ?_, M z x 2 fun p => ?_] at L
  · simp only [val] at L
    simpa [I] using L
  · rw [side D'']; simp [Fin.forall_fin_succ, c]; intro h; simp [h]
  · rw [side D']; simp [Fin.forall_fin_succ, c]; intro h; simp [h, and_comm]
  · rw [side D]; simp [Fin.forall_fin_succ, c]; intro h; simp [h]

/-- Step 1, for corners in general position. A side `u w` may be a single point. -/
lemma triangle {D : Set Plane} (gen : General D) {x y z : Plane} (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) {s : Plane × Plane}
    (hu : s.1 ∈ D) (hw : s.2 ∈ D)
    (a : ∀ p ∈ ({x, y, z} : Set Plane), s.1 ≠ p ∧ s.2 ≠ p) :
    cr s (x, y) + cr s (y, z) + cr s (z, x) =
      bit (Inside x y z s.1) + bit (Inside x y z s.2) := by
  obtain ⟨u, w⟩ := s
  by_cases uw : u = w
  · subst uw; simp [cr, bit, twice]
  obtain ⟨ux, wx⟩ := a x (by simp)
  obtain ⟨uy, wy⟩ := a y (by simp)
  obtain ⟨uz, wz⟩ := a z (by simp)
  simp only at *
  rw [← segment_triangle (gen x hx y hy z hz xy yz zx.symm)
    (gen x hx y hy u hu xy uy.symm ux.symm) (gen y hy z hz u hu yz uz.symm uy.symm)
    (gen z hz x hx u hu zx ux.symm uz.symm) (gen x hx y hy w hw xy wy.symm wx.symm)
    (gen y hy z hz w hw yz wz.symm wy.symm) (gen z hz x hx w hw zx wx.symm wz.symm)
    (gen u hu w hw x hx uw wx ux) (gen u hu w hw y hy uw wy uy) (gen u hu w hw z hz uw wz uz)]
  simp [cr, uw, xy, yz, zx]

/-- Step 2. A closed route and a triangle whose corners need not be different. -/
lemma route_triangle {D : Set Plane} (gen : General D) {M : List (Plane × Plane)}
    (hM : ∀ t ∈ M, t.1 ∈ D ∧ t.2 ∈ D) (closed : Closed M) {x y z : Plane} (hx : x ∈ D)
    (hy : y ∈ D) (hz : z ∈ D) (a : ∀ t ∈ M, ∀ p ∈ ({x, y, z} : Set Plane), t.1 ≠ p ∧ t.2 ≠ p) :
    count M [(x, y)] + count M [(y, z)] + count M [(z, x)] = 0 := by
  have col : count M [(x, y)] + count M [(y, z)] + count M [(z, x)] =
      (M.map fun t => cr t (x, y) + cr t (y, z) + cr t (z, x)).sum := by
    simp [count]
  rw [col]
  by_cases h : x ≠ y ∧ y ≠ z ∧ z ≠ x
  · rw [← closed (fun p => bit (Inside x y z p)), ends]
    congr 1
    exact List.map_congr_left fun t ht =>
      triangle gen hx hy hz h.1 h.2.1 h.2.2 (hM t ht).1 (hM t ht).2 (a t ht)
  · have : ∀ t, cr t (x, y) + cr t (y, z) + cr t (z, x) = 0 := by
      intro t
      by_cases h1 : x = y
      · subst h1; rw [cr_flip t x z]; simp [twice]
      by_cases h2 : y = z
      · subst h2; rw [cr_flip t x y]; simp [twice]
      have h3 : z = x := by tauto
      subst h3; rw [cr_flip t z y]; simp [twice]
    simp [this]

/-- Step 3 for routes that are given by their lists of sides: cut the first one into the triangles
with a common corner. -/
theorem even_routes {D : Set Plane} (gen : General D) {L M : List (Plane × Plane)}
    (hL : ∀ s ∈ L, s.1 ∈ D ∧ s.2 ∈ D) (hM : ∀ t ∈ M, t.1 ∈ D ∧ t.2 ∈ D)
    (disj : ∀ s ∈ L, ∀ t ∈ M, t.1 ≠ s.1 ∧ t.1 ≠ s.2 ∧ t.2 ≠ s.1 ∧ t.2 ≠ s.2)
    (cL : Closed L) (cM : Closed M) : count L M = 0 := by
  rcases L with _ | ⟨s₀, L'⟩
  · simp
  set L := s₀ :: L' with eL
  have m₀ : s₀ ∈ L := by simp [eL]
  set a := s₀.1
  -- every connection with the common corner is counted twice
  have tri (s) (hs : s ∈ L) : count [s] M = count M [(a, s.1)] + count M [(a, s.2)] := by
    have h := route_triangle gen hM cM (hL _ m₀).1 (hL s hs).1 (hL s hs).2 (by
      intro t ht p hp
      have h1 := disj _ m₀ t ht
      have h2 := disj s hs t ht
      rcases hp with rfl | rfl | rfl
      · exact ⟨h1.1, h1.2.2.1⟩
      · exact ⟨h2.1, h2.2.2.1⟩
      · exact ⟨h2.2.1, h2.2.2.2⟩)
    have f : count M [(s.2, a)] = count M [(a, s.2)] := by simp [count, cr_flip _ s.2 a]
    rw [f] at h
    rw [count_swap]
    linear_combination h - twice (count M [(a, s.1)] + count M [(a, s.2)])
  have fan (K : List (Plane × Plane)) (hK : ∀ s ∈ K, s ∈ L) :
      count K M = ends (fun p => count M [(a, p)]) K := by
    induction K with
    | nil => simp [ends]
    | cons s K ih =>
      rw [count_cons_left, ih fun t ht => hK t (by simp [ht]), tri s (hK s (by simp))]
      simp [ends]
  rw [fan L fun _ h => h]
  exact cL _

/-- The sides of the closed route with the corners `p 0, …, p (k - 1)`. The sum `i + 1` is formed
modulo `k`, so the last side leads back to the first corner. -/
def sides {k : ℕ} [NeZero k] (p : Fin k → Plane) : List (Plane × Plane) :=
  (List.finRange k).map fun i => (p i, p (i + 1))

lemma sum_finRange {k : ℕ} (f : Fin k → ZMod 2) : ((List.finRange k).map f).sum = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

/-- On a closed route everything that changes at the corners changes an even number of times. -/
lemma sides_closed {k : ℕ} [NeZero k] (p : Fin k → Plane) : Closed (sides p) := by
  intro g
  have : ends g (sides p) = ∑ i, (g (p i) + g (p (i + 1))) := by
    simp only [ends, sides, List.map_map, ← sum_finRange]; rfl
  have shift := Equiv.sum_comp (Equiv.addRight (1 : Fin k)) fun i => g (p i)
  simp only [Equiv.coe_addRight] at shift
  rw [this, Finset.sum_add_distrib, shift]
  exact twice _

open Classical in
/-- top.second-proofs.even.proof. Two closed polygonal routes without a common corner, for which no
three different corners lie on a line, have an even number of pairs of sides that meet. -/
theorem even {k l : ℕ} [NeZero k] [NeZero l] (_ : 2 ≤ k) (_ : 2 ≤ l)
    (p : Fin k → ℝ × ℝ) (q : Fin l → ℝ × ℝ) (hp : ∀ i, p i ≠ p (i + 1))
    (hq : ∀ j, q j ≠ q (j + 1)) (common : ∀ i j, p i ≠ q j)
    (line : ∀ a ∈ range p ∪ range q, ∀ b ∈ range p ∪ range q, ∀ c ∈ range p ∪ range q,
      a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    Even (Finset.univ.filter fun x : Fin k × Fin l =>
      (segment ℝ (p x.1) (p (x.1 + 1)) ∩ segment ℝ (q x.2) (q (x.2 + 1))).Nonempty).card := by
  have gen : General (range p ∪ range q) := fun a ha b hb c hc ab bc ac h =>
    line a ha b hb c hc ab bc ac (collinear_of_det ab h)
  have h := even_routes gen (L := sides p) (M := sides q) (by simp [sides]) (by simp [sides])
    (by
      simp only [sides, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact fun i j => ⟨(common _ _).symm, (common _ _).symm, (common _ _).symm, (common _ _).symm⟩)
    (sides_closed p) (sides_closed q)
  rw [← ZMod.natCast_eq_zero_iff_even, ← h, Finset.card_filter, Nat.cast_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  simp only [count, sides, List.map_map, ← sum_finRange]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp [cr, bit, Meet, hp i, hq j]

end Arche.Lessons.SecondProofs.EvenCrossings
