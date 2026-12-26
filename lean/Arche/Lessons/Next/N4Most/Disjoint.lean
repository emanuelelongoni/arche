import Arche.Lessons.Next.N4Most.ClosedCover
import Mathlib.Topology.Order.IntermediateValue

/-! The interval `[0,1]` is not a countable union of at least two disjoint nonempty closed sets. -/

namespace Arche.Lessons.Next.N4Most.Disjoint
open Set ClosedCover

/-- `x` is an inner point of `F`, in the space `[0,1]`. -/
def Inner (F : Set ℝ) (x : ℝ) : Prop := ∃ δ > 0, ∀ y ∈ Icc (0:ℝ) 1, |y - x| < δ → y ∈ F

/-- `E`: the points of `[0,1]` that are inner points of no `F i`. -/
def border {ι : Type*} (F : ι → Set ℝ) : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧ ∀ i, ¬ Inner (F i) x}

/-- The interval `[0,1]` is the union of the closed sets `F i`, of which none is empty and no two have
a common point. -/
structure Pieces {ι : Type*} (F : ι → Set ℝ) : Prop where
  closed : ∀ i, IsClosed (F i)
  nonempty : ∀ i, (F i).Nonempty
  disjoint : ∀ i j, i ≠ j → F i ∩ F j = ∅
  union : ⋃ i, F i = Icc 0 1

variable {ι : Type*} {F : ι → Set ℝ}

/-- Step 1. The inner points of a set form an open subset of `[0,1]`. -/
lemma inner_open (A : Set ℝ) : IsOpen {x : Icc (0:ℝ) 1 | Inner A x} := by
  refine Metric.isOpen_iff.mpr fun x ⟨δ, hδ, h⟩ => ⟨δ/2, half_pos hδ, fun y hy => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
  exact ⟨δ/2, half_pos hδ, fun z hz hzy => h z hz (by
    linarith [abs_sub_le z (y:ℝ) (x:ℝ)])⟩

/-- Step 1. `E` is closed. -/
lemma border_closed (F : ι → Set ℝ) : IsClosed (border F) := by
  have e : border F = Subtype.val '' (⋃ i, {x : Icc (0:ℝ) 1 | Inner (F i) x})ᶜ := by
    ext x
    simp [border, and_comm]
  rw [e]
  exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _
    (isOpen_iUnion fun i => inner_open (F i)).isClosed_compl

/-- An inner point of `A` in `[0,1]` lies in `A`. -/
lemma Inner.mem {A : Set ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h : Inner A x) : x ∈ A := by
  obtain ⟨δ, hδ, h⟩ := h
  exact h x hx (by simpa using hδ)

lemma Pieces.sub (h : Pieces F) (i : ι) : F i ⊆ Icc 0 1 := h.union ▸ subset_iUnion F i

lemma Pieces.eq (h : Pieces F) {i j : ι} {x : ℝ} (hi : x ∈ F i) (hj : x ∈ F j) : i = j := by
  by_contra ne
  exact (h.disjoint i j ne).subset ⟨hi, hj⟩

lemma Pieces.exists_mem (h : Pieces F) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ∃ i, x ∈ F i := by
  rw [← h.union] at hx
  exact mem_iUnion.mp hx

/-- Step 1. `E` is not empty: otherwise each `F i` is open in `[0,1]`, and one of them and the union of
the others divide the interval. -/
lemma border_nonempty [Nontrivial ι] (h : Pieces F) : (border F).Nonempty := by
  by_contra emp
  have op (i : ι) : IsOpen (Subtype.val ⁻¹' F i : Set (Icc (0:ℝ) 1)) := by
    have : (Subtype.val ⁻¹' F i : Set (Icc (0:ℝ) 1)) = {x : Icc (0:ℝ) 1 | Inner (F i) x} := by
      refine Subset.antisymm (fun x hx => ?_) fun x hx => Inner.mem x.2 hx
      by_contra no
      refine emp ⟨x, x.2, fun j hj => no ?_⟩
      rw [h.eq hx (Inner.mem x.2 hj)]
      exact hj
    rw [this]
    exact inner_open _
  obtain ⟨i, j, ne⟩ := exists_pair_ne ι
  have other : IsOpen (⋃ k ∈ {k | k ≠ i}, (Subtype.val ⁻¹' F k : Set (Icc (0:ℝ) 1))) :=
    isOpen_biUnion fun k _ => op k
  obtain ⟨a, ha⟩ := h.nonempty i
  obtain ⟨b, hb⟩ := h.nonempty j
  have conn : IsPreconnected (univ : Set (Icc (0:ℝ) 1)) := isPreconnected_univ
  obtain ⟨x, -, hx, hx'⟩ := conn _ _ (op i) other (fun x _ => by
      obtain ⟨k, hk⟩ := h.exists_mem x.2
      by_cases e : k = i
      · exact Or.inl (e ▸ hk)
      · exact Or.inr (mem_biUnion (show k ∈ {k | k ≠ i} from e) hk))
    ⟨⟨a, h.sub i ha⟩, mem_univ _, ha⟩
    ⟨⟨b, h.sub j hb⟩, mem_univ _, mem_biUnion (show j ∈ {k | k ≠ i} from ne.symm) hb⟩
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx'
  exact hk (h.eq hxk hx)

/-- Step 2. By Baire's theorem in `E` some open interval `(x-r, x+r)` meets `E`, and its part of `E` lies
in one of the sets. -/
lemma one_piece [Countable ι] [Nontrivial ι] (h : Pieces F) :
    ∃ n, ∃ x ∈ border F, ∃ r > 0, ∀ y ∈ border F, |y - x| < r → y ∈ F n := by
  have : CompleteSpace (border F) := (border_closed F).completeSpace_coe
  obtain ⟨e, he⟩ := border_nonempty h
  obtain ⟨n, V, hV, ⟨x, hx⟩, -, sub⟩ := baire_closed (X := border F) isOpen_univ ⟨⟨e, he⟩, mem_univ _⟩
    (F := fun i => Subtype.val ⁻¹' F i) (fun i => (h.closed i).preimage continuous_subtypeVal)
    (fun y _ => mem_iUnion.mpr (h.exists_mem y.2.1))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hV x hx
  exact ⟨n, x, x.2, r, hr, fun y hy hyx => sub (hb (show (⟨y, hy⟩ : border F) ∈ Metric.ball x r from hyx))⟩

/-- Step 3, the walk from `y` in `A` towards `x > y` outside `A`: the least upper bound `z` of all `s` with
`[y,s] ⊆ A` lies in `A`, and in every neighbourhood of `z` there are greater points outside `A`. -/
lemma walk {A : Set ℝ} (hA : IsClosed A) {x y : ℝ} (hy : y ∈ A) (hx : x ∉ A) (hyx : y < x) :
    ∃ z ∈ A, y ≤ z ∧ z < x ∧ ∀ δ > 0, ∃ w, z < w ∧ w < z + δ ∧ w ≤ x ∧ w ∉ A := by
  let S : Set ℝ := {s | s ∈ Icc y x ∧ Icc y s ⊆ A}
  have hyS : y ∈ S := ⟨⟨le_rfl, hyx.le⟩, by rw [Icc_self]; exact singleton_subset_iff.mpr hy⟩
  have bd : BddAbove S := ⟨x, fun s hs => hs.1.2⟩
  have hSA : S ⊆ A := fun s hs => hs.2 ⟨hs.1.1, le_rfl⟩
  have zA : sSup S ∈ A := hA.closure_subset_iff.mpr hSA (csSup_mem_closure ⟨y, hyS⟩ bd)
  have yz : y ≤ sSup S := le_csSup bd hyS
  have zx : sSup S < x := lt_of_le_of_ne (csSup_le ⟨y, hyS⟩ fun s hs => hs.1.2)
    fun e => hx (e ▸ zA)
  refine ⟨sSup S, zA, yz, zx, fun δ hδ => ?_⟩
  by_contra! H
  -- otherwise the walk goes on
  let s := min x (sSup S + δ/2)
  have h1 : sSup S < s := lt_min zx (by linarith)
  have h2 : s ≤ sSup S + δ/2 := min_le_right _ _
  have h3 : s ≤ x := min_le_left _ _
  refine absurd (le_csSup bd (show s ∈ S from ⟨⟨yz.trans h1.le, h3⟩, fun t ht => ?_⟩)) (not_le.mpr h1)
  rcases lt_trichotomy t (sSup S) with l | e | g
  · obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨y, hyS⟩ l
    exact hu.2 ⟨ht.1, htu.le⟩
  · rw [e]; exact zA
  · exact H t g (by linarith [ht.2]) (ht.2.trans h3)

/-- Step 3, the mirror image of the walk. -/
lemma walk_down {A : Set ℝ} (hA : IsClosed A) {x y : ℝ} (hy : y ∈ A) (hx : x ∉ A) (hxy : x < y) :
    ∃ z ∈ A, z ≤ y ∧ x < z ∧ ∀ δ > 0, ∃ w, w < z ∧ z - δ < w ∧ x ≤ w ∧ w ∉ A := by
  obtain ⟨z, zA, h1, h2, H⟩ := walk (A := (fun t => -t) ⁻¹' A) (hA.preimage continuous_neg)
    (x := -x) (y := -y) (by simpa using hy) (by simpa using hx) (neg_lt_neg hxy)
  refine ⟨-z, zA, by linarith, by linarith, fun δ hδ => ?_⟩
  obtain ⟨w, a, b, c, d⟩ := H δ hδ
  exact ⟨-w, by linarith, by linarith, by linarith, d⟩

/-- Step 3. A point `z` of `F m` with points of `[0,1]` outside `F m` in every neighbourhood lies in `E`. -/
lemma mem_border (h : Pieces F) {m : ι} {z : ℝ} (hz : z ∈ F m)
    (H : ∀ δ > 0, ∃ w ∈ Icc (0:ℝ) 1, |w - z| < δ ∧ w ∉ F m) : z ∈ border F := by
  refine ⟨h.sub m hz, fun k hk => ?_⟩
  obtain rfl : k = m := h.eq (hk.mem (h.sub m hz)) hz
  obtain ⟨δ, hδ, hk⟩ := hk
  obtain ⟨w, w1, w2, w3⟩ := H δ hδ
  exact w3 (hk w w1 w2)

/-- Step 3, part (b): the contradiction. -/
theorem no_list [Countable ι] [Nontrivial ι] (h : Pieces F) : False := by
  obtain ⟨n, x, hx, r, hr, near⟩ := one_piece h
  have hxn : x ∈ F n := near x hx (by simpa using hr)
  obtain ⟨y, hy, hyx, hyn⟩ : ∃ y ∈ Icc (0:ℝ) 1, |y - x| < r ∧ y ∉ F n := by
    by_contra! H
    exact hx.2 n ⟨r, hr, H⟩
  obtain ⟨m, hm⟩ := h.exists_mem hy
  have hmn : m ≠ n := fun e => hyn (e ▸ hm)
  have hxm : x ∉ F m := fun k => hmn (h.eq k hxn)
  have x01 := hx.1
  rw [abs_lt] at hyx
  -- it is enough to reach a point of `E` in `F m` that is as near to `x`
  suffices ∃ z ∈ F m, z ∈ border F ∧ |z - x| < r by
    obtain ⟨z, zm, zE, zx⟩ := this
    exact hmn (h.eq zm (near z zE zx))
  rcases lt_or_gt_of_ne (show y ≠ x from fun e => hyn (e ▸ hxn)) with l | g
  · obtain ⟨z, zm, h1, h2, H⟩ := walk (h.closed m) hm hxm l
    refine ⟨z, zm, mem_border h zm fun δ hδ => ?_, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨w, a, b, c, d⟩ := H δ hδ
    exact ⟨w, ⟨by linarith [hy.1], c.trans x01.2⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, d⟩
  · obtain ⟨z, zm, h1, h2, H⟩ := walk_down (h.closed m) hm hxm g
    refine ⟨z, zm, mem_border h zm fun δ hδ => ?_, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨w, a, b, c, d⟩ := H δ hδ
    exact ⟨w, ⟨x01.1.trans c, by linarith [hy.2]⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, d⟩

/-- Step 4. The sets with one point. -/
lemma points : Pieces (fun x : Icc (0:ℝ) 1 => ({(x:ℝ)} : Set ℝ)) where
  closed _ := isClosed_singleton
  nonempty _ := singleton_nonempty _
  disjoint x y ne := by
    rw [singleton_inter_eq_empty]
    exact fun e => ne (Subtype.ext e)
  union := by ext x; simp

/-- `x.top.most.disjoint.solution`. (a) If `[0,1]` is the union of at least two disjoint nonempty closed
sets `F i`, listed or not, then `E` is closed and not empty. (b) There is no such family with a finite or
countable index set. (c) With an index set that is not countable there is one, the sets with one point. -/
theorem disjoint :
    (∀ (ι : Type*) [Nontrivial ι] (F : ι → Set ℝ), Pieces F →
      IsClosed (border F) ∧ (border F).Nonempty) ∧
    (∀ (ι : Type*) [Countable ι] [Nontrivial ι] (F : ι → Set ℝ), ¬ Pieces F) ∧
    (Pieces (fun x : Icc (0:ℝ) 1 => ({(x:ℝ)} : Set ℝ)) ∧ Uncountable (Icc (0:ℝ) 1)) := by
  refine ⟨fun ι _ F h => ⟨border_closed F, border_nonempty h⟩, fun ι _ _ F h => no_list h, points, ?_⟩
  -- there are uncountably many, as there must be
  by_contra c
  have : Countable (Icc (0:ℝ) 1) := not_uncountable_iff.mp c
  have : Nontrivial (Icc (0:ℝ) 1) := ⟨0, 1, zero_ne_one⟩
  exact no_list points

end Arche.Lessons.Next.N4Most.Disjoint
