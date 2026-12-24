import Arche.Lessons.Metrisation.Irrationals
import Mathlib.Topology.Separation.CompletelyRegular

/-! The square of the line with half-open intervals is not normal. Mathlib's own file on this line
is not used. -/

namespace Arche.Lessons.Metrisation.Sorgenfrey
open Set Filter Topology

/-- The line with one-sided neighbourhoods. -/
def S : Type := ℝ

/-- The number that belongs to a point. -/
def val (x : S) : ℝ := x

/-- The interval `[a,b)` as a subset of `S`. -/
def ico (a b : ℝ) : Set S := {x | a ≤ val x ∧ val x < b}

lemma left_mem {x : S} {b : ℝ} (h : val x < b) : x ∈ ico (val x) b := ⟨le_rfl, h⟩

/-- A set is open if with every point `x` it contains some `[x,y)`. -/
instance : TopologicalSpace S where
  IsOpen U := ∀ x ∈ U, ∃ y, val x < y ∧ ico (val x) y ⊆ U
  isOpen_univ x _ := ⟨val x + 1, lt_add_one _, subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨y, hy, h⟩ := hU x hx.1
    obtain ⟨z, hz, h'⟩ := hV x hx.2
    exact ⟨min y z, lt_min hy hz, fun t ht =>
      ⟨h ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, h' ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩⟩
  isOpen_sUnion F hF x hx := by
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨y, hy, h⟩ := hF U hU x hxU
    exact ⟨y, hy, h.trans (subset_sUnion_of_mem hU)⟩

lemma isOpen_iff {U : Set S} : IsOpen U ↔ ∀ x ∈ U, ∃ y, val x < y ∧ ico (val x) y ⊆ U := Iff.rfl

lemma isOpen_ico (a b : ℝ) : IsOpen (ico a b) :=
  fun _ hx => ⟨b, hx.2, fun _ ht => ⟨hx.1.trans ht.1, ht.2⟩⟩

/-- The intervals `[a,b)` with `a < b` are a basis. -/
theorem basis : TopologicalSpace.IsTopologicalBasis {U : Set S | ∃ a b, a < b ∧ U = ico a b} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU => ?_
  · rintro _ ⟨a, b, -, rfl⟩
    exact isOpen_ico a b
  · obtain ⟨y, hy, h⟩ := hU x hx
    exact ⟨_, ⟨val x, y, hy, rfl⟩, left_mem hy, h⟩

/-- Every usual open set is open in `S`. -/
theorem val_continuous : Continuous val := by
  refine continuous_def.mpr fun U hU x hx => ?_
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hU _ hx
  refine ⟨val x + ε, lt_add_of_pos_right _ hε, fun t ht => h ?_⟩
  change val t ∈ Metric.ball (val x) ε
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

lemma val_injective : Function.Injective val := fun _ _ h => h

instance : T2Space S := T2Space.of_injective_continuous val_injective val_continuous

/-- `S` is normal. -/
instance normal : NormalSpace S where
  normal A B hA hB hd := by
    have away {A B : Set S} (hB : IsClosed B) (hd : Disjoint A B) :
        ∀ a ∈ A, ∃ a', val a < a' ∧ ico (val a) a' ⊆ Bᶜ := fun a ha =>
      hB.isOpen_compl a (disjoint_left.mp hd ha)
    choose! p hp hpB using away hB hd
    choose! q hq hqA using away hA hd.symm
    refine ⟨⋃ a ∈ A, ico (val a) (p a), ⋃ b ∈ B, ico (val b) (q b),
      isOpen_biUnion fun _ _ => isOpen_ico _ _, isOpen_biUnion fun _ _ => isOpen_ico _ _,
      fun a ha => mem_iUnion₂.mpr ⟨a, ha, left_mem (hp a ha)⟩,
      fun b hb => mem_iUnion₂.mpr ⟨b, hb, left_mem (hq b hb)⟩, disjoint_left.mpr fun t h1 h2 => ?_⟩
    obtain ⟨a, ha, h1⟩ := mem_iUnion₂.mp h1
    obtain ⟨b, hb, h2⟩ := mem_iUnion₂.mp h2
    -- `a ≤ b` gives `b ∈ [a,a')`, and `b ≤ a` gives `a ∈ [b,b')`
    rcases le_total (val a) (val b) with h | h
    · exact hpB a ha ⟨h, h2.1.trans_lt h1.2⟩ hb
    · exact hqA b hb ⟨h, h1.1.trans_lt h2.2⟩ ha

/-- The product `[x,x+r) × [y,y+r)`. -/
def rect (x y r : ℝ) : Set (S × S) := ico x (x + r) ×ˢ ico y (y + r)

lemma isOpen_rect (x y r : ℝ) : IsOpen (rect x y r) := (isOpen_ico _ _).prod (isOpen_ico _ _)

lemma rect_mono (x y : ℝ) {r s : ℝ} (h : r ≤ s) : rect x y r ⊆ rect x y s :=
  fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_le (by linarith)⟩, ⟨hp.2.1, hp.2.2.trans_le (by linarith)⟩⟩

lemma exists_rect {U : Set (S × S)} (hU : IsOpen U) {p : S × S} (hp : p ∈ U) :
    ∃ n : ℕ, rect (val p.1) (val p.2) (1/((n:ℝ)+1)) ⊆ U := by
  obtain ⟨u, v, hu, hv, h1, h2, sub⟩ := isOpen_prod_iff.mp hU p.1 p.2 hp
  obtain ⟨a, ha, ha'⟩ := hu _ h1
  obtain ⟨b, hb, hb'⟩ := hv _ h2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  obtain ⟨n1, n2⟩ := lt_min_iff.mp hn
  exact ⟨n, fun q hq => sub ⟨ha' ⟨hq.1.1, by linarith [hq.1.2]⟩, hb' ⟨hq.2.1, by linarith [hq.2.2]⟩⟩⟩

/-- The point `(x,-x)`. -/
def diag (x : ℝ) : S × S := (x, (-x : ℝ))

/-- The set `D` of the points `(x,-x)`. -/
def D : Set (S × S) := range diag

theorem D_closed : IsClosed D := by
  have e : D = {p | val p.1 + val p.2 = 0} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨x, h⟩
      rw [← h]
      exact add_neg_cancel x
    · intro h
      exact ⟨a, Prod.ext rfl (show -(val a) = val b by
        have : val a + val b = 0 := h
        linarith)⟩
  rw [e]
  exact isClosed_eq ((val_continuous.comp continuous_fst).add (val_continuous.comp continuous_snd))
    continuous_const

/-- The set `[x,x+1) × [-x,-x+1)` meets `D` only in `(x,-x)`. -/
theorem rect_inter (x : ℝ) : rect x (-x) 1 ∩ D = {diag x} := by
  ext p
  constructor
  · rintro ⟨h, y, rfl⟩
    have h1 : x ≤ y := h.1.1
    have h2 : -x ≤ -y := h.2.1
    rw [show y = x by linarith]; rfl
  · rintro rfl
    refine ⟨⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩, x, rfl⟩
    · change x < x + 1; linarith
    · change -x < -x + 1; linarith

/-- Every subset of `D` is closed in `S × S`. -/
theorem subset_closed {A : Set (S × S)} (hA : A ⊆ D) : IsClosed A := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun p hp => ?_)
  by_cases hD : p ∈ D
  · obtain ⟨x, rfl⟩ := hD
    have hx : diag x ∈ rect x (-x) 1 ∩ D := rect_inter x ▸ rfl
    refine ⟨_, fun q hq hqA => hp ?_, isOpen_rect x (-x) 1, hx.1⟩
    have : q ∈ rect x (-x) 1 ∩ D := ⟨hq, hA hqA⟩
    rw [rect_inter] at this
    exact (show q = diag x from this) ▸ hqA
  · exact ⟨Dᶜ, compl_subset_compl.mpr hA, D_closed.isOpen_compl, hD⟩

/-- The rational and the irrational points of `D` cannot be separated. -/
theorem not_separated {U V : Set (S × S)} (hU : IsOpen U) (hV : IsOpen V)
    (hA : diag '' range ((↑) : ℚ → ℝ) ⊆ U) (hB : diag '' (range ((↑) : ℚ → ℝ))ᶜ ⊆ V) :
    ¬ Disjoint U V := by
  intro hd
  let E (n : ℕ) : Set ℝ := {x | x ∉ range ((↑) : ℚ → ℝ) ∧ rect x (-x) (1/((n:ℝ)+1)) ⊆ V}
  have cov : ∀ x ∉ range ((↑) : ℚ → ℝ), ∃ n, x ∈ closure (E n) := fun x hx => by
    obtain ⟨n, hn⟩ := exists_rect hV (hB (mem_image_of_mem diag hx))
    exact ⟨n, subset_closure ⟨hx, hn⟩⟩
  obtain ⟨n, z, ρ, hρ, sub⟩ := Irrationals.baire_rat (fun n => isClosed_closure (s := E n)) cov
  -- a rational number inside the interval
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (lt_add_of_pos_right z hρ)
  have hr : (r:ℝ) ∈ closure (E n) :=
    sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨m, hm⟩ := exists_rect hU (hA (mem_image_of_mem diag (mem_range_self r)))
  obtain ⟨x, hx, near⟩ := Metric.mem_closure_iff.mp hr (min (1/((m:ℝ)+1)) (1/((n:ℝ)+1)))
    (lt_min (by positivity) (by positivity))
  rw [Real.dist_eq] at near
  obtain ⟨d1, d2⟩ := lt_min_iff.mp near
  rw [abs_lt] at d1 d2
  have pm : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
  have pn : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  -- the point `(max(x,r), max(-x,-r))` lies in both products
  let P : S × S := ((max x r : ℝ), (max (-x) (-r) : ℝ))
  have hPV : P ∈ rect x (-x) (1/((n:ℝ)+1)) := by
    refine ⟨⟨le_max_left _ _, max_lt ?_ ?_⟩, ⟨le_max_left _ _, max_lt ?_ ?_⟩⟩ <;> linarith
  have hPU : P ∈ rect r (-r) (1/((m:ℝ)+1)) := by
    refine ⟨⟨le_max_right _ _, max_lt ?_ ?_⟩, ⟨le_max_right _ _, max_lt ?_ ?_⟩⟩ <;> linarith
  exact disjoint_left.mp hd (hm hPU) (hx.2 hPV)

/-- `S × S` is not normal. -/
theorem product_not_normal : ¬ NormalSpace (S × S) := fun h => by
  have inj : Function.Injective diag := fun x y e => congrArg Prod.fst e
  obtain ⟨U, V, hU, hV, hA, hB, hd⟩ := h.normal _ _
    (subset_closed (image_subset_range diag (range ((↑) : ℚ → ℝ))))
    (subset_closed (image_subset_range diag (range ((↑) : ℚ → ℝ))ᶜ))
    ((disjoint_image_iff inj).mpr disjoint_compl_right)
  exact not_separated hU hV hA hB hd

/-- top.metrisation.false-product.witness. The claim is false, `S` and `S × S` are the example, and
the two facts under "What is true". -/
theorem falseProduct :
    (TopologicalSpace.IsTopologicalBasis {U : Set S | ∃ a b, a < b ∧ U = ico a b} ∧
      T1Space S ∧ T2Space S ∧ NormalSpace S ∧ ¬ NormalSpace (S × S)) ∧
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], NormalSpace X → T1Space X →
      NormalSpace Y → T1Space Y → NormalSpace (X × Y)) ∧
    (CompletelyRegularSpace S ∧ CompletelyRegularSpace (S × S)) ∧
    ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
      [CompactSpace Y] [T2Space Y], CompactSpace (X × Y) ∧ NormalSpace (X × Y) :=
  ⟨⟨basis, inferInstance, inferInstance, normal, product_not_normal⟩,
    fun h => product_not_normal (h S S normal inferInstance normal inferInstance),
    ⟨inferInstance, inferInstance⟩, fun _ _ => ⟨inferInstance, inferInstance⟩⟩

end Arche.Lessons.Metrisation.Sorgenfrey
