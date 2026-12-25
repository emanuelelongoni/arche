import Arche.Developments.SuperfluousPoint.Claim1
import Arche.Lessons.First.W4Topology.GluedTorus

set_option autoImplicit false

namespace Arche.Developments.SuperfluousPoint.Claim6

/-!
Certificate for the claim `m6` of `dev.top.built.quotient-map.the-superfluous-point`, the three
problems.

Every gluing is given as the smallest equivalence relation that contains the named pairs, and a
lemma says which points are equivalent. `GluedCircle.I` is `[0, 1]`, `GluedTorus.Q` the square, and
`GluedCircle.S1` the unit circle in the plane.
-/

open Set Function Filter Topology
open Arche.Lessons.First.W4Topology
open Arche.Lessons.First.W4Topology.GluedCircle (I S1 e e₀ glued quotient_of_compact)
open Arche.Lessons.First.W4Topology.GluedTorus (Q)

/-! ### A line with two zeros -/

/-- Two copies of the line, side by side, and each `x ≠ 0` of the first glued to the same number of
the second. -/
def twoLines : Setoid (ℝ ⊕ ℝ) :=
  Relation.EqvGen.setoid fun p q => ∃ x : ℝ, x ≠ 0 ∧ p = Sum.inl x ∧ q = Sum.inr x

/-- The number that a point of one of the two copies is. -/
def num : ℝ ⊕ ℝ → ℝ := Sum.elim id id

theorem twoLines_iff (p q : ℝ ⊕ ℝ) : twoLines p q ↔ p = q ∨ (num p = num q ∧ num p ≠ 0) := by
  constructor
  · intro h
    induction h with
    | rel _ _ h =>
      obtain ⟨x, hx, rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, hx⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨h, h'⟩
      exacts [Or.inl rfl, Or.inr ⟨h.symm, h ▸ h'⟩]
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with rfl | ⟨h, h'⟩
      · exact ih'
      · rcases ih' with rfl | ⟨k, -⟩
        exacts [Or.inr ⟨h, h'⟩, Or.inr ⟨h.trans k, h'⟩]
  · rintro (rfl | ⟨h, h'⟩)
    · exact twoLines.refl _
    · have key : ∀ x : ℝ, x ≠ 0 → twoLines (Sum.inl x) (Sum.inr x) :=
        fun x hx => .rel _ _ ⟨x, hx, rfl, rfl⟩
      rcases p with x | x <;> rcases q with y | y <;> obtain rfl : x = y := h
      exacts [twoLines.refl _, key x h', twoLines.symm (key x h'), twoLines.refl _]

/-- The space with two zeros. -/
abbrev TwoZeros : Type := Quotient twoLines

/-- The map from the first copy: a number goes to its class. -/
def first (x : ℝ) : TwoZeros := Quotient.mk _ (Sum.inl x)
/-- The map from the second copy: a number goes to its class. -/
def second (x : ℝ) : TwoZeros := Quotient.mk _ (Sum.inr x)

theorem first_eq_second {x : ℝ} : first x = second x ↔ x ≠ 0 := by
  rw [first, second, Quotient.eq]
  exact (twoLines_iff _ _).trans (by simp [num])

theorem continuous_first : Continuous first := continuous_quotient_mk'.comp continuous_inl
theorem continuous_second : Continuous second := continuous_quotient_mk'.comp continuous_inr

theorem injective_first : Injective first := fun x y h => by
  rcases (twoLines_iff _ _).1 (Quotient.exact h) with h | ⟨h, -⟩
  exacts [Sum.inl_injective h, h]

theorem injective_second : Injective second := fun x y h => by
  rcases (twoLines_iff _ _).1 (Quotient.exact h) with h | ⟨h, -⟩
  exacts [Sum.inr_injective h, h]

/-- Behind the classes of an open `U` of the first copy lie `U` and, in the second copy, `U` without
`0`. -/
theorem behind_first (U : Set ℝ) :
    first ⁻¹' (first '' U) = U ∧ second ⁻¹' (first '' U) = U ∩ {0}ᶜ := by
  refine ⟨preimage_image_eq U injective_first, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    rcases (twoLines_iff _ _).1 (Quotient.exact h) with h | ⟨h, h'⟩
    · exact absurd h (by simp)
    · obtain rfl : y = x := h
      exact ⟨hy, h'⟩
  · rintro ⟨hx, h⟩
    exact ⟨x, hx, first_eq_second.2 h⟩

theorem behind_second (U : Set ℝ) :
    first ⁻¹' (second '' U) = U ∩ {0}ᶜ ∧ second ⁻¹' (second '' U) = U := by
  refine ⟨?_, preimage_image_eq U injective_second⟩
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    rcases (twoLines_iff _ _).1 (Quotient.exact h) with h | ⟨h, h'⟩
    · exact absurd h (by simp)
    · obtain rfl : y = x := h
      exact ⟨hy, h'⟩
  · rintro ⟨hx, h⟩
    exact ⟨x, hx, (first_eq_second.2 h).symm⟩

/-- A set of classes is open if its parts in the two copies are. -/
theorem isOpen_two {V : Set TwoZeros} (h1 : IsOpen (first ⁻¹' V)) (h2 : IsOpen (second ⁻¹' V)) :
    IsOpen V := by
  change IsOpen (Quotient.mk twoLines ⁻¹' V)
  exact isOpen_sum_iff.2 ⟨h1, h2⟩

theorem openEmbedding_first : IsOpenEmbedding first :=
  .of_continuous_injective_isOpenMap continuous_first injective_first fun U hU => by
    refine isOpen_two ?_ ?_
    · rwa [(behind_first U).1]
    · rw [(behind_first U).2]
      exact hU.inter isOpen_compl_singleton

theorem openEmbedding_second : IsOpenEmbedding second :=
  .of_continuous_injective_isOpenMap continuous_second injective_second fun U hU => by
    refine isOpen_two ?_ ?_
    · rw [(behind_second U).1]
      exact hU.inter isOpen_compl_singleton
    · rwa [(behind_second U).2]

/-- The numbers `1, 1/2, 1/3, …` tend to `0`. -/
theorem tendsto_inv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_first : Tendsto (fun n : ℕ => first (1 / ((n : ℝ) + 1))) atTop (𝓝 (first 0)) :=
  (continuous_first.tendsto 0).comp tendsto_inv

theorem tendsto_second : Tendsto (fun n : ℕ => first (1 / ((n : ℝ) + 1))) atTop (𝓝 (second 0)) := by
  have h : (fun n : ℕ => first (1 / ((n : ℝ) + 1))) = fun n : ℕ => second (1 / ((n : ℝ) + 1)) :=
    funext fun n => first_eq_second.2 (by positivity)
  rw [h]
  exact (continuous_second.tendsto 0).comp tendsto_inv

/-! ### Shrinking a piece to a point -/

/-- All points of `A` are glued to one point, and nothing else. -/
def shrink (A : Set I) : Setoid I :=
  Relation.EqvGen.setoid fun t t' => t ∈ A ∧ t' ∈ A

theorem shrink_iff (A : Set I) (t t' : I) : shrink A t t' ↔ t = t' ∨ (t ∈ A ∧ t' ∈ A) := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact Or.inr h
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨h, h'⟩
      exacts [Or.inl rfl, Or.inr ⟨h', h⟩]
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with rfl | ⟨h, h'⟩
      · exact ih'
      · rcases ih' with rfl | ⟨-, k⟩
        exacts [Or.inr ⟨h, h'⟩, Or.inr ⟨h, k⟩]
  · rintro (rfl | h)
    exacts [(shrink A).refl _, .rel _ _ h]

/-- The numbers from `1/3` to `2/3`. -/
def closedThird : Set I := {t | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3}
/-- The numbers strictly between `1/3` and `2/3`. -/
def openThird : Set I := {t | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3}

/-- The function of the solution: it stands still between `1/3` and `2/3`. -/
noncomputable def still (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then t else if t ≤ 2 / 3 then 1 / 3 else t - 1 / 3

theorem still_eq (t : ℝ) : still t = min t (1 / 3) + max t (2 / 3) - 2 / 3 := by
  unfold still
  split_ifs with h h'
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_right h']; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem continuous_still : Continuous still := by
  rw [show still = _ from funext still_eq]
  fun_prop

/-- The function of the solution, as a map from `[0, 1]` to `[0, 2/3]`. -/
noncomputable def still' (t : I) : Icc (0 : ℝ) (2 / 3) :=
  ⟨still t, by
    obtain ⟨t, h0, h1⟩ := t
    unfold still
    split_ifs with h h' <;> constructor <;> simp only at * <;> linarith⟩

theorem surjective_still' : Surjective still' := by
  rintro ⟨y, h0, h1⟩
  by_cases h : y ≤ 1 / 3
  · refine ⟨⟨y, h0, by linarith⟩, Subtype.ext ?_⟩
    exact ite_eq_left h
  · refine ⟨⟨y + 1 / 3, by linarith, by linarith⟩, Subtype.ext ?_⟩
    have h1 : ¬ y + 1 / 3 ≤ 1 / 3 := by linarith
    have h2 : ¬ y + 1 / 3 ≤ 2 / 3 := by linarith
    change still (y + 1 / 3) = y
    rw [still, ite_eq_right h1, ite_eq_right h2]
    ring

theorem still_iff (t t' : I) : shrink closedThird t t' ↔ still' t = still' t' := by
  rw [shrink_iff, Subtype.ext_iff, Subtype.ext_iff]
  change _ ∨ ((_ ∧ _) ∧ (_ ∧ _)) ↔ still t = still t'
  unfold still
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, h3, h4⟩)
    · rw [h]
    · split_ifs <;> linarith
  · intro h
    by_cases ht : (t : ℝ) = t'
    · exact Or.inl ht
    · right
      split_ifs at h <;> first
        | exact absurd h ht
        | exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        | exact absurd (by linarith) ht

/-- The closed piece shrunk to a point: the glued space is `[0, 2/3]`. -/
theorem shrink_closed :
    ∃ h : Quotient (shrink closedThird) ≃ₜ Icc (0 : ℝ) (2 / 3),
      ∀ t : I, (h (Quotient.mk _ t) : ℝ) = still t := by
  obtain ⟨h, hh⟩ := glued (quotient_of_compact
    ((continuous_still.comp continuous_subtypeVal).subtype_mk _) surjective_still')
    (shrink closedThird) still_iff
  exact ⟨h, fun t => congrArg Subtype.val (hh t)⟩

/-- The number `1/3` of the interval. -/
noncomputable def third : I := ⟨1 / 3, by norm_num, by norm_num⟩
/-- The number `1/2` of the interval; its class is the point `m`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem half_mem : half ∈ openThird := by constructor <;> norm_num [half]

/-- Behind `m` lies the open interval. -/
theorem behind_m : Quotient.mk (shrink openThird) ⁻¹' {Quotient.mk _ half} = openThird := by
  ext t
  change Quotient.mk _ t = Quotient.mk _ half ↔ _
  rw [Quotient.eq]
  refine (shrink_iff _ _ _).trans ⟨?_, fun h => Or.inr ⟨h, half_mem⟩⟩
  rintro (rfl | h)
  exacts [half_mem, h.1]

theorem isOpen_m : IsOpen {Quotient.mk (shrink openThird) half} := by
  change IsOpen (Quotient.mk (shrink openThird) ⁻¹' {Quotient.mk _ half})
  rw [behind_m]
  have h1 : IsOpen {t : I | 1 / 3 < (t : ℝ)} := isOpen_lt continuous_const continuous_subtypeVal
  have h2 : IsOpen {t : I | (t : ℝ) < 2 / 3} := isOpen_lt continuous_subtypeVal continuous_const
  exact h1.inter h2

/-- An open set that contains the class of `1/3` contains `m`. -/
theorem m_mem {V : Set (Quotient (shrink openThird))} (hV : IsOpen V)
    (h : Quotient.mk (shrink openThird) third ∈ V) : Quotient.mk (shrink openThird) half ∈ V := by
  have hb : IsOpen (Quotient.mk (shrink openThird) ⁻¹' V) := hV.preimage continuous_quotient_mk'
  obtain ⟨r, hr, hn⟩ := Metric.isOpen_iff.1 hb third h
  have h1 : 0 < min r (1 / 3) := lt_min hr (by norm_num)
  have h2 := min_le_left r (1 / 3)
  have h3 := min_le_right r (1 / 3)
  let t : I := ⟨1 / 3 + min r (1 / 3) / 2, by linarith, by linarith⟩
  have ht : t ∈ openThird :=
    ⟨show (1 : ℝ) / 3 < 1 / 3 + min r (1 / 3) / 2 by linarith,
      show (1 : ℝ) / 3 + min r (1 / 3) / 2 < 2 / 3 by linarith⟩
  have htV : Quotient.mk (shrink openThird) t ∈ V := hn (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |1 / 3 + min r (1 / 3) / 2 - 1 / 3| < r
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith)
  rwa [show Quotient.mk (shrink openThird) half = Quotient.mk _ t from
    Quotient.sound ((shrink_iff _ _ _).2 (Or.inr ⟨half_mem, ht⟩))]

theorem third_ne_m : Quotient.mk (shrink openThird) third ≠ Quotient.mk _ half := by
  intro h
  have : third ∈ Quotient.mk (shrink openThird) ⁻¹' {Quotient.mk _ half} := h
  rw [behind_m] at this
  exact lt_irrefl _ this.1

theorem not_hausdorff : ¬ T2Space (Quotient (shrink openThird)) := by
  intro h
  obtain ⟨U, V, hU, hV, h3, hm, hd⟩ := t2_separation third_ne_m
  exact disjoint_left.1 hd (m_mem hU h3) hm

/-! ### A part of a glued space -/

/-- Let `E` be a closed part of a compact space `X` that contains with a point all points that are
glued to it. If a continuous map from `E` onto a Hausdorff space `Z` takes the same value exactly at
glued points, then the classes of the points of `E`, as a part of the glued space, are homeomorphic
to `Z`. This is the argument of the solution of the problem on the Möbius band. -/
theorem part_homeo {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace X]
    [T2Space Z] (s : Setoid X) {E : Set X} (hE : IsClosed E)
    (sat : ∀ x ∈ E, ∀ y, s x y → y ∈ E) (f : E → Z) (hf : Continuous f) (hs : Surjective f)
    (hk : ∀ a b : E, s a b ↔ f a = f b) : Nonempty (Quotient.mk s '' E ≃ₜ Z) := by
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE.isCompact
  let π : E → Quotient.mk s '' E := fun a => ⟨Quotient.mk s a, a, a.2, rfl⟩
  have hc : Continuous π := (continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk _
  have hπ : Surjective π := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have qπ : IsQuotientMap π := by
    refine isQuotientMap_iff_isClosed.2 ⟨hπ, fun C => ⟨fun h => h.preimage hc, fun h => ?_⟩⟩
    -- the points of `X` behind `C` are those behind it in `E`
    have h1 : IsClosed (Quotient.mk s ⁻¹' (Subtype.val '' C)) := by
      have : Quotient.mk s ⁻¹' (Subtype.val '' C) = Subtype.val '' (π ⁻¹' C) := by
        ext x
        constructor
        · rintro ⟨⟨_, y, hy, rfl⟩, hC, h⟩
          have hx : x ∈ E := sat y hy x (Quotient.exact h)
          refine ⟨⟨x, hx⟩, ?_, rfl⟩
          rwa [mem_preimage, show π ⟨x, hx⟩ = ⟨Quotient.mk s y, y, hy, rfl⟩ from
            Subtype.ext h.symm]
        · rintro ⟨a, ha, rfl⟩
          exact ⟨π a, ha, rfl⟩
      rw [this]
      exact hE.isClosedMap_subtypeVal _ h
    have h2 : IsClosed (Subtype.val '' C) := by
      rw [← isOpen_compl_iff] at h1 ⊢
      exact h1
    have := h2.preimage (continuous_subtypeVal (p := (· ∈ Quotient.mk s '' E)))
    rwa [preimage_image_eq _ Subtype.val_injective] at this
  obtain ⟨h₁, -⟩ := glued qπ (Setoid.comap Subtype.val s) fun a b =>
    ⟨fun h => Subtype.ext (Quotient.sound h),
      fun h => Quotient.exact (s := s) (Subtype.ext_iff.1 h)⟩
  obtain ⟨h₂, -⟩ := glued (quotient_of_compact hf hs) (Setoid.comap Subtype.val s) hk
  exact ⟨h₁.symm.trans h₂⟩

/-- The classes of a closed part that contains with a point all points glued to it form a closed
set. -/
theorem part_closed {X : Type*} [TopologicalSpace X] (s : Setoid X) {E : Set X} (hE : IsClosed E)
    (sat : ∀ x ∈ E, ∀ y, s x y → y ∈ E) : IsClosed (Quotient.mk s '' E) := by
  have : Quotient.mk s ⁻¹' (Quotient.mk s '' E) = E := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => sat y hy x (Quotient.exact h), fun h => ⟨x, h, rfl⟩⟩
  rw [← isOpen_compl_iff]
  change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' E)ᶜ)
  rw [preimage_compl, this]
  exact hE.isOpen_compl

/-! ### The Möbius band and the tube -/

/-- The square with each `(0, y)` glued to `(1, 1 - y)`: the Möbius band is `Quotient moebius`. -/
def moebius : Setoid Q :=
  Relation.EqvGen.setoid fun p q => ∃ y : I, p = (0, y) ∧ q = (1, unitInterval.symm y)

/-- The square with each `(0, y)` glued to `(1, y)`. -/
def tube : Setoid Q :=
  Relation.EqvGen.setoid fun p q => ∃ y : I, p = (0, y) ∧ q = (1, y)

theorem moebius_iff (p q : Q) : moebius p q ↔ p = q ∨
    (((p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) ∧ q.2 = unitInterval.symm p.2) := by
  constructor
  · intro h
    induction h with
    | rel _ _ h =>
      obtain ⟨y, rfl, rfl⟩ := h
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by tauto, by rw [h', unitInterval.symm_symm]⟩
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | ⟨h, h'⟩
      · exact ih'
      · rcases ih' with rfl | ⟨k, k'⟩
        · exact Or.inr ⟨h, h'⟩
        · left
          rw [h', unitInterval.symm_symm] at k'
          have h01 : (0 : I) ≠ 1 := zero_ne_one
          refine Prod.ext ?_ k'.symm
          rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases k with ⟨c, d⟩ | ⟨c, d⟩
          exacts [absurd (c.symm.trans b) h01, a.trans d.symm, a.trans d.symm,
            absurd (b.symm.trans c) h01]
  · rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    rintro (h | ⟨⟨h, h'⟩ | ⟨h, h'⟩, k⟩)
    · rw [h]
    · simp only at h h' k
      subst h h' k
      exact .rel _ _ ⟨y, rfl, rfl⟩
    · simp only at h h' k
      subst h h' k
      exact moebius.symm (.rel _ _ ⟨_, rfl, by rw [unitInterval.symm_symm]⟩)

theorem tube_iff (p q : Q) : tube p q ↔ e₀ p.1 = e₀ q.1 ∧ p.2 = q.2 := by
  constructor
  · intro h
    induction h with
    | rel _ _ h =>
      obtain ⟨y, rfl, rfl⟩ := h
      exact ⟨(GluedCircle.e₀_eq_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
    | refl _ => exact ⟨rfl, rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  · rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    rintro ⟨h, k⟩
    obtain rfl : y = y' := k
    rcases (GluedCircle.e₀_eq_iff _ _).1 h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only at h
    · rw [h]
    · simp only at h'
      subst h h'
      exact .rel _ _ ⟨y, rfl, rfl⟩
    · simp only at h'
      subst h h'
      exact tube.symm (.rel _ _ ⟨y, rfl, rfl⟩)

/-- The lower and the upper side of the square. -/
def sides : Set Q := {p | p.2 = 0 ∨ p.2 = 1}
/-- The side at the height `c`. -/
def side (c : I) : Set Q := {p | p.2 = c}

theorem isClosed_side (c : I) : IsClosed (side c) := isClosed_eq continuous_snd continuous_const

theorem sides_eq : sides = side 0 ∪ side 1 := rfl

theorem isClosed_sides : IsClosed sides := (isClosed_side 0).union (isClosed_side 1)

/-- The map of the solution: `(x, 0) ↦ e(x/2)` and `(x, 1) ↦ e((1 + x)/2)`. -/
noncomputable def around (p : sides) : S1 := e (((p.1.1 : ℝ) + (p.1.2 : ℝ)) / 2)

theorem continuous_around : Continuous around :=
  GluedCircle.continuous_e.comp (by fun_prop)

theorem surjective_around : Surjective around := by
  intro z
  obtain ⟨⟨t, h0, h1⟩, rfl⟩ := GluedCircle.surjective_e₀ z
  by_cases h : t ≤ 1 / 2
  · refine ⟨⟨(⟨2 * t, by linarith, by linarith⟩, 0), Or.inl rfl⟩, ?_⟩
    change e ((2 * t + ((0 : I) : ℝ)) / 2) = e t
    congr 1
    simp
  · refine ⟨⟨(⟨2 * t - 1, by linarith, by linarith⟩, 1), Or.inr rfl⟩, ?_⟩
    change e ((2 * t - 1 + ((1 : I) : ℝ)) / 2) = e t
    congr 1
    simp

theorem around_iff (a b : sides) : moebius a b ↔ around a = around b := by
  obtain ⟨⟨⟨x, x0, x1⟩, y⟩, hy⟩ := a
  obtain ⟨⟨⟨x', x0', x1'⟩, y'⟩, hy'⟩ := b
  rw [moebius_iff, around, around, GluedCircle.e_eq_iff]
  simp only [Prod.ext_iff, Subtype.ext_iff, unitInterval.coe_symm_eq, Icc.coe_zero, Icc.coe_one]
  have h1 : (y : ℝ) = 0 ∨ (y : ℝ) = 1 := hy.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have h2 : (y' : ℝ) = 0 ∨ (y' : ℝ) = 1 := hy'.imp (congrArg Subtype.val) (congrArg Subtype.val)
  generalize (y : ℝ) = u at *
  generalize (y' : ℝ) = v at *
  constructor
  · rintro (⟨h, h'⟩ | ⟨⟨h, h'⟩ | ⟨h, h'⟩, k⟩)
    · exact ⟨0, by rw [h, h']; simp⟩
    · rcases h1 with rfl | rfl
      · exact ⟨-1, by rw [k, h, h']; norm_num⟩
      · exact ⟨0, by rw [k, h, h']; norm_num⟩
    · rcases h1 with rfl | rfl
      · exact ⟨0, by rw [k, h, h']; norm_num⟩
      · exact ⟨1, by rw [k, h, h']; norm_num⟩
  · rintro ⟨n, hn⟩
    have hu : 0 ≤ u ∧ u ≤ 1 := by rcases h1 with rfl | rfl <;> norm_num
    have hv : 0 ≤ v ∧ v ≤ 1 := by rcases h2 with rfl | rfl <;> norm_num
    have hlo : (-1 : ℤ) ≤ n := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ n)
    have hhi : n ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> interval_cases n <;>
      push_cast at hn <;> first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨Or.inl ⟨by linarith, by linarith⟩, by norm_num⟩
        | exact Or.inr ⟨Or.inr ⟨by linarith, by linarith⟩, by norm_num⟩

theorem sides_saturated (p : Q) (hp : p ∈ sides) (q : Q) (h : moebius p q) : q ∈ sides := by
  rcases (moebius_iff p q).1 h with rfl | ⟨-, h⟩
  · exact hp
  · rcases hp with hp | hp <;> rw [hp] at h
    · exact Or.inr (h.trans unitInterval.symm_zero)
    · exact Or.inl (h.trans unitInterval.symm_one)

/-- The edge of the Möbius band is a circle. -/
theorem moebius_edge : Nonempty (Quotient.mk moebius '' sides ≃ₜ S1) :=
  part_homeo moebius isClosed_sides sides_saturated around continuous_around surjective_around
    around_iff

theorem side_saturated (c : I) (p : Q) (hp : p ∈ side c) (q : Q) (h : tube p q) : q ∈ side c :=
  ((tube_iff p q).1 h).2.symm.trans hp

/-- In the tube each of the two sides closes to a circle by itself. -/
theorem tube_side (c : I) : Nonempty (Quotient.mk tube '' side c ≃ₜ S1) := by
  refine part_homeo tube (isClosed_side c) (side_saturated c) (fun a => e₀ a.1.1)
    (GluedCircle.continuous_e₀.comp (continuous_fst.comp continuous_subtypeVal)) (fun z => ?_)
    fun a b => (tube_iff a b).trans (and_iff_left (a.2.trans b.2.symm))
  obtain ⟨t, ht⟩ := GluedCircle.surjective_e₀ z
  exact ⟨⟨(t, c), rfl⟩, ht⟩

theorem tube_disjoint : Disjoint (Quotient.mk tube '' side 0) (Quotient.mk tube '' side 1) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have := ((tube_iff q p).1 (Quotient.exact h)).2
  exact zero_ne_one (hp.symm.trans (this.symm.trans hq))

/-- Two disjoint closed sets are both open and closed in their union. -/
theorem clopen_in_union {Y : Type*} [TopologicalSpace Y] {A B E : Set Y} (hA : IsClosed A)
    (hB : IsClosed B) (hE : E = A ∪ B) (hd : Disjoint A B) :
    IsClopen (Subtype.val ⁻¹' A : Set E) := by
  refine ⟨hA.preimage continuous_subtypeVal, ?_⟩
  have : (Subtype.val ⁻¹' A : Set E) = (Subtype.val ⁻¹' B)ᶜ := by
    ext ⟨y, hy⟩
    subst hE
    exact ⟨fun h h' => disjoint_left.1 hd h h', fun h => hy.resolve_right h⟩
  rw [this]
  exact (hB.preimage continuous_subtypeVal).isOpen_compl

/-- `m6`. -/
theorem certificate :
    -- (1) the line with two zeros: which points are glued
    ((∀ p q : ℝ ⊕ ℝ, Quotient.mk twoLines p = Quotient.mk twoLines q ↔
        p = q ∨ ∃ x : ℝ, x ≠ 0 ∧
          ((p = Sum.inl x ∧ q = Sum.inr x) ∨ (p = Sum.inr x ∧ q = Sum.inl x))) ∧
      first 0 ≠ second 0 ∧
      -- `1, 1/2, 1/3, …` converges to both zeros
      Tendsto (fun n : ℕ => first (1 / ((n : ℝ) + 1))) atTop (𝓝 (first 0)) ∧
      Tendsto (fun n : ℕ => first (1 / ((n : ℝ) + 1))) atTop (𝓝 (second 0)) ∧
      -- open sets around the two zeros have a common point
      (∀ U V : Set TwoZeros, IsOpen U → IsOpen V → first 0 ∈ U → second 0 ∈ V →
        (U ∩ V).Nonempty) ∧
      -- around each point the space looks like the line
      ∀ c : TwoZeros, ∃ V : Set TwoZeros, IsOpen V ∧ c ∈ V ∧ Nonempty (V ≃ₜ ℝ)) ∧
    -- (2) all points of `[1/3, 2/3]` glued: the interval `[0, 2/3]`, and so `[0, 1]`
    ((∀ t t' : I, Quotient.mk (shrink closedThird) t = Quotient.mk _ t' ↔
        t = t' ∨ (t ∈ closedThird ∧ t' ∈ closedThird)) ∧
      (∃ h : Quotient (shrink closedThird) ≃ₜ Icc (0 : ℝ) (2 / 3),
        ∀ t : I, (h (Quotient.mk _ t) : ℝ) = still t) ∧
      Nonempty (Quotient (shrink closedThird) ≃ₜ I)) ∧
    -- all points of `(1/3, 2/3)` glued to the point `m`, the class of `1/2`
    ((∀ t t' : I, Quotient.mk (shrink openThird) t = Quotient.mk _ t' ↔
        t = t' ∨ (t ∈ openThird ∧ t' ∈ openThird)) ∧
      Quotient.mk (shrink openThird) ⁻¹' {Quotient.mk _ half} = openThird ∧
      Quotient.mk (shrink openThird) third ≠ Quotient.mk _ half ∧
      (∀ V : Set (Quotient (shrink openThird)), IsOpen V → Quotient.mk _ third ∈ V →
        Quotient.mk _ half ∈ V) ∧
      IsOpen {Quotient.mk (shrink openThird) half} ∧
      ¬ T2Space (Quotient (shrink openThird)) ∧
      ∀ (Y : Type*) [MetricSpace Y], IsEmpty (Quotient (shrink openThird) ≃ₜ Y)) ∧
    -- (3) the edge of the Möbius band is one circle
    ((∀ p q : Q, Quotient.mk moebius p = Quotient.mk moebius q ↔ p = q ∨
        (((p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) ∧ (q.2 : ℝ) = 1 - p.2)) ∧
      Nonempty (Quotient.mk moebius '' {p | p.2 = 0 ∨ p.2 = 1} ≃ₜ S1)) ∧
    -- without the turn it is two circles without a common point
    ((∀ p q : Q, Quotient.mk tube p = Quotient.mk tube q ↔ p = q ∨
        (((p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) ∧ q.2 = p.2)) ∧
      ∃ A B : Set (Quotient tube),
        A = Quotient.mk tube '' {p | p.2 = 0} ∧ B = Quotient.mk tube '' {p | p.2 = 1} ∧
        Quotient.mk tube '' {p | p.2 = 0 ∨ p.2 = 1} = A ∪ B ∧ Disjoint A B ∧
        IsClopen (Subtype.val ⁻¹' A : Set (Quotient.mk tube '' {p | p.2 = 0 ∨ p.2 = 1})) ∧
        IsClopen (Subtype.val ⁻¹' B : Set (Quotient.mk tube '' {p | p.2 = 0 ∨ p.2 = 1})) ∧
        Nonempty (A ≃ₜ S1) ∧ Nonempty (B ≃ₜ S1)) := by
  have hU : Quotient.mk tube '' {p | p.2 = 0 ∨ p.2 = 1} =
      Quotient.mk tube '' side 0 ∪ Quotient.mk tube '' side 1 := image_union _ (side 0) (side 1)
  have hcl := fun c => part_closed tube (isClosed_side c) (side_saturated c)
  refine ⟨⟨fun p q => ?_, fun h => first_eq_second.1 h rfl, tendsto_first, tendsto_second,
      fun U V hU hV h1 h2 => ?_, fun c => ?_⟩,
    ⟨fun t t' => Quotient.eq.trans (shrink_iff _ t t'), shrink_closed, ?_⟩,
    ⟨fun t t' => Quotient.eq.trans (shrink_iff _ t t'), behind_m, third_ne_m,
      fun V hV h => m_mem hV h, isOpen_m, not_hausdorff, fun Y _ => ⟨fun h => not_hausdorff h.symm.t2Space⟩⟩,
    ⟨fun p q => ?_, moebius_edge⟩,
    ⟨fun p q => ?_, _, _, rfl, rfl, hU, tube_disjoint,
      clopen_in_union (hcl 0) (hcl 1) hU tube_disjoint,
      clopen_in_union (hcl 1) (hcl 0) (hU.trans (union_comm _ _)) tube_disjoint.symm,
      tube_side 0, tube_side 1⟩⟩
  · refine Quotient.eq.trans ((twoLines_iff p q).trans (or_congr_right' fun hne => ?_))
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨num p, h', ?_⟩
      rcases p with x | x <;> rcases q with y | y <;> obtain rfl : x = y := h
      exacts [absurd rfl hne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hne]
    · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨rfl, hx⟩
  · obtain ⟨n, h, h'⟩ := ((tendsto_first.eventually (hU.mem_nhds h1)).and
      (tendsto_second.eventually (hV.mem_nhds h2))).exists
    exact ⟨_, h, h'⟩
  · obtain ⟨x | x, rfl⟩ := Quotient.exists_rep c
    · exact ⟨range first, openEmbedding_first.isOpen_range, ⟨x, rfl⟩,
        ⟨openEmbedding_first.isEmbedding.toHomeomorph.symm⟩⟩
    · exact ⟨range second, openEmbedding_second.isOpen_range, ⟨x, rfl⟩,
        ⟨openEmbedding_second.isEmbedding.toHomeomorph.symm⟩⟩
  · obtain ⟨h, -⟩ := shrink_closed
    exact ⟨h.trans (iccHomeoI 0 (2 / 3) (by norm_num))⟩
  · refine Quotient.eq.trans ((moebius_iff p q).trans ?_)
    rw [Subtype.ext_iff (a1 := q.2), unitInterval.coe_symm_eq]
  · refine Quotient.eq.trans ((tube_iff p q).trans ?_)
    rw [GluedCircle.e₀_eq_iff, Prod.ext_iff, eq_comm (a := q.2)]
    tauto

end Arche.Developments.SuperfluousPoint.Claim6
