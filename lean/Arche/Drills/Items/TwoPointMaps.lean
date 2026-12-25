import Arche.Developments.TwoPointMaps.Claim1
import Arche.Developments.TwoPointMaps.Claim3
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational

set_option autoImplicit false

open Set Topology

namespace Arche.Drills.Items.TwoPointMaps

/-!
Certificates for the drills of `library/drills/dev.top.sierpinski.restore.two-point-maps.yaml`.

The spaces with the points 0 and 1, the space with the points `a`, `b`, `c` and the properties that can
be confirmed are defined in the certificates of the claims of the same reading.
-/

open Arche.Developments.TwoPointMaps

/-! ### What can be confirmed? -/

/-- The whole numbers, as a set of real numbers. -/
def whole : Set ℝ := range ((↑) : ℤ → ℝ)

/-- The fractions, as a set of real numbers. -/
def fractions : Set ℝ := range ((↑) : ℚ → ℝ)

theorem closed_whole : IsClosed whole := Int.isClosedEmbedding_coe_real.isClosed_range

theorem not_open_fractions : ¬ IsOpen fractions := fun h => by
  obtain ⟨y, hy, k⟩ := dense_irrational.exists_mem_open h ⟨0, 0, Rat.cast_zero⟩
  exact hy k

theorem not_closed_fractions : ¬ IsClosed fractions := fun h =>
  irrational_sqrt_two (h.closure_eq ▸ Rat.denseRange_cast (𝕜 := ℝ) (√2) : √2 ∈ fractions)

/-- The drill `confirm-by-measuring`. The properties `x < 1`, `x ≠ 1/3` and "not a whole number" are
confirmed by every sufficiently short interval, the other two are not. -/
theorem confirm_by_measuring :
    (ShortIntervalsConfirm {x | x < 1} ∧ ¬ ShortIntervalsConfirm {x | x ≤ 1} ∧
      ShortIntervalsConfirm {x | x ≠ 1 / 3} ∧ ¬ ShortIntervalsConfirm fractions ∧
      ShortIntervalsConfirm wholeᶜ) ∧
    -- a positive distance from all numbers without the property, and shorter intervals
    (∀ U ∈ ({{x | x < 1}, {x | x ≠ 1 / 3}, wholeᶜ} : Set (Set ℝ)), ∀ x ∈ U,
      ∃ r > 0, (∀ y ∉ U, r ≤ |y - x|) ∧ ∀ a b : ℝ, x ∈ Ioo a b → b - a < r → Ioo a b ⊆ U) ∧
    -- the reasons for the other two
    (∀ a b : ℝ, 1 ∈ Ioo a b → ∃ y ∈ Ioo a b, 1 < y) ∧
    (∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, y ∉ fractions) := by
  have iff (U : Set ℝ) : ShortIntervalsConfirm U ↔ IsOpen U :=
    (shortIntervalsConfirm_iff U).trans (confirmable_iff U)
  have o1 : IsOpen {x : ℝ | x < 1} := isOpen_Iio
  have o3 : IsOpen {x : ℝ | x ≠ 1 / 3} := isOpen_ne
  have o5 : IsOpen wholeᶜ := closed_whole.isOpen_compl
  have up (a b : ℝ) (h : 1 ∈ Ioo a b) : ∃ y ∈ Ioo a b, 1 < y :=
    ⟨(1 + b) / 2, ⟨by linarith [h.1, h.2], by linarith [h.2]⟩, by linarith [h.2]⟩
  refine ⟨⟨(iff _).2 o1, fun h => ?_, (iff _).2 o3, fun h => not_open_fractions ((iff _).1 h),
    (iff _).2 o5⟩, fun U hU x hx => ?_, up, fun a b hab => ?_⟩
  · obtain ⟨r, hr, k⟩ := h 1 (le_refl (1 : ℝ))
    have h1 : (1 : ℝ) ∈ Ioo (1 - r / 3) (1 + r / 3) := ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, l⟩ := up _ _ h1
    exact absurd (k _ _ h1 (by linarith) hy) (not_le.2 l)
  · have hU : IsOpen U := by
      rcases hU with rfl | rfl | rfl
      exacts [o1, o3, o5]
    obtain ⟨r, hr, k⟩ := (confirmable_iff U).2 hU x hx
    refine ⟨r, hr, fun y hy => not_lt.1 fun l => hy (k y l), fun a b h l y hy =>
      k y (abs_lt.2 ⟨by linarith [h.2, hy.1], by linarith [h.1, hy.2]⟩)⟩
  · obtain ⟨y, hy, k⟩ := dense_irrational.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
    exact ⟨y, k, hy⟩

/-! ### Read the rows -/

open Three

/-- A sequence converges to `p` if every open set around `p` contains all its terms from some place
on. -/
def ConvergesTo {X : Type*} [TopologicalSpace X] (x : ℕ → X) (p : X) : Prop :=
  ∀ U, IsOpen U → p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U

theorem constant_converges {X : Type*} [TopologicalSpace X] (q p : X) :
    ConvergesTo (fun _ => q) p ↔ ∀ U, IsOpen U → p ∈ U → q ∈ U :=
  forall₃_congr fun _ _ _ => ⟨fun ⟨N, h⟩ => h N le_rfl, fun h => ⟨0, fun _ _ => h⟩⟩

theorem card_lost : {U : Set Three | IsOpen[lost] U}.ncard = 5 := by
  classical
  let F : Finset (Finset Three) := {s | ∀ x ∈ s, b ∈ s}
  have : {U : Set Three | IsOpen[lost] U} = (fun s : Finset Three => (s : Set Three)) '' F := by
    ext U
    refine (lost_iff U).trans ⟨fun h => ⟨U.toFinset, by simpa [F] using h, by simp⟩, ?_⟩
    rintro ⟨s, hs, rfl⟩
    simpa [F] using hs
  rw [this, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset]
  decide

/-- The drill `read-the-rows`. The numbers are 5, 2, 3 and 1, for every topology on the points `a`,
`b`, `c` with these continuous maps to `S`. There is exactly one. -/
theorem read_the_rows :
    (∀ t : TopologicalSpace Three,
      {f : Three → Fin 2 | Continuous[t, S] f} =
        {row 0 0 0, row 0 1 0, row 1 1 0, row 0 1 1, row 1 1 1} →
      {U : Set Three | IsOpen U}.ncard = 5 ∧
      (∃ M : Set Three, IsLeast {U | IsOpen U ∧ a ∈ U} M ∧ M.ncard = 2) ∧
      {p | ConvergesTo (fun _ => b) p}.ncard = 3 ∧
      {p | ConvergesTo (fun _ => a) p}.ncard = 1 ∧
      -- the explanation
      {U : Set Three | IsOpen U} = {∅, {b}, {a, b}, {b, c}, univ} ∧
      IsLeast {U : Set Three | IsOpen U ∧ a ∈ U} {a, b} ∧
      (∀ U : Set Three, IsOpen U → U.Nonempty → b ∈ U) ∧
      {U : Set Three | IsOpen U ∧ a ∈ U} = {{a, b}, univ} ∧
      {p | ConvergesTo (fun _ => b) p} = univ ∧ {p | ConvergesTo (fun _ => a) p} = {a}) ∧
    ∃! t : TopologicalSpace Three, {f : Three → Fin 2 | Continuous[t, S] f} =
      {row 0 0 0, row 0 1 0, row 1 1 0, row 0 1 1, row 1 1 1} := by
  have hl : {f : Three → Fin 2 | Continuous[lost, S] f} = rows := ext continuous_lost
  have uniq (t : TopologicalSpace Three) (h : {f : Three → Fin 2 | Continuous[t, S] f} = rows) :
      t = lost := same_maps fun f => Set.ext_iff.1 (h.trans hl.symm) f
  refine ⟨fun t h => ?_, lost, hl, uniq⟩
  obtain rfl := uniq t h
  have hb (U : Set Three) (hU : IsOpen[lost] U) (h : U.Nonempty) : b ∈ U :=
    (lost_iff U).1 hU _ h.some_mem
  have least : IsLeast {U : Set Three | IsOpen[lost] U ∧ a ∈ U} {a, b} :=
    ⟨⟨.inr (.inr (.inl rfl)), by simp⟩, fun U hU => by
      rintro x (rfl | rfl)
      exacts [hU.2, hb U hU.1 ⟨a, hU.2⟩]⟩
  have around : {U : Set Three | IsOpen[lost] U ∧ a ∈ U} = {{a, b}, univ} := by
    ext U
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, ha⟩ <;> simp at ha ⊢
    · rintro (rfl | rfl)
      · exact least.1
      · exact ⟨.inr (.inr (.inr (.inr rfl))), trivial⟩
  have cb : {p | @ConvergesTo _ lost (fun _ => b) p} = univ :=
    eq_univ_of_forall fun p => (@constant_converges _ lost b p).2 fun U hU h => hb U hU ⟨p, h⟩
  have ca : {p | @ConvergesTo _ lost (fun _ => a) p} = {a} := by
    ext p
    refine (@constant_converges _ lost a p).trans ⟨fun h => ?_, ?_⟩
    · cases p with
      | a => rfl
      | b => simpa using h {b} (.inr (.inl rfl)) rfl
      | c => simpa using h {b, c} (.inr (.inr (.inr (.inl rfl)))) (by simp)
    · rintro rfl U _ h
      exact h
  have two : ({a, b} : Set Three).ncard = 2 := ncard_pair (by decide)
  refine ⟨card_lost, ⟨_, least, two⟩, ?_, ?_, rfl, least, hb, around, cb, ca⟩
  · rw [cb, ncard_univ, Nat.card_eq_fintype_card]
    rfl
  · rw [ca, ncard_singleton]

/-! ### Which key? -/

/-- The drill `ones-with-the-other-key`. The map is continuous for the interval with its ends, the whole
numbers and the empty set, and not for the other two sets. -/
theorem ones_with_the_other_key :
    (∀ U : Set (Fin 2), IsOpen[R] U ↔ U = ∅ ∨ U = {0} ∨ U = {0, 1}) ∧
    -- `mark F` is 1 on `F` and 0 at all other real numbers
    (∀ (F : Set ℝ) (x : ℝ), (x ∈ F → mark F x = 1) ∧ (x ∉ F → mark F x = 0)) ∧
    (¬ Continuous[inferInstance, R] (mark {x : ℝ | 0 < x}) ∧
      Continuous[inferInstance, R] (mark {x : ℝ | 0 ≤ x ∧ x ≤ 1}) ∧
      Continuous[inferInstance, R] (mark whole) ∧
      ¬ Continuous[inferInstance, R] (mark fractions) ∧
      Continuous[inferInstance, R] (mark (∅ : Set ℝ))) ∧
    -- the explanation
    (∀ F : Set ℝ, (Continuous[inferInstance, R] (mark F) ↔ IsOpen {x | mark F x = 0}) ∧
      (Continuous[inferInstance, R] (mark F) ↔ IsClosed F)) ∧
    (IsOpen {x : ℝ | 0 < x} ∧ 0 ∈ {x : ℝ | 0 < x}ᶜ ∧
      ∀ a b : ℝ, 0 ∈ Ioo a b → ¬ Ioo a b ⊆ {x : ℝ | 0 < x}ᶜ) ∧
    (∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ fractionsᶜ) := by
  have ends (a b : ℝ) (h : 0 ∈ Ioo a b) : ¬ Ioo a b ⊆ {x : ℝ | 0 < x}ᶜ := fun k =>
    k (show b / 2 ∈ Ioo a b from ⟨by linarith [h.1, h.2], by linarith [h.2]⟩) (half_pos h.2)
  refine ⟨open_R_pair, fun F x => ⟨(mark_one F x).2, (mark_zero F x).2⟩,
    ⟨fun h => ?_, (mark_continuous_R _).2 isClosed_Icc, (mark_continuous_R _).2 closed_whole,
      fun h => not_closed_fractions ((mark_continuous_R _).1 h),
      (mark_continuous_R _).2 isClosed_empty⟩,
    fun F => ⟨continuous_R _, mark_continuous_R F⟩, ⟨isOpen_Ioi, lt_irrefl (0 : ℝ), ends⟩,
    fun a b hab k => ?_⟩
  · obtain ⟨r, hr, k⟩ := (confirmable_iff _).2 ((mark_continuous_R _).1 h).isOpen_compl 0
      (lt_irrefl (0 : ℝ))
    exact ends (-r) r ⟨by linarith, hr⟩ fun y hy => k y (by rw [sub_zero]; exact abs_lt.2 hy)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    exact k ⟨h1, h2⟩ ⟨q, rfl⟩

/-! ### Who notices? -/

theorem not_open_Iic (c : ℝ) : ¬ IsOpen {x : ℝ | x ≤ c} := fun h => by
  obtain ⟨r, hr, k⟩ := (confirmable_iff _).2 h c (le_refl c)
  have : c + r / 2 ≤ c := k (c + r / 2) (by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  linarith

/-- The drill `which-detects`. The second and the third set show the jump, the others do not. -/
theorem which_detects (h : ℝ → ℝ) (h0 : ∀ x ≤ 0, h x = 0) (h1 : ∀ x > 0, h x = 1) :
    (IsOpen {y : ℝ | 1 / 2 < y} ∧ IsOpen {y : ℝ | y < 1 / 2} ∧ IsOpen {y : ℝ | -1 < y ∧ y < 1} ∧
      IsOpen {y : ℝ | 2 < y} ∧ IsOpen {y : ℝ | -1 < y ∧ y < 2}) ∧
    (IsOpen {x | h x ∈ {y : ℝ | 1 / 2 < y}} ∧ ¬ IsOpen {x | h x ∈ {y : ℝ | y < 1 / 2}} ∧
      ¬ IsOpen {x | h x ∈ {y : ℝ | -1 < y ∧ y < 1}} ∧ IsOpen {x | h x ∈ {y : ℝ | 2 < y}} ∧
      IsOpen {x | h x ∈ {y : ℝ | -1 < y ∧ y < 2}}) ∧
    ¬ Continuous h ∧
    -- the four cases of the explanation
    (∀ U : Set ℝ, (0 ∈ U → 1 ∉ U → {x | h x ∈ U} = {x | x ≤ 0}) ∧
      (1 ∈ U → 0 ∉ U → {x | h x ∈ U} = {x | 0 < x}) ∧
      (0 ∉ U → 1 ∉ U → {x | h x ∈ U} = ∅) ∧ (0 ∈ U → 1 ∈ U → {x | h x ∈ U} = univ)) ∧
    ¬ IsOpen {x : ℝ | x ≤ 0} ∧ IsOpen {x : ℝ | 0 < x} := by
  have cases (U : Set ℝ) : (0 ∈ U → 1 ∉ U → {x | h x ∈ U} = {x | x ≤ 0}) ∧
      (1 ∈ U → 0 ∉ U → {x | h x ∈ U} = {x | 0 < x}) ∧
      (0 ∉ U → 1 ∉ U → {x | h x ∈ U} = ∅) ∧ (0 ∈ U → 1 ∈ U → {x | h x ∈ U} = univ) := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;> ext x <;>
      rcases le_or_gt x 0 with hx | hx <;>
      simp [h0, h1, hx, a, b, not_le.2, not_lt.2]
  have o2 : ¬ IsOpen {x | h x ∈ {y : ℝ | y < 1 / 2}} := by
    rw [(cases _).1 (by norm_num) (by norm_num)]
    exact not_open_Iic 0
  refine ⟨⟨isOpen_Ioi, isOpen_Iio, isOpen_Ioo, isOpen_Ioi, isOpen_Ioo⟩, ⟨?_, o2, ?_, ?_, ?_⟩,
    fun hc => o2 (isOpen_Iio.preimage hc), cases, not_open_Iic 0, isOpen_Ioi⟩
  · rw [(cases _).2.1 (by norm_num) (by norm_num)]
    exact isOpen_Ioi
  · rw [(cases _).1 (by norm_num) (by norm_num)]
    exact not_open_Iic 0
  · rw [(cases _).2.2.1 (by norm_num) (by norm_num)]
    exact isOpen_empty
  · rw [(cases _).2.2.2 (by norm_num) (by norm_num)]
    exact isOpen_univ

/-! ### Appear and disappear -/

/-- For each `x` the set of all `z` with `x ∈ A z` is open. -/
def Moves (A : ℝ → Set ℝ) : Prop := ∀ x, IsOpen {z | x ∈ A z}

/-- The drill `appear-and-disappear`. The first, the third and the fourth family satisfy the condition,
the second and the last do not. All members of all five are open. -/
theorem appear_and_disappear (A₁ A₂ A₃ A₄ A₅ : ℝ → Set ℝ) (h1 : ∀ z, A₁ z = {x | z < x})
    (h2 : A₂ 0 = univ ∧ ∀ z ≠ 0, A₂ z = ∅) (h3 : A₃ 0 = ∅ ∧ ∀ z ≠ 0, A₃ z = univ)
    (h4 : ∀ z, A₄ z = {x | |x| < |z|})
    (h5 : (∀ z ≥ 0, A₅ z = {x | x < 1}) ∧ ∀ z < 0, A₅ z = {x | x < 0}) :
    (∀ z, IsOpen (A₁ z) ∧ IsOpen (A₂ z) ∧ IsOpen (A₃ z) ∧ IsOpen (A₄ z) ∧ IsOpen (A₅ z)) ∧
    (Moves A₁ ∧ ¬ Moves A₂ ∧ Moves A₃ ∧ Moves A₄ ∧ ¬ Moves A₅) ∧
    -- the sets of the explanation
    (∀ x, {z | x ∈ A₁ z} = {z | z < x} ∧ {z | x ∈ A₂ z} = {0} ∧ {z | x ∈ A₃ z} = {z | z ≠ 0} ∧
      {z | x ∈ A₄ z} = {z | |x| < |z|}) ∧
    {z | 1 / 2 ∈ A₅ z} = {z | 0 ≤ z} ∧
    -- present at one parameter only is never allowed; absent at one only is allowed
    (∀ (A : ℝ → Set ℝ) (x z : ℝ), {w | x ∈ A w} = {z} → ¬ Moves A) ∧
    ∀ z : ℝ, ∃ A : ℝ → Set ℝ, (∀ w, IsOpen (A w)) ∧ Moves A ∧ ∀ x, {w | x ∉ A w} = {z} := by
  have e2 (x : ℝ) : {z | x ∈ A₂ z} = {0} := by
    ext z
    by_cases hz : z = 0
    · simp [hz, h2.1]
    · simp [hz, h2.2 z hz]
  have e3 (x : ℝ) : {z | x ∈ A₃ z} = {z | z ≠ 0} := by
    ext z
    by_cases hz : z = 0
    · simp [hz, h3.1]
    · simp [hz, h3.2 z hz]
  have e5 : {z | 1 / 2 ∈ A₅ z} = {z | 0 ≤ z} := by
    ext z
    rcases lt_or_ge z 0 with hz | hz
    · simp only [mem_ofPred_eq, h5.2 z hz, not_le.2 hz, iff_false]
      norm_num
    · simp only [mem_ofPred_eq, h5.1 z hz, hz, iff_true]
      norm_num
  have e1 (x : ℝ) : {z | x ∈ A₁ z} = {z | z < x} := by ext z; simp [h1]
  have e4 (x : ℝ) : {z | x ∈ A₄ z} = {z | |x| < |z|} := by ext z; simp [h4]
  have single (A : ℝ → Set ℝ) (x z : ℝ) (h : {w | x ∈ A w} = {z}) : ¬ Moves A := fun k =>
    not_isOpen_singleton z (h ▸ k x)
  refine ⟨fun z => ⟨h1 z ▸ isOpen_Ioi, ?_, ?_, h4 z ▸ isOpen_lt continuous_abs continuous_const,
      ?_⟩, ⟨fun x => e1 x ▸ isOpen_Iio, single A₂ 0 0 (e2 0), fun x => e3 x ▸ isOpen_ne,
      fun x => e4 x ▸ isOpen_lt continuous_const continuous_abs, fun h => ?_⟩,
    fun x => ⟨e1 x, e2 x, e3 x, e4 x⟩, e5, single, fun z =>
      ⟨fun w => {_x | w ≠ z}, fun w => isOpen_const, fun x => isOpen_ne, fun x => ?_⟩⟩
  · by_cases hz : z = 0
    · rw [hz, h2.1]; exact isOpen_univ
    · rw [h2.2 z hz]; exact isOpen_empty
  · by_cases hz : z = 0
    · rw [hz, h3.1]; exact isOpen_empty
    · rw [h3.2 z hz]; exact isOpen_univ
  · rcases lt_or_ge z 0 with hz | hz
    · rw [h5.2 z hz]; exact isOpen_Iio
    · rw [h5.1 z hz]; exact isOpen_Iio
  · obtain ⟨r, hr, k⟩ := (confirmable_iff _).2 (e5 ▸ h (1 / 2)) 0 (le_refl (0 : ℝ))
    have : 0 ≤ -(r / 2) := k (-(r / 2)) (by
      rw [sub_zero, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    linarith
  · ext w
    simp

end Arche.Drills.Items.TwoPointMaps
