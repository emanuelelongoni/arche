import Arche.Developments.CountableLists.Claim1

set_option autoImplicit false

open Set

namespace Arche.Developments.CountableLists

/-!
Certificate for the claim `m3` of `dev.top.base.construct.countable-lists`, stated in "When there is
no distance" and in the margin note with the star. The space is defined for any set with a zero,
since a drill uses it with six points.
-/

/-- The set `X`, with the open sets described below. -/
def ZeroInAll (X : Type*) : Type _ := X

section
variable {X : Type*} [Zero X]

instance : Zero (ZeroInAll X) := ⟨(0 : X)⟩

/-- A set is open if it is empty or contains 0. This is a topology. -/
instance : TopologicalSpace (ZeroInAll X) where
  IsOpen U := U = ∅ ∨ 0 ∈ U
  isOpen_univ := .inr trivial
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU
    · exact .inl (empty_inter V)
    · rcases hV with rfl | hV
      · exact .inl (inter_empty U)
      · exact .inr ⟨hU, hV⟩
  isOpen_sUnion F hF := by
    by_cases h : ∃ U ∈ F, (0 : ZeroInAll X) ∈ U
    · exact .inr h
    · refine .inl (sUnion_eq_empty.2 fun U hU => ?_)
      exact (hF U hU).resolve_right fun k => h ⟨U, hU, k⟩

theorem zero_open_iff (U : Set (ZeroInAll X)) : IsOpen U ↔ U = ∅ ∨ 0 ∈ U := Iff.rfl

theorem zero_mem_open {U : Set (ZeroInAll X)} (hU : IsOpen U) {x : ZeroInAll X} (hx : x ∈ U) :
    0 ∈ U := hU.resolve_left (nonempty_of_mem hx).ne_empty

theorem zero_dense : Dense ({0} : Set (ZeroInAll X)) :=
  dense_iff_inter_open.2 fun _ hU ⟨_, hx⟩ => ⟨0, zero_mem_open hU hx, rfl⟩

theorem pair_open (x : ZeroInAll X) : IsOpen ({0, x} : Set (ZeroInAll X)) := .inr (.inl rfl)

theorem pair_smallest (x : ZeroInAll X) (U : Set (ZeroInAll X)) (hU : IsOpen U) (hx : x ∈ U) :
    {0, x} ⊆ U := insert_subset (zero_mem_open hU hx) (singleton_subset_iff.2 hx)

theorem pair_mem_base {B : Set (Set (ZeroInAll X))} (hB : IsBase B) (x : ZeroInAll X) :
    {0, x} ∈ B := hB.mem_of_smallest (pair_open x) (.inr rfl) (pair_smallest x)

theorem pair_injective :
    Function.Injective fun x : ZeroInAll X => ({0, x} : Set (ZeroInAll X)) := by
  intro x y h
  have h1 : x ∈ ({0, y} : Set (ZeroInAll X)) := h.subset (.inr rfl)
  have h2 : y ∈ ({0, x} : Set (ZeroInAll X)) := h.symm.subset (.inr rfl)
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact h1.trans h2.symm
    · exact h2.symm
  · exact h1

/-- The sets `{0, x}` are a base. -/
theorem pairs_base : IsBase (range fun x : ZeroInAll X => ({0, x} : Set (ZeroInAll X))) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact pair_open x,
    fun U hU x hx => ⟨_, ⟨x, rfl⟩, .inr rfl, pair_smallest x U hU hx⟩⟩

end

theorem real_no_countable_base {B : Set (Set (ZeroInAll ℝ))} (hB : IsBase B) : ¬ B.Countable :=
  fun h => Cardinal.not_countable_real <| (h.preimage pair_injective).mono
    fun x _ => pair_mem_base hB x

namespace Claim3

/-- The claim `m3`. That the open sets form a topology is the instance above. -/
theorem certificate :
    -- the open sets
    (∀ U : Set (ZeroInAll ℝ), IsOpen U ↔ U = ∅ ∨ 0 ∈ U) ∧
    -- `{0}` is dense
    Dense ({0} : Set (ZeroInAll ℝ)) ∧
    -- `{0, x}` is open, lies in every open set that contains `x`, and belongs to every base
    (∀ x : ZeroInAll ℝ, IsOpen ({0, x} : Set (ZeroInAll ℝ)) ∧
      (∀ U : Set (ZeroInAll ℝ), IsOpen U → x ∈ U → {0, x} ⊆ U) ∧
      ∀ B : Set (Set (ZeroInAll ℝ)), IsBase B → {0, x} ∈ B) ∧
    -- no base is countable
    (∀ B : Set (Set (ZeroInAll ℝ)), IsBase B → ¬ B.Countable) ∧
    -- no distance has these open sets
    (¬ ∃ m : MetricSpace (ZeroInAll ℝ), ∀ U : Set (ZeroInAll ℝ),
      IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ y, m.dist y x < r → y ∈ U) ∧
    -- `{0}` is open and does not contain `x`, if `x` is not 0
    (IsOpen ({0} : Set (ZeroInAll ℝ)) ∧ ∀ x : ZeroInAll ℝ, x ≠ 0 → x ∉ ({0} : Set (ZeroInAll ℝ))) ∧
    -- for `x ≠ 0` the subspace `{0, x}` has exactly three open sets: `∅`, `{0}`, `{0, x}`
    (∀ x : ZeroInAll ℝ, x ≠ 0 → ∀ V : Set (ZeroInAll ℝ),
      (∃ U, IsOpen U ∧ V = U ∩ {0, x}) ↔ V = ∅ ∨ V = {0} ∨ V = {0, x}) := by
  refine ⟨fun U => Iff.rfl, zero_dense,
    fun x => ⟨pair_open x, pair_smallest x, fun B hB => pair_mem_base hB x⟩,
    fun B hB => real_no_countable_base hB, ?_, ⟨.inr rfl, fun x h => h⟩, fun x hx V => ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    -- the ball around 1 with the radius `d(0, 1)` is a neighbourhood of 1 without 0
    let one : ZeroInAll ℝ := (1 : ℝ)
    have ne : (0 : ZeroInAll ℝ) ≠ one := zero_ne_one (α := ℝ)
    have hopen : IsOpen {y : ZeroInAll ℝ | y ≠ 0} := (hm _).2 fun y hy =>
      ⟨m.dist 0 y, @dist_pos _ m 0 y |>.2 (Ne.symm hy), by
        rintro z hz rfl
        exact lt_irrefl _ hz⟩
    exact zero_mem_open hopen (x := one) ne.symm rfl
  · rintro ⟨U, hU, rfl⟩
    rcases hU with rfl | h0
    · exact .inl (empty_inter _)
    · by_cases h : x ∈ U
      · exact .inr (.inr (inter_eq_right.2 (pair_smallest x U (.inr h0) h)))
      · refine .inr (.inl (ext fun y => ⟨?_, ?_⟩))
        · rintro ⟨hy, rfl | rfl⟩
          · rfl
          · exact (h hy).elim
        · rintro rfl
          exact ⟨h0, .inl rfl⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨∅, isOpen_empty, (empty_inter _).symm⟩
    · exact ⟨{0}, .inr rfl, (inter_eq_left.2 (singleton_subset_iff.2 (mem_insert 0 _))).symm⟩
    · exact ⟨_, pair_open x, (inter_self _).symm⟩

end Claim3

end Arche.Developments.CountableLists
