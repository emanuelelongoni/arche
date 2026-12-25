import Arche.Lessons.First.W4Topology.Patching

set_option autoImplicit false

namespace Arche.Developments.CutAndJoin.Claim3

/-!
Certificate for the claim `m3` of `dev.top.built.patching.cut-and-join`, stated in the opening and
in the section "Which cuts are good?", with its margin note and its pause.

`f` is continuous on the part `A` if the restriction `A.domRestrict f` is continuous, where `A` carries
the topology of the traces. The parts are a family `A j`, and "finitely many" says that the
family has finitely many different members. The lemmas `two_closed` and `few_at_a_time` are the exercise
"Two closed halves" and the first problem of the page; the other claims and the drills use them.
-/

open Set Topology
open Arche.Lessons.First.W4Topology
open Patching (jump jump_of_neg jump_of_nonneg)

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two closed parts. -/
theorem two_closed {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hX : A ∪ B = univ) {f : X → Y}
    (fA : Continuous (A.domRestrict f)) (fB : Continuous (B.domRestrict f)) : Continuous f := by
  refine Patching.continuous_of_closed (A := fun b : Bool => cond b A B)
    (by rw [← union_eq_iUnion, hX]) (finite_range _) ?_ ?_
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption

/-- A restriction to a smaller part. -/
theorem restrict_mono {A B : Set X} (h : A ⊆ B) {f : X → Y} (hf : Continuous (B.domRestrict f)) :
    Continuous (A.domRestrict f) :=
  hf.comp ((Subspaces.continuous_iff B (fun a : A => (⟨a, h a.2⟩ : B))).2
    (Subspaces.continuous_inclusion A))

/-- Closed parts, infinitely many perhaps, but around each point an open set that meets only finitely
many of them. The open sets are good parts, and each is cut into finitely many closed pieces. -/
theorem few_at_a_time {ι : Type*} {A : ι → Set X} (hA : ⋃ j, A j = univ)
    (hc : ∀ j, IsClosed (A j))
    (hU : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (A '' {j | (U ∩ A j).Nonempty}).Finite)
    {f : X → Y} (hf : ∀ j, Continuous ((A j).domRestrict f)) : Continuous f := by
  choose U ho hx hfin using hU
  refine Patching.continuous_of_open (A := U)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hx x⟩) ho fun x => ?_
  -- the pieces of `U x` that are not empty
  refine Patching.continuous_of_closed
    (A := fun j : {j | (U x ∩ A j).Nonempty} => ((↑) ⁻¹' A j : Set (U x))) ?_ ?_ ?_ ?_
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hA ▸ mem_univ (y : X) : (y : X) ∈ ⋃ j, A j)
    exact mem_iUnion.2 ⟨⟨j, y, y.2, hj⟩, hj⟩
  · refine ((hfin x).image fun B => ((↑) ⁻¹' B : Set (U x))).subset ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨A j, ⟨j, j.2, rfl⟩, rfl⟩
  · exact fun j => (Subspaces.isClosed_iff _ _).2 ⟨A j, hc j, Subspaces.image_trace _ _⟩
  · intro j
    have h : Continuous fun y : (((↑) : U x → X) ⁻¹' A j : Set (U x)) => (⟨(y : U x), y.2⟩ : A j) :=
      Continuous.subtype_mk (by fun_prop) _
    exact (hf j).comp h

end

/-- The two halves of the line, with `0` in both. -/
theorem halves : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici

/-- `|x|` is `-x` on the left and `x` on the right. -/
theorem continuous_abs_line : Continuous fun x : ℝ => |x| := by
  refine two_closed isClosed_Iic isClosed_Ici halves ?_ ?_
  · exact (Subspaces.continuous_inclusion (Iic (0 : ℝ))).neg.congr fun x => (abs_of_nonpos x.2).symm
  · exact (Subspaces.continuous_inclusion (Ici (0 : ℝ))).congr fun x => (abs_of_nonneg x.2).symm

theorem jump_left : Continuous ((Iio (0 : ℝ)).domRestrict jump) := by
  exact continuous_const.congr fun x => (jump_of_neg x.2).symm

theorem jump_right : Continuous ((Ici (0 : ℝ)).domRestrict jump) := by
  exact continuous_const.congr fun x => (jump_of_nonneg x.2).symm

theorem not_isClosed_Iio : ¬ IsClosed (Iio (0 : ℝ)) := fun h =>
  Patching.not_isOpen_Ici (by simpa only [compl_Iio] using h.isOpen_compl)

/-- The claim `m3`. -/
theorem certificate :
    -- continuity, tested on closed sets
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f ↔ ∀ C : Set Y, IsClosed C → IsClosed (f ⁻¹' C)) ∧
    -- the theorem
    (∀ (X Y ι : Type*) [TopologicalSpace X] [TopologicalSpace Y] (A : ι → Set X), ⋃ j, A j = univ →
      ((∀ j, IsOpen (A j)) ∨ (range A).Finite ∧ ∀ j, IsClosed (A j)) →
      (∀ f : X → Y, Continuous f ↔ ∀ j, Continuous ((A j).domRestrict f)) ∧
      ∀ g : ∀ j, A j → Y, (∀ j, Continuous (g j)) →
        (∀ j k x (hj : x ∈ A j) (hk : x ∈ A k), g j ⟨x, hj⟩ = g k ⟨x, hk⟩) →
        ∃ f : X → Y, (∀ j, (A j).domRestrict f = g j) ∧ Continuous f ∧
          ∀ f' : X → Y, (∀ j, (A j).domRestrict f' = g j) → f' = f) ∧
    -- single points
    (∀ (f : ℝ → ℝ) (x : ℝ), Continuous (({x} : Set ℝ).domRestrict f)) ∧
    -- `|x|`
    ((∀ x ∈ Iic (0 : ℝ), |x| = -x) ∧ (∀ x ∈ Ici (0 : ℝ), |x| = x) ∧
      Continuous fun x : ℝ => |x|) ∧
    -- the function that is `0` for `x < 0` and `1` for `x ≥ 0`
    (∀ f : ℝ → ℝ, (∀ x < 0, f x = 0) → (∀ x ≥ 0, f x = 1) →
      Continuous ((Iio (0 : ℝ)).domRestrict f) ∧ Continuous ((Ici (0 : ℝ)).domRestrict f) ∧
        ¬ Continuous f) ∧
    -- its two parts
    (Iio (0 : ℝ) ∪ Ici 0 = univ ∧ Iio (0 : ℝ) ∩ Ici 0 = ∅ ∧
      IsOpen (Iio (0 : ℝ)) ∧ ¬ IsClosed (Iio (0 : ℝ)) ∧
      IsClosed (Ici (0 : ℝ)) ∧ ¬ IsOpen (Ici (0 : ℝ))) := by
  refine ⟨fun X Y _ _ f => continuous_iff_isClosed,
    fun X Y ι _ _ A hA hg => Patching.patching X Y ι A hA hg,
    fun f x => Patching.continuous_on_point x _,
    ⟨fun x hx => abs_of_nonpos hx, fun x hx => abs_of_nonneg hx, continuous_abs_line⟩,
    fun f h0 h1 => ?_,
    Iio_union_Ici, Iio_inter_Ici.trans (Ico_self 0), isOpen_Iio, not_isClosed_Iio,
    isClosed_Ici, Patching.not_isOpen_Ici⟩
  obtain rfl : f = jump := by
    funext x
    rcases lt_or_ge x 0 with h | h
    · rw [h0 x h, jump_of_neg h]
    · rw [h1 x h, jump_of_nonneg h]
  exact ⟨jump_left, jump_right, Patching.not_continuous_jump⟩

end Arche.Developments.CutAndJoin.Claim3
