import Arche.Lessons.Sheaves.Sheafify
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Arche.Developments.NearEachPoint.Claim3

open TopologicalSpace Arche.Lessons.Sheaves

/-!
Certificate for the claim `m3` of `dev.top.sheaves.sheaf.near-each-point`, stated in the section
"Rules that are not made of functions" and in the pauses on `Q`.

`continuousSheaf ℝ ℝ` is the sheaf of continuous real functions on open sets of the line. Presheaf,
sheaf, germ, stalk and `F⁺` (`Sheafify.plus`) are those of the lessons on sheaves.
-/

/-- The continuous real functions on `U`. -/
abbrev C (U : Opens ℝ) : Type := (continuousSheaf ℝ ℝ).sec U

/-- The restriction of continuous functions. -/
abbrev resC {U V : Opens ℝ} (h : V ≤ U) : C U →+ C V := (continuousSheaf ℝ ℝ).res h

/-- The subgroup of the bounded continuous functions on `U`. -/
def bounded (U : Opens ℝ) : AddSubgroup (C U) where
  carrier := {f | ∃ B, ∀ x, |f.1 x| ≤ B}
  zero_mem' := ⟨0, fun _ => (abs_zero).le⟩
  add_mem' := by
    rintro f g ⟨B, hB⟩ ⟨D, hD⟩
    exact ⟨B + D, fun x => (abs_add_le _ _).trans (add_le_add (hB x) (hD x))⟩
  neg_mem' := by
    rintro f ⟨B, hB⟩
    exact ⟨B, fun x => (abs_neg _).le.trans (hB x)⟩

/-- A bounded function remains bounded on a smaller set. -/
theorem bounded_res {U V : Opens ℝ} (h : V ≤ U) : bounded U ≤ (bounded V).comap (resC h) :=
  fun _ ⟨B, hB⟩ => ⟨B, fun x => hB ⟨x.1, h x.2⟩⟩

/-- The presheaf `Q`: continuous functions modulo bounded ones, with the restriction of
representatives. -/
def Q : Presheaf ℝ where
  sec U := C U ⧸ bounded U
  res h := QuotientAddGroup.map _ _ (resC h) (bounded_res h)
  res_self h s := by
    induction s using QuotientAddGroup.induction_on
    rfl
  res_res h k s := by
    induction s using QuotientAddGroup.induction_on
    rfl

/-- The class of a continuous function in `Q(U)`. -/
def cls (U : Opens ℝ) : C U →+ Q.sec U := QuotientAddGroup.mk' (bounded U)

theorem cls_surjective (U : Opens ℝ) : Function.Surjective (cls U) :=
  QuotientAddGroup.mk'_surjective _

theorem cls_eq_zero_iff {U : Opens ℝ} (f : C U) : cls U f = 0 ↔ ∃ B, ∀ x, |f.1 x| ≤ B :=
  QuotientAddGroup.eq_zero_iff f

theorem res_cls {U V : Opens ℝ} (h : V ≤ U) (f : C U) : Q.res h (cls U f) = cls V (resC h f) :=
  rfl

/-- The function `x` on the whole line. -/
def line : C ⊤ := ⟨fun x => x.1, continuous_subtypeVal⟩

/-- Every section of `Q` is `0` near each point. -/
theorem locally_zero (U : Opens ℝ) (s : Q.sec U) (a : ℝ) (ha : a ∈ U) :
    ∃ (V : Opens ℝ) (_ : a ∈ V) (h : V ≤ U), Q.res h s = 0 := by
  obtain ⟨f, rfl⟩ := cls_surjective U s
  have hf : Continuous f.1 := f.2
  have ho : IsOpen {x : U | |f.1 x| < |f.1 ⟨a, ha⟩| + 1} := isOpen_lt hf.abs continuous_const
  have hV : Subtype.val '' {x : U | |f.1 x| < |f.1 ⟨a, ha⟩| + 1} ⊆ (U : Set ℝ) := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  refine ⟨⟨_, U.2.isOpenMap_subtypeVal _ ho⟩, ⟨⟨a, ha⟩, lt_add_one |f.1 ⟨a, ha⟩|, rfl⟩, hV,
    (cls_eq_zero_iff (resC hV f)).2 ⟨|f.1 ⟨a, ha⟩| + 1, ?_⟩⟩
  rintro ⟨_, y, hy, rfl⟩
  exact le_of_lt hy

/-- All germs of `Q` are `0`. -/
theorem stalk_zero (a : ℝ) (g : Q.Stalk a) : g = 0 := by
  obtain ⟨U, ha, s, rfl⟩ := Q.exists_germ g
  exact (Q.germ_eq_zero_iff ha s).2 (locally_zero U s a ha)

/-- The class of `x` over the whole line is not `0`. -/
theorem line_ne_zero : cls ⊤ line ≠ 0 := by
  rw [Ne, cls_eq_zero_iff]
  rintro ⟨B, hB⟩
  have h : |B + 1| ≤ B := hB ⟨B + 1, trivial⟩
  linarith [le_abs_self (B + 1)]

/-- The claim `m3`. -/
theorem certificate :
    -- `Q(U)` consists of the classes of continuous functions, two of them are the same exactly if
    -- the difference is bounded, and one restricts a class by restricting a representative
    ((∀ U, Function.Surjective (cls U)) ∧
      (∀ U (f g : C U), cls U f = cls U g ↔ ∃ B, ∀ x, |f.1 x - g.1 x| ≤ B) ∧
      ∀ (U V : Opens ℝ) (h : V ≤ U) (f : C U), Q.res h (cls U f) = cls V (resC h f)) ∧
    -- every section is `0` near each point, and so all stalks are `0`
    (∀ (U : Opens ℝ) (s : Q.sec U), ∀ a ∈ U,
      ∃ (V : Opens ℝ) (_ : a ∈ V) (h : V ≤ U), Q.res h s = 0) ∧
    (∀ (a : ℝ) (g : Q.Stalk a), g = 0) ∧
    -- the class of `x` over the line is not `0`
    cls ⊤ line ≠ 0 ∧
    -- `Q` is not a sheaf, and `Q⁺` has only the section `0`
    ¬Q.IsSheaf ∧
    (∀ (U : Opens ℝ) (s : (Sheafify.plus Q).sec U), s = 0) := by
  refine ⟨⟨cls_surjective, fun U f g => ?_, fun _ _ => res_cls⟩, locally_zero, stalk_zero,
    line_ne_zero, fun hQ => line_ne_zero ?_, fun U s => ?_⟩
  · rw [← sub_eq_zero, ← map_sub, cls_eq_zero_iff]
    rfl
  · exact Stalks.eq_of_germ hQ fun x hx => (stalk_zero x _).trans (stalk_zero x _).symm
  · exact Subtype.ext (funext fun x => stalk_zero x.1 _)

end Arche.Developments.NearEachPoint.Claim3
