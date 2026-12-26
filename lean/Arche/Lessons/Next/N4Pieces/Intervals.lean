import Arche.Lessons.SineCurve
import Arche.Lessons.Topology.MissingDistance

/-!
Spaces in one piece, the test with two colours, and the connected subsets of the line. The proof
carries the colour of a point to the right as far as it goes.
-/

namespace Arche.Lessons.Next.N4Pieces.Intervals
open Set
open Arche.Lessons.Topology.MissingDistance (Separation)

universe u
variable {X : Type u} [TopologicalSpace X]

/-- A space is in one piece if it is not empty and is not the union of two disjoint nonempty open
subsets. A subset `A` is in one piece if the subspace `A` is, which is written `OnePiece A`. -/
def OnePiece (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ¬ ∃ U V : Set X, Separation U V

/-- The test of `top.trace.test`: every colouring with two colours uses only one of them. -/
theorem colours : OnePiece X ↔
    Nonempty X ∧ ∀ k : X → Bool, Continuous k → ∀ x y, k x = k y :=
  and_congr_right fun _ =>
    Topology.MissingDistance.connected_iff_isPreconnected.trans Arche.SineCurve.twoColours

/-- Comparison with the notion of Mathlib. -/
theorem onePiece_iff (A : Set X) : OnePiece A ↔ IsConnected A := by
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_univ]
  exact and_congr nonempty_iff_univ_nonempty
    Topology.MissingDistance.connected_iff_isPreconnected

/-- The space and its largest subset. -/
theorem onePiece_univ : OnePiece X ↔ IsConnected (univ : Set X) :=
  and_congr nonempty_iff_univ_nonempty Topology.MissingDistance.connected_iff_isPreconnected

/-- `top.trace.image`: a continuous image of a connected set is connected. -/
theorem image {Y : Type*} [TopologicalSpace Y] {A : Set X} (hA : OnePiece A) {f : X → Y}
    (hf : ContinuousOn f A) : OnePiece (f '' A) := by
  rw [onePiece_iff] at *
  exact ⟨hA.1.image f, Arche.SineCurve.imageTest hA.2 f hf⟩

/-- What continuity of a colouring says: each point has a neighbourhood in its own colour. -/
theorem stretch {k : X → Bool} (hk : Continuous k) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, k y = k x :=
  ⟨k ⁻¹' {k x}, (isOpen_discrete _).preimage hk, rfl, fun _ h => h⟩

variable {E : Set ℝ}

/-- Step 1. A missing number divides the set. -/
theorem missing_number {a b c : ℝ} (ha : a ∈ E) (hb : b ∈ E) (hac : a < c) (hcb : c < b)
    (hc : c ∉ E) : ¬ OnePiece E := fun h => h.2
  ⟨{x | (x : ℝ) < c}, {x | c < (x : ℝ)},
    { openU := isOpen_lt continuous_subtypeVal continuous_const
      openV := isOpen_lt continuous_const continuous_subtypeVal
      left := ⟨⟨a, ha⟩, hac⟩
      right := ⟨⟨b, hb⟩, hcb⟩
      apart := disjoint_left.mpr fun x (h : (x : ℝ) < c) (h' : c < (x : ℝ)) => lt_asymm h h'
      cover := eq_univ_of_forall fun x =>
        lt_or_gt_of_ne fun e : (x : ℝ) = c => hc (e ▸ x.2) }⟩

/-- Step 2, the colour of the left end reaches the right end. `T` is the set of the `t` such that
the colouring is constant on `[a,t]`, and `s` is its least upper bound. -/
theorem carry (hE : ∀ a b c : ℝ, a ∈ E → b ∈ E → a < c → c < b → c ∈ E) {k : E → Bool}
    (hk : Continuous k) (a b : E) (hab : (a : ℝ) < b) : k b = k a := by
  have hsub : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b → x ∈ E := fun x h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact a.2
    rcases h2.eq_or_lt with rfl | h2
    · exact b.2
    exact hE a b x a.2 b.2 h1 h2
  let T : Set ℝ := {t | t ∈ Icc (a : ℝ) b ∧ ∀ y : E, (a : ℝ) ≤ y → (y : ℝ) ≤ t → k y = k a}
  have haT : (a : ℝ) ∈ T :=
    ⟨left_mem_Icc.mpr hab.le, fun y h1 h2 => congrArg k (Subtype.ext (le_antisymm h2 h1))⟩
  have hbd : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  let s := sSup T
  have has : (a : ℝ) ≤ s := le_csSup hbd haT
  have hsb : s ≤ b := csSup_le ⟨_, haT⟩ fun t ht => ht.1.2
  let σ : E := ⟨s, hsub s has hsb⟩
  -- a stretch around `s` in its own colour
  obtain ⟨δ, hδ, hs⟩ : ∃ δ > 0, ∀ y : E, |(y : ℝ) - s| < δ → k y = k σ := by
    obtain ⟨U, hU, hmem, hc⟩ := stretch hk σ
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU σ hmem
    exact ⟨δ, hδ, fun y hy => hc y (hb hy)⟩
  -- a point of `T` in this stretch
  obtain ⟨t, htT, hst⟩ := exists_lt_of_lt_csSup ⟨_, haT⟩ (sub_lt_self s hδ)
  have hts : t ≤ s := le_csSup hbd htT
  have hsa : k σ = k a := by
    have h1 := hs ⟨t, hsub t htT.1.1 htT.1.2⟩
      (abs_lt.mpr ⟨by dsimp only; linarith, by dsimp only; linarith⟩)
    exact h1.symm.trans (htT.2 _ htT.1.1 le_rfl)
  -- the colour of `a` holds at all points of `[a,b]` that are less than `s + δ`
  have hfar : ∀ y : E, (a : ℝ) ≤ y → (y : ℝ) < s + δ → k y = k a := fun y h1 h2 => by
    rcases le_or_gt (y : ℝ) t with h | h
    · exact htT.2 y h1 h
    · exact (hs y (abs_lt.mpr ⟨by linarith, by linarith⟩)).trans hsa
  have hsb' : s = b := by
    by_contra hne
    have hlt : s < b := lt_of_le_of_ne hsb hne
    have hr : min (b : ℝ) (s + δ / 2) ∈ T :=
      ⟨⟨le_min hab.le (by linarith), min_le_left _ _⟩, fun y h1 h2 =>
        hfar y h1 (by linarith [h2.trans (min_le_right _ _)])⟩
    exact absurd (le_csSup hbd hr) (not_le.mpr (lt_min hlt (by linarith)))
  exact hfar b hab.le (by rw [← hsb']; linarith)

/-- Step 2. A nonempty set with the property is in one piece. -/
theorem of_property (ne : E.Nonempty)
    (hE : ∀ a b c : ℝ, a ∈ E → b ∈ E → a < c → c < b → c ∈ E) : OnePiece E := by
  refine colours.mpr ⟨ne.to_subtype, fun k hk x y => ?_⟩
  rcases lt_trichotomy (x : ℝ) y with h | h | h
  · exact (carry hE hk x y h).symm
  · rw [Subtype.ext h]
  · exact carry hE hk y x h

/-- `top.connected.intervals.proof`: a nonempty set of real numbers is in one piece if and only if
it contains every number between two of its points. The line and all nonempty intervals are in one
piece. -/
theorem intervals :
    (∀ E : Set ℝ, E.Nonempty →
      (OnePiece E ↔ ∀ a b c : ℝ, a ∈ E → b ∈ E → a < c → c < b → c ∈ E)) ∧
    OnePiece ℝ ∧
    (∀ a b : ℝ, ((Ioo a b).Nonempty → OnePiece (Ioo a b)) ∧
      ((Ioc a b).Nonempty → OnePiece (Ioc a b)) ∧ ((Ico a b).Nonempty → OnePiece (Ico a b)) ∧
      ((Icc a b).Nonempty → OnePiece (Icc a b))) ∧
    ∀ a : ℝ, OnePiece (Ioi a) ∧ OnePiece (Ici a) ∧ OnePiece (Iio a) ∧ OnePiece (Iic a) := by
  refine ⟨fun E ne => ⟨fun h a b c ha hb hac hcb => ?_, of_property ne⟩, ?_, fun a b => ?_,
    fun a => ?_⟩
  · by_contra hc
    exact missing_number ha hb hac hcb hc h
  · exact onePiece_univ.mpr ((onePiece_iff _).mp
      (of_property univ_nonempty fun _ _ _ _ _ _ _ => mem_univ _))
  · refine ⟨fun h => of_property h ?_, fun h => of_property h ?_, fun h => of_property h ?_,
      fun h => of_property h ?_⟩ <;>
    · rintro x y c ⟨_, _⟩ ⟨_, _⟩ _ _
      constructor <;> linarith
  · refine ⟨of_property nonempty_Ioi ?_, of_property nonempty_Ici ?_, of_property nonempty_Iio ?_,
      of_property nonempty_Iic ?_⟩ <;>
    · intro x y c hx hy _ _
      simp only [mem_Ioi, mem_Ici, mem_Iio, mem_Iic] at *
      linarith

end Arche.Lessons.Next.N4Pieces.Intervals
