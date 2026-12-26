import Arche.Lessons.Next.N4Functions.NormalTests
import Mathlib.Topology.Connected.PathConnected

/-! Spaces into which every continuous map from a closed subset of a normal space extends. -/

namespace Arche.Lessons.Next.N4Functions.Targets
open Set Topology

universe u v

/-- A good target. The normal spaces `X` are those of the universe `u`, which is arbitrary. -/
def GoodTarget (Y : Type v) [TopologicalSpace Y] : Prop :=
  Nonempty Y ∧ ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (A : Set X), IsClosed A →
    ∀ f : A → Y, Continuous f → ∃ g : X → Y, Continuous g ∧ ∀ a : A, g a = f a

/-- Step 1. The coordinates extend one after the other. -/
theorem space (n : ℕ) : GoodTarget.{u} (Fin n → ℝ) := by
  refine ⟨⟨0⟩, fun X _ _ A hA f hf => ?_⟩
  choose g hg hge using fun i : Fin n =>
    NormalTests.extends_ A hA (fun a => f a i) ((continuous_apply i).comp hf)
  exact ⟨fun x i => g i x, continuous_pi hg, fun a => funext fun i => hge i a⟩

/-- The cube `[0,1]^n` in `ℝ^n`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := {y | ∀ i, y i ∈ Icc (0 : ℝ) 1}

/-- Step 1. For the cube the extended coordinates are cut off at 0 and 1. -/
theorem cube_target (n : ℕ) : GoodTarget.{u} (cube n) := by
  refine ⟨⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩, fun X _ _ A hA f hf => ?_⟩
  obtain ⟨g, hg, hge⟩ := (space.{u} n).2 X A hA (fun a => (f a).1) (continuous_subtypeVal.comp hf)
  refine ⟨fun x => ⟨fun i => max 0 (min 1 (g x i)),
    fun i => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, ?_, fun a => ?_⟩
  · exact (continuous_pi fun i => continuous_const.max
      (continuous_const.min ((continuous_apply i).comp hg))).subtype_mk _
  · refine Subtype.ext (funext fun i => ?_)
    have h := (f a).2 i
    change max 0 (min 1 (g a i)) = (f a).1 i
    rw [hge a, min_eq_right h.2, max_eq_right h.1]

/-- Step 2. A map that keeps the points of `Y` pushes the extension back. -/
theorem retract {Z : Type v} [TopologicalSpace Z] (hZ : GoodTarget.{u} Z) (Y : Set Z) (r : Z → Y)
    (hr : Continuous r) (fix : ∀ y : Y, r y = y) : GoodTarget.{u} Y := by
  refine ⟨hZ.1.map r, fun X _ _ A hA f hf => ?_⟩
  obtain ⟨g, hg, hge⟩ := hZ.2 X A hA (fun a => (f a).1) (continuous_subtypeVal.comp hf)
  exact ⟨r ∘ g, hr.comp hg, fun a => by rw [Function.comp_apply, hge, fix]⟩

/-! ### Step 3: the cross -/

/-- The union of the two coordinate axes. -/
def cross : Set (Fin 2 → ℝ) := {p | p 0 = 0 ∨ p 1 = 0}

/-- Move `x` towards 0 by `m`. -/
def φ (x m : ℝ) : ℝ := max (x - m) 0 + min (x + m) 0

lemma φ_self (x : ℝ) : φ x |x| = 0 := by
  unfold φ
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, sub_self, max_self, min_eq_right (by linarith), add_zero]
  · rw [abs_of_nonpos h, add_neg_cancel, min_self, max_eq_right (by linarith), add_zero]

lemma φ_zero (x : ℝ) : φ x 0 = x := by
  unfold φ
  rw [sub_zero, add_zero, max_add_min, add_zero]

/-- The map of Step 3. Both coordinates move by the smaller absolute value. -/
def push (p : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => φ (p i) (min |p 0| |p 1|)

lemma push_mem (p : Fin 2 → ℝ) : push p ∈ cross := by
  rcases le_total |p 0| |p 1| with h | h
  · left; change φ (p 0) (min |p 0| |p 1|) = 0; rw [min_eq_left h, φ_self]
  · right; change φ (p 1) (min |p 0| |p 1|) = 0; rw [min_eq_right h, φ_self]

lemma push_fix {p : Fin 2 → ℝ} (h : p ∈ cross) : push p = p := by
  have hm : min |p 0| |p 1| = 0 := by
    rcases h with h | h
    · rw [h, abs_zero, min_eq_left (abs_nonneg _)]
    · rw [h, abs_zero, min_eq_right (abs_nonneg _)]
  funext i
  rw [push, hm, φ_zero]

lemma push_continuous : Continuous push := by
  unfold push φ
  fun_prop

theorem cross_target : GoodTarget.{u} cross :=
  retract (space 2) cross (fun p => ⟨push p, push_mem p⟩) (push_continuous.subtype_mk _)
    fun y => Subtype.ext (push_fix y.2)

/-! ### Step 4: paths -/

/-- Step 4. The ends of the interval go to two given points, and an extension is a path. The lift
only moves the interval to the universe `u`. -/
theorem path {Y : Type v} [TopologicalSpace Y] (hY : GoodTarget.{u} Y) (y₀ y₁ : Y) :
    ∃ g : unitInterval → Y, Continuous g ∧ g 0 = y₀ ∧ g 1 = y₁ := by
  classical
  let A : Set (ULift.{u} unitInterval) := {⟨0⟩, ⟨1⟩}
  have ne : (⟨1⟩ : ULift.{u} unitInterval) ≠ ⟨0⟩ := fun h => one_ne_zero (congrArg ULift.down h)
  have fin : A.Finite := toFinite _
  have : Finite A := fin
  have : NormalSpace (ULift.{u} unitInterval) :=
    Homeomorph.ulift.isClosedEmbedding.normalSpace
  obtain ⟨g, hg, hge⟩ := hY.2 (ULift.{u} unitInterval) A fin.isClosed
    (fun a => if a.1 = ⟨0⟩ then y₀ else y₁) continuous_of_discreteTopology
  refine ⟨fun t => g ⟨t⟩, hg.comp continuous_uliftUp, ?_, ?_⟩
  · exact (hge ⟨⟨0⟩, .inl rfl⟩).trans (ite_eq_left rfl)
  · exact (hge ⟨⟨1⟩, .inr rfl⟩).trans (ite_eq_right ne)

theorem pathConnected {Y : Type v} [TopologicalSpace Y] (hY : GoodTarget.{u} Y) :
    PathConnectedSpace Y where
  nonempty := hY.1
  joined a b := by
    obtain ⟨g, hg, h0, h1⟩ := path hY a b
    exact ⟨⟨⟨g, hg⟩, h0, h1⟩⟩

/-- Step 4. The interval is connected, so a path in a discrete space is constant. -/
theorem two_points {Y : Type v} [TopologicalSpace Y] [DiscreteTopology Y] (h : Nat.card Y = 2) :
    ¬ GoodTarget.{u} Y := by
  intro hY
  obtain ⟨a, b, hab, -⟩ := Nat.card_eq_two_iff.1 h
  obtain ⟨g, hg, h0, h1⟩ := path hY a b
  exact hab (h0.symm.trans ((hg.isConst_of_preconnectedSpace 0 1).trans h1))

/-- `x.top.functions.targets.solution`. The four parts. -/
theorem solution :
    (∀ n ≥ 1, GoodTarget.{u} (Fin n → ℝ) ∧ GoodTarget.{u} (cube n)) ∧
    (∀ (Z : Type v) [TopologicalSpace Z], GoodTarget.{u} Z → ∀ (Y : Set Z) (r : Z → Y),
      Continuous r → (∀ y : Y, r y = y) → GoodTarget.{u} Y) ∧
    GoodTarget.{u} cross ∧
    (∀ (Y : Type v) [TopologicalSpace Y], GoodTarget.{u} Y → PathConnectedSpace Y) ∧
    ∀ (Y : Type v) [TopologicalSpace Y] [DiscreteTopology Y], Nat.card Y = 2 → ¬ GoodTarget.{u} Y :=
  ⟨fun n _ => ⟨space n, cube_target n⟩, fun _ _ hZ Y r hr fix => retract hZ Y r hr fix,
    cross_target, fun _ _ => pathConnected, fun _ _ _ => two_points⟩

end Arche.Lessons.Next.N4Functions.Targets
