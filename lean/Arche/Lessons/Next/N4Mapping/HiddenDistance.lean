import Arche.Lessons.CompactSpaces.HeineCantor
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
A group of homeomorphisms of a compact metric space keeps some distance that gives the topology if
and only if it has a common margin at each point: take the worst case over the group.
-/

namespace Arche.Lessons.Next.N4Mapping.HiddenDistance
open Set Filter unitInterval

/-- `D` is a distance on the set `X`. -/
structure IsDistance {X : Type*} (D : X → X → ℝ) : Prop where
  zero_iff : ∀ x y, D x y = 0 ↔ x = y
  symm : ∀ x y, D x y = D y x
  triangle : ∀ x y z, D x z ≤ D x y + D y z

/-- The distance `D` gives the topology of `X`. -/
def Gives {X : Type*} [TopologicalSpace X] (D : X → X → ℝ) : Prop :=
  ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, D x y < ε → y ∈ U

/-- The map `g` keeps the distance `D`. -/
def Keeps {X : Type*} (g : X → X) (D : X → X → ℝ) : Prop := ∀ x y, D (g x) (g y) = D x y

theorem IsDistance.nonneg {X : Type*} {D : X → X → ℝ} (h : IsDistance D) (x y : X) :
    0 ≤ D x y := by
  have := h.triangle x y x
  rw [(h.zero_iff x x).mpr rfl, h.symm y x] at this
  linarith

section
variable {X : Type*} [MetricSpace X]

/-- The group has a common margin at each point. -/
def CommonMargin (G : Subgroup (X ≃ₜ X)) : Prop :=
  ∀ x : X, ∀ ε > 0, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ g ∈ G, dist (g x) (g y) < ε

/-- The worst case over the group. -/
noncomputable def worst (G : Subgroup (X ≃ₜ X)) (x y : X) : ℝ :=
  ⨆ g : G, dist ((g : X ≃ₜ X) x) ((g : X ≃ₜ X) y)

variable [CompactSpace X] {G : Subgroup (X ≃ₜ X)}

/-- Step 1: the distance `d` is bounded, so the least upper bound is a real number. -/
theorem bounded (G : Subgroup (X ≃ₜ X)) (x y : X) :
    BddAbove (range fun g : G => dist ((g : X ≃ₜ X) x) ((g : X ≃ₜ X) y)) := by
  refine ⟨Metric.diam (univ : Set X), ?_⟩
  rintro _ ⟨g, rfl⟩
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

theorem le_worst {g : X ≃ₜ X} (hg : g ∈ G) (x y : X) : dist (g x) (g y) ≤ worst G x y :=
  le_ciSup (bounded G x y) ⟨g, hg⟩

omit [CompactSpace X] in
theorem worst_le {x y : X} {c : ℝ} (h : ∀ g ∈ G, dist (g x) (g y) ≤ c) : worst G x y ≤ c :=
  ciSup_le fun g => h g g.2

/-- The identity belongs to `G`, so `d ≤ d'`. -/
theorem dist_le_worst (x y : X) : dist x y ≤ worst G x y := le_worst G.one_mem x y

theorem worst_isDistance (G : Subgroup (X ≃ₜ X)) : IsDistance (worst G) where
  zero_iff x y := by
    constructor
    · exact fun h => dist_le_zero.mp (h ▸ dist_le_worst x y)
    · rintro rfl
      exact le_antisymm (worst_le fun g _ => (dist_self _).le)
        ((dist_self x).symm.le.trans (dist_le_worst x x))
  symm x y := by simp only [worst, dist_comm]
  triangle x y z := worst_le fun g hg => (dist_triangle _ (g y) _).trans
    (add_le_add (le_worst hg x y) (le_worst hg y z))

/-- Step 1: the open sets for `d'` are the open sets for `d`. -/
theorem worst_gives (hG : CommonMargin G) : Gives (worst G) := by
  intro U
  constructor
  · intro hU x hx
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨ε, hε, fun y hy => h ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact (dist_le_worst x y).trans_lt hy
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε, hε, hU⟩ := h x hx
    obtain ⟨V, hV, hxV, hm⟩ := hG x (ε / 2) (half_pos hε)
    refine mem_of_superset (hV.mem_nhds hxV) fun y hy => hU y ?_
    exact (worst_le fun g hg => (hm y hy g hg).le).trans_lt (half_lt_self hε)

/-- Step 1: the elements `g h` with `g ∈ G` are all elements of `G`. -/
theorem worst_kept {h : X ≃ₜ X} (hh : h ∈ G) : Keeps h (worst G) := by
  intro x y
  apply le_antisymm
  · exact worst_le fun g hg => le_worst (G.mul_mem hg hh) x y
  · refine worst_le fun g hg => ?_
    have := le_worst (G.mul_mem hg (G.inv_mem hh)) (h x) (h y)
    simpa using this

omit [MetricSpace X] [CompactSpace X] in
/-- The space `X` with the distance `D`. -/
@[reducible] noncomputable def metricOf [TopologicalSpace X] {D : X → X → ℝ} (hD : IsDistance D)
    (gives : Gives D) : MetricSpace X :=
  { PseudoMetricSpace.ofDistTopology D (fun x => (hD.zero_iff x x).mpr rfl) hD.symm hD.triangle
      gives with
    eq_of_dist_eq_zero := fun {x y} h => (hD.zero_iff x y).mp h }

/-- Step 2, by the theorem of Heine and Cantor: the identity from `(X, D)` to `(X, d)` is uniformly
continuous. -/
theorem identity_uniform {D : X → X → ℝ} (hD : IsDistance D) (gives : Gives D) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x y, D x y < δ → dist x y < ε :=
  @CompactSpaces.HeineCantor.uniform X X (metricOf hD gives) ‹CompactSpace X› _ id continuous_id ε hε

/-- Step 2: a distance that is kept gives a common margin. -/
theorem margin_of_kept {D : X → X → ℝ} (hD : IsDistance D) (gives : Gives D)
    (kept : ∀ g ∈ G, Keeps g D) : CommonMargin G := by
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := identity_uniform hD gives hε
  refine ⟨{y | D x y < δ}, (gives _).mpr fun y hy => ?_, ?_, fun y hy g hg => ?_⟩
  · have hy : D x y < δ := hy
    exact ⟨δ - D x y, by linarith, fun z hz => by
      have := hD.triangle x y z
      change D x z < δ
      linarith⟩
  · change D x x < δ
    rwa [(hD.zero_iff x x).mpr rfl]
  · exact h _ _ (by rw [kept g hg x y]; exact hy)

end

/-- Step 3: the map `x ↦ x ^ 2` of `[0,1]`. -/
def square (x : I) : I := ⟨(x : ℝ) ^ 2, by positivity, pow_le_one₀ x.2.1 x.2.2⟩

/-- It is a homeomorphism; the inverse map is the square root. -/
noncomputable def squareHomeo : I ≃ₜ I where
  toFun := square
  invFun x := ⟨√x, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr x.2.2⟩
  left_inv x := Subtype.ext (Real.sqrt_sq x.2.1)
  right_inv x := Subtype.ext (Real.sq_sqrt x.2.1)
  continuous_toFun := by unfold square; fun_prop
  continuous_invFun := by fun_prop

/-- `h ^ n (y) = y ^ (2 ^ n)`. -/
theorem square_pow (n : ℕ) (y : I) : ((squareHomeo ^ n) y : ℝ) = (y : ℝ) ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply]
    change (((squareHomeo ^ n) y : I) : ℝ) ^ 2 = _
    rw [ih, ← pow_mul, pow_succ]

/-- The group of all `h ^ n` has no common margin at `1`. -/
theorem square_no_margin : ¬ CommonMargin (Subgroup.zpowers squareHomeo) := by
  intro hm
  obtain ⟨U, hU, h1, h⟩ := hm 1 (1 / 2) (by norm_num)
  -- there is a point `y < 1` in `U`
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU 1 h1
  let y : I := ⟨max 0 (1 - δ / 2), le_max_left _ _, max_le zero_le_one (by linarith)⟩
  have hy1 : (y : ℝ) < 1 := max_lt zero_lt_one (by linarith)
  have hyU : y ∈ U := hb (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have : 1 - δ / 2 ≤ (y : ℝ) := le_max_right _ _
    constructor
    · change -δ < (y : ℝ) - 1; linarith
    · change (y : ℝ) - 1 < δ; linarith)
  -- `y ^ (2 ^ n) → 0`
  have lim : Tendsto (fun n : ℕ => (y : ℝ) ^ 2 ^ n) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one y.2.1 hy1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  have far := h y hyU (squareHomeo ^ n) (Subgroup.npow_mem_zpowers _ n)
  rw [Subtype.dist_eq, square_pow, square_pow, Real.dist_eq, abs_lt] at far
  have e : ((1 : I) : ℝ) ^ 2 ^ n = 1 := one_pow _
  rw [e] at far
  linarith [far.2]

/-- Step 3: there is no such distance for the square. -/
theorem square_no_distance :
    ¬ ∃ D : I → I → ℝ, IsDistance D ∧ Gives D ∧ Keeps square D := by
  rintro ⟨D, hD, gives, kept⟩
  refine square_no_margin (margin_of_kept hD gives fun g hg => ?_)
  -- the homeomorphisms that keep `D` form a group
  let S : Subgroup (I ≃ₜ I) :=
    { carrier := {g | Keeps g D}
      mul_mem' := fun {a b} ha hb x y => (ha (b x) (b y)).trans (hb x y)
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {a} ha x y => by
        have := ha (a⁻¹ x) (a⁻¹ y)
        simpa using this.symm }
  exact (Subgroup.zpowers_le (H := S)).mpr (show Keeps squareHomeo D from kept) hg

/-- Certifies `x.top.mapping.hidden-distance.solution`. -/
theorem solution :
    (∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] (G : Subgroup (X ≃ₜ X)),
      (CommonMargin G →
        (∀ x y, IsLUB (range fun g : G => dist ((g : X ≃ₜ X) x) ((g : X ≃ₜ X) y)) (worst G x y)) ∧
        IsDistance (worst G) ∧ Gives (worst G) ∧ ∀ g ∈ G, Keeps g (worst G)) ∧
      ((∃ D : X → X → ℝ, IsDistance D ∧ Gives D ∧ ∀ g ∈ G, Keeps g D) → CommonMargin G)) ∧
    ¬ ∃ D : I → I → ℝ, IsDistance D ∧ Gives D ∧ Keeps (fun x => square x) D :=
  ⟨fun _ _ _ _ G => ⟨fun hG => ⟨fun x y => isLUB_ciSup (bounded G x y), worst_isDistance G,
      worst_gives hG, fun _ => worst_kept⟩,
    fun ⟨_, hD, gives, kept⟩ => margin_of_kept hD gives kept⟩, square_no_distance⟩

end Arche.Lessons.Next.N4Mapping.HiddenDistance
