import Arche.Lessons.Adjunctions.FourForms
import Mathlib.Topology.Category.TopCat.Basic

/-!
Certificate for `cat.partners.false-discrete`. `TopCat.discrete` is the functor that gives each set the
discrete topology. A universal arrow is the condition (b) of `cat.adjunction.four-forms`, whose
certificate is used, as in the prose. In Lean, `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.Discrete

open CategoryTheory Arche.Lessons.Adjunctions

universe u

/-- The set `{0, 1, 1/2, 1/3, …}` on the real line. -/
def points : Set ℝ := {t | t = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ t = 1 / n}

/-- The space `X`, with the topology of the real line. -/
abbrev X : TopCat.{0} := TopCat.of points

def zero : X := ⟨0, Or.inl rfl⟩

/-- The point `1/n`. -/
noncomputable def pt (n : ℕ) (hn : 1 ≤ n) : X := ⟨1 / n, Or.inr ⟨n, hn, rfl⟩⟩

theorem pt_ne_zero (n : ℕ) (hn : 1 ≤ n) : zero ≠ pt n hn := by
  intro h
  have h' : (0 : ℝ) = 1 / n := congrArg Subtype.val h
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

/-- Step 1. The set `{1/n}` is open and closed in `X`. -/
theorem clopen (n : ℕ) (hn : 1 ≤ n) : IsClopen ({pt n hn} : Set X) := by
  refine ⟨isClosed_singleton, ?_⟩
  -- `1/n` is the only point `t` with `t > 1/(n+1)` and `(n-1) t < 1`.
  have cut : ({pt n hn} : Set X) =
      (fun t : X => (t : ℝ)) ⁻¹' ({t | 1 / ((n : ℝ) + 1) < t} ∩ {t | ((n : ℝ) - 1) * t < 1}) := by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    ext t
    constructor
    · rintro rfl
      refine ⟨one_div_lt_one_div_of_lt n0 (lt_add_one _), ?_⟩
      change ((n : ℝ) - 1) * (1 / n) < 1
      rw [mul_one_div, div_lt_one n0]
      linarith
    · rintro ⟨low, high⟩
      obtain ⟨t, rfl | ⟨m, hm, rfl⟩⟩ := t
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact absurd low (not_lt.mpr this.le)
      · have m0 : (0 : ℝ) < m := by exact_mod_cast hm
        change 1 / ((n : ℝ) + 1) < 1 / m at low
        change ((n : ℝ) - 1) * (1 / m) < 1 at high
        rw [one_div_lt_one_div (by positivity) m0] at low
        rw [mul_one_div, div_lt_one m0] at high
        have a : m < n + 1 := by exact_mod_cast low
        have b : n < m + 1 := by
          have : (n : ℝ) < m + 1 := by linarith
          exact_mod_cast this
        obtain rfl : m = n := by omega
        rfl
  rw [cut]
  exact ((isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const)).preimage continuous_subtypeVal

open Classical in
/-- Step 1. The function that is `1` at `1/n` and `0` elsewhere, to the discrete space `{0, 1}`. -/
noncomputable def f (n : ℕ) (hn : 1 ≤ n) : X ⟶ TopCat.discrete.obj (Fin 2) :=
  TopCat.ofHom ⟨fun t => (if t = pt n hn then 1 else 0 : Fin 2), by
    have h : IsLocallyConstant fun t : X => (if t = pt n hn then 1 else 0 : Fin 2) := by
      rw [IsLocallyConstant.iff_exists_open]
      intro t
      by_cases e : t = pt n hn
      · exact ⟨_, (clopen n hn).isOpen, e, fun s hs => (ite_eq_left hs).trans (ite_eq_left e).symm⟩
      · exact ⟨_, (clopen n hn).compl.isOpen, e, fun s hs => (ite_eq_right hs).trans (ite_eq_right e).symm⟩
    exact continuous_def.mpr fun s _ => h s⟩

/-- Step 2. There is no universal continuous map from `X` to a discrete space. -/
theorem noUniversal (S : Type) (m : X ⟶ TopCat.discrete.obj S) :
    ¬ FourForms.Universal TopCat.discrete X S m := by
  intro univ
  -- `u(0) ≠ u(1/n)`, because `f_n` separates the two points.
  have apart (n : ℕ) (hn : 1 ≤ n) : m zero ≠ m (pt n hn) := by
    obtain ⟨h, hh⟩ := (univ (Fin 2)).2 (f n hn)
    have value (t : X) : h (m t) = f n hn t := ConcreteCategory.congr_hom hh t
    intro same
    have : f n hn zero = f n hn (pt n hn) := by
      rw [← value, ← value]
      exact congrArg h same
    have a : f n hn zero = (0 : Fin 2) := ite_eq_right (pt_ne_zero n hn)
    have b : f n hn (pt n hn) = (1 : Fin 2) := ite_eq_left rfl
    rw [a, b] at this
    exact absurd this (by decide : (0 : Fin 2) ≠ 1)
  -- `{0}` is the inverse image of the open set `{u(0)}`.
  have single : ({zero} : Set X) = m ⁻¹' {m zero} := by
    ext t
    constructor
    · rintro rfl
      rfl
    · intro ht
      obtain ⟨t, rfl | ⟨n, hn, rfl⟩⟩ := t
      · rfl
      · exact absurd (Eq.symm ht) (apart n hn)
  have isOpen : IsOpen ({zero} : Set X) := by
    rw [single]
    exact (isOpen_discrete _).preimage m.hom.continuous
  -- But every open set around `0` contains some `1/n`.
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.mp isOpen zero rfl
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt pos
  have near : pt (n + 1) (by omega) ∈ Metric.ball zero ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |1 / ((n + 1 : ℕ) : ℝ) - 0| < ε
    rw [sub_zero, abs_of_pos (by positivity)]
    push_cast
    exact hn
  exact pt_ne_zero _ _ (ball near).symm

/-- Step 3. If all components are open, the map to the discrete set of components is universal. -/
theorem components (Y : TopCat.{u}) (isOpen : ∀ y : Y, IsOpen (connectedComponent y)) :
    ∃ m : Y ⟶ TopCat.discrete.obj (ConnectedComponents Y),
      (∀ y, m y = ConnectedComponents.mk y) ∧ FourForms.Universal TopCat.discrete Y _ m := by
  -- It is continuous: it is constant on the open set `connectedComponent y`.
  have cont : IsLocallyConstant (ConnectedComponents.mk : Y → ConnectedComponents Y) := by
    rw [IsLocallyConstant.iff_exists_open]
    exact fun y => ⟨_, isOpen y, mem_connectedComponent, fun z hz =>
      ConnectedComponents.coe_eq_coe'.mpr hz⟩
  let m : Y ⟶ TopCat.discrete.obj (ConnectedComponents Y) :=
    @TopCat.ofHom Y (ConnectedComponents Y) _ ⊥ (@ContinuousMap.mk _ _ _ ⊥ ConnectedComponents.mk
      (@continuous_def _ _ _ ⊥ _ |>.mpr fun s _ => cont s))
  refine ⟨m, fun _ => rfl, fun S => ⟨fun h k same => ?_, fun g => ?_⟩⟩
  · -- Every component has a point, so there is at most one factor.
    ext y
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    exact ConcreteCategory.congr_hom same y
  · -- A continuous map to a discrete space is constant on each component.
    have const (y z : Y) (h : ConnectedComponents.mk y = ConnectedComponents.mk z) : g y = g z := by
      have image : IsPreconnected (g '' connectedComponent z) :=
        isPreconnected_connectedComponent.image _ g.hom.continuous.continuousOn
      exact image.subsingleton ⟨y, ConnectedComponents.coe_eq_coe'.mp h, rfl⟩
        ⟨z, mem_connectedComponent, rfl⟩
    refine ⟨↾fun q => g (Function.surjInv ConnectedComponents.surjective_coe q), ?_⟩
    ext y
    exact const _ _ (Function.surjInv_eq ConnectedComponents.surjective_coe _)

/-- `cat.partners.false-discrete.witness`. The functor that gives each set the discrete topology has no
left adjoint: the space `X` has no universal continuous map to a discrete space. If all components of a
space are open, the map to the discrete set of components is universal. -/
theorem falseDiscrete :
    (∀ n hn, IsClopen ({pt n hn} : Set X)) ∧
    (∀ (S : Type) (m : X ⟶ TopCat.discrete.obj S), ¬ FourForms.Universal TopCat.discrete X S m) ∧
    (¬ ∃ F : TopCat.{0} ⥤ Type, Nonempty (F ⊣ TopCat.discrete)) ∧
    ∀ Y : TopCat.{u}, (∀ y : Y, IsOpen (connectedComponent y)) →
      ∃ m : Y ⟶ TopCat.discrete.obj (ConnectedComponents Y),
        (∀ y, m y = ConnectedComponents.mk y) ∧ FourForms.Universal TopCat.discrete Y _ m := by
  refine ⟨clopen, noUniversal, fun adj => ?_, components⟩
  obtain ⟨S, m, univ⟩ := (FourForms.four TopCat.discrete).2.1.mpr adj X
  exact noUniversal S m univ

end Arche.Lessons.Next.N6Partners.Discrete
