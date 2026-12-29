import Arche.Lessons.Contractions.Picard

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

/-- The upper end may be infinity. -/
def span (a : ℝ) (b : WithTop ℝ) : Set ℝ := {t | a ≤ t ∧ (t : WithTop ℝ) < b}

structure Law (a : ℝ) (b : WithTop ℝ) (U : Set E) (F : ℝ × E → E) : Prop where
  start : (a : WithTop ℝ) < b
  region : IsOpen U
  cont : ContinuousOn F (span a b ×ˢ U)
  lip : ∀ c : ℝ, a < c → (c : WithTop ℝ) < b → ∀ z r, closedBall z r ⊆ U →
    ∃ L : ℝ, ∀ t ∈ Icc a c, ∀ u ∈ closedBall z r, ∀ v ∈ closedBall z r,
      ‖F (t,u) - F (t,v)‖ ≤ L * ‖u-v‖

structure Solves (F : ℝ × E → E) (U : Set E) (S : Set ℝ) (x : ℝ → E) : Prop where
  maps : MapsTo x S U
  deriv : ∀ t ∈ S, HasDerivWithinAt x (F (t,x t)) S t

structure Starts (a : ℝ) (b : WithTop ℝ) (S : Set ℝ) : Prop where
  interval : OrdConnected S
  left : a ∈ S
  sub : S ⊆ span a b
  more : ∃ t ∈ S, a < t

/-- Equality of solutions means equality on their domain. -/
structure Maximal (F : ℝ × E → E) (U : Set E) (a : ℝ) (b : WithTop ℝ) (p : E)
    (ω : WithTop ℝ) (x : ℝ → E) : Prop where
  pos : (a : WithTop ℝ) < ω
  le : ω ≤ b
  sol : Solves F U (span a ω) x
  initial : x a = p
  restrict : ∀ S y, Starts a b S → Solves F U S y → y a = p →
    S ⊆ span a ω ∧ EqOn y x S

def affine (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (s : ℝ × E) := A s.1 s.2 + g s.1

def UniqueOn (F : ℝ × E → E) (a : ℝ) (p : E) (S : Set ℝ) : Prop :=
  ∃ x, Solves F univ S x ∧ x a = p ∧
    ∀ y, Solves F univ S y → y a = p → EqOn y x S

lemma later (h : (a : WithTop ℝ) < b) : ∃ c : ℝ, a < c ∧ (c : WithTop ℝ) < b := by
  obtain ⟨u,hu,ub⟩ := exists_between h
  obtain ⟨c,rfl,cb⟩ := WithTop.lt_iff_exists_coe.mp ub
  exact ⟨c,WithTop.coe_lt_coe.mp hu,cb⟩

lemma toSpan (h : (c : WithTop ℝ) < b) : Icc a c ⊆ span a b :=
  fun _ ht => ⟨ht.1,(WithTop.coe_le_coe.mpr ht.2).trans_lt h⟩

lemma starts (ha : (a : WithTop ℝ) < ω) (hb : ω ≤ b) : Starts a b (span a ω) := by
  obtain ⟨t,at',ht⟩ := later ha
  exact ⟨⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1,
    (WithTop.coe_le_coe.mpr hz.2).trans_lt hy.2⟩⟩,⟨le_rfl,ha⟩,
    fun _ hu => ⟨hu.1,hu.2.trans_le hb⟩,t,⟨at'.le,ht⟩,at'⟩

lemma startsIcc (ac : a < c) (cb : (c : WithTop ℝ) < b) : Starts a b (Icc a c) :=
  ⟨ordConnected_Icc,left_mem_Icc.mpr ac.le,toSpan cb,c,right_mem_Icc.mpr ac.le,ac⟩

omit [FiniteDimensional ℝ E] in
lemma Solves.mono {T : Set ℝ} (h : Solves F U S x) (sub : T ⊆ S) : Solves F U T x :=
  ⟨fun _ ht => h.maps (sub ht),fun t ht => (h.deriv t (sub ht)).mono sub⟩

omit [FiniteDimensional ℝ E] in
lemma Solves.cont (h : Solves F U S x) : ContinuousOn x S :=
  fun t ht => (h.deriv t ht).continuousWithinAt
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

