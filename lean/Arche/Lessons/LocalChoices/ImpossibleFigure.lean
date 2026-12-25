import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic
import Arche.Lessons.Sheaves.Cech

/-! # x.top.choices.impossible-figure.solution: is this a picture of a solid thing? -/

open TopologicalSpace
noncomputable section
namespace Arche.Lessons.LocalChoices.ImpossibleFigure
open Arche.Lessons.Sheaves

/-- The positive numbers, a group with multiplication. -/
abbrev Pos : Type := {x : ℝ // 0 < x}

instance : IsTopologicalGroup Pos where
  continuous_mul := ((continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_inv := (continuous_subtypeVal.inv₀ fun x : Pos => x.2.ne').subtype_mk _

/-- A drawing on `X` (for the problem an open set of the plane) in `m` pieces: the distances `r i` seen
in the piece `P i`, and the numbers `d i j` with `r_j = d_{ij} r_i` on `P_i ∩ P_j`. If this set is
empty, nothing is said about `d i j`. -/
structure Drawing (X : Type) [TopologicalSpace X] (m : ℕ) where
  P : Fin m → Opens X
  cover : ⨆ i, P i = ⊤
  conn : ∀ i j, P i ⊓ P j = ⊥ ∨ IsConnected ((P i ⊓ P j : Opens X) : Set X)
  r : ∀ i, P i → Pos
  cont : ∀ i, Continuous (r i)
  d : Fin m → Fin m → Pos
  rel : ∀ i j (x : X) (hi : x ∈ P i) (hj : x ∈ P j), r j ⟨x, hj⟩ = d i j * r i ⟨x, hi⟩

variable {X : Type} [TopologicalSpace X] {m : ℕ} (D : Drawing X m)
namespace Drawing

/-- `P_i` and `P_j` meet. -/
def Meet (i j : Fin m) : Prop := ∃ x, x ∈ D.P i ∧ x ∈ D.P j

/-- The distances agree on `P_i ∩ P_j` after the pieces are enlarged by the numbers `l`. -/
def AgreeOn (l : Fin m → Pos) (i j : Fin m) : Prop :=
  ∀ (x : X) (hi : x ∈ D.P i) (hj : x ∈ D.P j), l i * D.r i ⟨x, hi⟩ = l j * D.r j ⟨x, hj⟩

/-! ## Step 1: enlarging -/

/-- The enlarged distances agree on `P_i ∩ P_j` if and only if `λ_i = λ_j d_{ij}`. -/
lemma agreeOn_iff (l : Fin m → Pos) (i j : Fin m) :
    D.AgreeOn l i j ↔ (D.Meet i j → l i = l j * D.d i j) := by
  constructor
  · rintro h ⟨x, hi, hj⟩
    have := h x hi hj
    rw [D.rel i j x hi hj, ← mul_assoc] at this
    exact mul_right_cancel this
  · intro h x hi hj
    rw [D.rel i j x hi hj, h ⟨x, hi, hj⟩, mul_assoc]

/-- Part (a). -/
theorem partA : (∃ l : Fin m → Pos, ∀ i j, D.AgreeOn l i j) ↔
    ∃ l : Fin m → Pos, ∀ i j, D.Meet i j → D.d i j = l i / l j := by
  refine exists_congr fun l => forall₂_congr fun i j => (D.agreeOn_iff l i j).trans
    (imp_congr_right fun _ => ?_)
  rw [eq_div_iff_mul_eq', eq_comm, mul_comm]

/-- `d_{ij} d_{jk} = d_{ik}` wherever three pieces meet. -/
lemma cocycle (i j k : Fin m) (h : ∃ x, x ∈ D.P i ∧ x ∈ D.P j ∧ x ∈ D.P k) :
    D.d i j * D.d j k = D.d i k := by
  obtain ⟨x, hi, hj, hk⟩ := h
  have h1 := D.rel i k x hi hk
  rw [D.rel j k x hj hk, D.rel i j x hi hj, ← mul_assoc] at h1
  rw [mul_comm]
  exact mul_right_cancel h1

/-- The numbers `d_{ij}` as constant sections over `P_i ∩ P_j`, in any sheaf of functions that
contains the constants. The positive numbers are written additively. -/
def coc (S : LocalCondition X (Additive Pos))
    (hS : ∀ (U : Opens X) (a : Additive Pos), (fun _ : U => a) ∈ S.good U) :
    Z1 (functions S) D.P :=
  ⟨fun i j => ⟨fun _ => .ofMul (D.d i j), hS _ _⟩, fun i j k => Subtype.ext (funext fun x =>
    congrArg Additive.ofMul (D.cocycle i j k ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩))⟩

/-- The class of the numbers `d_{ij}` with locally constant factors. -/
def constantClass : H (constantSheaf X (Additive Pos)) D.P 1 :=
  cls _ _ (D.coc (constantCondition X _) fun _ a => IsLocallyConstant.const a)

/-- The class of the numbers `d_{ij}` with continuous factors. -/
def continuousClass : H (continuousSheaf X (Additive Pos)) D.P 1 :=
  cls _ _ (D.coc (continuousCondition X _) fun _ _ => continuous_const)

/-- The question is whether the cocycle is a coboundary, `d_{ij} = b_j / b_i` with `b_i = 1 / λ_i`.
Locally constant functions `b_i` are numbers, since every piece `P_i = P_i ∩ P_i` is connected. -/
theorem constantClass_eq_zero_iff : D.constantClass = 0 ↔
    ∃ l : Fin m → Pos, ∀ i j, D.Meet i j → D.d i j = l i / l j := by
  refine (cls_eq_zero_iff _).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    have const (i : Fin m) : ∃ b : Pos, ∀ x, (g i).1 x = Additive.ofMul b := by
      by_cases ne : Nonempty (D.P i)
      · obtain ⟨x₀⟩ := ne
        refine ⟨((g i).1 x₀).toMul, fun x => ?_⟩
        have c : IsPreconnected ((D.P i : Opens X) : Set X) := by
          have := D.conn i i
          rw [inf_idem] at this
          exact this.elim (fun h => by rw [h]; exact isPreconnected_empty) fun h => h.isPreconnected
        have := isPreconnected_iff_preconnectedSpace.1 c
        exact IsLocallyConstant.apply_eq_of_preconnectedSpace (g i).2 x x₀
      · exact ⟨1, fun x => (ne ⟨x⟩).elim⟩
    choose b hb using const
    refine ⟨fun i => (b i)⁻¹, fun i j ⟨x, hi, hj⟩ => ?_⟩
    have e : Additive.ofMul (D.d i j) = (g j).1 ⟨x, hj⟩ - (g i).1 ⟨x, hi⟩ :=
      congrFun (congrArg Subtype.val (hg i j)) ⟨x, hi, hj⟩
    rw [hb, hb] at e
    have e' : D.d i j = b j / b i := e
    rw [e', div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_comm]
  · rintro ⟨l, hl⟩
    refine ⟨fun i => ⟨fun _ => .ofMul (l i)⁻¹, IsLocallyConstant.const _⟩, fun i j =>
      Subtype.ext (funext fun x => ?_)⟩
    change Additive.ofMul (D.d i j) = Additive.ofMul ((l j)⁻¹ / (l i)⁻¹)
    rw [hl i j ⟨x.1, x.2.1, x.2.2⟩, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_comm]

/-! ## Step 2: three pieces -/

lemma d_self {i : Fin m} (h : D.Meet i i) : D.d i i = 1 := by
  obtain ⟨x, hi, -⟩ := h
  exact mul_eq_right.1 (D.rel i i x hi hi).symm

lemma d_symm {i j : Fin m} (h : D.Meet i j) : D.d j i = (D.d i j)⁻¹ := by
  obtain ⟨x, hi, hj⟩ := h
  rw [eq_inv_iff_mul_eq_one, ← D.cocycle j i j ⟨x, hj, hi, hj⟩ |>.trans (D.d_self ⟨x, hj, hj⟩)]

/-- The enlargements `1`, `1/d₁₂`, `1/(d₁₂ d₂₃)`. -/
def factors (D : Drawing X 3) : Fin 3 → Pos := ![1, (D.d 0 1)⁻¹, (D.d 0 1 * D.d 1 2)⁻¹]

/-- With these factors the conditions for the pairs `1,2` and `2,3` hold in any case. -/
lemma two_pairs (D : Drawing X 3) : D.AgreeOn D.factors 0 1 ∧ D.AgreeOn D.factors 1 2 := by
  refine ⟨(D.agreeOn_iff _ _ _).2 fun _ => ?_, (D.agreeOn_iff _ _ _).2 fun _ => ?_⟩
  · simp [factors]
  · simp [factors]

/-- Part (b): the condition for three pieces, of which any two meet. -/
theorem partB (D : Drawing X 3) (meet : ∀ i j, D.Meet i j) :
    (∃ l : Fin 3 → Pos, ∀ i j, D.Meet i j → D.d i j = l i / l j) ↔
      D.d 0 1 * D.d 1 2 * D.d 2 0 = 1 := by
  constructor
  · rintro ⟨l, hl⟩
    rw [hl _ _ (meet 0 1), hl _ _ (meet 1 2), hl _ _ (meet 2 0), div_mul_div_cancel,
      div_mul_div_cancel, div_self']
  · intro h
    have a01 : D.d 0 1 = D.factors 0 / D.factors 1 := by simp [factors]
    have a12 : D.d 1 2 = D.factors 1 / D.factors 2 := by simp [factors]
    have a20 : D.d 2 0 = D.factors 2 / D.factors 0 := by
      rw [eq_inv_of_mul_eq_one_right h]; simp [factors]
    refine ⟨D.factors, fun i j _ => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (D.d_self (meet 0 0)).trans (div_self' _).symm
    · exact a01
    · exact (D.d_symm (meet 2 0)).trans ((congrArg _ a20).trans (inv_div _ _))
    · exact (D.d_symm (meet 0 1)).trans ((congrArg _ a01).trans (inv_div _ _))
    · exact (D.d_self (meet 1 1)).trans (div_self' _).symm
    · exact a12
    · exact a20
    · exact (D.d_symm (meet 1 2)).trans ((congrArg _ a12).trans (inv_div _ _))
    · exact (D.d_self (meet 2 2)).trans (div_self' _).symm

/-- If all three numbers are greater than `1`, no enlargements make the three corners fit. -/
theorem impossible (D : Drawing X 3) (meet : ∀ i j, D.Meet i j) (h01 : 1 < D.d 0 1)
    (h12 : 1 < D.d 1 2) (h20 : 1 < D.d 2 0) : ¬ ∃ l : Fin 3 → Pos, ∀ i j, D.AgreeOn l i j := by
  rw [partA, D.partB meet]
  exact (one_lt_mul'' (one_lt_mul'' h01 h12) h20).ne'

/-- Any two pieces fit together. -/
theorem any_two (i j : Fin m) (h : i ≠ j) : ∃ l : Fin m → Pos, D.AgreeOn l i j := by
  refine ⟨Function.update 1 i (D.d i j), (D.agreeOn_iff _ _ _).2 fun _ => ?_⟩
  rw [Function.update_self, Function.update_of_ne h.symm, Pi.one_apply, one_mul]

/-! ## Step 3: deforming -/

/-- Part (c): with `λ_i = 1 / r_i` all distances are `1`. -/
theorem partC : ∃ l : ∀ i, D.P i → Pos, (∀ i, Continuous (l i)) ∧
    (∀ i x, l i x * D.r i x = 1) ∧
    ∀ i j (x : X) (hi : x ∈ D.P i) (hj : x ∈ D.P j),
      l i ⟨x, hi⟩ * D.r i ⟨x, hi⟩ = l j ⟨x, hj⟩ * D.r j ⟨x, hj⟩ :=
  ⟨fun i x => (D.r i x)⁻¹, fun i => (D.cont i).inv, fun _ _ => inv_mul_cancel _,
    fun _ _ _ _ _ => (inv_mul_cancel _).trans (inv_mul_cancel _).symm⟩

/-- With continuous factors the class is trivial: `d_{ij} = r_j / r_i`. -/
theorem continuousClass_eq_zero : D.continuousClass = 0 :=
  (cls_eq_zero_iff _).2 ⟨fun i => ⟨fun x => .ofMul (D.r i x), D.cont i⟩, fun i j =>
    Subtype.ext (funext fun x => congrArg Additive.ofMul
      (eq_div_of_mul_eq' (D.rel i j x.1 x.2.1 x.2.2).symm))⟩

end Drawing

/-- Certifies `x.top.choices.impossible-figure.solution`: (a) with its meaning in the language of
covers; (b) with the case of three numbers greater than `1`, and the two pairs that always fit; (c). -/
theorem solution :
    (∀ {m : ℕ} (D : Drawing X m),
      ((∃ l : Fin m → Pos, ∀ i j, D.AgreeOn l i j) ↔
        ∃ l : Fin m → Pos, ∀ i j, D.Meet i j → D.d i j = l i / l j) ∧
      (D.constantClass = 0 ↔ ∃ l : Fin m → Pos, ∀ i j, D.Meet i j → D.d i j = l i / l j) ∧
      (∃ l : ∀ i, D.P i → Pos, (∀ i, Continuous (l i)) ∧ (∀ i x, l i x * D.r i x = 1) ∧
        ∀ i j (x : X) (hi : x ∈ D.P i) (hj : x ∈ D.P j),
          l i ⟨x, hi⟩ * D.r i ⟨x, hi⟩ = l j ⟨x, hj⟩ * D.r j ⟨x, hj⟩) ∧
      D.continuousClass = 0) ∧
    ∀ D : Drawing X 3, (∀ i j, D.Meet i j) →
      ((∃ l : Fin 3 → Pos, ∀ i j, D.Meet i j → D.d i j = l i / l j) ↔
        D.d 0 1 * D.d 1 2 * D.d 2 0 = 1) ∧
      (1 < D.d 0 1 → 1 < D.d 1 2 → 1 < D.d 2 0 →
        ¬ ∃ l : Fin 3 → Pos, ∀ i j, D.AgreeOn l i j) ∧
      (∀ i j, i ≠ j → ∃ l : Fin 3 → Pos, D.AgreeOn l i j) ∧
      ∃ l : Fin 3 → Pos, D.AgreeOn l 0 1 ∧ D.AgreeOn l 1 2 :=
  ⟨fun D => ⟨D.partA, D.constantClass_eq_zero_iff, D.partC, D.continuousClass_eq_zero⟩,
    fun D meet => ⟨D.partB meet, D.impossible meet, D.any_two, D.factors, D.two_pairs⟩⟩

end Arche.Lessons.LocalChoices.ImpossibleFigure
