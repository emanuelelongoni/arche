import Arche.Lessons.SimplicialSets.Horns
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic

/-!
# The group of loops in a Kan complex

Part (a) of `cat.simplicial.fundamental-group`: all laws of the group are read from tetrahedra.
The corners of a tetrahedron are `0, 1, 2, 3`, all equal to `x`, and its edges are named
`01 = a`, `12 = b`, `23 = c`, `02 = d`, `13 = e`, `03 = h`.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.LoopGroup

open Horns

variable {X : SSet.{u}} {x : X _⦋0⦌}

/-- A loop at `x`: an edge `f` with `d_0 f = d_1 f = x`. -/
@[ext]
structure Loop (X : SSet.{u}) (x : X _⦋0⦌) where
  /-- the edge -/
  edge : X _⦋1⦌
  d0 : X.δ 0 edge = x
  d1 : X.δ 1 edge = x

/-- The loop `1 = s_0 x`. -/
def Loop.one (x : X _⦋0⦌) : Loop X x where
  edge := X.σ 0 x
  d0 := SSet.δ_comp_σ_self_apply (S := X) 0 x
  d1 := SSet.δ_comp_σ_succ_apply (S := X) 0 x

/-- `(f, g, h) ∈ T`: there is a triangle with `d_2 σ = f`, `d_0 σ = g`, `d_1 σ = h`. -/
def T (f g h : Loop X x) : Prop :=
  ∃ σ : X _⦋2⦌, X.δ 2 σ = f.edge ∧ X.δ 0 σ = g.edge ∧ X.δ 1 σ = h.edge

/-- `f ∼ g` if `(f, 1, g) ∈ T`. -/
def Sim (f g : Loop X x) : Prop := T f (Loop.one x) g

/-! ### Step 1: three faces of a tetrahedron give the fourth -/

/-- A horn in dimension `3`: three triangles `t i`, `i ≠ k`, whose common edges agree. -/
theorem fill3 (hX : IsKan X) (k : Fin 4) (t : Fin 4 → X _⦋2⦌)
    (ht : ∀ i j : Fin 3, i ≤ j → i.castSucc ≠ k → j.succ ≠ k →
      X.δ i (t j.succ) = X.δ j (t i.castSucc)) :
    ∃ τ : X _⦋3⦌, ∀ i, i ≠ k → X.δ i τ = t i :=
  hX 2 k (fun i _ => t i) fun i j hi hj hij => ht i j hij hi hj

/-- The faces of a triangle of a tetrahedron. -/
theorem edge_edge (τ : X _⦋3⦌) (i j : Fin 3) (h : i ≤ j) :
    X.δ i (X.δ j.succ τ) = X.δ j (X.δ i.castSucc τ) := SSet.δ_comp_δ_apply h τ

variable {a b c d e h : Loop X x}

/-- The face `023` is missing. -/
theorem rule_dch (hX : IsKan X) (h₁ : T a b d) (h₂ : T b c e) (h₃ : T a e h) : T d c h := by
  obtain ⟨s3, p2, p0, p1⟩ := h₁
  obtain ⟨s0, q2, q0, q1⟩ := h₂
  obtain ⟨s2, r2, r0, r1⟩ := h₃
  obtain ⟨τ, hτ⟩ := fill3 hX 1 ![s0, s0, s2, s3] (by
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact absurd rfl hi
      | exact absurd rfl hj
      | exact r0.trans q1.symm
      | exact p0.trans q2.symm
      | exact p2.trans r2.symm)
  have t0 : X.δ 0 τ = s0 := hτ 0 (by decide)
  have t2 : X.δ 2 τ = s2 := hτ 2 (by decide)
  have t3 : X.δ 3 τ = s3 := hτ 3 (by decide)
  refine ⟨X.δ 1 τ, ?_, ?_, ?_⟩
  · exact (edge_edge τ 1 2 (by decide)).symm.trans ((congrArg (X.δ 1) t3).trans p1)
  · exact (edge_edge τ 0 0 le_rfl).trans ((congrArg (X.δ 0) t0).trans q0)
  · exact (edge_edge τ 1 1 le_rfl).symm.trans ((congrArg (X.δ 1) t2).trans r1)

/-- The face `013` is missing. -/
theorem rule_aeh (hX : IsKan X) (h₁ : T a b d) (h₂ : T b c e) (h₄ : T d c h) : T a e h := by
  obtain ⟨s3, p2, p0, p1⟩ := h₁
  obtain ⟨s0, q2, q0, q1⟩ := h₂
  obtain ⟨s1, r2, r0, r1⟩ := h₄
  obtain ⟨τ, hτ⟩ := fill3 hX 2 ![s0, s1, s0, s3] (by
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact absurd rfl hi
      | exact absurd rfl hj
      | exact r0.trans q0.symm
      | exact p0.trans q2.symm
      | exact p1.trans r2.symm)
  have t0 : X.δ 0 τ = s0 := hτ 0 (by decide)
  have t1 : X.δ 1 τ = s1 := hτ 1 (by decide)
  have t3 : X.δ 3 τ = s3 := hτ 3 (by decide)
  refine ⟨X.δ 2 τ, ?_, ?_, ?_⟩
  · exact (edge_edge τ 2 2 le_rfl).symm.trans ((congrArg (X.δ 2) t3).trans p2)
  · exact (edge_edge τ 0 1 (by decide)).trans ((congrArg (X.δ 1) t0).trans q1)
  · exact (edge_edge τ 1 1 le_rfl).trans ((congrArg (X.δ 1) t1).trans r1)

/-- The face `012` is missing. -/
theorem rule_abd (hX : IsKan X) (h₂ : T b c e) (h₃ : T a e h) (h₄ : T d c h) : T a b d := by
  obtain ⟨s0, q2, q0, q1⟩ := h₂
  obtain ⟨s2, p2, p0, p1⟩ := h₃
  obtain ⟨s1, r2, r0, r1⟩ := h₄
  obtain ⟨τ, hτ⟩ := fill3 hX 3 ![s0, s1, s2, s0] (by
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact absurd rfl hj
      | exact r0.trans q0.symm
      | exact p0.trans q1.symm
      | exact p1.trans r1.symm)
  have t0 : X.δ 0 τ = s0 := hτ 0 (by decide)
  have t1 : X.δ 1 τ = s1 := hτ 1 (by decide)
  have t2 : X.δ 2 τ = s2 := hτ 2 (by decide)
  refine ⟨X.δ 3 τ, ?_, ?_, ?_⟩
  · exact (edge_edge τ 2 2 le_rfl).trans ((congrArg (X.δ 2) t2).trans p2)
  · exact (edge_edge τ 0 2 (by decide)).trans ((congrArg (X.δ 2) t0).trans q2)
  · exact (edge_edge τ 1 2 (by decide)).trans ((congrArg (X.δ 2) t1).trans r2)

/-- The face `123` is missing. -/
theorem rule_bce (hX : IsKan X) (h₁ : T a b d) (h₃ : T a e h) (h₄ : T d c h) : T b c e := by
  obtain ⟨s3, q2, q0, q1⟩ := h₁
  obtain ⟨s2, p2, p0, p1⟩ := h₃
  obtain ⟨s1, r2, r0, r1⟩ := h₄
  obtain ⟨τ, hτ⟩ := fill3 hX 0 ![s1, s1, s2, s3] (by
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact absurd rfl hi
      | exact p1.trans r1.symm
      | exact q1.trans r2.symm
      | exact q2.trans p2.symm)
  have t1 : X.δ 1 τ = s1 := hτ 1 (by decide)
  have t2 : X.δ 2 τ = s2 := hτ 2 (by decide)
  have t3 : X.δ 3 τ = s3 := hτ 3 (by decide)
  refine ⟨X.δ 0 τ, ?_, ?_, ?_⟩
  · exact (edge_edge τ 0 2 (by decide)).symm.trans ((congrArg (X.δ 0) t3).trans q0)
  · exact (edge_edge τ 0 0 le_rfl).symm.trans ((congrArg (X.δ 0) t1).trans r0)
  · exact (edge_edge τ 0 1 (by decide)).symm.trans ((congrArg (X.δ 0) t2).trans p0)

/-- `(f, 1, f) ∈ T`, shown by `s_1 f`. -/
theorem T_one_right (f : Loop X x) : T f (Loop.one x) f := by
  refine ⟨X.σ 1 f.edge, ?_, ?_, ?_⟩
  · exact SSet.δ_comp_σ_succ_apply (S := X) 1 f.edge
  · exact (SSet.δ_comp_σ_of_le_apply (S := X) (i := 0) (j := 0) le_rfl f.edge).trans
      (congrArg (X.σ 0) f.d0)
  · exact SSet.δ_comp_σ_self_apply (S := X) 1 f.edge

/-- `(1, f, f) ∈ T`, shown by `s_0 f`. -/
theorem T_one_left (f : Loop X x) : T (Loop.one x) f f := by
  refine ⟨X.σ 0 f.edge, ?_, ?_, ?_⟩
  · exact (SSet.δ_comp_σ_of_gt_apply (S := X) (i := 1) (j := 0) (by decide) f.edge).trans
      (congrArg (X.σ 0) f.d1)
  · exact SSet.δ_comp_σ_self_apply (S := X) 0 f.edge
  · exact SSet.δ_comp_σ_succ_apply (S := X) 0 f.edge

/-! ### Step 2: an equivalence relation -/

theorem sim_symm (hX : IsKan X) {f g : Loop X x} (hfg : Sim f g) : Sim g f :=
  rule_dch hX (a := f) (b := Loop.one x) (c := Loop.one x) (d := g) (e := Loop.one x) (h := f)
    hfg (T_one_right _) (T_one_right f)

theorem sim_trans (hX : IsKan X) {f g k : Loop X x} (hfg : Sim f g) (hgk : Sim g k) : Sim f k :=
  rule_aeh hX (a := f) (b := Loop.one x) (c := Loop.one x) (d := g) (e := Loop.one x) (h := k)
    hfg (T_one_right _) hgk

/-- `∼` is an equivalence relation. -/
theorem sim_equivalence (hX : IsKan X) (x : X _⦋0⦌) : Equivalence (Sim (X := X) (x := x)) :=
  ⟨T_one_right, sim_symm hX, sim_trans hX⟩

/-! ### Step 3: the product is defined -/

/-- A horn in dimension `2`: two edges `t i`, `i ≠ k`, whose common corner agrees. -/
theorem fill2 (hX : IsKan X) (k : Fin 3) (t : Fin 3 → Loop X x) :
    ∃ σ : X _⦋2⦌, ∀ i, i ≠ k → X.δ i σ = (t i).edge := by
  refine hX 1 k (fun i _ => (t i).edge) fun i j hi hj hij => ?_
  have key : ∀ (i : Fin 2) (f : Loop X x), X.δ i f.edge = x := by
    intro i f
    fin_cases i
    exacts [f.d0, f.d1]
  exact (key _ _).trans (key _ _).symm

/-- For loops `f, g` there is `h` with `(f, g, h) ∈ T`. -/
theorem exists_mul (hX : IsKan X) (f g : Loop X x) : ∃ h, T f g h := by
  obtain ⟨σ, hσ⟩ := fill2 hX 1 ![g, f, f]
  have h0 : X.δ 0 σ = g.edge := hσ 0 (by decide)
  have h2 : X.δ 2 σ = f.edge := hσ 2 (by decide)
  refine ⟨⟨X.δ 1 σ, ?_, ?_⟩, σ, h2, h0, rfl⟩
  · exact (SSet.δ_comp_δ_apply (S := X) (i := 0) (j := 0) le_rfl σ).trans
      ((congrArg (X.δ 0) h0).trans g.d0)
  · exact (SSet.δ_comp_δ_apply (S := X) (i := 1) (j := 1) le_rfl σ).symm.trans
      ((congrArg (X.δ 1) h2).trans f.d1)

/-- Any two products of `f` and `g` are equivalent. -/
theorem mul_unique (hX : IsKan X) {f g h h' : Loop X x} (H : T f g h) (H' : T f g h') : Sim h h' :=
  rule_dch hX (a := f) (b := g) (c := Loop.one x) (d := h) (e := g) (h := h') H (T_one_right g) H'

/-- A loop equivalent to a product of `f` and `g` is a product of `f` and `g`. -/
theorem mul_of_sim (hX : IsKan X) {f g h h' : Loop X x} (H : T f g h) (H' : Sim h h') : T f g h' :=
  rule_aeh hX (a := f) (b := g) (c := Loop.one x) (d := h) (e := g) (h := h') H (T_one_right g) H'

theorem mul_congr_right (hX : IsKan X) {f g g' h : Loop X x} (H : T f g h) (hg : Sim g g') :
    T f g' h :=
  rule_aeh hX (a := f) (b := g) (c := Loop.one x) (d := h) (e := g') (h := h) H hg (T_one_right h)

theorem mul_congr_left (hX : IsKan X) {f f' g h : Loop X x} (H : T f g h) (hf : Sim f f') :
    T f' g h :=
  rule_dch hX (a := f) (b := Loop.one x) (c := g) (d := f') (e := g) (h := h) hf (T_one_left g) H

/-! ### Step 4: the group -/

/-- The equivalence relation `∼`. -/
def setoid (hX : IsKan X) (x : X _⦋0⦌) : Setoid (Loop X x) := ⟨Sim, sim_equivalence hX x⟩

/-- The set `π₁(X, x)` of the classes of loops in a Kan complex. -/
def Pi1 (hX : IsKan X) (x : X _⦋0⦌) : Type u := Quotient (setoid hX x)

/-- The class `[f]`. -/
def Pi1.mk (hX : IsKan X) (f : Loop X x) : Pi1 hX x := Quotient.mk (setoid hX x) f

theorem mk_eq_iff (hX : IsKan X) {f g : Loop X x} : Pi1.mk hX f = Pi1.mk hX g ↔ Sim f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := setoid hX x) h⟩

theorem mk_surjective (hX : IsKan X) (p : Pi1 hX x) : ∃ f, Pi1.mk hX f = p := Quotient.exists_rep p

/-- The product of classes: `[f][g] = [h]` for any `h` with `(f, g, h) ∈ T`. -/
noncomputable def mul (hX : IsKan X) : Pi1 hX x → Pi1 hX x → Pi1 hX x :=
  Quotient.lift₂ (s₁ := setoid hX x) (s₂ := setoid hX x)
    (fun f g => Pi1.mk hX (exists_mul hX f g).choose) fun f g f' g' hf hg =>
      (mk_eq_iff hX).2 (mul_unique hX
        (mul_congr_right hX (mul_congr_left hX (exists_mul hX f g).choose_spec hf) hg)
        (exists_mul hX f' g').choose_spec)

theorem mul_mk (hX : IsKan X) {f g h : Loop X x} (H : T f g h) :
    mul hX (Pi1.mk hX f) (Pi1.mk hX g) = Pi1.mk hX h :=
  (mk_eq_iff hX).2 (mul_unique hX (exists_mul hX f g).choose_spec H)

/-- A filler of `Λ_0[2]` with `x₀₁ = f`, `x₀₂ = 1` gives `g` with `(f, g, 1) ∈ T`. -/
theorem exists_right_inverse (hX : IsKan X) (f : Loop X x) : ∃ g, T f g (Loop.one x) := by
  obtain ⟨σ, hσ⟩ := fill2 hX 0 ![f, Loop.one x, f]
  have h1 : X.δ 1 σ = (Loop.one x).edge := hσ 1 (by decide)
  have h2 : X.δ 2 σ = f.edge := hσ 2 (by decide)
  refine ⟨⟨X.δ 0 σ, ?_, ?_⟩, σ, h2, rfl, h1⟩
  · exact (SSet.δ_comp_δ_apply (S := X) (i := 0) (j := 0) le_rfl σ).symm.trans
      ((congrArg (X.δ 0) h1).trans (Loop.one x).d0)
  · exact (SSet.δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) σ).symm.trans
      ((congrArg (X.δ 0) h2).trans f.d0)

/-- A filler of `Λ_2[2]` with `x₁₂ = f`, `x₀₂ = 1` gives `g'` with `(g', f, 1) ∈ T`. -/
theorem exists_left_inverse (hX : IsKan X) (f : Loop X x) : ∃ g', T g' f (Loop.one x) := by
  obtain ⟨σ, hσ⟩ := fill2 hX 2 ![f, Loop.one x, f]
  have h0 : X.δ 0 σ = f.edge := hσ 0 (by decide)
  have h1 : X.δ 1 σ = (Loop.one x).edge := hσ 1 (by decide)
  refine ⟨⟨X.δ 2 σ, ?_, ?_⟩, σ, rfl, h0, h1⟩
  · exact (SSet.δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) σ).trans
      ((congrArg (X.δ 1) h0).trans f.d1)
  · exact (SSet.δ_comp_δ_apply (S := X) (i := 1) (j := 1) le_rfl σ).trans
      ((congrArg (X.δ 1) h1).trans (Loop.one x).d1)

/-- The group `π₁(X, x)`. The class of `1` is neutral, and the associative law is the rule of step 1
for `a, b, c`. -/
noncomputable instance group (hX : IsKan X) (x : X _⦋0⦌) : Group (Pi1 hX x) :=
  have inverse (p : Pi1 hX x) : ∃ q, mul hX q p = Pi1.mk hX (Loop.one x) := by
    obtain ⟨f, rfl⟩ := mk_surjective hX p
    obtain ⟨g', hg'⟩ := exists_left_inverse hX f
    exact ⟨_, mul_mk hX hg'⟩
  letI : Mul (Pi1 hX x) := ⟨mul hX⟩
  letI : One (Pi1 hX x) := ⟨Pi1.mk hX (Loop.one x)⟩
  letI : Inv (Pi1 hX x) := ⟨fun p => (inverse p).choose⟩
  Group.ofLeftAxioms
    (by
      intro p q r
      obtain ⟨a, rfl⟩ := mk_surjective hX p
      obtain ⟨b, rfl⟩ := mk_surjective hX q
      obtain ⟨c, rfl⟩ := mk_surjective hX r
      obtain ⟨d, hd⟩ := exists_mul hX a b
      obtain ⟨e, he⟩ := exists_mul hX b c
      obtain ⟨h, hh⟩ := exists_mul hX a e
      change mul hX (mul hX _ _) _ = mul hX _ (mul hX _ _)
      rw [mul_mk hX hd, mul_mk hX he, mul_mk hX hh, mul_mk hX (rule_dch hX hd he hh)])
    (by
      intro p
      obtain ⟨f, rfl⟩ := mk_surjective hX p
      exact mul_mk hX (T_one_left f))
    (fun p => (inverse p).choose_spec)

/-- `[f][g] = [h]` exactly for `(f, g, h) ∈ T`. -/
theorem mk_mul_mk_iff (hX : IsKan X) {f g h : Loop X x} :
    Pi1.mk hX f * Pi1.mk hX g = Pi1.mk hX h ↔ T f g h := by
  refine ⟨fun H => ?_, mul_mk hX⟩
  obtain ⟨k, hk⟩ := exists_mul hX f g
  exact mul_of_sim hX hk ((mk_eq_iff hX).1 ((mul_mk hX hk).symm.trans H))

theorem one_eq (hX : IsKan X) (x : X _⦋0⦌) : (1 : Pi1 hX x) = Pi1.mk hX (Loop.one x) := rfl

end Arche.Lessons.SimplicialSets.LoopGroup
