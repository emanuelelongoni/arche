import Arche.Lessons.SurfaceWords.VanKampen
import Arche.Lessons.SurfaceWords.Discs

/-! Preparations for Step 4 of top.surfaces.van-kampen.proof: a loop as a map of the circle, the loops in
the punctured plane, and small rules for the classes of loops. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Discs
namespace Arche.Lessons.SurfaceWords.DiscLoop
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Classes of loops -/

/-- The homomorphism of the groups that a continuous map induces, if the base points are named. -/
abbrev push (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) : FundamentalGroup X x →* FundamentalGroup Y y :=
  FundamentalGroup.mapOfEq f h

lemma push_cls (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (p : Path x x) :
    push f h (cls p) = cls ((p.map f.continuous).cast h.symm h.symm) :=
  FundamentalGroup.mapOfEq_apply f h _

/-- The class of the loop does not change if the loop is written down in a different way. -/
lemma cls_congr {x : X} {p q : Path x x} (h : ∀ t, p t = q t) : cls p = cls q :=
  congrArg cls (Path.ext (funext h))

lemma push_eq {f : C(X, Y)} {x : X} {y : Y} (h : f x = y) {p : Path x x} {q : Path y y}
    (e : ∀ t, f (p t) = q t) : push f h (cls p) = cls q := by
  rw [push_cls]; exact cls_congr e

/-- In a simply connected space all loops are trivial, and so are their images. -/
lemma cls_null [SimplyConnectedSpace Z] (f : C(Z, X)) {x : X} (p : Path x x) (q : C(I, Z))
    (closed : q 0 = q 1) (h : ∀ t, f (q t) = p t) : cls p = 1 := by
  let q' : Path (q 0) (q 0) := ⟨q, rfl, closed.symm⟩
  have e : f (q 0) = x := (h 0).trans p.source
  rw [← push_eq e (p := q') h, Subsingleton.elim (cls q') 1, map_one]

/-- The class of the loop `ργρ⁻¹`. -/
def around {x y : X} (ρ : Path x y) (p : Path y y) : Path x x := ρ.trans (p.trans ρ.symm)

/-- Moving the base point along the path `ρ`. -/
def move {x y : X} (ρ : Path x y) : FundamentalGroup X y ≃* FundamentalGroup X x :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath ρ.symm

lemma move_cls {x y : X} (ρ : Path x y) (p : Path y y) : move ρ (cls p) = cls (around ρ p) := by
  refine (cls_eq.mpr (Path.Homotopic.Quotient.eq.mp ?_) :
    cls (ρ.symm.symm.trans (p.trans ρ.symm)) = _)
  rw [Path.symm_symm]; rfl

/-- A deformation `K` of a loop, whose base point moves on the path `ρ`. -/
lemma cls_deform (K : C(I × I, X)) {x y : X} (p : Path x x) (q : Path y y) (ρ : Path x y)
    (h0 : ∀ t, K (0, t) = p t) (h1 : ∀ t, K (1, t) = q t) (hl : ∀ s, K (s, 0) = ρ s)
    (hr : ∀ s, K (s, 1) = ρ s) : cls p = cls (around ρ q) := by
  let a : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod Path.id
  let b : Path ((0, 0) : I × I) (1, 0) := Path.id.prod (Path.refl 0)
  let c : Path ((1, 0) : I × I) (1, 1) := (Path.refl 1).prod Path.id
  let d : Path ((0, 1) : I × I) (1, 1) := Path.id.prod (Path.refl 1)
  have hx : K (0, 0) = x := (h0 0).trans p.source
  have hx' : K (0, 1) = x := (h0 1).trans p.target
  have key : a.Homotopic (b.trans (c.trans d.symm)) := by
    have : ContractibleSpace (I × I) := by
      have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
      infer_instance
    exact SimplyConnectedSpace.paths_homotopic _ _
  have := (key.map K).pathCast hx.symm hx'.symm
  have e : cls p = cls ((a.map K.continuous).cast hx.symm hx'.symm) := cls_congr fun t => (h0 t).symm
  rw [e, cls_eq.mpr this]
  refine cls_congr fun t => ?_
  unfold around
  rw [Path.map_trans, Path.map_trans]
  exact trans_congr hl (trans_congr h1 fun t => hr _) t

/-! ### The loop as a map of the circle -/

instance : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {y : Y} (w : Path y y)

/-- The map of the circle that belongs to the loop `w`. -/
def wrap : C(AddCircle (2 * Real.pi), Y) where
  toFun := AddCircle.liftIco (2 * Real.pi) 0 fun s => w.extend (s / (2 * Real.pi))
  continuous_toFun := AddCircle.liftIco_zero_continuous (by simp [Real.pi_ne_zero])
    (by fun_prop)

lemma wrap_def (a : AddCircle (2 * Real.pi)) :
    wrap w a = AddCircle.liftIco (2 * Real.pi) 0 (fun s => w.extend (s / (2 * Real.pi))) a := rfl

lemma wrap_apply (t : I) : wrap w ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) = w t := by
  have pi := Real.two_pi_pos
  rcases t.2.2.eq_or_lt with h | h
  · obtain rfl : t = 1 := Subtype.ext h
    have : ((2 * Real.pi * (1 : I) : ℝ) : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      simp
    rw [this]
    rw [wrap_def, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, pi⟩]
    simp
  · rw [wrap_def, AddCircle.liftIco_zero_coe_apply ⟨mul_nonneg pi.le t.2.1, ?_⟩]
    · rw [mul_div_cancel_left₀ _ pi.ne']; exact w.extend_apply t.2
    · nlinarith

/-- The angle of a complex number. -/
def angle (z : ℂ) : AddCircle (2 * Real.pi) := ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi))

lemma continuousOn_angle : ContinuousOn angle {0}ᶜ := fun _ hz =>
  (Complex.continuousAt_arg_coe_angle hz).continuousWithinAt

lemma angle_circ {r : ℝ} (hr : 0 < r) (t : ℝ) :
    angle ((r : ℂ) * circ 1 t) = ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) := by
  unfold angle
  rw [Complex.arg_ofReal_mul hr, circ_val, Nat.cast_one, div_one, Complex.arg_exp]
  refine (Real.Angle.coe_toIocMod _ _).trans ?_
  simp; rfl

/-- Each loop in the circle is homotopic to a power of the standard loop, so its image by `wrap w` is a
power of the class of `w`. -/
lemma cls_wrap (c : Path (((0 : ℝ) : AddCircle (2 * Real.pi))) ((0 : ℝ) : AddCircle (2 * Real.pi)))
    (h : wrap w ((0 : ℝ) : AddCircle (2 * Real.pi)) = y) :
    ∃ n : ℤ, push (wrap w) h (cls c) = cls w ^ n := by
  let s := AddCircle.zsmulLoop (2 * Real.pi) 0 1
  refine ⟨AddCircle.windingNumber (cls c), ?_⟩
  have e : cls c = cls s ^ AddCircle.windingNumber (cls c) := by
    apply (AddCircle.windingNumberIso _).injective
    rw [map_zpow]
    have : AddCircle.windingNumberIso _ (cls s) = Multiplicative.ofAdd 1 :=
      congrArg Multiplicative.ofAdd (AddCircle.windingNumber_zsmulLoop (p := 2 * Real.pi) 0 1)
    rw [this, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl
  conv_lhs => rw [e]
  rw [map_zpow]
  congr 1
  refine push_eq h fun t => ?_
  refine Eq.trans ?_ (wrap_apply w t)
  refine congrArg (wrap w) ?_
  refine (AddCircle.zsmulLoop_apply (2 * Real.pi) 0 1 t).trans ?_
  simp [mul_comm]

end
end Arche.Lessons.SurfaceWords.DiscLoop
