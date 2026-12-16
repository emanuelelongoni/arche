import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Perm.Basic

/-! B, Exercise 6.4. The two diagonal fillings need no associativity. -/
namespace Arche.Interchange

theorem diagonals {A : Type*} (H V : A → A → A) (e : A)
    (hu : ∀ a, H e a = a ∧ H a e = a)
    (vu : ∀ a, V e a = a ∧ V a e = a)
    (grid : ∀ a b c d, H (V a c) (V b d) = V (H a b) (H c d)) :
    H = V ∧ (∀ x y, H x y = H y x) ∧ (∀ x y, V x y = V y x) := by
  have agree (x y) : H x y = V x y := by
    simpa only [(hu x).2, (hu y).1, (vu x).2, (vu y).1] using grid x e e y
  have cross (x y) : H x y = V y x := by
    simpa only [(hu x).2, (hu y).1, (vu x).1, (vu y).2] using grid e y x e
  exact ⟨funext fun x => funext (agree x), fun x y => (cross x y).trans (agree y x).symm,
    fun x y => (agree x y).symm.trans (cross x y)⟩

abbrev Lights := Equiv.Perm (Fin 3)
def across (a b : Lights) := a * b
def down (a b : Lights) := b * a
def p : Lights := Equiv.swap 0 1
def q : Lights := Equiv.swap 1 2

theorem switches :
    (∀ a, across 1 a = a ∧ across a 1 = a ∧ down 1 a = a ∧ down a 1 = a) ∧
    across p q 0 = 1 ∧ down p q 0 = 2 ∧
    across p q ≠ down p q ∧ across p q ≠ across q p ∧ down p q ≠ down q p ∧
    across (down p 1) (down 1 q) ≠ down (across p 1) (across 1 q) := by
  have unit (a : Lights) : across 1 a = a ∧ across a 1 = a ∧ down 1 a = a ∧ down a 1 = a :=
    ⟨one_mul a, mul_one a, mul_one a, one_mul a⟩
  have f : across p q 0 = 1 := by decide
  have g : down p q 0 = 2 := by decide
  have ne : across p q ≠ down p q := by
    intro same
    have eq := congrArg (fun r : Lights => r 0) same
    exact (by decide : (1 : Fin 3) ≠ 2) (f.symm.trans (eq.trans g))
  refine ⟨unit, f, g, ne, ne, ne.symm, ?_⟩
  rw [(unit p).2.2.2, (unit q).2.2.1, (unit p).2.1, (unit q).1]
  exact ne

noncomputable section
open unitInterval

section
variable {Y : Type*} [TopologicalSpace Y] {o : Y}

/-- s chooses a loop, t traverses it. Both endpoints in ΩY are the constant loop. -/
abbrev Square (o : Y) := Path (Path.refl o) (Path.refl o)
abbrev Classes (o : Y) := Path.Homotopic.Quotient (Path.refl o) (Path.refl o)

def turn (f : Square o) : Square o where
  toFun s := {
    toFun t := f t s
    continuous_toFun := by fun_prop
    source' := by rw [f.source]; rfl
    target' := by rw [f.target]; rfl }
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : I × I => f z.2 z.1)
    fun_prop
  source' := by ext t; exact (f t).source
  target' := by ext t; exact (f t).target

theorem turn_apply (f : Square o) (s t : I) : turn f s t = f t s := rfl
theorem turn_twice (f : Square o) : turn (turn f) = f := by ext; rfl

theorem turn_constant : turn (Path.refl (Path.refl o)) = Path.refl (Path.refl o) := rfl

def vertical (f g : Square o) := turn ((turn f).trans (turn g))

/-- Swap s and t at every deformation time u. -/
def turnFamily {f g : Square o} (F : f.Homotopy g) : (turn f).Homotopy (turn g) where
  toFun z := {
    toFun t := F (z.1, t) z.2
    continuous_toFun := by fun_prop
    source' := by rw [F.source]; rfl
    target' := by rw [F.target]; rfl }
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (I × I) × I => F (z.1.1, z.2) z.1.2)
    fun_prop
  map_zero_left s := by ext t; exact congrArg (fun r : Path o o => r s) (F.apply_zero t)
  map_one_left s := by ext t; exact congrArg (fun r : Path o o => r s) (F.apply_one t)
  prop' u s hs := by
    ext t
    change F (u, t) s = f t s
    rcases hs with rfl | hs
    · rw [(F (u,t)).source, (f t).source]
    · rw [Set.mem_singleton_iff] at hs
      rw [hs, (F (u,t)).target, (f t).target]

theorem turn_homotopic {f g : Square o} (h : f.Homotopic g) :
    (turn f).Homotopic (turn g) := Nonempty.map turnFamily h

theorem descend {f f' g g' : Square o} (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (f.trans g).Homotopic (f'.trans g') ∧
    (vertical f g).Homotopic (vertical f' g') :=
  ⟨hf.hcomp hg, turn_homotopic ((turn_homotopic hf).hcomp (turn_homotopic hg))⟩

abbrev mk (f : Square o) := Path.Homotopic.Quotient.mk f
def blank : Classes o := mk (Path.refl _)
def H (x y : Classes o) := x.trans y
def T (x : Classes o) : Classes o := Quotient.map turn
  (fun (_ _ : Square o) h => turn_homotopic h) x
def V (x y : Classes o) := T (H (T x) (T y))

theorem representative (f g : Square o) :
    H (mk f) (mk g) = mk (f.trans g) ∧ V (mk f) (mk g) = mk (vertical f g) :=
  ⟨rfl, rfl⟩

theorem twice (x : Classes o) : T (T x) = x := by
  induction x using Path.Homotopic.Quotient.ind with
  | mk f => exact congrArg mk (turn_twice f)

theorem pause (x : Classes o) : H blank x = x ∧ H x blank = x :=
  ⟨x.refl_trans, x.trans_refl⟩

theorem units (x : Classes o) :
    (H blank x = x ∧ H x blank = x) ∧ (V blank x = x ∧ V x blank = x) := by
  have fixed : T (blank : Classes o) = blank := rfl
  refine ⟨pause x, ?_⟩
  unfold V
  rw [fixed, (pause (T x)).1, (pause (T x)).2, twice]
  exact ⟨rfl, rfl⟩

/-- Two independent half-interval decisions. On a seam take the first half. -/
theorem quadrants (a b c d : Square o) :
    (vertical a c).trans (vertical b d) = vertical (a.trans b) (c.trans d) := by
  ext s t
  unfold vertical
  rw [Path.trans_apply, turn_apply, Path.trans_apply]
  split_ifs <;> simp only [turn_apply, Path.trans_apply] <;> split_ifs <;> rfl

theorem onClasses (a b c d : Classes o) :
    H (V a c) (V b d) = V (H a b) (H c d) := by
  induction a using Path.Homotopic.Quotient.ind
  induction b using Path.Homotopic.Quotient.ind
  induction c using Path.Homotopic.Quotient.ind
  induction d using Path.Homotopic.Quotient.ind
  exact congrArg mk (quadrants _ _ _ _)

theorem squares (x y : Classes o) :
    H x y = V x y ∧ H x y = H y x ∧ V x y = V y x := by
  obtain ⟨same, hc, vc⟩ := diagonals (H (o := o)) V blank
    (fun z => (units z).1) (fun z => (units z).2) onClasses
  exact ⟨congrFun (congrFun same x) y, hc x y, vc x y⟩

theorem doubleLoops (x y : FundamentalGroup (Path o o) (Path.refl o)) : x * y = y * x :=
  congrArg FundamentalGroup.fromPath (squares y.toPath x.toPath).2.1

end

universe u

structure Based where
  carrier : Type u
  [space : TopologicalSpace carrier]
  point : carrier
attribute [instance] Based.space

def iter : ℕ → Based.{u} → Based.{u}
  | 0, X => X
  | m + 1, X =>
    let Y := iter m X
    { carrier := Path Y.point Y.point, point := Path.refl Y.point }

/-- The loop model for the group in dimension m+2, without a shift hypothesis. -/
abbrev Higher (m : ℕ) (X : Based) :=
  FundamentalGroup (Path (iter m X).point (iter m X).point) (Path.refl (iter m X).point)

theorem higher (m : ℕ) (X : Based) (p q : Higher m X) : p * q = q * p := doubleLoops p q

/-- B's unit sphere with first coordinate distinguished. -/
def unitSphere (n : ℕ) := {v : Fin (n + 1) → ℝ | ∑ i, (v i)^2 = 1}

def pole (n : ℕ) : ↥(unitSphere n) :=
  ⟨fun i => if i = 0 then 1 else 0, by simp [unitSphere]⟩

abbrev BasedMaps (n : ℕ) (X : Based) :=
  {f : C(↥(unitSphere n), X.carrier) // f (pole n) = X.point}

def sphereSetoid (n : ℕ) (X : Based) : Setoid (BasedMaps n X) where
  r f g := f.val.HomotopicRel g.val {pole n}
  iseqv := ⟨fun f => .refl f.val, fun h => h.symm, fun h k => h.trans k⟩

def SphereClasses (n : ℕ) (X : Based) := Quotient (sphereSetoid n X)

/-- The identification F in the iteration following B Theorem 6.4 is quoted.
We use exactly the multiplication pulled back from the loop model. -/
theorem sphere (m : ℕ) (X : Based) (F : SphereClasses (m + 2) X ≃ Higher m X)
    (x y : SphereClasses (m + 2) X) :
    F.symm (F x * F y) = F.symm (F y * F x) :=
  congrArg F.symm (higher m X (F x) (F y))

end
end Arche.Interchange
