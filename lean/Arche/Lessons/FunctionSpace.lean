import Arche.Lessons.Category.Evaluation
import Arche.Lessons.Family

/-! M096. Concrete Top arrows, ordinary products and the hom-set definition of
adjunction. The first three results vary the mapping topology explicitly. -/
namespace Arche.FunctionSpace

open MapFamily
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {Z W D : Type*} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace D]

/-- From evaluation to any parameter space, in any universe. -/
theorem feedFamily (τ : TopologicalSpace C(X, Y)) :
    letI : TopologicalSpace C(X, Y) := τ
    Continuous (fun p : X × C(X, Y) => p.2 p.1) →
    ∀ a : Z → C(X, Y), Continuous a → Continuous (fun p : X × Z => a p.2 p.1) := by
  let : TopologicalSpace C(X, Y) := τ
  intro reader a ha
  exact reader.comp (continuous_fst.prodMk (ha.comp continuous_snd))

/-- The identity itself appears among the families indexed at this universe. -/
theorem identityTest (τ : TopologicalSpace C(X, Y)) :
    letI : TopologicalSpace C(X, Y) := τ
    (∀ (P : Type (max u v)) [TopologicalSpace P] (a : P → C(X, Y)), Continuous a →
      Continuous (fun p : X × P => a p.2 p.1)) ↔
      Continuous (fun p : X × C(X, Y) => p.2 p.1) := by
  let : TopologicalSpace C(X, Y) := τ
  constructor
  · intro test
    exact test C(X, Y) id continuous_id
  · intro h P _
    exact feedFamily τ h

/-- Swap the pair before evaluating to use the function-first failure. -/
theorem pointwiseIdentity :
    letI : TopologicalSpace C(ℝ, ℝ) := pointwise ℝ ℝ
    Continuous (id : C(ℝ, ℝ) → C(ℝ, ℝ)) ∧
      ¬ Continuous (fun p : ℝ × C(ℝ, ℝ) => p.2 p.1) := by
  let : TopologicalSpace C(ℝ, ℝ) := pointwise ℝ ℝ
  refine ⟨continuous_id, fun h => ?_⟩
  have wrong : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) :=
    h.comp (continuous_snd.prodMk continuous_fst)
  exact pointwiseFails wrong.continuousAt

/-- The tube argument supplies continuity without any local hypothesis. -/
def takeRows (g : C(X × Z, Y)) : C(Z, C(X, Y)) := ⟨rows g, MapFamily.split g⟩

variable [WeaklyLocallyCompactSpace X] [T2Space X]

/-- At this step the required reader uses the rectangle proof. -/
def readRows (a : C(Z, C(X, Y))) : C(X × Z, Y) :=
  ⟨fun p => a p.2 p.1, joinFamily a.continuous⟩

/-- Use the two Set computations after restoring the order of the inputs. -/
def correspondence : C(X × Z, Y) ≃ C(Z, C(X, Y)) where
  toFun := takeRows
  invFun := readRows
  left_inv g := by
    refine ContinuousMap.ext ?_
    rintro ⟨x, z⟩
    exact congrFun (Evaluation.chartTrip (fun p : Z × X => g (p.2, p.1))) (z, x)
  right_inv a := by
    refine ContinuousMap.ext fun z => ?_
    refine ContinuousMap.ext ?_
    intro x
    exact congrFun (congrFun (Evaluation.logbook (fun w y => a w y)).2 z) x

theorem inverseTrips (g : C(X × Z, Y)) (a : C(Z, C(X, Y))) :
    readRows (takeRows g) = g ∧ takeRows (readRows a) = a ∧
    Function.Bijective (takeRows : C(X × Z, Y) → C(Z, C(X, Y))) :=
  ⟨correspondence.left_inv g, correspondence.right_inv a, correspondence.bijective⟩

section
variable (X)
variable {A : Type*} [TopologicalSpace A]

/-- L keeps x and rewires only the dial. -/
def leftMap (u : C(W, Z)) : C(X × W, X × Z) :=
  ⟨fun p => (p.1, u p.2), continuous_fst.prodMk (u.continuous.comp continuous_snd)⟩

omit [WeaklyLocallyCompactSpace X] [T2Space X] in
theorem leftLaws (u : C(W, Z)) (u' : C(Z, A)) :
    leftMap X (ContinuousMap.id W) = ContinuousMap.id (X × W) ∧
    leftMap X (u'.comp u) = (leftMap X u').comp (leftMap X u) := by
  constructor
  · exact ContinuousMap.ext fun p => Eq.refl p
  · exact ContinuousMap.ext fun p => Eq.refl (p.1, u' (u p.2))

/-- Convert the result of joint evaluation, then take rows of the whole log. -/
def rightMap (v : C(Y, D)) : C(C(X, Y), C(X, D)) :=
  let e : C(X × C(X, Y), Y) := ⟨fun p => p.2 p.1, MapFamily.evaluate⟩
  takeRows (v.comp e)

theorem rightLaws (v : C(Y, D)) (v' : C(D, A)) :
    rightMap X (ContinuousMap.id Y) = ContinuousMap.id C(X, Y) ∧
    rightMap X (v'.comp v) = (rightMap X v').comp (rightMap X v) := by
  constructor
  · exact ContinuousMap.ext fun f => ContinuousMap.ext fun x => Eq.refl (f x)
  · exact ContinuousMap.ext fun f => ContinuousMap.ext fun x => Eq.refl (v' (v (f x)))
end

/-- Both orders give the same reading at every new setting and every point. -/
theorem naturality (u : C(W, Z)) (g : C(X × Z, Y)) (v : C(Y, D)) :
    takeRows (v.comp (g.comp (leftMap X u))) =
      (rightMap X v).comp ((takeRows g).comp u) := by
  refine ContinuousMap.ext fun w => ContinuousMap.ext fun x => ?_
  calc
    takeRows (v.comp (g.comp (leftMap X u))) w x = v (g (x, u w)) := rfl
    _ = v (takeRows g (u w) x) := rfl
    _ = (rightMap X v).comp ((takeRows g).comp u) w x := rfl

noncomputable def oldLog : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => p.1 + p.2, continuous_fst.add continuous_snd⟩

noncomputable def dial : C(ℝ, ℝ) := ⟨fun s => s^2, continuous_id.pow 2⟩
noncomputable def display : C(ℝ, ℝ) := ⟨fun y => -y, continuous_id.neg⟩

/-- Two continuous routes to one family, then evaluation on the moving pair. -/
theorem changedDisplay :
    let g := display.comp (oldLog.comp (leftMap ℝ dial))
    let a := (rightMap ℝ display).comp ((takeRows oldLog).comp dial)
    Continuous g ∧ (∀ x s, g (x, s) = -(x + s^2)) ∧
    Continuous (takeRows g) ∧ (∀ s x, takeRows g s x = -(x + s^2)) ∧
    (∀ t x, takeRows oldLog t x = x + t) ∧ Continuous (takeRows oldLog) ∧
    Continuous a ∧ takeRows g = a ∧ readRows a = g ∧
    Continuous (readRows a) ∧ (∀ s, readRows a (s, s) = -(s + s^2)) ∧
    Continuous (fun s => readRows a (s, s)) := by
  intro g a
  have logValue (x s : ℝ) : g (x, s) = -(x + s^2) := rfl
  have same : takeRows g = a := naturality dial oldLog display
  have recover : readRows a = g :=
    (congrArg readRows same.symm).trans (inverseTrips g a).1
  have move (s : ℝ) : readRows a (s, s) = -(s + s^2) := by
    rw [recover]
    exact logValue s s
  exact ⟨g.continuous, logValue, (takeRows g).continuous, fun s x => logValue x s,
    fun _ _ => rfl, (takeRows oldLog).continuous, a.continuous, same, recover,
    (readRows a).continuous, move, (readRows a).continuous.comp (continuous_id.prodMk continuous_id)⟩

/-- All the data of the hom-set adjunction in concrete spaces. The four
laws and bijection still hold when one of the arrow sets is empty. -/
theorem assembly (X Z W Y D A B : Type*) [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace D] [TopologicalSpace A]
    [TopologicalSpace B] [WeaklyLocallyCompactSpace X] [T2Space X] :
    (∀ g : C(X × Z, Y), readRows (takeRows g) = g) ∧
    (∀ a : C(Z, C(X, Y)), takeRows (readRows a) = a) ∧
    Function.Bijective (takeRows : C(X × Z, Y) → C(Z, C(X, Y))) ∧
    leftMap X (ContinuousMap.id W) = ContinuousMap.id (X × W) ∧
    (∀ (u : C(W, Z)) (u' : C(Z, A)), leftMap X (u'.comp u) = (leftMap X u').comp (leftMap X u)) ∧
    rightMap X (ContinuousMap.id Y) = ContinuousMap.id C(X, Y) ∧
    (∀ (v : C(Y, D)) (v' : C(D, B)), rightMap X (v'.comp v) = (rightMap X v').comp (rightMap X v)) ∧
    (∀ (u : C(W, Z)) (g : C(X × Z, Y)) (v : C(Y, D)),
      takeRows (v.comp (g.comp (leftMap X u))) = (rightMap X v).comp ((takeRows g).comp u)) :=
  ⟨correspondence.left_inv, correspondence.right_inv, correspondence.bijective,
    (leftLaws X (ContinuousMap.id W) (ContinuousMap.id W)).1,
    fun u u' => (leftLaws X u u').2,
    (rightLaws X (ContinuousMap.id Y) (ContinuousMap.id Y)).1,
    fun v v' => (rightLaws X v v').2, naturality⟩

end Arche.FunctionSpace
