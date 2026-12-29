import Arche.Lessons.Astra.TopCellsLTopologyCategories1.ReadCycle
import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Addition

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Recover

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Straighten Prism Deform Point Absolute Image AddPieces ReadCycle Addition

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable [PathConnectedSpace X] (h : ConnectedBelow x (n+1)) (T : Chart (n+1))

/-- The sum of the normalized, straightened simplices with the original
integer coefficients. -/
def normalizedSum (h : ConnectedBelow x (n+1)) : Chain X (n+2) →ₗ[ℤ] AZ X (n+1) :=
  Finsupp.linearCombination ℤ fun φ => Image.z (basedEnd h φ)

lemma sum_unit (φ : C(Δ (n+2),X)) :
    normalizedSum h (unitC φ) = Image.z (basedEnd h φ) := by simp [normalizedSum,unitC]

lemma residual (y : Chain X (n+2)) :
    ∃ a : ℤ, R h _ y - raw X _ (normalizedSum h y) = a • pt x (n+2) := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add y z hy hz =>
    obtain ⟨a,p⟩ := hy
    obtain ⟨b,t⟩ := hz
    refine ⟨a+b,?_⟩
    rw [add_smul,← p,← t,map_add,map_add,map_add]
    abel
  | single φ a =>
    have e : (Finsupp.single φ a : Chain X (n+2)) = a • unitC φ := by simp [unitC]
    refine ⟨a,?_⟩
    rw [e,map_smul,map_smul,map_smul,R_unit,sum_unit,raw_z,normalized]
    change a • unitC (rho h φ) - a • (unitC (rho h φ) - _) = _
    rw [← smul_sub,sub_sub_cancel]

lemma same_class (y : AZ X (n+1)) :
    project X _ (normalizedSum h (raw X _ y)) = project X _ y := by
  let z := raw X _ y
  have e : bd ℤ X (n+1) z = 0 := abs_bd y
  obtain ⟨a,t⟩ := residual h z
  have l : bd ℤ X (n+1) (R h _ z - raw X _ (normalizedSum h z)) = 0 := by
    rw [map_sub,R_bd,e,map_zero,abs_bd,sub_zero]
  obtain ⟨b,w⟩ := constant_bounds a t l
  refine (project_eq _ _).mpr ⟨D h _ z - b,?_⟩
  rw [map_sub,w,difference h e]
  change _ = raw X _ (normalizedSum h z) - z
  abel

def descend (T : Chart (n+1)) (x : X) : A n X x →ₗ[ℤ] HAbs ℤ X (n+1) :=
  let L := Group.Abelianization.lift (hMap T x)
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Multiplicative.toAdd (L (Additive.toMul a))
      map_zero' := congrArg Multiplicative.toAdd (map_one L)
      map_add' := fun a b => congrArg Multiplicative.toAdd (map_mul L a.toMul b.toMul) }

omit [PathConnectedSpace X] in
lemma descend_class (a : π_ (n+1) X x) : descend T x (ab a) = hurewicz T a := rfl

lemma sum_eq (y : Chain X (n+2)) :
    descend T x (ReadCycle.read h T y) = project X _ (normalizedSum h y) := by
  refine hom_ext (f := descend T x ∘ₗ ReadCycle.read h T)
    (g := project X _ ∘ₗ normalizedSum h) (fun φ => ?_) y
  change descend T x (ReadCycle.read h T (unitC φ)) = project X _ (normalizedSum h (unitC φ))
  rw [read_unit,sum_unit,symb,descend_class,on_class]
  rfl

theorem right (y : HAbs ℤ X (n+1)) : descend T x (q h T y) = y := by
  obtain ⟨z,rfl⟩ := project_surj y
  rw [q_on,sum_eq,same_class]

include h in
theorem onto : Function.Surjective (hMap T x) := by
  intro y
  obtain ⟨a,e⟩ := Group.Abelianization.surjective_of _ (q h T y.toAdd).toMul
  have t : ab a = q h T y.toAdd := congrArg Additive.ofMul e
  have p := right h T y.toAdd
  rw [← t,descend_class] at p
  exact ⟨a,congrArg Multiplicative.ofAdd p⟩

include h in
theorem kernel : (hMap T x).ker = commutator (π_ (n+1) X x) := by
  refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker _)
  rw [← Group.Abelianization.ker_of]
  intro a m
  have v := MonoidHom.mem_ker.mp m
  have w : hurewicz T a = 0 := congrArg Multiplicative.toAdd v
  apply MonoidHom.mem_ker.mpr
  have l := left h T a
  rw [w,map_zero] at l
  exact congrArg Additive.toMul l.symm

theorem higher (h : ConnectedBelow x (n+2)) (T : Chart (n+2)) :
    Function.Bijective (hMap T x) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ?_,onto h T⟩
  rw [kernel h T,commutator_eq_bot]

omit [PathConnectedSpace X] in
lemma absolute_vanishes (e : Subsingleton (HRed ℤ X (n+2))) :
    Subsingleton (HAbs ℤ X (n+1)) := by
  have t (a : HAbs ℤ X (n+1)) : a = 0 := by
    obtain ⟨y,rfl⟩ := project_surj a
    have m : raw X _ y ∈ Z (Pairs.all (Sing ℤ X)) (Pairs.none (Sing ℤ X)) (n+2) :=
      ⟨trivial,(Submodule.mem_bot ℤ).mpr (abs_bd y)⟩
    obtain ⟨b,_,u,hu,hb⟩ := mem_B.mp ((cls_zero _).mp (e.elim (cls m) 0))
    have l := (Submodule.mem_bot ℤ).mp hu
    subst u
    rw [← map_zero (project X (n+1))]
    refine (project_eq _ _).mpr ⟨b,?_⟩
    rw [map_zero,sub_zero]
    exact (add_zero (bd ℤ X (n+2) b)).symm.trans hb
  exact ⟨fun a b => (t a).trans (t b).symm⟩
