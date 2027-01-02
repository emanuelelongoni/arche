import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Shared

/-! Step 5. Smooth loads and weak derivative tests in L²(U). -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.TestSpace

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


open scoped InnerProductSpace
variable {U : Set Plane}

def smoothLoads (U : Set Plane) : Submodule ℝ (L U) where
  carrier := {A | ∃ f, IsTest U f ∧ A =ᵐ[volume.restrict U] f}
  zero_mem' := ⟨0, SobolevSpaces.Shared.isTest_zero.1, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro A B ⟨f, hf, a⟩ ⟨g, hg, b⟩
    have h := (SobolevSpaces.Shared.IsTest.add_smul hf hg 1).1
    rw [one_smul] at h
    exact ⟨f + g, h, (Lp.coeFn_add _ _).trans (a.add b)⟩
  smul_mem' := by
    rintro c A ⟨f, hf, a⟩
    have h := (SobolevSpaces.Shared.IsTest.add_smul SobolevSpaces.Shared.isTest_zero.1 hf c).1
    rw [zero_add] at h
    exact ⟨c • f, h, (Lp.coeFn_smul _ _).trans (a.const_smul _)⟩

def test {φ : Scalar} (t : IsTest U φ) : L U := (t.memLp _).toLp _

lemma test_ae {φ : Scalar} (t : IsTest U φ) : test t =ᵐ[volume.restrict U] φ :=
  MemLp.coeFn_toLp _

lemma separate (o : IsOpen U) {F : L U}
    (h : ∀ φ, ∀ t : IsTest U φ, ⟪F, test t⟫ = 0) : F = 0 := by
  have a : F =ᵐ[volume.restrict U] 0 := by
    apply ae_zero_test o (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp F).locallyIntegrable (by norm_num)))
    exact fun φ t => (inner_ae .rfl (test_ae t)).symm.trans (h φ t)
  exact Lp.ext (a.trans (Lp.coeFn_zero _ _ _).symm)

/-- Test functions are dense even if the boundary is irregular. -/
lemma loads (o : IsOpen U) (F : L U) :
    ∃ f : ℕ → L U, (∀ j, f j ∈ smoothLoads U) ∧ Tendsto f atTop (𝓝 F) := by
  have e : (smoothLoads U).topologicalClosure = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [Submodule.orthogonal_closure, eq_bot_iff]
    intro A a
    change A = 0
    exact (separate o fun φ t =>
      ((smoothLoads U).mem_orthogonal' A).mp a _ ⟨φ, t, test_ae t⟩)
  have f : F ∈ (smoothLoads U).topologicalClosure := by rw [e]; trivial
  exact mem_closure_iff_seq_limit.mp f

def coord (U : Set Plane) (i : Fin 2) : G U →L[ℝ] L U :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).compLpL 2 _

lemma coord_ae {g : Vector} {v : G U} (a : v =ᵐ[volume.restrict U] g) (i : Fin 2) :
    coord U i v =ᵐ[volume.restrict U] (fun x => g x i) :=
  ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).coeFn_compLp' v).trans
    (a.mono fun _ h => by dsimp only; rw [h]; rfl)

def Entry (v : G U) (i j : Fin 2) (A : L U) : Prop :=
  ∀ φ, ∀ t : IsTest U φ, ⟪coord U i v, test (t.pderiv j)⟫ = -⟪A, test t⟫

variable {v w : G U} {i j : Fin 2} {A B : L U}

lemma entry_iff {g : Vector} {a : Scalar} (hv : v =ᵐ[volume.restrict U] g)
    (ha : A =ᵐ[volume.restrict U] a) :
    Entry v i j A ↔ WeakDeriv U j (fun x => g x i) a := by
  unfold Entry WeakDeriv
  apply forall_congr'
  intro φ
  apply forall_congr'
  intro t
  rw [inner_ae (coord_ae hv _) (test_ae _), inner_ae ha (test_ae _)]

lemma Entry.sub (ha : Entry v i j A) (hb : Entry w i j B) : Entry (v - w) i j (A - B) := by
  intro φ t
  rw [map_sub, inner_sub_left, inner_sub_left, ha φ t, hb φ t]
  ring

lemma Entry.unique (o : IsOpen U) (ha : Entry v i j A) (hb : Entry v i j B) : A = B := by
  apply sub_eq_zero.mp
  apply separate o
  intro φ t
  rw [inner_sub_left, neg_inj.mp ((ha φ t).symm.trans (hb φ t)), sub_self]

lemma Entry.limit {s : ℕ → G U} {a : ℕ → L U} (h : ∀ n, Entry (s n) i j (a n))
    (hs : Tendsto s atTop (𝓝 v)) (ha : Tendsto a atTop (𝓝 A)) : Entry v i j A := by
  intro φ t
  exact tendsto_nhds_unique_of_eventuallyEq
    ((((coord U i).continuous.tendsto _).comp hs).inner tendsto_const_nhds)
    (ha.inner tendsto_const_nhds).neg (.of_forall fun n => h n φ t)

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.TestSpace
