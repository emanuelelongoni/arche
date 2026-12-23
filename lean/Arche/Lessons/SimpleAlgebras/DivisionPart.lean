import Arche.Lessons.SimpleAlgebras.Shared
import Mathlib.Algebra.BrauerGroup.Defs

/-! Similar algebras and their division algebras: step 1 of `ring.simple-algebras.brauer.proof`.
The simple module over `Mₙ(D)` is `Dⁿ`, its endomorphisms form `Dᵒᵖ`, and so `Mₙ(D)` determines `D`. -/

namespace Arche.Lessons.SimpleAlgebras.DivisionPart
universe u
open TensorProduct Module MulOpposite
open Arche.Lessons.NoncommutativeRings Shared

/-- `D` is a division algebra: `D ≠ 0`, and every element other than `0` is a unit. -/
def IsDivision (D : Type*) [Ring D] : Prop := Nontrivial D ∧ ∀ x : D, x ≠ 0 → IsUnit x

lemma IsDivision.ofDivisionRing (D : Type*) [DivisionRing D] : IsDivision D :=
  ⟨inferInstance, fun _ h => h.isUnit⟩

lemma IsDivision.simple {D : Type*} [Ring D] (h : IsDivision D) : IsSimpleRing D := by
  classical
  have := h.1
  let _ : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun a => or_iff_not_imp_right.mpr (h.2 a)
  infer_instance

lemma IsDivision.equiv {D D' : Type*} [Ring D] [Ring D'] (h : IsDivision D) (e : D ≃+* D') :
    IsDivision D' :=
  have := h.1
  have := e.toEquiv.symm.nontrivial
  ⟨this, fun x hx => by
    simpa using (h.2 (e.symm x) (by simpa using hx)).map e⟩

section Column
variable {K D ι : Type*} [Field K] [Ring D] [Algebra K D] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The module `Dⁿ` over `Mₙ(D)` is simple. -/
lemma columnSimple (h : IsDivision D) : IsSimpleModule (Matrix ι ι D) (ι → D) := by
  have := h.1
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨inferInstance, fun v hv w => ?_⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨u,hu⟩ := h.2 (v j) hj
  refine ⟨Matrix.of fun i k => if k = j then w i * ↑u⁻¹ else 0, funext fun i => ?_⟩
  simp [LinearMap.toSpanSingleton_apply, Matrix.mulVec, dotProduct, ← hu]

/-- Multiplication of a column by an element of `D` from the right. -/
def rightMul : Dᵐᵒᵖ →ₐ[K] End (Matrix ι ι D) (ι → D) :=
  .ofLinearMap
    { toFun := fun d =>
        { toFun := fun v i => v i * unop d
          map_add' := fun v w => funext fun i => add_mul ..
          map_smul' := fun m v => funext fun i => by
            simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc] }
      map_add' := fun c d => LinearMap.ext fun v => funext fun i => mul_add ..
      map_smul' := fun k c => LinearMap.ext fun v => funext fun i => mul_smul_comm .. }
    (LinearMap.ext fun v => funext fun i => mul_one _)
    (fun c d => LinearMap.ext fun v => funext fun i => (mul_assoc ..).symm)

/-- The endomorphisms of `Dⁿ` over `Mₙ(D)` form `Dᵒᵖ`. -/
lemma rightMulBijective : Function.Bijective (rightMul (K := K) (D := D) (ι := ι)) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  constructor
  · intro c d h
    have := congrFun (LinearMap.congr_fun h (Pi.single o 1)) o
    exact unop_injective (by simpa [rightMul] using this)
  · intro g
    refine ⟨op (g (Pi.single o 1) o), LinearMap.ext fun v => funext fun i => ?_⟩
    have e := g.map_smul (Matrix.of fun i k => if k = o then v i else 0) (Pi.single o 1)
    have e' : (Matrix.of fun i k => if k = o then v i else 0) • (Pi.single o 1 : ι → D) = v := by
      ext i; simp
    rw [e'] at e
    rw [e]
    simp [rightMul, Matrix.mulVec, dotProduct]
end Column

section Unique
variable {K D D' ι κ : Type*} [Field K] [Ring D] [Algebra K D] [Ring D'] [Algebra K D']
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- `Mₙ(D)` determines the division algebra `D`. -/
theorem unique [FiniteDimensional K D] (h : IsDivision D) (h' : IsDivision D')
    (f : Matrix ι ι D ≃ₐ[K] Matrix κ κ D') : Nonempty (D ≃ₐ[K] D') := by
  have := h.simple
  have := columnSimple (ι := ι) h
  have := columnSimple (ι := κ) h'
  let _ : Module (Matrix ι ι D) (κ → D') := Module.compHom _ f.toRingEquiv.toRingHom
  have sm (m : Matrix ι ι D) (v : κ → D') : m • v = f m • v := rfl
  have : SMulCommClass (Matrix ι ι D) K (κ → D') := ⟨fun m k v => by rw [sm, sm, smul_comm]⟩
  have : IsScalarTower K (Matrix ι ι D) (κ → D') := ⟨fun k m v => by rw [sm, sm, map_smul, smul_assoc]⟩
  -- The simple module of the second algebra is simple over the first one.
  have : IsSimpleModule (Matrix ι ι D) (κ → D') := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨IsSimpleModule.nontrivial (Matrix κ κ D') _, fun v hv w => ?_⟩
    obtain ⟨m,hm⟩ := IsSimpleModule.toSpanSingleton_surjective (Matrix κ κ D') hv w
    exact ⟨f.symm m, by simpa [LinearMap.toSpanSingleton_apply, sm] using hm⟩
  obtain ⟨e⟩ := SimpleAlgebra.uniqueSimple K (Matrix ι ι D) (ι → D) (κ → D')
  let back : End (Matrix ι ι D) (κ → D') →ₐ[K] End (Matrix κ κ D') (κ → D') :=
    .ofLinearMap
      { toFun := fun g =>
          { toFun := g
            map_add' := g.map_add
            map_smul' := fun m v => by simpa [sm] using g.map_smul (f.symm m) v }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } rfl (fun _ _ => rfl)
  have hb : Function.Bijective back := by
    refine ⟨fun g g' h => LinearMap.ext fun v => LinearMap.congr_fun h v, fun g => ?_⟩
    exact ⟨⟨g.toAddHom, fun m v => g.map_smul (f m) v⟩, rfl⟩
  exact ⟨AlgEquiv.op.symm <| (AlgEquiv.ofBijective _ (rightMulBijective (ι := ι))).trans <|
    (e.conjAlgEquiv K).trans <| (AlgEquiv.ofBijective back hb).trans
      (AlgEquiv.ofBijective _ (rightMulBijective (ι := κ))).symm⟩
end Unique

/-- `A` and `B` are similar if `M_r(A) ≅ M_s(B)` for some `r, s ≥ 1`. -/
def Similar (K A B : Type*) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] : Prop :=
  ∃ r s : ℕ, r ≠ 0 ∧ s ≠ 0 ∧ Nonempty (Matrix (Fin r) (Fin r) A ≃ₐ[K] Matrix (Fin s) (Fin s) B)

section Relation
variable {K A B C D D' : Type*} [Field K] [Ring A] [Ring B] [Ring C] [Ring D] [Ring D']
  [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D] [Algebra K D']

/-- Any finite index sets may be used. -/
lemma Similar.of {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (e : Matrix ι ι A ≃ₐ[K] Matrix κ κ B) : Similar K A B :=
  ⟨Fintype.card ι, Fintype.card κ, Fintype.card_ne_zero, Fintype.card_ne_zero,
    ⟨(Matrix.reindexAlgEquiv K A (Fintype.equivFin ι)).symm.trans <| e.trans <|
      Matrix.reindexAlgEquiv K B (Fintype.equivFin κ)⟩⟩

lemma Similar.ofEquiv (e : A ≃ₐ[K] B) : Similar K A B := ⟨1, 1, by simp, by simp, ⟨e.mapMatrix⟩⟩

lemma Similar.matrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (e : A ≃ₐ[K] Matrix ι ι D) :
    Similar K A D :=
  .of ((Matrix.uniqueAlgEquiv (m := Unit)).trans e)

lemma Similar.symm (h : Similar K A B) : Similar K B A :=
  let ⟨r,s,hr,hs,⟨e⟩⟩ := h; ⟨s,r,hs,hr,⟨e.symm⟩⟩

/-- Similar algebras have the same division algebra, since `M_r(Mₙ(D)) = M_{rn}(D)`. -/
theorem Similar.division [FiniteDimensional K D] (hD : IsDivision D) (hD' : IsDivision D')
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (a : A ≃ₐ[K] Matrix ι ι D) (b : B ≃ₐ[K] Matrix κ κ D') (h : Similar K A B) :
    Nonempty (D ≃ₐ[K] D') := by
  obtain ⟨r,s,hr,hs,⟨e⟩⟩ := h
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hs)
  exact unique hD hD' <| (Matrix.compAlgEquiv (Fin r) ι D K).symm.trans <| a.symm.mapMatrix.trans <|
    e.trans <| b.mapMatrix.trans <| Matrix.compAlgEquiv (Fin s) κ D' K

/-- Algebras with the same division algebra are similar. -/
lemma Similar.ofDivision {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (a : A ≃ₐ[K] Matrix ι ι D) (b : B ≃ₐ[K] Matrix κ κ D')
    (d : D ≃ₐ[K] D') : Similar K A B :=
  .of (ι := κ) (κ := ι) <| a.mapMatrix.trans <| (Matrix.compAlgEquiv κ ι D K).trans <|
    (Matrix.reindexAlgEquiv K D (Equiv.prodComm κ ι)).trans <| d.mapMatrix.trans <|
    (Matrix.compAlgEquiv ι κ D' K).symm.trans b.symm.mapMatrix

/-- A central simple algebra is `Mₙ(D)` with a division algebra `D`, whose centre is that of `A`. -/
theorem exists_division {A : Type u} [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D) (_ : Algebra K D),
      FiniteDimensional K D ∧ (Algebra.IsCentral K A → Algebra.IsCentral K D) ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  obtain ⟨n,hn,D,i1,i2,i3,⟨e⟩⟩ := SimpleAlgebra.matrixForm K A
  refine ⟨n,hn,D,i1,i2,i3,fun hA => ?_,⟨e⟩⟩
  have : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) := .of_algEquiv K _ _ e
  refine ⟨fun d hd => ?_⟩
  have hs : Matrix.scalar (Fin n) d ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) :=
    Subalgebra.mem_center_iff.mpr fun m =>
      (Matrix.scalar_commute d (fun r => (Subalgebra.mem_center_iff.mp hd r).symm) m).symm
  obtain ⟨k,hk⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hs)
  exact Algebra.mem_bot.mpr ⟨k, by simpa [Matrix.algebraMap_matrix_apply] using congrFun (congrFun hk 0) 0⟩

/-- Similarity is transitive: all three algebras have the same division algebra. -/
theorem Similar.trans [FiniteDimensional K A] [IsSimpleRing A] [FiniteDimensional K B] [IsSimpleRing B]
    [FiniteDimensional K C] [IsSimpleRing C] (h : Similar K A B) (h' : Similar K B C) :
    Similar K A C := by
  obtain ⟨_,_,D,_,_,_,_,⟨a⟩⟩ := exists_division (K := K) (A := A)
  obtain ⟨_,_,E,_,_,_,_,⟨b⟩⟩ := exists_division (K := K) (A := B)
  obtain ⟨_,_,F,_,_,_,_,⟨c⟩⟩ := exists_division (K := K) (A := C)
  obtain ⟨d⟩ := h.division (.ofDivisionRing D) (.ofDivisionRing E) a b
  obtain ⟨d'⟩ := h'.division (.ofDivisionRing E) (.ofDivisionRing F) b c
  exact .ofDivision a c (d.trans d')
end Relation
end Arche.Lessons.SimpleAlgebras.DivisionPart
