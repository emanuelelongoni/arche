import Arche.Lessons.SimpleAlgebras.Centraliser
import Arche.Lessons.SimpleAlgebras.DivisionPart
import Arche.Lessons.SimpleAlgebras.Separable
import Arche.Lessons.NoncommutativeRings.MaximalSubfield

/-! Fields that split an algebra (`ring.simple-algebras.splitting`). A subfield of `D` is given by a
homomorphism `f : L →ₐ[K] D`; `MaxField f` says that no larger commutative subfield contains `f(L)`. -/

namespace Arche.Lessons.SimpleAlgebras.Splitting
universe u v
open TensorProduct Module Polynomial
open Arche.Lessons.NoncommutativeRings Shared DivisionPart
open MaximalSubfield (MaxField squareDim)

section Maximal
variable {K D L : Type*} [Field K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
  [Algebra.IsCentral K D] [Field L] [Algebra K L]

/-- Step 1, part (a). `D ⊗ L` acts on `D` by `(d ⊗ l) x = d x l`, linearly over `L`. If `L` is a maximal
commutative subfield, both `D ⊗ L` and `M_n(L)` have the dimension `n²` over `L`. -/
theorem partA (f : L →ₐ[K] D) (hm : MaxField f) :
    Nonempty (L ⊗[K] D ≃ₐ[L] Matrix (Fin (finrank K L)) (Fin (finrank K L)) L) := by
  have : FiniteDimensional K L := .of_injective f.toLinearMap f.toRingHom.injective
  -- `D` as a vector space over `L` by multiplication from the right.
  let _ : Module L D := Module.compHom D (f.toRingHom.toOpposite fun x y => (Commute.all x y).map f)
  have sm (l : L) (x : D) : l • x = x * f l := rfl
  have : IsScalarTower K L D := .of_algebraMap_smul fun k x => by
    rw [sm, f.commutes, ← Algebra.commutes, ← Algebra.smul_def]
  have : SMulCommClass D L D := ⟨fun d l x => by rw [sm, sm, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  have : FiniteDimensional L D := .of_restrictScalars_finite K L D
  have sq := squareDim f hm
  have dim : finrank L D = finrank K L := by
    have := finrank_mul_finrank K L D
    rw [sq, pow_two] at this
    exact Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := L)) this
  let b := finBasisOfFinrankEq L D dim
  exact ⟨splitOfHom (((LinearMap.toMatrixAlgEquiv b).toAlgHom.restrictScalars K).comp
    (Algebra.lsmul K L D)) (by rw [sq, Fintype.card_fin])⟩

/-- `f(L)` is a commutative subfield whose elements are separable over `K`. -/
def SepField (S : Subalgebra K D) : Prop := IsField S ∧ ∀ x ∈ S, IsSeparable K x

omit [FiniteDimensional K D] [Algebra.IsCentral K D] in
lemma SepField.range [Algebra.IsSeparable K L] (f : L →ₐ[K] D) : SepField f.range := by
  let e := AlgEquiv.ofInjective f f.toRingHom.injective
  refine ⟨e.symm.toMulEquiv.isField (Field.toIsField L), ?_⟩
  rintro _ ⟨l,rfl⟩
  have h := Algebra.IsSeparable.isSeparable K l
  rwa [IsSeparable, ← minpoly.algHom_eq f f.toRingHom.injective] at h

/-- Step 3. If the centraliser of a separable subfield `L` is larger than `L`, it contains an element
outside `L` that is separable over `L`, and this generates with `L` a larger separable subfield. -/
lemma grow [Algebra.IsSeparable K L] (f : L →ₐ[K] D)
    (h : ∃ c ∈ Subalgebra.centralizer K (f.range : Set D), c ∉ f.range) :
    ∃ T : Subalgebra K D, SepField T ∧ f.range < T := by
  have : FiniteDimensional K L := .of_injective f.toLinearMap f.toRingHom.injective
  have hS : IsDivision f.range := (IsDivision.ofDivisionRing L).equiv
    (AlgEquiv.ofInjective f f.toRingHom.injective).toRingEquiv
  have := hS.simple
  let C := Subalgebra.centralizer K (f.range : Set D)
  -- The centraliser is a division algebra over `L`, and its centre is `L`.
  let _ : DivisionRing C := divisionRingOfFiniteDimensional K C
  let j : L →ₐ[K] C := f.codRestrict C fun l => (Subalgebra.mem_centralizer_iff K).mpr <| by
    rintro _ ⟨m,rfl⟩
    exact ((Commute.all m l).map f).eq
  let _ : Algebra L C := j.toRingHom.toAlgebra' fun l c =>
    Subtype.ext ((Subalgebra.mem_centralizer_iff K).mp c.2 (f l) ⟨l,rfl⟩)
  have : IsScalarTower K L C := .of_algebraMap_eq fun k => (j.commutes k).symm
  have : FiniteDimensional L C := .of_restrictScalars_finite K L C
  have : Algebra.IsCentral L C := ⟨fun c hc => by
    have hc' : c ∈ Subalgebra.center K C :=
      Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hc)
    obtain ⟨l,hl⟩ := (Centraliser.centre f.range c).mp hc'
    exact Algebra.mem_bot.mpr ⟨l, Subtype.ext hl⟩⟩
  have bot (c : C) : c ∈ (⊥ : Subalgebra L C) ↔ (c:D) ∈ f.range := by
    rw [Algebra.mem_bot]
    exact ⟨fun ⟨l,hl⟩ => ⟨l, congrArg Subtype.val hl⟩, fun ⟨l,hl⟩ => ⟨l, Subtype.ext hl⟩⟩
  obtain ⟨c,hc,hcL⟩ := h
  obtain ⟨x,hx,sep⟩ := Separable.separable (K := L) (D := C) fun e =>
    hcL ((bot ⟨c,hc⟩).mp (e ▸ Algebra.mem_top))
  -- The field `L(x)`, first as `L[X]` modulo the minimal polynomial of `x`.
  have int : IsIntegral L x := .of_finite L x
  have : Fact (Irreducible (minpoly L x)) := ⟨minpoly.irreducible int⟩
  let F := AdjoinRoot (minpoly L x)
  let g : F →ₐ[L] C := Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, minpoly.aeval, mul_zero]
  have gx : g (AdjoinRoot.root _) = x := by
    change aeval x X = x
    simp
  have : Algebra.IsSeparable L F := by
    have hr : IsSeparable L (AdjoinRoot.root (minpoly L x)) := by
      rwa [IsSeparable, ← gx, minpoly.algHom_eq g g.toRingHom.injective] at sep
    have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable L F).mpr hr
    rw [IntermediateField.adjoin_root_eq_top] at this
    exact .of_algHom L _ IntermediateField.topEquiv.symm.toAlgHom
  have : Algebra.IsSeparable K F := .trans K L F
  let k : F →ₐ[K] D := C.val.comp (g.restrictScalars K)
  refine ⟨k.range, .range k, lt_of_le_of_ne ?_ fun e => hx ((bot x).mpr ?_)⟩
  · rintro _ ⟨l,rfl⟩
    exact ⟨algebraMap L F l, congrArg Subtype.val (g.commutes l)⟩
  · rw [e]
    exact ⟨AdjoinRoot.root _, congrArg Subtype.val gx⟩
end Maximal

section Main
variable {K : Type v} {A D : Type u} [Field K]

/-- Step 3, part (b). A largest separable subfield is its own centraliser, so it is a maximal commutative
subfield. -/
theorem partB [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (f : L →ₐ[K] D),
      MaxField f ∧ Algebra.IsSeparable K L := by
  obtain ⟨S,hS,max⟩ : ∃ S : Subalgebra K D, SepField S ∧ ∀ T, SepField T → finrank K T ≤ finrank K S := by
    let N := {n | ∃ S : Subalgebra K D, SepField S ∧ finrank K S = n}
    have ne : N.Nonempty := ⟨_, _, .range (Algebra.ofId K D), rfl⟩
    have bd : BddAbove N := ⟨finrank K D, by rintro _ ⟨S,-,rfl⟩; exact S.toSubmodule.finrank_le⟩
    obtain ⟨S,hS,e⟩ := Nat.sSup_mem ne bd
    exact ⟨S, hS, fun T hT => e ▸ le_csSup bd ⟨T,hT,rfl⟩⟩
  let _ : Field S := hS.1.toField
  have sep : Algebra.IsSeparable K S := ⟨fun x => by
    have := hS.2 x x.2
    rwa [IsSeparable, ← minpoly.algHom_eq S.val Subtype.val_injective x]⟩
  have range : S.val.range = S := S.range_val
  refine ⟨S, inferInstance, inferInstance, S.val, fun T hT le x hx => ?_, sep⟩
  by_contra hxS
  obtain ⟨T',hT',lt⟩ := grow S.val ⟨x, (Subalgebra.mem_centralizer_iff K).mpr fun y hy =>
    congrArg Subtype.val (hT.mul_comm ⟨y, le hy⟩ ⟨x,hx⟩), hxS⟩
  rw [range] at lt
  exact (max T' hT').not_gt (Submodule.finrank_lt_finrank_of_lt (s := S.toSubmodule) (t := T'.toSubmodule) lt)

variable [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A]

omit [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] in
/-- A finite separable extension lies in a finite Galois extension. -/
lemma galoisClosure {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ (L' : Type v) (_ : Field L') (_ : Algebra K L'),
      FiniteDimensional K L' ∧ IsGalois K L' ∧ Nonempty (L →ₐ[K] L') := by
  let i : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let N := IntermediateField.normalClosure K L (SeparableClosure K)
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(IntermediateField.inclusion (show i.fieldRange ≤ N from le_iSup (fun f : L →ₐ[K] _ => f.fieldRange) i)).comp
      i.rangeRestrict⟩⟩

omit [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] in
/-- Step 4. If `L` splits `D`, contained in `L'`, then `A ⊗ L' ≅ M_r(D ⊗ L ⊗_L L') ≅ M_{rn}(L')` for
`A ≅ M_r(D)`. -/
theorem splitMatrix [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A]
    [Ring D] [Algebra K D] [FiniteDimensional K D] [IsSimpleRing D] [Algebra.IsCentral K D]
    {L L' : Type*} [Field L] [Algebra K L] [Field L'] [Algebra K L'] (i : L →ₐ[K] L') {r n : ℕ}
    (e : A ≃ₐ[K] Matrix (Fin r) (Fin r) D) (φ : L ⊗[K] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    Nonempty (L' ⊗[K] A ≃ₐ[L'] Matrix (Fin r × Fin n) (Fin r × Fin n) L') := by
  obtain ⟨ψ,-⟩ := extend i φ
  let g : D →ₐ[K] Matrix (Fin n) (Fin n) L' :=
    (ψ.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight
  refine ⟨splitOfHom (((Matrix.compAlgEquiv (Fin r) (Fin n) L' K).toAlgHom.comp g.mapMatrix).comp e.toAlgHom) ?_⟩
  rw [e.toLinearEquiv.finrank_eq, finrank_matrix, dimSplit φ]
  simp; ring

/-- Step 4, part (c). -/
theorem partC : (∃ (L : Type v) (_ : Field L) (_ : Algebra K L),
    FiniteDimensional K L ∧ IsGalois K L ∧ Splits K A L) ∧ ∃ n, finrank K A = n^2 := by
  obtain ⟨r,_,D,_,_,_,hc,⟨e⟩⟩ := exists_division (K := K) (A := A)
  have := hc inferInstance
  obtain ⟨L,_,_,f,hm,_⟩ := partB (K := K) (D := D)
  have : FiniteDimensional K L := .of_injective f.toLinearMap f.toRingHom.injective
  obtain ⟨φ⟩ := partA f hm
  obtain ⟨L',_,_,fin,gal,⟨i⟩⟩ := galoisClosure (K := K) (L := L)
  obtain ⟨ψ⟩ := splitMatrix i e φ
  exact ⟨⟨L', inferInstance, inferInstance, fin, gal, .of ψ⟩, _, dimSplit ψ⟩

/-- `ring.simple-algebras.splitting.proof`. (a) A maximal commutative subfield splits the division algebra
`D`; (b) `D` has a maximal commutative subfield that is separable over `K`; (c) a central simple algebra `A`
is split by a finite Galois extension of `K`, and its dimension is a square. -/
theorem splitting [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D] :
    (∀ (L : Type u) [Field L] [Algebra K L] (f : L →ₐ[K] D), MaxField f → Splits K D L) ∧
    (∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (f : L →ₐ[K] D),
      MaxField f ∧ Algebra.IsSeparable K L) ∧
    (∃ (L : Type v) (_ : Field L) (_ : Algebra K L),
      FiniteDimensional K L ∧ IsGalois K L ∧ Splits K A L) ∧ ∃ n, finrank K A = n^2 :=
  ⟨fun _ _ _ f hm => ⟨_, partA f hm⟩, partB, partC⟩
end Main
end Arche.Lessons.SimpleAlgebras.Splitting
