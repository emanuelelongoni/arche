import Arche.Lessons.SimpleAlgebras.DivisionPart

/-! The Brauer group (`ring.simple-algebras.brauer`). A class is a class of `CSA K`, Mathlib's structure of
a central simple algebra of finite dimension over `K` in the universe of `K`. The relation, its properties
and the group are constructed here. -/

namespace Arche.Lessons.SimpleAlgebras.Brauer
universe u
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings Shared DivisionPart

section Sandwich
variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
  [Algebra.IsCentral K A]

/-- Step 3. `a ⊗ a'` acts on `A` by `x ↦ a x a'`; this is an isomorphism from `A ⊗ Aᵒᵖ` to the algebra of
the linear maps `A → A`. -/
theorem sandwich : ∃ e : A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] End K A, ∀ a a' x, e (a ⊗ₜ a') x = a*x*a'.unop := by
  have : IsSimpleRing (A ⊗[K] Aᵐᵒᵖ) := CentralTensor.simple
  refine ⟨.ofBijective (AlgHom.mulLeftRight K A) (bijective _ ?_), AlgHom.mulLeftRight_apply K A⟩
  rw [finrank_tensorProduct, ← (MulOpposite.opLinearEquiv K (M := A)).finrank_eq]
  exact (finrank_linearMap K K A A).symm

/-- Step 3. `A ⊗ Aᵒᵖ ≅ M_m(K)` with `m = dim A`. -/
theorem sandwichMatrix :
    Nonempty (A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] Matrix (Fin (finrank K A)) (Fin (finrank K A)) K) :=
  let ⟨e,_⟩ := sandwich K A
  ⟨e.trans (LinearMap.toMatrixAlgEquiv (finBasis K A))⟩
end Sandwich

section Product
variable {K A A' B B' : Type*} [Field K] [Ring A] [Algebra K A] [Ring A'] [Algebra K A']
  [Ring B] [Algebra K B] [Ring B'] [Algebra K B']

/-- Step 2. `M_r(A) ⊗ M_s(B) ≅ M_{rs}(A ⊗ B)`, so the class of `A ⊗ B` depends only on the classes. -/
lemma tensorCongr (h : Similar K A A') (h' : Similar K B B') : Similar K (A ⊗[K] B) (A' ⊗[K] B') := by
  obtain ⟨r,s,hr,hs,⟨e⟩⟩ := h
  obtain ⟨p,q,hp,hq,⟨f⟩⟩ := h'
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hs)
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp)
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hq)
  exact .of <| (Matrix.kroneckerTMulAlgEquiv (Fin r) (Fin p) K K A B).symm.trans <|
    (Algebra.TensorProduct.congr e f).trans <| Matrix.kroneckerTMulAlgEquiv (Fin s) (Fin q) K K A' B'

/-- The opposite algebras of similar algebras are similar. -/
lemma opCongr (h : Similar K A A') : Similar K Aᵐᵒᵖ A'ᵐᵒᵖ := by
  obtain ⟨r,s,hr,hs,⟨e⟩⟩ := h
  exact ⟨r,s,hr,hs,⟨AlgEquiv.mopMatrix.trans <| (AlgEquiv.op e).trans AlgEquiv.mopMatrix.symm⟩⟩
end Product

variable (K : Type u) [Field K]

/-- Similarity is an equivalence relation on the central simple algebras. -/
theorem equivalence : Equivalence fun A B : CSA.{u,u} K => Similar K A B :=
  ⟨fun _ => .ofEquiv .refl, .symm, .trans⟩

/-- The relation of similarity. -/
@[reducible] def setoid : Setoid (CSA.{u,u} K) := ⟨_, equivalence K⟩

/-- `Br(K)`, the set of classes of similar central simple algebras. -/
def Br : Type (u+1) := Quotient (setoid K)

/-- An algebra as a member of `CSA K`. -/
abbrev csa (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] : CSA.{u,u} K := { AlgCat.of K A with }

/-- The class `[A]`. -/
def cls (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] : Br K := Quotient.mk (setoid K) (csa K A)

section Class
variable {K} {A B : Type u} [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] [Ring B] [Algebra K B] [FiniteDimensional K B] [IsSimpleRing B]
    [Algebra.IsCentral K B]

lemma cls_eq : cls K A = cls K B ↔ Similar K A B := Quotient.eq (r := setoid K)

lemma cls_surj (x : Br K) : ∃ A : CSA.{u,u} K, x = cls K A := by
  induction x using Quotient.inductionOn with | h A => exact ⟨A,rfl⟩

local instance tensorSimple : IsSimpleRing (A ⊗[K] B) := CentralTensor.simple
local instance tensorCentral : Algebra.IsCentral K (A ⊗[K] B) := CentralTensor.central

/-- The group `Br(K)` with `[A][B] = [A ⊗ B]`. -/
@[reducible] noncomputable def group : CommGroup (Br K) :=
  let mul : Br K → Br K → Br K := Quotient.map₂ (sa := setoid K) (sb := setoid K) (sc := setoid K)
    (fun A B => csa K (A ⊗[K] B)) fun _ _ h _ _ h' => tensorCongr h h'
  let inv : Br K → Br K := Quotient.map (sa := setoid K) (sb := setoid K)
    (fun A => csa K Aᵐᵒᵖ) fun _ _ h => opCongr h
  have comm (x y) : mul x y = mul y x := by
    obtain ⟨A,rfl⟩ := cls_surj x; obtain ⟨B,rfl⟩ := cls_surj y
    exact cls_eq.mpr (.ofEquiv (Algebra.TensorProduct.comm K A B))
  have one (x) : mul (cls K K) x = x := by
    obtain ⟨A,rfl⟩ := cls_surj x
    exact cls_eq.mpr (.ofEquiv (Algebra.TensorProduct.lid K A))
  { mul := mul
    one := cls K K
    inv := inv
    mul_assoc := fun x y z => by
      obtain ⟨A,rfl⟩ := cls_surj x; obtain ⟨B,rfl⟩ := cls_surj y; obtain ⟨C,rfl⟩ := cls_surj z
      exact cls_eq.mpr (.ofEquiv (Algebra.TensorProduct.assoc K K K A B C))
    one_mul := one
    mul_one := fun x => (comm x _).trans (one x)
    inv_mul_cancel := fun x => by
      obtain ⟨A,rfl⟩ := cls_surj x
      have : NeZero (finrank K A) := ⟨(finrank_pos (R := K) (M := A)).ne'⟩
      obtain ⟨e⟩ := sandwichMatrix K A
      exact (comm _ _).trans (cls_eq.mpr (.matrix e))
    mul_comm := comm }

end Class

/-- Step 1, part (a). Each class contains a division algebra, and only one up to isomorphism. -/
theorem partA (A : CSA.{u,u} K) : ∃ D : CSA.{u,u} K, (IsDivision D ∧ Similar K A D) ∧
    ∀ D' : CSA.{u,u} K, IsDivision D' → Similar K A D' → Nonempty (D ≃ₐ[K] D') := by
  obtain ⟨n,_,D,_,_,_,hc,⟨a⟩⟩ := exists_division (K := K) (A := A)
  have := hc inferInstance
  refine ⟨csa K D, ⟨.ofDivisionRing D, .matrix a⟩, fun D' hD' h => ?_⟩
  exact h.division (.ofDivisionRing D) hD' a (Matrix.uniqueAlgEquiv (m := Unit)).symm

attribute [local instance] group tensorSimple tensorCentral in
/-- `ring.simple-algebras.brauer.proof`: similarity is an equivalence relation; each class contains
exactly one division algebra; `[A][B] = [A ⊗ B]` is a commutative group with the identity `[K]` and the
inverse `[Aᵒᵖ]` of `[A]`. -/
theorem brauer : (Equivalence fun A B : CSA.{u,u} K => Similar K A B) ∧
    (∀ A : CSA.{u,u} K, ∃ D : CSA.{u,u} K, (IsDivision D ∧ Similar K A D) ∧
      ∀ D' : CSA.{u,u} K, IsDivision D' → Similar K A D' → Nonempty (D ≃ₐ[K] D')) ∧
    (∀ A B : CSA.{u,u} K, cls K A * cls K B = cls K (A ⊗[K] B)) ∧
    (1 : Br K) = cls K K ∧ ∀ A : CSA.{u,u} K, (cls K A)⁻¹ = cls K Aᵐᵒᵖ :=
  ⟨equivalence K, partA K, fun _ _ => rfl, rfl, fun _ => rfl⟩

end Arche.Lessons.SimpleAlgebras.Brauer
