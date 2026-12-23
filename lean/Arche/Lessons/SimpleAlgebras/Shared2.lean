import Arche.Lessons.SimpleAlgebras.Centraliser
import Arche.Lessons.SimpleAlgebras.DivisionPart
import Arche.Lessons.NoncommutativeRings.SkolemNoether
import Arche.Lessons.Quaternions.General

/-! Further facts that several atoms of `ring.simple-algebras` use: quaternion algebras are central and
simple, a subfield `L` of an algebra of dimension `[L:K]²` is its own centraliser and its symmetries are
conjugations, similar algebras of the same dimension are isomorphic, and whether `L` splits an algebra
depends only on its class. -/

namespace Arche.Lessons.SimpleAlgebras.Shared2
universe u
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings Shared DivisionPart
open scoped Quaternion

section Quaternions
variable {K : Type*} [Field K] {a b : K}

/-- Every homomorphism from `(a,b)_K` is injective, so there are no proper two-sided ideals. -/
theorem quaternionSimple (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) : IsSimpleRing ℍ[K,a,b] := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases ht : I = ⊤
  · exact .inr ht
  refine .inl ?_
  have : Nontrivial I.ringCon.Quotient := by
    refine ⟨⟨1, 0, fun e => ht (I.eq_top ?_)⟩⟩
    exact (I.mem_iff 1).mpr (I.ringCon.eq.mp e)
  have inj := Quaternions.General.faithful h ha hb (I.ringCon.mkₐ K)
  rw [eq_bot_iff]
  intro x hx
  rw [TwoSidedIdeal.mem_bot]
  exact inj ((I.ringCon.eq.mpr ((I.mem_iff x).mp hx)).trans (map_zero (I.ringCon.mkₐ K)).symm)

/-- An element that commutes with `i` and `j` lies in `K`. -/
theorem quaternionCentral (h : (2:K) ≠ 0) (ha : a ≠ 0) : Algebra.IsCentral K ℍ[K,a,b] where
  out := by
    intro q hq
    rw [Subalgebra.mem_center_iff] at hq
    have hi := hq ⟨0,1,0,0⟩
    have hj := hq ⟨0,0,1,0⟩
    have two {x : K} (e : x = -x) : x = 0 := by
      have : 2*x = 0 := by linear_combination e
      exact (mul_eq_zero.mp this).resolve_left h
    have h1 : q.imJ = 0 := two (by simpa using congrArg QuaternionAlgebra.imK hi)
    have h2 : a*q.imK = 0 := two (by simpa using congrArg QuaternionAlgebra.imJ hi)
    have h3 : q.imI = 0 := two (by simpa using (congrArg QuaternionAlgebra.imK hj).symm)
    refine Algebra.mem_bot.mpr ⟨q.re, ?_⟩
    ext <;> simp [QuaternionAlgebra.algebraMap_eq, h1, h3, (mul_eq_zero.mp h2).resolve_left ha]
end Quaternions

section Subfield
variable {K L A : Type*} [Field K] [Field L] [Algebra K L] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A]

/-- Let `dim A = [L:K]²`. By `ring.simple-algebras.centraliser` the centraliser of `L` in `A` has the
dimension `[L:K]`, so it is `L`. -/
theorem ownCentraliser (f : L →ₐ[K] A) (h : finrank K A = finrank K L ^ 2) {z : A}
    (hz : ∀ x, f x * z = z * f x) : ∃ x, f x = z := by
  have : FiniteDimensional K L := .of_injective f.toLinearMap f.toRingHom.injective
  let e := AlgEquiv.ofInjective f f.toRingHom.injective
  have : IsSimpleRing f.range := .of_ringEquiv e.toRingEquiv inferInstance
  have d := (Centraliser.partA f.range).2
  have d' : finrank K f.range = finrank K L := e.toLinearEquiv.finrank_eq.symm
  rw [d', h, pow_two] at d
  have d'' := Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := L)) d
  have le : f.range ≤ Subalgebra.centralizer K (f.range : Set A) := by
    rintro _ ⟨x,rfl⟩
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨y,rfl⟩
    exact ((Commute.all y x).map f).eq
  have eq := Subalgebra.eq_of_le_of_finrank_eq le (d'.trans d''.symm)
  have : z ∈ f.range := by
    rw [eq, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x,rfl⟩
    exact hz x
  exact this

/-- By the theorem of Skolem and Noether a symmetry of `L` is a conjugation in `A`. -/
theorem symbol (f : L →ₐ[K] A) (σ : L ≃ₐ[K] L) : ∃ u : Aˣ, ∀ x, u * f x = f (σ x) * u := by
  obtain ⟨u,hu⟩ := SkolemNoether.conjugate f (f.comp σ.toAlgHom)
  refine ⟨u, fun x => ?_⟩
  have : f (σ x) = _ := hu x
  rw [this, mul_assoc, u.inv_mul, mul_one]

omit [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] in
/-- If `u x u⁻¹ = σ(x)` on `L`, then `uⁱ x u⁻ⁱ = σⁱ(x)`. -/
lemma powerRule (f : L →ₐ[K] A) (σ : L ≃ₐ[K] L) {u : A} (h : ∀ x, u * f x = f (σ x) * u) (i : ℕ) (x : L) :
    u^i * f x = f ((σ^i) x) * u^i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, pow_succ]; rfl

/-- Let `L` be a cyclic extension with the generator `σ` and `dim A = [L:K]²`. If the unit `u` induces `σ`,
then `uⁿ` with `n = [L:K]` commutes with `L` and with `u`, so it lies in `K`. -/
theorem symbolPower [FiniteDimensional K L] [IsGalois K L] (f : L →ₐ[K] A)
    (h : finrank K A = finrank K L ^ 2) (σ : L ≃ₐ[K] L) (gen : ∀ τ, τ ∈ Subgroup.zpowers σ) (u : Aˣ)
    (hu : ∀ x, u * f x = f (σ x) * u) : ∃ a : Kˣ, (u:A)^finrank K L = algebraMap K A a := by
  have one : σ^finrank K L = 1 := by rw [← IsGalois.card_aut_eq_finrank K L]; exact pow_card_eq_one'
  obtain ⟨y,hy⟩ := ownCentraliser f h (z := (u:A)^finrank K L) fun x => by
    rw [powerRule f σ hu, one]; rfl
  have fixed : σ y = y := by
    apply f.toRingHom.injective
    change f (σ y) = f y
    apply u.isUnit.mul_right_cancel
    rw [← hu, hy, ← pow_succ, ← pow_succ']
  have all (τ : L ≃ₐ[K] L) : τ y = y := by
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) y := by
      rw [Subgroup.zpowers_le]; exact fixed
    exact this (gen τ)
  obtain ⟨a,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr all
  rw [f.commutes] at hy
  refine ⟨Units.mk0 a ?_, hy.symm⟩
  rintro rfl
  exact (u^finrank K L).ne_zero (by rw [Units.val_pow_eq_pow_val, ← hy, map_zero])
end Subfield

section Classes
variable {K : Type*} [Field K]

/-- Similar algebras of the same dimension are isomorphic: both are matrix algebras over the same
division algebra, and the dimension gives the size. -/
theorem isoOfSimilar {A B : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Ring B] [Algebra K B] [FiniteDimensional K B] [IsSimpleRing B]
    (h : Similar K A B) (d : finrank K A = finrank K B) : Nonempty (A ≃ₐ[K] B) := by
  obtain ⟨r,_,D,_,_,_,_,⟨a⟩⟩ := exists_division (K := K) (A := A)
  obtain ⟨s,_,E,_,_,_,_,⟨b⟩⟩ := exists_division (K := K) (A := B)
  obtain ⟨e⟩ := h.division (.ofDivisionRing D) (.ofDivisionRing E) a b
  rw [a.toLinearEquiv.finrank_eq, b.toLinearEquiv.finrank_eq, finrank_matrix, finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, e.toLinearEquiv.finrank_eq] at d
  have := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := K) (M := E)) d
  obtain rfl : r = s := Nat.mul_self_inj.mp this
  exact ⟨a.trans (e.mapMatrix.trans b.symm)⟩

variable (L : Type*) [Field L] [Algebra K L]

/-- `L ⊗ M_r(A) ≅ M_r(L ⊗ A)`, so an extension of the field keeps similar algebras similar. -/
theorem similarBase {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B] (h : Similar K A B) :
    Similar L (L ⊗[K] A) (L ⊗[K] B) := by
  obtain ⟨r,s,hr,hs,⟨e⟩⟩ := h
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
  have := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hs)
  let u : L ≃ₐ[L] Matrix Unit Unit L := (Matrix.uniqueAlgEquiv (m := Unit)).symm
  exact .of <| (Matrix.kroneckerTMulAlgEquiv Unit (Fin r) K L L A).symm.trans <|
    (Algebra.TensorProduct.congr .refl e).trans <| Matrix.kroneckerTMulAlgEquiv Unit (Fin s) K L L B

/-- Whether `L` splits an algebra depends only on its class. -/
theorem splitsOfSimilar {A B : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] [Ring B] [Algebra K B] [FiniteDimensional K B] [IsSimpleRing B]
    [Algebra.IsCentral K B] (h : Similar K A B) (hB : Splits K B L) : Splits K A L := by
  obtain ⟨n,⟨φ⟩⟩ := hB
  have : IsSimpleRing (L ⊗[K] A) := simpleRight
  have : IsSimpleRing (L ⊗[K] B) := simpleRight
  have : Nonempty (Fin n) := by
    by_contra e
    rw [not_nonempty_iff] at e
    exact not_subsingleton _ φ.toEquiv.subsingleton
  obtain ⟨r,_,D,_,_,_,_,⟨a⟩⟩ := exists_division (K := L) (A := L ⊗[K] A)
  obtain ⟨e⟩ := (similarBase L h).division (.ofDivisionRing D) (.ofDivisionRing L) a φ
  exact ⟨r, ⟨a.trans e.mapMatrix⟩⟩
end Classes
end Arche.Lessons.SimpleAlgebras.Shared2
