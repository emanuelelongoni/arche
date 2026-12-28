import Arche.Lessons.PGroups.ElementaryAbelianClassification
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic

/-!
# The automorphisms of `C_p^n`

An automorphism of `C_p^n` is an invertible linear map, and it is given by the images of the unit
vectors, which form a basis. The three parts of the theorem follow by counting, matching and
extending bases.
-/

namespace Arche.Lessons.PGroups.ElementaryAbelianAutomorphisms

open Module ElementaryAbelianClassification

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- The generator `e_j` of the `j`-th factor of `C_p^n`. -/
def unit (p : ℕ) {n : ℕ} (j : Fin n) : Power p n := Pi.mulSingle j (Multiplicative.ofAdd 1)

/-- The vector space of rows of length `n` over the field with `p` elements. -/
abbrev Vec (p n : ℕ) : Type := Fin n → ZMod p

/-- An element of `C_p^n` as a vector. -/
def vec : Power p n ≃* Multiplicative (Vec p n) where
  toFun a := Multiplicative.ofAdd fun i => (a i).toAdd
  invFun v := fun i => Multiplicative.ofAdd (v.toAdd i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The automorphisms of the group are the invertible linear maps. -/
def linear : MulAut (Power p n) ≃* (Vec p n ≃ₗ[ZMod p] Vec p n) where
  toFun α :=
    { toFun := fun v => (vec (α (vec.symm (Multiplicative.ofAdd v)))).toAdd
      invFun := fun v => (vec (α.symm (vec.symm (Multiplicative.ofAdd v)))).toAdd
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' := fun v w => by simp
      map_smul' := fun c v => by
        let f : Vec p n →+ Vec p n :=
          { toFun := fun v => (vec (α (vec.symm (Multiplicative.ofAdd v)))).toAdd
            map_zero' := by simp
            map_add' := fun v w => by simp }
        exact ZMod.map_smul f c v }
  invFun f :=
    { toFun := fun a => vec.symm (Multiplicative.ofAdd (f (vec a).toAdd))
      invFun := fun a => vec.symm (Multiplicative.ofAdd (f.symm (vec a).toAdd))
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_mul' := fun a b => by simp }
  left_inv α := by ext; rfl
  right_inv f := by ext; rfl
  map_mul' α β := by ext; rfl

/-- An automorphism as an invertible matrix. -/
noncomputable def matrix : MulAut (Power p n) ≃* GL (Fin n) (ZMod p) :=
  linear.trans ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Vec p n)).symm.trans
    Matrix.GeneralLinearGroup.toLin.symm)

/-- The `j`-th column of the matrix of `α` is `α(e_j)`. -/
theorem matrix_apply (α : MulAut (Power p n)) (i j : Fin n) :
    (matrix α : Matrix (Fin n) (Fin n) (ZMod p)) i j = (α (unit p j) i).toAdd := by
  have h : (matrix α : Matrix (Fin n) (Fin n) (ZMod p)) =
      LinearMap.toMatrix' ((linear α : Vec p n ≃ₗ[ZMod p] Vec p n) : Vec p n →ₗ[ZMod p] Vec p n) :=
    rfl
  rw [h, LinearMap.toMatrix'_apply]
  have e : vec.symm (Multiplicative.ofAdd (fun k => if k = j then (1 : ZMod p) else 0)) =
      unit p j := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [vec, unit]
    · simp [vec, unit, hk]
  have e' : vec.symm (Multiplicative.ofAdd (Pi.single j (1 : ZMod p))) = unit p j := by
    rw [← e]; congr 2; funext k; simp [Pi.single_apply]
  change (vec (α (vec.symm (Multiplicative.ofAdd (Pi.single j (1 : ZMod p)))))).toAdd i = _
  rw [e']; rfl

/-- An ordered basis of `C_p^n` as a vector space over the field with `p` elements. -/
def IsBasis (u : Fin n → Power p n) : Prop :=
  LinearIndependent (ZMod p) (fun j => (vec (u j)).toAdd) ∧
    Submodule.span (ZMod p) (Set.range fun j => (vec (u j)).toAdd) = ⊤

/-- A basis is the image of the unit vectors under exactly one automorphism. -/
theorem existsUnique_of_basis {u : Fin n → Power p n} (hu : IsBasis u) :
    ∃! β : MulAut (Power p n), ∀ j, β (unit p j) = u j := by
  let b := Basis.mk hu.1 hu.2.ge
  have key (β : MulAut (Power p n)) :
      (∀ j, β (unit p j) = u j) ↔ linear β = (Pi.basisFun (ZMod p) (Fin n)).equiv b (.refl _) := by
    have col (j : Fin n) : linear β (Pi.basisFun (ZMod p) (Fin n) j) =
        (vec (β (unit p j))).toAdd := by
      funext i
      have := matrix_apply β i j
      rw [show (matrix β : Matrix (Fin n) (Fin n) (ZMod p)) = LinearMap.toMatrix'
        ((linear β : Vec p n ≃ₗ[ZMod p] Vec p n) : Vec p n →ₗ[ZMod p] Vec p n) from rfl,
        LinearMap.toMatrix'_apply] at this
      rw [Pi.basisFun_apply]
      exact this
    constructor
    · intro h
      refine (Pi.basisFun (ZMod p) (Fin n)).ext' fun j => ?_
      rw [col, h, Basis.equiv_apply, Basis.mk_apply]; rfl
    · intro h j
      have := col j
      rw [h, Basis.equiv_apply, Basis.mk_apply] at this
      exact (vec.injective (Multiplicative.toAdd.injective this)).symm
  refine ⟨linear.symm _, (key _).2 (linear.apply_symm_apply _), fun β hβ => ?_⟩
  exact linear.eq_symm_apply.2 ((key β).1 hβ)

/-- Part 2: `γβ⁻¹` is the one automorphism that takes the first basis to the second. -/
theorem existsUnique_matching {u w : Fin n → Power p n} (hu : IsBasis u) (hw : IsBasis w) :
    ∃! α : MulAut (Power p n), ∀ j, α (u j) = w j := by
  obtain ⟨β, hβ, -⟩ := existsUnique_of_basis hu
  obtain ⟨γ, hγ, uniq⟩ := existsUnique_of_basis hw
  refine ⟨γ * β⁻¹, fun j => ?_, fun α hα => ?_⟩
  · rw [← hβ, MulAut.mul_apply, MulAut.inv_apply_self, hγ]
  · rw [eq_mul_inv_iff_mul_eq]
    exact uniq _ fun j => by rw [MulAut.mul_apply, hβ, hα]

/-- Independent vectors are the beginning of a basis: vectors outside the span are added one at a
time. -/
theorem exists_extension {k : ℕ} (hk : k ≤ n) (s : Fin k → Vec p n)
    (hs : LinearIndependent (ZMod p) s) :
    ∃ u : Fin n → Vec p n, LinearIndependent (ZMod p) u ∧
      Submodule.span (ZMod p) (Set.range u) = ⊤ ∧ ∀ i, u (Fin.castLE hk i) = s i := by
  suffices H : ∀ m (hkm : k ≤ m), m ≤ n → ∃ u : Fin m → Vec p n,
      LinearIndependent (ZMod p) u ∧ ∀ i, u (Fin.castLE hkm i) = s i by
    obtain ⟨u, ind, ext⟩ := H n hk le_rfl
    exact ⟨u, ind, ind.span_eq_top_of_card_eq_finrank' (by simp), ext⟩
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => exact fun _ => ⟨s, hs, fun i => rfl⟩
  | succ m hkm ih =>
    intro hm
    obtain ⟨u, ind, ext⟩ := ih (by omega)
    obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span (ZMod p) (Set.range u) := by
      by_contra! all
      have e := finrank_span_eq_card ind
      rw [(Submodule.eq_top_iff').2 all, finrank_top] at e
      simp at e
      omega
    refine ⟨Fin.snoc u v, linearIndependent_finSnoc.2 ⟨ind, hv⟩, fun i => ?_⟩
    rw [← ext i]
    exact Fin.snoc_castSucc (α := fun _ => Vec p n) v u (Fin.castLE hkm i)

theorem isBasis_of {u : Fin n → Vec p n} (h : LinearIndependent (ZMod p) u)
    (h' : Submodule.span (ZMod p) (Set.range u) = ⊤) :
    IsBasis fun j => vec.symm (Multiplicative.ofAdd (u j)) := by
  simpa [IsBasis] using And.intro h h'

/-- Two independent tuples of the same length are matched by an automorphism. -/
theorem exists_matching {k : ℕ} (hk : k ≤ n) (s t : Fin k → Vec p n)
    (hs : LinearIndependent (ZMod p) s) (ht : LinearIndependent (ZMod p) t) :
    ∃ α : MulAut (Power p n), ∀ i, linear α (s i) = t i := by
  obtain ⟨u, u1, u2, u3⟩ := exists_extension hk s hs
  obtain ⟨w, w1, w2, w3⟩ := exists_extension hk t ht
  obtain ⟨α, hα, -⟩ := existsUnique_matching (isBasis_of u1 u2) (isBasis_of w1 w2)
  refine ⟨α, fun i => ?_⟩
  rw [← u3, ← w3]
  exact congrArg (fun a => (vec a).toAdd) (hα (Fin.castLE hk i))

/-- A subgroup of `C_p^n` as a subspace. -/
def subspace (W : Subgroup (Power p n)) : Submodule (ZMod p) (Vec p n) :=
  AddSubgroup.toZModSubmodule p
    { carrier := {v | vec.symm (Multiplicative.ofAdd v) ∈ W}
      zero_mem' := W.one_mem
      add_mem' := fun ha hb => W.mul_mem ha hb
      neg_mem' := fun ha => W.inv_mem ha }

theorem mem_subspace {W : Subgroup (Power p n)} {v : Vec p n} :
    v ∈ subspace W ↔ vec.symm (Multiplicative.ofAdd v) ∈ W := Iff.rfl

/-- A subgroup of order `p^k` is spanned by `k` independent vectors, and `k ≤ n`. -/
theorem exists_basis_subspace {k : ℕ} {W : Subgroup (Power p n)} (hW : Nat.card W = p ^ k) :
    k ≤ n ∧ ∃ s : Fin k → Vec p n, LinearIndependent (ZMod p) s ∧
      Submodule.span (ZMod p) (Set.range s) = subspace W := by
  have card : Nat.card (subspace W) = p ^ k := by
    rw [← hW]
    exact Nat.card_congr ((Multiplicative.ofAdd.trans vec.symm.toEquiv).subtypeEquiv
      fun v => mem_subspace)
  have rank : finrank (ZMod p) (subspace W) = k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at card
    exact Nat.pow_right_injective hp.out.two_le card
  let b := finBasisOfFinrankEq (ZMod p) (subspace W) rank
  refine ⟨?_, fun i => b i, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
  · have := (subspace W).finrank_le
    rw [rank] at this
    simpa using this
  · have := congrArg (Submodule.map (subspace W).subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this

/-- grp.pgroups.elementary-abelian-automorphisms.proof-columns-form-a-basis. Sending `α` to the
matrix with columns `α(e_j)` is an isomorphism `Aut(C_p^n) ≅ GL_n(F_p)`; the order of the group; one
automorphism for each pair of ordered bases; transitivity on the elements other than the identity
and on the subgroups of order `p^k`. -/
theorem columns_form_a_basis (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (∃ Φ : MulAut (Power p n) ≃* GL (Fin n) (ZMod p), ∀ α i j,
      (Φ α : Matrix (Fin n) (Fin n) (ZMod p)) i j = (α (unit p j) i).toAdd) ∧
    Nat.card (MulAut (Power p n)) = ∏ i ∈ Finset.range n, (p ^ n - p ^ i) ∧
    (∀ u w : Fin n → Power p n, IsBasis u → IsBasis w →
      ∃! α : MulAut (Power p n), ∀ j, α (u j) = w j) ∧
    (∀ a b : Power p n, a ≠ 1 → b ≠ 1 → ∃ α : MulAut (Power p n), α a = b) ∧
    ∀ (k : ℕ) (W W' : Subgroup (Power p n)), Nat.card W = p ^ k → Nat.card W' = p ^ k →
      ∃ α : MulAut (Power p n), W.map α.toMonoidHom = W' := by
  refine ⟨⟨matrix, matrix_apply⟩, ?_, fun u w hu hw => existsUnique_matching hu hw, ?_, ?_⟩
  · rw [Nat.card_congr matrix.toEquiv, Matrix.card_GL_field, ZMod.card, Finset.prod_range]
  · intro a b ha hb
    have ne {c : Power p n} (hc : c ≠ 1) : (vec c).toAdd ≠ 0 := fun h =>
      hc (vec.injective (Multiplicative.toAdd.injective h))
    have hn : 1 ≤ n := by
      rcases n with _ | n
      · exact absurd (Subsingleton.elim a 1) ha
      · omega
    obtain ⟨α, hα⟩ := exists_matching hn (fun _ => (vec a).toAdd) (fun _ => (vec b).toAdd)
      (LinearIndependent.of_subsingleton 0 (ne ha)) (LinearIndependent.of_subsingleton 0 (ne hb))
    exact ⟨α, vec.injective (Multiplicative.toAdd.injective (hα 0))⟩
  · intro k W W' hW hW'
    obtain ⟨hk, s, s1, s2⟩ := exists_basis_subspace hW
    obtain ⟨-, t, t1, t2⟩ := exists_basis_subspace hW'
    obtain ⟨α, hα⟩ := exists_matching hk s t s1 t1
    refine ⟨α, ?_⟩
    have key : (subspace W).map (linear α).toLinearMap = subspace W' := by
      rw [← s2, ← t2, Submodule.map_span, ← Set.range_comp]
      exact congrArg (fun f => Submodule.span (ZMod p) (Set.range f)) (funext hα)
    ext c
    have h := SetLike.ext_iff.1 key (vec c).toAdd
    rw [mem_subspace] at h
    refine Iff.trans ?_ h
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(vec a).toAdd, ha, rfl⟩
    · rintro ⟨v, hv, e⟩
      exact ⟨vec.symm (Multiplicative.ofAdd v), hv, vec.injective (Multiplicative.toAdd.injective e)⟩

end Arche.Lessons.PGroups.ElementaryAbelianAutomorphisms
