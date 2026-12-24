import Mathlib
namespace Arche.Lessons.Invariants.Matrices
noncomputable section
open Matrix MvPolynomial Module
variable {K : Type*} [Field K] {n : ℕ}
abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K
abbrev P (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin n × Fin n) K
def U : Mat n (P n K) := of fun i j => X (i,j)
def ev (A : Mat n K) := eval (fun ij : Fin n × Fin n => A ij.1 ij.2)
def restrict : P n K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun ij => diagonal X ij.1 ij.2
def gen (i : Fin n) : P n K := (-U).charpoly.coeff (n-(i.val+1))
def sub : MvPolynomial (Fin n) K →ₐ[K] P n K := aeval gen

def similar (A B : Mat n K) := ∃ e : (Fin n → K) ≃ₗ[K] (Fin n → K),
  e.conj A.toLin' = B.toLin'
def invariant (F : P n K) := ∀ A B, similar A B → ev A F = ev B F

lemma mapU (A : Mat n K) : U.map (ev A) = A := by ext; simp [U,ev]

lemma gen_eval (A : Mat n K) (i : Fin n) :
    ev A (gen i) = (-A).charpoly.coeff (n-(i.val+1)) := by
  rw [gen, ← Polynomial.coeff_map, ← charpoly_map, Matrix.map_neg _ (map_neg _), mapU]

lemma inv_sub (p : MvPolynomial (Fin n) K) : invariant (sub p) := by
  rintro A B ⟨e,h⟩
  have hc : (-A).charpoly = (-B).charpoly := by
    rw [← charpoly_toLin', ← charpoly_toLin', ← e.charpoly_conj, map_neg, map_neg, h, map_neg]
  have eq : (ev A).comp sub.toRingHom = (ev B).comp sub.toRingHom := by
    ext i
    · simp [sub, ev]
    · simp [sub, gen_eval, hc]
  exact DFunLike.congr_fun eq p

lemma onDiag (t : Fin n → K) (p : P n K) :
    eval t (restrict p) = ev (diagonal t) p := by
  have e : (eval t).comp restrict.toRingHom = ev (diagonal t) := by
    ext ij
    · simp [restrict, ev]
    · rcases ij with ⟨i,j⟩
      by_cases h : i = j <;> simp [restrict, ev, diagonal_apply, h]
  exact DFunLike.congr_fun e p

lemma symmetric [Infinite K] {F : P n K} (h : invariant F) :
    IsSymmetric (restrict F) := by
  intro σ
  apply MvPolynomial.funext
  intro t
  rw [eval_rename, onDiag, onDiag]
  symm
  apply h
  refine ⟨LinearEquiv.funCongrLeft K K σ, ?_⟩
  ext v i
  simp [LinearEquiv.conj_apply, mulVec_diagonal, LinearEquiv.funCongrLeft]

lemma diagonal_gen (i : Fin n) :
    restrict (gen i : P n K) = esymm (Fin n) K (i.val+1) := by
  have e : U.map (restrict (K := K) (n := n)) = diagonal X := by
    ext; simp [U, restrict]
  rw [gen, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, ← charpoly_map,
    Matrix.map_neg _ (map_neg _), AlgHom.coe_toRingHom, e, diagonal_neg, charpoly_diagonal]
  simp only [map_neg, sub_neg_eq_add]
  rw [MvPolynomial.prod_X_add_C_coeff _ _ _ (by simp)]
  simp [Nat.sub_sub_self (show i.val+1 ≤ n from i.isLt)]

lemma restriction (p : MvPolynomial (Fin n) K) :
    restrict (sub p) = (esymmAlgHom (Fin n) K n p).val := by
  have e : restrict.comp sub =
      (symmetricSubalgebra (Fin n) K).val.comp (esymmAlgHom (Fin n) K n) := by
    ext i
    simp [sub, diagonal_gen, esymmAlgHom]
  exact DFunLike.congr_fun e p

def delta : P n K := U.charpoly.resultant U.charpoly.derivative n n

lemma simple (A : Mat n K) : ev A delta ≠ 0 ↔ A.charpoly.Separable := by
  have d : A.charpoly.natDegree = n := by simp
  have h := Polynomial.natDegree_derivative_le A.charpoly
  have r := Polynomial.resultant_add_right_deg A.charpoly A.charpoly.derivative
    A.charpoly.natDegree A.charpoly.derivative.natDegree
    (n-A.charpoly.derivative.natDegree) le_rfl
  rw [Nat.add_sub_of_le (by omega), ← Polynomial.leadingCoeff,
    A.charpoly_monic.leadingCoeff, one_pow, one_mul] at r
  rw [delta, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map,
    ← charpoly_map, mapU]
  conv_lhs => lhs; arg 3; rw [← d]
  rw [r, ne_eq, Polynomial.resultant_eq_zero_iff]
  simp [A.charpoly_monic.ne_zero, Polynomial.Separable]

lemma diagonalize [IsAlgClosed K] (A : Mat n K) (hs : A.charpoly.Separable) :
    ∃ t, similar (diagonal t) A := by
  classical
  cases n with
  | zero =>
    exact ⟨0, LinearEquiv.refl K _, Subsingleton.elim _ _⟩
  | succ n =>
    have hc : A.charpoly.roots.toFinset.card = n+1 := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
        ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
      simp
    let e := (Finset.equivFinOfCardEq hc).symm
    let t := fun i => (e i).val
    have he (i) : Module.End.HasEigenvalue A.toLin' (t i) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin',
        ← Polynomial.mem_roots A.charpoly_monic.ne_zero]
      exact Multiset.mem_toFinset.mp (e i).property
    choose v hv using fun i => (he i).exists_hasEigenvector
    have li := Module.End.eigenvectors_linearIndependent' A.toLin' t
      (Subtype.val_injective.comp e.injective) v hv
    let b := Basis.mk li (li.span_eq_top_of_card_eq_finrank (by simp)).ge
    have hb (i) : A.toLin' (b i) = t i • b i := by
      simpa [b] using Module.End.mem_eigenspace_iff.mp (hv i).1
    refine ⟨t,b.equivFun.symm,?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := b.equivFun.symm.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul, hb,
      toLin'_apply, mulVec_diagonal, smul_smul, mul_comm]

/-- ring.invariants.matrices.proof. Restrict to diagonals, then cancel
the resultant of the characteristic polynomial with its derivative. -/
theorem generators [IsAlgClosed K] :
    Function.Injective (sub (K := K) (n := n)) ∧
    ∀ F : P n K, invariant F ↔ ∃ p, sub p = F := by
  have bij := esymmAlgHom_fin_bijective K n
  constructor
  · intro p q eq
    apply bij.1
    apply Subtype.ext
    rw [← restriction, ← restriction, eq]
  intro F
  refine ⟨fun h => ?_, by rintro ⟨p,rfl⟩; exact inv_sub p⟩
  obtain ⟨p,hp⟩ := bij.2 ⟨_,symmetric h⟩
  have hd : restrict (sub p) = restrict F := by rw [restriction, hp]
  have hn : (delta : P n K) ≠ 0 := by
    let t := (Fin.valEmbedding (n := n)).trans (Infinite.natEmbedding K)
    have ht := (simple (diagonal (⇑t))).mpr (by
      rw [charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
      exact t.injective)
    intro e
    exact ht (by rw [e,map_zero])
  have zero : delta * (F - sub p) = 0 := by
    apply MvPolynomial.funext
    intro x
    let A : Mat n K := of fun i j => x (i,j)
    change ev A _ = ev A _
    rw [map_mul,map_sub,map_zero]
    by_cases hz : ev A delta = 0
    · rw [hz,zero_mul]
    obtain ⟨t,ht⟩ := diagonalize A ((simple A).mp hz)
    rw [← h _ _ ht, ← inv_sub p _ _ ht, ← onDiag, ← onDiag, hd, sub_self,mul_zero]
  exact ⟨p,(sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hn)).symm⟩
end
end Arche.Lessons.Invariants.Matrices
