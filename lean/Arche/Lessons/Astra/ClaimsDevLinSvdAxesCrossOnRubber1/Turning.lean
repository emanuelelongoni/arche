import Arche.Lessons.SingularValues.Consequences
open Arche.Lessons.SingularValues.Existence Arche.Lessons.SingularValues.Consequences
open Matrix LinearMap
open scoped RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Turning

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev O (n : ℕ) := E n ≃ₗᵢ[ℝ] E n
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {n m : ℕ}

abbrev Orth (n : ℕ) := ↥(orthogonalGroup (Fin n) ℝ)

private lemma inner_iff (A : Mat n n) : A ∈ orthogonalGroup (Fin n) ℝ ↔
    ∀ x y, ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫ = ⟪x,y⟫ := by
  rw [mem_orthogonalGroup_iff']
  have tr : Aᵀ = Aᴴ := by ext; simp
  rw [tr, ← Matrix.toEuclideanLin.injective.eq_iff, toEuclideanLin,
    toLpLin_mul_same, toLpLin_one]
  change Aᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin = _ ↔ _
  rw [toEuclideanLin_conjTranspose_eq_adjoint]
  constructor
  · intro h x y
    rw [← adjoint_inner_right]
    exact congrArg (inner ℝ x) (DFunLike.congr_fun h y)
  · intro h
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.comp_apply, adjoint_inner_right, LinearMap.id_apply]
    exact h y x

def iso (A : Orth n) : O n :=
  let u := A.val.toEuclideanLin.isometryOfInner ((inner_iff _).mp A.property)
  LinearIsometryEquiv.ofSurjective u (LinearMap.surjective_of_injective (f := u.toLinearMap)
    u.injective)

private lemma bijIso (n : ℕ) : Function.Bijective (iso (n := n)) := by
  constructor
  · intro A B e
    apply Subtype.ext
    apply Matrix.toEuclideanLin.injective
    exact LinearMap.ext fun x => congrArg (fun u : O n => u x) e
  · intro u
    let A : Mat n n := Matrix.toEuclideanLin.symm u.toLinearEquiv.toLinearMap
    have e : A.toEuclideanLin = u.toLinearEquiv.toLinearMap :=
      Matrix.toEuclideanLin.apply_symm_apply _
    have mem : A ∈ orthogonalGroup (Fin n) ℝ := by
      rw [inner_iff, e]
      exact u.inner_map_map
    exact ⟨⟨A, mem⟩, LinearIsometryEquiv.ext fun x => DFunLike.congr_fun e x⟩

private lemma commute (Q : Orth m) (R : Orth n) (A B : Mat m n) :
    Q.val * A = B * R.val ↔ ∀ x, iso Q (A.toEuclideanLin x) = B.toEuclideanLin (iso R x) := by
  rw [← Matrix.toEuclideanLin.injective.eq_iff, toEuclideanLin, toLpLin_mul_same,
    toLpLin_mul_same]
  exact ⟨fun h x => DFunLike.congr_fun h x, fun h => LinearMap.ext h⟩

variable {A B : E n →ₗ[ℝ] E m}

private def transport (d : SVD A n m) (Q : O m) (R : O n)
    (h : ∀ x, Q (A x) = B (R x)) : SVD B n m where
  v := d.v.map R
  u := d.u.map Q
  σ := d.σ
  anti := d.anti
  nn := d.nn
  eqn := by
    intro i j e
    rw [OrthonormalBasis.map_apply, ← h, d.eqn i j e, map_smul, OrthonormalBasis.map_apply]
  tail := by
    intro i e
    rw [OrthonormalBasis.map_apply, ← h, (d.tail i e).2, map_zero]
    exact ⟨(d.tail i e).1, rfl⟩

private lemma axes (d : SVD A n m) (e : SVD B n m) (h : d.σ = e.σ) :
    ∃ Q : O m, ∃ R : O n, ∀ x, Q (A x) = B (R x) := by
  let Q := d.u.equiv e.u (Equiv.refl _)
  let R := d.v.equiv e.v (Equiv.refl _)
  refine ⟨Q, R, fun x => ?_⟩
  rw [← d.v.sum_repr x, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, R, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
  by_cases k : i.val < m
  · let j : Fin m := ⟨_, k⟩
    rw [d.eqn i j rfl, e.eqn i j rfl, map_smul, h]
    simp [Q, OrthonormalBasis.equiv_apply_basis]
  · rw [(d.tail i (le_of_not_gt k)).2, (e.tail i (le_of_not_gt k)).2, map_zero]

theorem orbit (A B : Mat m n) (d : SVD A.toEuclideanLin n m) (e : SVD B.toEuclideanLin n m) :
    (∃ Q : Orth m, ∃ R : Orth n, B = Q.val * A * (R⁻¹).val) ↔ d.σ = e.σ := by
  constructor
  · rintro ⟨Q, R, h⟩
    have eq : Q.val * A = B * R.val := by
      rw [h, Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
        Matrix.mul_one]
    exact (uniqueness (transport d _ _ ((commute Q R A B).mp eq))).2.1 e
  · intro h
    obtain ⟨q, r, h⟩ := axes d e h
    obtain ⟨Q, rfl⟩ := (bijIso m).2 q
    obtain ⟨R, rfl⟩ := (bijIso n).2 r
    refine ⟨Q, R, ?_⟩
    rw [(commute Q R A B).mpr h, Matrix.mul_assoc, ← Submonoid.coe_mul,
      mul_inv_cancel, Submonoid.coe_one, Matrix.mul_one]

private def sign (b : Bool) : ℝ := if b then 1 else -1

private lemma sign_inj : Function.Injective sign := by
  intro i j
  cases i <;> cases j <;> norm_num [sign]

abbrev Basis (n : ℕ) := OrthonormalBasis (Fin n) ℝ (E n)

private lemma flip_exists (v : Basis n) (s : Fin n → Bool) :
    ∃ U : O n, ∀ i, U (v i) = sign (s i) • v i := by
  let w := fun i => sign (s i) • v i
  have hw : Orthonormal ℝ w := by
    constructor
    · intro i
      cases h : s i <;> simp [w,h,sign,v.orthonormal.1]
    · intro i j h
      simp [w,real_inner_smul_left,real_inner_smul_right,v.orthonormal.2 h]
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range w) := by
    intro x _
    rw [← v.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    have mem : w i ∈ Submodule.span ℝ (Set.range w) := Submodule.subset_span ⟨i,rfl⟩
    cases h : s i
    · simpa [w,h,sign] using (Submodule.neg_mem _ mem)
    · simpa [w,h,sign] using mem
  refine ⟨v.equiv (OrthonormalBasis.mk hw sp) (Equiv.refl _), fun i => ?_⟩
  rw [OrthonormalBasis.equiv_apply_basis, OrthonormalBasis.coe_mk]
  rfl

private lemma basis_ext (v : Basis n) {U W : O n} (eq : ∀ i, U (v i) = W (v i)) : U = W := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [← v.sum_repr x]
  simp only [map_sum, map_smul, eq]

private lemma offdiag {T : E n →ₗ[ℝ] E n} (d : SVD T n n) (inj : Function.Injective d.σ)
    {Q R : O n} (h : ∀ x, Q (T x) = T (R x)) (i j : Fin n) (ne : j ≠ i) :
    ⟪d.v j,R (d.v i)⟫ = 0 := by
  have a : T.adjoint (T (R (d.v i))) = (d.σ i ^ 2) • R (d.v i) := gram (transport d Q R h) i
  have b : T.adjoint (T (d.v j)) = (d.σ j ^ 2) • d.v j := gram d j
  have eq := T.isSymmetric_adjoint_comp_self (d.v j) (R (d.v i))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, a, b, real_inner_smul_left,
    real_inner_smul_right] at eq
  apply (mul_eq_mul_right_iff.mp eq).resolve_left
  intro sq
  exact ne (inj (by nlinarith [d.nn i, d.nn j]))

private lemma fixes {T : E n →ₗ[ℝ] E n} (d : SVD T n n) (inj : Function.Injective d.σ)
    (nz : ∀ i, d.σ i ≠ 0) {Q R : O n} (h : ∀ x, Q (T x) = T (R x)) (i : Fin n) :
    ∃ b : Bool, Q (d.u i) = sign b • d.u i ∧ R (d.v i) = sign b • d.v i := by
  let t := d.v.repr (R (d.v i)) i
  have line : R (d.v i) = t • d.v i := by
    conv_lhs => rw [← d.v.sum_repr (R (d.v i))]
    apply Finset.sum_eq_single i
    · intro j _ ne
      rw [d.v.repr_apply_apply, offdiag d inj h i j ne, zero_smul]
    · simp
  have abs : |t| = 1 := by
    simpa [norm_smul,d.v.orthonormal.1] using (congrArg norm line).symm
  obtain ⟨b, hb⟩ : ∃ b : Bool, t = sign b := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp abs with e | e
    · exact ⟨true,e⟩
    · exact ⟨false,e⟩
  rw [hb] at line
  refine ⟨b, ?_, line⟩
  have eq := h (d.v i)
  rw [line, map_smul, d.eqn i i rfl, map_smul, smul_comm] at eq
  exact smul_right_injective _ (nz i) eq

/-- Each basis admits an orthogonal matrix realising any assigned signs. -/
private lemma matrix_flip (v : Basis n) (s : Fin n → Bool) :
    ∃ U : Orth n, ∀ i, iso U (v i) = sign (s i) • v i := by
  obtain ⟨u, h⟩ := flip_exists v s
  obtain ⟨U, rfl⟩ := (bijIso n).2 u
  exact ⟨U, h⟩

/-- Each sign choice on the right forces the same choice on the left. -/
theorem count (A : Mat n n) (d : SVD A.toEuclideanLin n n)
    (inj : Function.Injective d.σ) (nz : ∀ i, d.σ i ≠ 0) :
    Nat.card {p : Orth n × Orth n // p.1.val * A = A * p.2.val} = 2 ^ n := by
  choose Q hQ using matrix_flip d.u
  choose R hR using matrix_flip d.v
  have good (s : Fin n → Bool) : (Q s).val * A = A * (R s).val := by
    apply (commute _ _ A A).mpr
    intro x
    rw [← d.v.sum_repr x, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, hR, d.eqn i i rfl, hQ, smul_comm (sign (s i))]
  let f : (Fin n → Bool) → {p : Orth n × Orth n // p.1.val * A = A * p.2.val} :=
    fun s => ⟨(Q s,R s), good s⟩
  have bij : Function.Bijective f := by
    constructor
    · intro s t e
      have eq : R s = R t := congrArg (fun p => p.val.2) e
      funext i
      apply sign_inj
      apply smul_left_injective ℝ (d.v.orthonormal.ne_zero i)
      exact (hR s i).symm.trans (eq ▸ hR t i)
    · rintro ⟨⟨q,r⟩, h⟩
      choose s hs using fixes d inj nz ((commute q r A A).mp h)
      refine ⟨s, Subtype.ext (Prod.ext ((bijIso n).1 ?_) ((bijIso n).1 ?_))⟩
      · exact basis_ext d.u fun i => (hQ s i).trans (hs i).1.symm
      · exact basis_ext d.v fun i => (hR s i).trans (hs i).2.symm
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Choose a decomposition. Its sorted list is independent of the choice,
and is padded with zeros after the last possible diagonal entry. -/
def decomposition (A : Mat m n) : SVD A.toEuclideanLin n m :=
  Classical.choose (maximising A.toEuclideanLin finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin)

def singular (A : Mat m n) := (decomposition A).σ

theorem certificate :
    (∀ (m n : ℕ) (A B : Mat m n), (∃ Q : Orth m, ∃ R : Orth n,
      B = Q.val * A * (R⁻¹).val) ↔ singular A = singular B) ∧
    (∀ (n : ℕ) (A : Mat n n), Function.Injective (singular A) →
      (∀ i, singular A i ≠ 0) →
      Nat.card {p : Orth n × Orth n // p.1.val * A = A * p.2.val} = 2 ^ n) :=
  ⟨fun _ _ A B => orbit A B (decomposition A) (decomposition B),
    fun _ A => count A (decomposition A)⟩

end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Turning
