import Arche.Lessons.FiniteLinear.Setting
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The conjugacy classes of the invertible two by two matrices over a finite field

`grp.finite-linear.classes.proof`, and the summation formula for class functions that the other
files of the folder use (`sum_class`).
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Classes
open Matrix Module Polynomial
open Arche.Lessons.FiniteLinear.Setting
open scoped Classical MatrixGroups
attribute [local instance 2000] Fintype.ofFinite

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-! ### Step 1: the characteristic polynomial is enough -/

lemma charpoly_iff (x y : Matrix (Fin 2) (Fin 2) F) :
    x.charpoly = y.charpoly ↔ x.trace = y.trace ∧ x.det = y.det := by
  constructor
  · intro h
    exact ⟨by rw [trace_eq_neg_charpoly_coeff, h, ← trace_eq_neg_charpoly_coeff],
      by rw [det_eq_sign_charpoly_coeff, h, ← det_eq_sign_charpoly_coeff]⟩
  · rintro ⟨h, k⟩
    rw [charpoly_fin_two, charpoly_fin_two, h, k]

/-- If `x` is not scalar, some `v` gives a basis `v, x v`: one of `e₁`, `e₂`, `e₁ + e₂`. -/
lemma cyclic (x : GL (Fin 2) F) (h : ¬ ∃ a, x = sc a) :
    ∃ v : Fin 2 → F, v 0 * (x.val *ᵥ v) 1 - (x.val *ᵥ v) 0 * v 1 ≠ 0 := by
  by_contra! q
  have h1 := q ![1, 0]
  have h2 := q ![0, 1]
  have h3 := q ![1, 1]
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3
  have e : x.val 0 0 = x.val 1 1 := by rw [h1, h2] at h3; linear_combination -h3
  have d := GeneralLinearGroup.det_ne_zero x
  rw [det_fin_two, h1, h2] at d
  refine h ⟨Units.mk0 (x.val 0 0) (fun z => d (by simp [z])), gl_ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, e]

/-- In the basis `v, x v` only the characteristic polynomial is visible. -/
lemma companion (x : GL (Fin 2) F) (h : ¬ ∃ a, x = sc a) :
    ∃ P : GL (Fin 2) F, x.val * P.val = P.val * !![0, -x.val.det; 1, x.val.trace] := by
  obtain ⟨v, hv⟩ := cyclic x h
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0, (x.val *ᵥ v) 0; v 1, (x.val *ᵥ v) 1]
    (by rwa [det_fin_two_of]), ?_⟩
  change x.val * !![v 0, (x.val *ᵥ v) 0; v 1, (x.val *ᵥ v) 1] =
    !![v 0, (x.val *ᵥ v) 0; v 1, (x.val *ᵥ v) 1] * _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct, det_fin_two, trace_fin_two] <;> ring

lemma conj_inv {x y : GL (Fin 2) F} (h : IsConj x y) :
    x.val.trace = y.val.trace ∧ x.val.det = y.val.det := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp only [Units.val_mul]
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul]; simp
  · rw [det_mul, det_mul, mul_right_comm, ← det_mul, ← Units.val_mul]; simp

/-- Step 1. -/
theorem conj_iff {x y : GL (Fin 2) F} (hx : ¬ ∃ a, x = sc a) (hy : ¬ ∃ a, y = sc a) :
    IsConj x y ↔ x.val.charpoly = y.val.charpoly := by
  rw [charpoly_iff]
  refine ⟨conj_inv, fun ⟨h, k⟩ => ?_⟩
  obtain ⟨P, hP⟩ := companion x hx
  obtain ⟨Q, hQ⟩ := companion y hy
  rw [← h, ← k] at hQ
  refine isConj_iff.mpr ⟨Q * P⁻¹, ?_⟩
  have e : P⁻¹ * x * P = Q⁻¹ * y * Q := gl_ext (by
    simp only [Units.val_mul, Matrix.mul_assoc]
    rw [hP, hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    simp)
  have : y = Q * (P⁻¹ * x * P) * Q⁻¹ := by rw [e]; group
  rw [this]; group

/-! ### Step 2: the four families -/

lemma sc_conj {a : Fˣ} {x : GL (Fin 2) F} : IsConj (sc a) x ↔ x = sc a := by
  refine ⟨fun h => ?_, fun h => h ▸ IsConj.refl _⟩
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have : c * sc a = sc a * c := gl_ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  rw [this, mul_inv_cancel_right]

lemma sc_inj {a b : Fˣ} (h : sc a = sc b) : a = b := by
  have := congrArg (fun x : GL (Fin 2) F => x.val 0 0) h
  exact Units.ext (by simpa using this)

lemma uu_ns (a : Fˣ) : ¬ ∃ c, uu a = sc c := fun ⟨c, h⟩ => by
  have := congrArg (fun x : GL (Fin 2) F => x.val 0 1) h
  simp at this

lemma dg_ns {a b : Fˣ} (hab : a ≠ b) : ¬ ∃ c, dg a b = sc c := fun ⟨c, h⟩ => by
  have h1 := congrArg (fun x : GL (Fin 2) F => x.val 0 0) h
  have h2 := congrArg (fun x : GL (Fin 2) F => x.val 1 1) h
  simp only [dg_val, sc_val, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    at h1 h2
  exact hab (Units.ext (h1.trans h2.symm))

section Ext
variable (b : Basis (Fin 2) F E)

lemma mz_inj : Function.Injective (mz b) := fun _ _ h =>
  Units.ext (Algebra.leftMulMatrix_injective b (congrArg Units.val h))

/-- `m_a = a · 1` for `a ∈ F`. -/
lemma mz_sc (a : Fˣ) : mz b (Units.map (algebraMap F E).toMonoidHom a) = sc a := gl_ext (by
  change Algebra.leftMulMatrix b (algebraMap F E a) = _
  rw [AlgHom.commutes]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [algebraMap_matrix_apply])

lemma mz_ns {z : Eˣ} (hz : Out F z) : ¬ ∃ c, mz b z = sc c := fun ⟨c, h⟩ => by
  rw [← mz_sc b c] at h
  exact hz ⟨c, (congrArg Units.val (mz_inj b h)).symm⟩

lemma not_out {z : Eˣ} (hz : ¬ Out F z) : ∃ a : Fˣ, z = Units.map (algebraMap F E).toMonoidHom a := by
  obtain ⟨a, ha⟩ := not_not.mp hz
  exact ⟨Units.mk0 a (fun h => z.ne_zero (by rw [← ha, h, map_zero])), Units.ext ha.symm⟩

/-- `P(m_z) = 0` gives `P(z) = 0` for the characteristic polynomial `P` of `m_z`. -/
lemma mz_root (z : Eˣ) : (z : E) * z = algebraMap F E (mz b z).val.trace * z
    - algebraMap F E (mz b z).val.det := by
  apply Algebra.leftMulMatrix_injective b
  rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mz_val]
  generalize Algebra.leftMulMatrix b (z : E) = M
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, algebraMap_matrix_apply, det_fin_two, trace_fin_two] <;> ring

variable [Finite F]

include b in
lemma fin_E : Finite E := by
  have := Module.Finite.of_basis b
  exact Module.finite_of_finite F

omit [Finite F] in
include b in
lemma card_E : Nat.card E = Nat.card F ^ 2 := by
  have := Module.Finite.of_basis b
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_eq_card_basis b, Fintype.card_fin]

/-- The powers with the exponent `q` are the values of an automorphism of `E` over `F`. -/
def fr (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] : E →ₐ[F] E :=
  FiniteField.frobeniusAlgHom F E

lemma fr_apply (z : E) : fr F E z = z ^ Nat.card F := by
  rw [fr, FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

/-- `z ^ q ≠ z` if `z` is not in `F`. -/
lemma pow_ne {z : Eˣ} (hz : Out F z) : z ^ Nat.card F ≠ z := by
  intro h
  have h2 := card_two (F := F)
  have h : (z : E) ^ Nat.card F = z := by exact_mod_cast congrArg Units.val h
  have ne : (X ^ Nat.card F - X : E[X]) ≠ 0 := X_pow_sub_X_ne_zero h2
  let T : Finset E := insert (z : E) (Finset.univ.image (algebraMap F E))
  have le : T ⊆ (X ^ Nat.card F - X : E[X]).roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, mem_roots ne, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact h
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
      rw [← fr_apply (F := F), AlgHom.commutes]
  have c : T.card = Nat.card F + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa [Out] using hz),
      Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have := (Finset.card_le_card le).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [c, natDegree_X_pow_sub_X h2] at this
  omega

lemma out_pow {z : Eˣ} (hz : Out F z) : Out F (z ^ Nat.card F) := by
  rintro ⟨a, ha⟩
  apply hz
  have h : fr F E (z - algebraMap F E a) = 0 := by
    rw [map_sub, AlgHom.commutes, fr_apply, ha]; simp
  exact ⟨a, (sub_eq_zero.mp ((map_eq_zero_iff _ (fr F E).injective).mp h)).symm⟩

/-- The roots of the characteristic polynomial of `m_z` are `z` and `z ^ q`. -/
lemma mz_coeff {z : Eˣ} (hz : Out F z) :
    algebraMap F E (mz b z).val.trace = z + (z : E) ^ Nat.card F ∧
    algebraMap F E (mz b z).val.det = z * (z : E) ^ Nat.card F := by
  have h := mz_root b z
  have h' := congrArg (fr F E) h
  simp only [map_mul, map_sub, AlgHom.commutes, fr_apply] at h'
  have ne : (z : E) - (z : E) ^ Nat.card F ≠ 0 := fun e => pow_ne hz (Units.ext (by
    simpa using (sub_eq_zero.mp e).symm))
  have t : algebraMap F E (mz b z).val.trace = z + (z : E) ^ Nat.card F :=
    mul_right_cancel₀ ne (by linear_combination h' - h)
  exact ⟨t, by rw [t] at h; linear_combination h⟩

/-- `det m_z = z ^ (q + 1)` for all `z ≠ 0`. -/
lemma mz_det (z : Eˣ) : algebraMap F E (mz b z).val.det = (z : E) ^ (Nat.card F + 1) := by
  by_cases hz : Out F z
  · rw [(mz_coeff b hz).2, pow_succ']
  · obtain ⟨a, rfl⟩ := not_out hz
    rw [mz_sc]
    have : algebraMap F E a ^ Nat.card F = algebraMap F E a := by
      rw [← fr_apply (F := F), AlgHom.commutes]
    change _ = algebraMap F E a ^ (Nat.card F + 1)
    rw [pow_succ, this]; simp [det_fin_two]

/-- The characteristic polynomial of `m_z` has no root in `F`. -/
lemma mz_noroot {z : Eˣ} (hz : Out F z) (c : F) :
    c * c - (mz b z).val.trace * c + (mz b z).val.det ≠ 0 := by
  intro h
  have h := congrArg (algebraMap F E) h
  obtain ⟨t, n⟩ := mz_coeff b hz
  simp only [map_add, map_sub, map_mul, map_zero, t, n] at h
  have : (algebraMap F E c - z) * (algebraMap F E c - (z : E) ^ Nat.card F) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact hz ⟨c, sub_eq_zero.mp h⟩
  · exact out_pow hz ⟨c, by simpa using sub_eq_zero.mp h⟩

include b in
/-- An irreducible polynomial of degree `2` over `F` has a root in `E`. -/
lemma exists_root (t n : F) (h : ∀ c : F, c * c - t * c + n ≠ 0) :
    ∃ z : E, z * z = algebraMap F E t * z - algebraMap F E n := by
  let P : F[X] := X ^ 2 - C t * X + C n
  have dP : P.natDegree = 2 := by unfold P; compute_degree!
  have mP : P.Monic := by unfold P; monicity!
  have iP : Irreducible P := irreducible_of_degree_le_three_of_not_isRoot (by rw [dP]; decide)
    (fun c hc => h c (by simpa [P, IsRoot.def, sq] using hc))
  have : Fact (Irreducible P) := ⟨iP⟩
  have : Module.Finite F (AdjoinRoot P) := mP.finite_adjoinRoot
  have := Module.Finite.of_basis b
  have : Finite E := fin_E b
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  obtain ⟨g⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := AdjoinRoot P) (L := E)
    (by rw [(AdjoinRoot.powerBasis iP.ne_zero).finrank, finrank_eq_card_basis b,
      AdjoinRoot.powerBasis_dim, dP, Fintype.card_fin])
  refine ⟨g (AdjoinRoot.root P), ?_⟩
  have e := congrArg g (AdjoinRoot.eval₂_root P)
  simp only [P, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_add, map_sub,
    map_mul, map_pow, map_zero, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes] at e
  linear_combination e

/-- Every matrix is conjugate to one of the representatives. -/
lemma exhaustive (x : GL (Fin 2) F) : (∃ a, IsConj x (sc a)) ∨ (∃ a, IsConj x (uu a)) ∨
    (∃ a c, a ≠ c ∧ IsConj x (dg a c)) ∨ ∃ z : Eˣ, Out F z ∧ IsConj x (mz b z) := by
  by_cases hs : ∃ a, x = sc a
  · obtain ⟨a, rfl⟩ := hs
    exact Or.inl ⟨a, IsConj.refl _⟩
  have dx := GeneralLinearGroup.det_ne_zero x
  by_cases hr : ∃ a : F, a * a - x.val.trace * a + x.val.det = 0
  · obtain ⟨a, ha⟩ := hr
    have pr : x.val.det = a * (x.val.trace - a) := by linear_combination ha
    let a' := Units.mk0 a (fun z => dx (by rw [pr, z, zero_mul]))
    let c' := Units.mk0 (x.val.trace - a) (fun z => dx (by rw [pr, z, mul_zero]))
    by_cases e : a' = c'
    · refine Or.inr (Or.inl ⟨a', (conj_iff hs (uu_ns _)).mpr ((charpoly_iff _ _).mpr ?_)⟩)
      have e : a = x.val.trace - a := congrArg Units.val e
      refine ⟨?_, ?_⟩
      · simp only [trace_fin_two, uu_val]; simp [a']; rw [trace_fin_two] at e; linear_combination -e
      · rw [pr, ← e]; simp [a', det_fin_two]
    · refine Or.inr (Or.inr (Or.inl ⟨a', c', e,
        (conj_iff hs (dg_ns e)).mpr ((charpoly_iff _ _).mpr ⟨?_, ?_⟩)⟩))
      · simp [a', c', trace_fin_two]
      · rw [pr]; simp [a', c', det_fin_two]
  · push Not at hr
    obtain ⟨z, hz⟩ := exists_root b _ _ hr
    have z0 : z ≠ 0 := by
      rintro rfl
      simp only [mul_zero, zero_sub, zero_eq_neg] at hz
      exact dx ((map_eq_zero _).mp hz)
    have oz : Out F (Units.mk0 z z0) := by
      rintro ⟨c, hc⟩
      apply hr c
      apply (algebraMap F E).injective
      simp only [Units.val_mk0] at hc
      simp only [map_add, map_sub, map_mul, map_zero, hc, hz]; ring
    refine Or.inr (Or.inr (Or.inr ⟨_, oz,
      (conj_iff hs (mz_ns b oz)).mpr ((charpoly_iff _ _).mpr ?_)⟩))
    have h2 := mz_root b (Units.mk0 z z0)
    rw [Units.val_mk0, hz] at h2
    have key : algebraMap F E (x.val.trace - (mz b (Units.mk0 z z0)).val.trace) * z =
        algebraMap F E (x.val.det - (mz b (Units.mk0 z z0)).val.det) := by
      rw [map_sub, map_sub]; linear_combination h2
    have tr : x.val.trace - (mz b (Units.mk0 z z0)).val.trace = 0 := by
      by_contra q
      exact oz ⟨_, by
        rw [Units.val_mk0]
        exact (map_div₀ (algebraMap F E) _ _).trans
          ((div_eq_iff ((_root_.map_ne_zero _).mpr q)).mpr (key.symm.trans (mul_comm _ _)))⟩
    rw [tr, map_zero, zero_mul] at key
    exact ⟨sub_eq_zero.mp tr, sub_eq_zero.mp ((map_eq_zero _).mp key.symm)⟩

omit [Finite F] in
lemma dg_iff {a c a' c' : Fˣ} (h : a ≠ c) (h' : a' ≠ c') :
    IsConj (dg a c) (dg a' c') ↔ (a', c') = (a, c) ∨ (a', c') = (c, a) := by
  rw [conj_iff (dg_ns h) (dg_ns h'), charpoly_iff]
  simp only [trace_fin_two, det_fin_two, dg_val, Prod.mk.injEq]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, sub_zero]
  constructor
  · rintro ⟨s, p⟩
    have : ((a' : F) - a) * (a' - c) = 0 := by linear_combination (-(a' : F)) * s + p
    rcases mul_eq_zero.mp this with e | e
    · have e := sub_eq_zero.mp e
      exact Or.inl ⟨Units.ext e, Units.ext (by linear_combination -s - e)⟩
    · have e := sub_eq_zero.mp e
      exact Or.inr ⟨Units.ext e, Units.ext (by linear_combination -s - e)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩

omit [Finite F] in
lemma uu_iff {a c : Fˣ} : IsConj (uu a) (uu c) ↔ a = c := by
  refine ⟨fun h => ?_, fun h => h ▸ IsConj.refl _⟩
  obtain ⟨s, p⟩ := conj_inv h
  simp [trace_fin_two, det_fin_two] at s p
  have : ((a : F) - c) * (a - c) = 0 := by linear_combination (a : F) * s - p
  rcases mul_eq_zero.mp this with e | e <;> exact Units.ext (sub_eq_zero.mp e)

lemma mz_iff {z w : Eˣ} (hz : Out F z) (hw : Out F w) :
    IsConj (mz b z) (mz b w) ↔ w = z ∨ w = z ^ Nat.card F := by
  rw [conj_iff (mz_ns b hz) (mz_ns b hw), charpoly_iff]
  constructor
  · rintro ⟨s, p⟩
    have h := mz_root b w
    rw [← s, ← p, (mz_coeff b hz).1, (mz_coeff b hz).2] at h
    have : ((w : E) - z) * (w - (z : E) ^ Nat.card F) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with e | e
    · exact Or.inl (Units.ext (sub_eq_zero.mp e))
    · exact Or.inr (Units.ext (by simpa using sub_eq_zero.mp e))
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · have h1 := mz_coeff b hz
      have h2 := mz_coeff b hw
      have : Finite E := fin_E b
      have e : ((z ^ Nat.card F : Eˣ) : E) ^ Nat.card F = z := by
        have := FiniteField.pow_card (z : E)
        rw [← Nat.card_eq_fintype_card, card_E b, sq, pow_mul] at this
        simpa using this
      rw [e] at h2
      constructor <;> apply (algebraMap F E).injective
      · rw [h1.1, h2.1, Units.val_pow_eq_pow_val, add_comm]
      · rw [h1.2, h2.2, Units.val_pow_eq_pow_val, mul_comm]

omit [Finite F] in
lemma uu_dg {a c d : Fˣ} (h : c ≠ d) : ¬ IsConj (uu a) (dg c d) := by
  intro k
  obtain ⟨s, p⟩ := conj_inv k
  simp [trace_fin_two, det_fin_two] at s p
  have h1 : ((c : F) - a) * (c - a) = 0 := by linear_combination (-(c : F)) * s + p
  have h2 : ((d : F) - a) * (d - a) = 0 := by linear_combination (-(d : F)) * s + p
  exact h (Units.ext ((sub_eq_zero.mp (mul_self_eq_zero.mp h1)).trans
    (sub_eq_zero.mp (mul_self_eq_zero.mp h2)).symm))

/-- No conjugate of `m_z`, `z ∉ F`, is upper triangular. -/
lemma mz_B {z : Eˣ} (hz : Out F z) {x : GL (Fin 2) F} (h : IsConj (mz b z) x) : x ∉ B F := by
  intro hx
  obtain ⟨s, p⟩ := conj_inv h
  apply mz_noroot b hz (x.val 0 0)
  rw [s, p, det_fin_two, trace_fin_two, mem_B.mp hx]; ring

omit [Finite F] in
lemma uu_B (a : Fˣ) : uu a ∈ B F := by simp [mem_B]
omit [Finite F] in
lemma dg_B (a c : Fˣ) : dg a c ∈ B F := by simp [mem_B]


/-! ### Step 3: the centralisers -/

omit [Finite F] in
/-- What commutes with `x` agrees with some `s + t x` on the basis `v, x v`. -/
lemma commute_iff {x : GL (Fin 2) F} (h : ¬ ∃ a, x = sc a) (y : GL (Fin 2) F) :
    y * x = x * y ↔ ∃ p : F × F, p.1 • (1 : Matrix (Fin 2) (Fin 2) F) + p.2 • x.val = y.val := by
  constructor
  · intro e
    obtain ⟨v, hv⟩ := cyclic x h
    let w := x.val *ᵥ v
    let u := y.val *ᵥ v
    let D := v 0 * w 1 - w 0 * v 1
    have hD : D ≠ 0 := hv
    let s := (u 0 * w 1 - w 0 * u 1) / D
    let t := (v 0 * u 1 - u 0 * v 1) / D
    have us (i : Fin 2) : u i = s * v i + t * w i := by
      have : u i * D = (s * D) * v i + (t * D) * w i := by
        simp only [s, t, div_mul_cancel₀ _ hD]
        simp only [D]
        fin_cases i <;> simp <;> ring
      apply mul_right_cancel₀ hD
      rw [this]; ring
    let N := y.val - (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • x.val)
    have hN : N *ᵥ v = 0 := by
      ext i
      simp only [N, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact sub_eq_zero.mpr (us i)
    have hNw : N *ᵥ w = 0 := by
      have c : N * x.val = x.val * N := by
        have e' : y.val * x.val = x.val * y.val := congrArg Units.val e
        simp only [N, Matrix.sub_mul, Matrix.mul_sub, e', Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      simp only [w, mulVec_mulVec, c]
      rw [← mulVec_mulVec, hN, mulVec_zero]
    have z : N = 0 := by
      ext i j
      have h1 := congrFun hN i
      have h2 := congrFun hNw i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1 h2
      apply mul_right_cancel₀ hD
      simp only [D, Matrix.zero_apply, zero_mul]
      fin_cases j
      · change N i 0 * _ = 0; linear_combination w 1 * h1 - v 1 * h2
      · change N i 1 * _ = 0; linear_combination v 0 * h2 - w 0 * h1
    exact ⟨(s, t), (sub_eq_zero.mp z).symm⟩
  · rintro ⟨p, hp⟩
    apply gl_ext
    simp only [Units.val_mul, ← hp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

omit [Finite F] in
/-- The centraliser consists of the invertible matrices `s + t x`. -/
lemma card_cent {x : GL (Fin 2) F} (h : ¬ ∃ a, x = sc a) :
    Nat.card (Subgroup.centralizer {x}) =
      Nat.card {p : F × F // (p.1 • (1 : Matrix (Fin 2) (Fin 2) F) + p.2 • x.val).det ≠ 0} := by
  symm
  refine Nat.card_eq_of_bijective (fun p => ⟨GeneralLinearGroup.mkOfDetNeZero _ p.2,
    Subgroup.mem_centralizer_singleton_iff.mpr ((commute_iff h _).mpr ⟨p.1, rfl⟩)⟩) ⟨?_, ?_⟩
  · intro p r e
    have e : p.1.1 • (1 : Matrix (Fin 2) (Fin 2) F) + p.1.2 • x.val =
        r.1.1 • (1 : Matrix (Fin 2) (Fin 2) F) + r.1.2 • x.val :=
      congrArg (fun y : Subgroup.centralizer {x} => y.1.val) e
    have e00 := congrFun (congrFun e 0) 0
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp at e00 e01 e10 e11
    have t : p.1.2 = r.1.2 := by
      by_contra q
      have q' := sub_ne_zero.mpr q
      have z1 : x.val 0 1 = 0 := (e01.resolve_left q)
      have z2 : x.val 1 0 = 0 := (e10.resolve_left q)
      have z3 : x.val 0 0 = x.val 1 1 := mul_left_cancel₀ q' (by linear_combination e00 - e11)
      have d := GeneralLinearGroup.det_ne_zero x
      rw [det_fin_two, z1, zero_mul, sub_zero] at d
      refine h ⟨Units.mk0 _ (left_ne_zero_of_mul d), gl_ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [z1, z2, z3]
    rw [t] at e00
    exact Subtype.ext (Prod.ext (by linear_combination e00) t)
  · rintro ⟨y, hy⟩
    obtain ⟨p, hp⟩ := (commute_iff h y).mp (Subgroup.mem_centralizer_singleton_iff.mp hy)
    exact ⟨⟨p, by rw [hp]; exact GeneralLinearGroup.det_ne_zero y⟩, Subtype.ext (gl_ext hp)⟩

omit [Finite F] in
lemma cent_uu (a : Fˣ) :
    Nat.card (Subgroup.centralizer {uu a}) = Nat.card F * (Nat.card F - 1) := by
  rw [card_cent (uu_ns a), ← Nat.card_units, mul_comm, ← Nat.card_prod]
  have d (p : F × F) : (p.1 • (1 : Matrix (Fin 2) (Fin 2) F) + p.2 • (uu a).val).det =
      (p.1 + p.2 * a) * (p.1 + p.2 * a) := by simp [det_fin_two]
  refine Nat.card_congr
    { toFun := fun p => (Units.mk0 (p.1.1 + p.1.2 * a) (left_ne_zero_of_mul (d p.1 ▸ p.2)), p.1.2)
      invFun := fun r => ⟨(r.1 - r.2 * a, r.2), by rw [d]; simp⟩
      left_inv := fun p => Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun r => Prod.ext (Units.ext (by simp)) rfl }

omit [Finite F] in
lemma cent_dg {a c : Fˣ} (h : a ≠ c) :
    Nat.card (Subgroup.centralizer {dg a c}) = (Nat.card F - 1) ^ 2 := by
  rw [card_cent (dg_ns h), ← Nat.card_units, sq, ← Nat.card_prod]
  have d (p : F × F) : (p.1 • (1 : Matrix (Fin 2) (Fin 2) F) + p.2 • (dg a c).val).det =
      (p.1 + p.2 * a) * (p.1 + p.2 * c) := by simp [det_fin_two]
  have hh : (a : F) - c ≠ 0 := sub_ne_zero.mpr fun e => h (Units.ext e)
  refine Nat.card_congr
    { toFun := fun p => (Units.mk0 (p.1.1 + p.1.2 * a) (left_ne_zero_of_mul (d p.1 ▸ p.2)),
        Units.mk0 (p.1.1 + p.1.2 * c) (right_ne_zero_of_mul (d p.1 ▸ p.2)))
      invFun := fun r => ⟨(r.1 - (r.1 - r.2) / (a - c) * a, (r.1 - r.2) / (a - c)), by
        rw [d]
        have e : (r.1 : F) - (r.1 - r.2) / (a - c) * a + (r.1 - r.2) / (a - c) * c = r.2 := by
          field_simp; ring
        simp [e]⟩
      left_inv := fun p => ?_
      right_inv := fun r => Prod.ext (Units.ext (by simp)) (Units.ext ?_) }
  · have e : (p.1.1 + p.1.2 * (a : F) - (p.1.1 + p.1.2 * c)) / (a - c) = p.1.2 := by
      field_simp; ring
    refine Subtype.ext (Prod.ext ?_ e)
    change p.1.1 + p.1.2 * (a : F) - (p.1.1 + p.1.2 * (a : F) - (p.1.1 + p.1.2 * c)) / (a - c) * a = _
    rw [e]; ring
  · change (r.1 : F) - (r.1 - r.2) / (a - c) * a + (r.1 - r.2) / (a - c) * c = r.2
    field_simp; ring

lemma cent_mz {z : Eˣ} (hz : Out F z) :
    Nat.card (Subgroup.centralizer {mz b z}) = Nat.card F ^ 2 - 1 := by
  rw [card_cent (mz_ns b hz)]
  have m (p : F × F) : p.1 • (1 : Matrix (Fin 2) (Fin 2) F) + p.2 • (mz b z).val =
      Algebra.leftMulMatrix b (algebraMap F E p.1 + algebraMap F E p.2 * z) := by
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, mz_val, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one]
  have d (p : F × F) : (p.1 • (1 : Matrix (Fin 2) (Fin 2) F) + p.2 • (mz b z).val).det ≠ 0 ↔
      p ≠ 0 := by
    rw [m]
    constructor
    · rintro h rfl
      apply h; simp
    · intro hp
      have ne : algebraMap F E p.1 + algebraMap F E p.2 * z ≠ 0 := by
        intro h0
        by_cases h2 : p.2 = 0
        · rw [h2, map_zero, zero_mul, add_zero, _root_.map_eq_zero] at h0
          exact hp (Prod.ext h0 h2)
        · refine hz ⟨-p.1 / p.2, ?_⟩
          have : algebraMap F E p.2 ≠ 0 := (_root_.map_ne_zero _).mpr h2
          rw [map_div₀, map_neg, div_eq_iff this]
          linear_combination -h0
      exact GeneralLinearGroup.det_ne_zero (mz b (Units.mk0 _ ne))
  rw [Nat.card_congr (Equiv.subtypeEquivRight d), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
    Nat.card_prod, sq]

/-! ### Step 4: the numbers -/

lemma card_class {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card (ConjClasses.mk x).carrier * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer, ← ConjAct.orbit_eq_carrier_conjClasses]
  simp only [Nat.card_eq_fintype_card]
  exact h

omit [Field F] [Finite F] in
lemma nats [Finite F] [Nontrivial F] : ∃ k, Nat.card F = k + 1 ∧ 1 ≤ k ∧
    Nat.card F ^ 2 - 1 = k * (k + 2) ∧ Nat.card F ^ 2 - Nat.card F = (k + 1) * k ∧
    Nat.card F - 1 = k := by
  have h : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Nat.card F = k + 1 := ⟨Nat.card F - 1, by omega⟩
  refine ⟨k, hk, by omega, ?_, ?_, by omega⟩ <;> rw [hk]
  · rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
  · rw [Nat.sub_eq_iff_eq_add (Nat.le_self_pow two_ne_zero _)]; ring

lemma size_sc (a : Fˣ) : Nat.card (ConjClasses.mk (sc a)).carrier = 1 := by
  have : (ConjClasses.mk (sc a)).carrier = {sc a} := by
    ext x
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, sc_conj]
    rfl
  rw [this]; simp

lemma size_uu (a : Fˣ) : Nat.card (ConjClasses.mk (uu a)).carrier = Nat.card F ^ 2 - 1 := by
  have h := card_class (uu a)
  obtain ⟨k, hk, k1, e1, e2, e3⟩ := nats (F := F)
  rw [cent_uu, card_G, e2, e3, hk] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (h.trans (by rw [← hk]))

lemma size_dg {a c : Fˣ} (h : a ≠ c) :
    Nat.card (ConjClasses.mk (dg a c)).carrier = Nat.card F * (Nat.card F + 1) := by
  have h := cent_dg h ▸ card_class (dg a c)
  obtain ⟨k, hk, k1, e1, e2, e3⟩ := nats (F := F)
  rw [card_G, e1, e2, e3] at h
  rw [hk]
  exact Nat.eq_of_mul_eq_mul_right (show 0 < k ^ 2 by positivity) (h.trans (by ring))

lemma size_mz {z : Eˣ} (hz : Out F z) :
    Nat.card (ConjClasses.mk (mz b z)).carrier = Nat.card F * (Nat.card F - 1) := by
  have h := cent_mz b hz ▸ card_class (mz b z)
  obtain ⟨k, hk, k1, e1, e2, e3⟩ := nats (F := F)
  rw [card_G, e1, e2] at h
  rw [e3, hk]
  exact Nat.eq_of_mul_eq_mul_right (show 0 < k * (k + 2) by positivity) (h.trans (by ring))

/-- The pairs `(a, b)` with `a ≠ b`, for the family (c). -/
abbrev Off (A : Type*) := {p : A × A // p.1 ≠ p.2}
/-- The `z` outside `F`, for the family (d). -/
abbrev OutE (F E : Type*) [Field F] [Field E] [Algebra F E] := {z : Eˣ // Out F z}

lemma card_off {A : Type*} [Finite A] : Nat.card (Off A) = Nat.card A * (Nat.card A - 1) := by
  have h := Fintype.card_subtype_compl (fun p : A × A => p.1 = p.2)
  have d : Fintype.card {p : A × A // p.1 = p.2} = Fintype.card A :=
    Fintype.card_congr ⟨fun p => p.1.1, fun a => ⟨(a, a), rfl⟩,
      fun p => Subtype.ext (Prod.ext rfl p.2), fun _ => rfl⟩
  simp only [d, ← Nat.card_eq_fintype_card, Nat.card_prod] at h
  rw [Nat.mul_sub_one]
  exact h

include b in
lemma card_out : Nat.card (OutE F E) = Nat.card F ^ 2 - Nat.card F := by
  have : Finite E := fin_E b
  have h := Fintype.card_subtype_compl (fun z : Eˣ => (z : E) ∈ Set.range (algebraMap F E))
  have inj : Function.Injective (Units.map (algebraMap F E).toMonoidHom) :=
    Units.map_injective (algebraMap F E).injective
  have d : Nat.card {z : Eˣ // (z : E) ∈ Set.range (algebraMap F E)} = Nat.card Fˣ :=
    (Nat.card_eq_of_bijective
      (fun a => ⟨Units.map (algebraMap F E).toMonoidHom a, ⟨a, rfl⟩⟩)
      ⟨fun a c e => inj (congrArg Subtype.val e), fun z => by
        obtain ⟨a, ha⟩ := not_out (F := F) (z := z.1) (not_not.mpr z.2)
        exact ⟨a, Subtype.ext ha.symm⟩⟩).symm
  simp only [← Nat.card_eq_fintype_card] at h
  rw [d, Nat.card_units, Nat.card_units, card_E b] at h
  have := card_two (F := F)
  have : Nat.card F ≤ Nat.card F ^ 2 := Nat.le_self_pow two_ne_zero _
  refine h.trans (by omega)

/-- The class of `d_{a,b}`. -/
def cdg (p : Off Fˣ) : ConjClasses (GL (Fin 2) F) := ConjClasses.mk (dg p.1.1 p.1.2)
/-- The class of `m_z`. -/
def cmz (z : OutE F E) : ConjClasses (GL (Fin 2) F) := ConjClasses.mk (mz b z.1)

/-- Exchange of `a` and `b`. -/
def swp {A : Type*} (p : Off A) : Off A := ⟨(p.1.2, p.1.1), p.2.symm⟩
/-- `z ↦ z ^ q`. -/
def pwr (z : OutE F E) : OutE F E := ⟨z.1 ^ Nat.card F, out_pow z.2⟩

omit [Finite F] in
lemma swp_ne {A : Type*} (p : Off A) : swp p ≠ p := fun h =>
  p.2 (congrArg (fun r : Off A => r.1.1) h).symm

lemma pwr_ne (z : OutE F E) : pwr z ≠ z := fun h => pow_ne z.2 (congrArg Subtype.val h)

omit [Finite F] in
lemma cdg_iff (p r : Off Fˣ) : cdg p = cdg r ↔ r = p ∨ r = swp p := by
  rw [cdg, cdg, ConjClasses.mk_eq_mk_iff_isConj, dg_iff p.2 r.2, Subtype.ext_iff, Subtype.ext_iff]
  rfl

lemma cmz_iff (z w : OutE F E) : cmz b z = cmz b w ↔ w = z ∨ w = pwr z := by
  rw [cmz, cmz, ConjClasses.mk_eq_mk_iff_isConj, mz_iff b z.2 w.2, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- The four families of the statement. -/
def Family : Fin 4 → GL (Fin 2) F → Prop
  | 0, x => ∃ a, IsConj x (sc a)
  | 1, x => ∃ a, IsConj x (uu a)
  | 2, x => ∃ a c, a ≠ c ∧ IsConj x (dg a c)
  | 3, x => ∃ z : Eˣ, Out F z ∧ IsConj x (mz b z)

/-- Step 2: exactly one family. -/
lemma one_family (x : GL (Fin 2) F) : ∃! i, Family b i x := by
  have s {x : GL (Fin 2) F} : Family b 0 x → ∃ a, x = sc a := fun ⟨a, h⟩ => ⟨a, sc_conj.mp h.symm⟩
  have h01 {x} : Family b 0 x → ¬ Family b 1 x := fun h ⟨a, k⟩ => by
    obtain ⟨c, rfl⟩ := s h
    exact uu_ns a ⟨c, sc_conj.mp k⟩
  have h02 {x} : Family b 0 x → ¬ Family b 2 x := fun h ⟨a, d, ad, k⟩ => by
    obtain ⟨c, rfl⟩ := s h
    exact dg_ns ad ⟨c, sc_conj.mp k⟩
  have h03 {x} : Family b 0 x → ¬ Family b 3 x := fun h ⟨z, hz, k⟩ => by
    obtain ⟨c, rfl⟩ := s h
    exact mz_ns b hz ⟨c, sc_conj.mp k⟩
  have h12 {x} : Family b 1 x → ¬ Family b 2 x := fun ⟨a, h⟩ ⟨c, d, cd, k⟩ =>
    uu_dg cd (h.symm.trans k)
  have h13 {x} : Family b 1 x → ¬ Family b 3 x := fun ⟨a, h⟩ ⟨z, hz, k⟩ =>
    mz_B b hz (k.symm.trans h) (uu_B a)
  have h23 {x} : Family b 2 x → ¬ Family b 3 x := fun ⟨a, c, _, h⟩ ⟨z, hz, k⟩ =>
    mz_B b hz (k.symm.trans h) (dg_B a c)
  have ex : ∃ i, Family b i x := by
    rcases exhaustive b x with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  obtain ⟨i, hi⟩ := ex
  refine ⟨i, hi, fun j hj => ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hj (h01 hi) | exact absurd hj (h02 hi) | exact absurd hj (h03 hi)
    | exact absurd hj (h12 hi) | exact absurd hj (h13 hi) | exact absurd hj (h23 hi)
    | exact absurd hi (h01 hj) | exact absurd hi (h02 hj) | exact absurd hi (h03 hj)
    | exact absurd hi (h12 hj) | exact absurd hi (h13 hj) | exact absurd hi (h23 hj)

/-- A sum over all classes is a sum over the four families. -/
lemma sum_classes (H : ConjClasses (GL (Fin 2) F) → ℂ) : ∑ c, H c =
    ∑ a : Fˣ, H (ConjClasses.mk (sc a)) + ∑ a : Fˣ, H (ConjClasses.mk (uu a)) +
      (∑ p : Off Fˣ, H (cdg p)) / 2 + (letI := fin_E b; ∑ z : OutE F E, H (cmz b z)) / 2 := by
  have := fin_E b
  let T : Fin 4 → Finset (ConjClasses (GL (Fin 2) F)) :=
    ![Finset.univ.image fun a : Fˣ => ConjClasses.mk (sc a),
      Finset.univ.image fun a : Fˣ => ConjClasses.mk (uu a),
      Finset.univ.image cdg, Finset.univ.image (cmz b)]
  have hT (i : Fin 4) (x : GL (Fin 2) F) : ConjClasses.mk x ∈ T i ↔ Family b i x := by
    have sy (y : GL (Fin 2) F) : IsConj y x ↔ IsConj x y := isConj_comm
    fin_cases i <;> simp [T, Family, cdg, cmz, ConjClasses.mk_eq_mk_iff_isConj, sy, -isConj_iff]
  have split : ∑ c, H c = ∑ i, ∑ c ∈ T i, H c := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      obtain ⟨i, hi, _⟩ := one_family b x
      simpa using ⟨i, (hT i x).mpr hi⟩
    · intro i _ j _ ij
      refine Finset.disjoint_left.mpr fun c => ?_
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      exact fun h k => ij ((one_family b x).unique ((hT i x).mp h) ((hT j x).mp k))
  rw [split, Fin.sum_univ_four, sum_two swp cdg swp_ne cdg_iff H,
    sum_two pwr (cmz b) pwr_ne (cmz_iff b) H]
  have e0 : ∑ c ∈ T 0, H c = ∑ a : Fˣ, H (ConjClasses.mk (sc a)) :=
    Finset.sum_image fun a _ c _ h => sc_inj (sc_conj.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  have e1 : ∑ c ∈ T 1, H c = ∑ a : Fˣ, H (ConjClasses.mk (uu a)) :=
    Finset.sum_image fun a _ c _ h => uu_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [e0, e1, two_smul, two_smul]
  simp only [T]
  simp
  congr!

/-- `grp.finite-linear.classes.proof`, all parts of the statement. -/
theorem classes :
    (∀ x, ∃! i, Family b i x) ∧
    -- the coincidences
    ((∀ a c : Fˣ, IsConj (sc a) (sc c) ↔ a = c) ∧ (∀ a c : Fˣ, IsConj (uu a) (uu c) ↔ a = c) ∧
      (∀ a c a' c' : Fˣ, a ≠ c → a' ≠ c' →
        (IsConj (dg a c) (dg a' c') ↔ (a', c') = (a, c) ∨ (a', c') = (c, a))) ∧
      ∀ z w : Eˣ, Out F z → Out F w →
        (IsConj (mz b z) (mz b w) ↔ w = z ∨ w = z ^ Nat.card F)) ∧
    -- the sizes
    ((∀ a : Fˣ, Nat.card (ConjClasses.mk (sc a)).carrier = 1) ∧
      (∀ a : Fˣ, Nat.card (ConjClasses.mk (uu a)).carrier = Nat.card F ^ 2 - 1) ∧
      (∀ a c : Fˣ, a ≠ c →
        Nat.card (ConjClasses.mk (dg a c)).carrier = Nat.card F * (Nat.card F + 1)) ∧
      ∀ z : Eˣ, Out F z →
        Nat.card (ConjClasses.mk (mz b z)).carrier = Nat.card F * (Nat.card F - 1)) ∧
    -- the numbers of the classes
    ((ConjClasses.mk '' {x | Family b 0 x}).ncard = Nat.card F - 1 ∧
      (ConjClasses.mk '' {x | Family b 1 x}).ncard = Nat.card F - 1 ∧
      (ConjClasses.mk '' {x | Family b 2 x}).ncard = (Nat.card F - 1) * (Nat.card F - 2) / 2 ∧
      (ConjClasses.mk '' {x | Family b 3 x}).ncard = Nat.card F * (Nat.card F - 1) / 2 ∧
      Nat.card (ConjClasses (GL (Fin 2) F)) = Nat.card F ^ 2 - 1) ∧
    ∀ z : Eˣ, algebraMap F E (mz b z).val.det = (z : E) ^ (Nat.card F + 1) := by
  have := fin_E b
  obtain ⟨k, hk, k1, e1, e2, e3⟩ := nats (F := F)
  have n2 : Nat.card (Off Fˣ) = (Nat.card F - 1) * (Nat.card F - 2) := by
    rw [card_off, Nat.card_units]; rfl
  have n3 : Nat.card (OutE F E) = Nat.card F * (Nat.card F - 1) := by
    rw [card_out b, e2, e3, hk]
  refine ⟨one_family b, ⟨fun a c => ?_, fun a c => uu_iff, fun a c a' c' h h' => dg_iff h h',
    fun z w hz hw => mz_iff b hz hw⟩, ⟨size_sc, size_uu, fun a c h => size_dg h,
    fun z hz => size_mz b hz⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, mz_det b⟩
  · rw [sc_conj]; exact ⟨fun h => (sc_inj h).symm, fun h => h ▸ rfl⟩
  · have : ConjClasses.mk '' {x | Family b 0 x} = Set.range fun a : Fˣ => ConjClasses.mk (sc a) := by
      ext c
      constructor
      · rintro ⟨x, ⟨a, h⟩, rfl⟩; exact ⟨a, (ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, IsConj.refl _⟩, rfl⟩
    rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_units]
    exact fun a c h => sc_inj (sc_conj.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  · have : ConjClasses.mk '' {x | Family b 1 x} = Set.range fun a : Fˣ => ConjClasses.mk (uu a) := by
      ext c
      constructor
      · rintro ⟨x, ⟨a, h⟩, rfl⟩; exact ⟨a, (ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, IsConj.refl _⟩, rfl⟩
    rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_units]
    exact fun a c h => uu_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · have : ConjClasses.mk '' {x | Family b 2 x} = Set.range (cdg (F := F)) := by
      ext c
      constructor
      · rintro ⟨x, ⟨a, c, h, k⟩, rfl⟩
        exact ⟨⟨(a, c), h⟩, (ConjClasses.mk_eq_mk_iff_isConj.mpr k).symm⟩
      · rintro ⟨p, rfl⟩; exact ⟨_, ⟨_, _, p.2, IsConj.refl _⟩, rfl⟩
    rw [this]
    have := card_two_to_one swp (cdg (F := F)) swp_ne cdg_iff
    omega
  · have : ConjClasses.mk '' {x | Family b 3 x} = Set.range (cmz b) := by
      ext c
      constructor
      · rintro ⟨x, ⟨z, h, k⟩, rfl⟩
        exact ⟨⟨z, h⟩, (ConjClasses.mk_eq_mk_iff_isConj.mpr k).symm⟩
      · rintro ⟨p, rfl⟩; exact ⟨_, ⟨_, p.2, IsConj.refl _⟩, rfl⟩
    rw [this]
    have := card_two_to_one pwr (cmz b) pwr_ne (cmz_iff b)
    omega
  · have h := sum_classes b fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card] at h
    rw [n2, n3, Nat.card_units, e3, hk, show k + 1 - 2 = k - 1 by omega] at h
    rw [e1]
    have k2 : ((k - 1 : ℕ) : ℂ) = k - 1 := by rw [Nat.cast_sub k1, Nat.cast_one]
    push_cast [k2] at h
    have : (Nat.card (ConjClasses (GL (Fin 2) F)) : ℂ) = (k * (k + 2) : ℕ) := by
      rw [h]; push_cast; ring
    exact_mod_cast this

/-- The summation formula: a sum of a class function over `G` by the classes and their sizes. -/
theorem sum_class (f : GL (Fin 2) F → ℂ) (hf : ∀ g x, f (g * x * g⁻¹) = f x) :
    ∑ x, f x = ∑ a : Fˣ, f (sc a) + ((Nat.card F : ℂ) ^ 2 - 1) * ∑ a : Fˣ, f (uu a) +
      Nat.card F * (Nat.card F + 1) / 2 *
        (∑ a : Fˣ, ∑ c : Fˣ, if a ≠ c then f (dg a c) else 0) +
      Nat.card F * (Nat.card F - 1) / 2 *
        (letI := fin_E b; ∑ z : Eˣ, if Out F z then f (mz b z) else 0) := by
  have := fin_E b
  let f' : ConjClasses (GL (Fin 2) F) → ℂ := fun c => f (Quotient.out c)
  have hf' (x : GL (Fin 2) F) : f' (ConjClasses.mk x) = f x := by
    have : IsConj x (Quotient.out (ConjClasses.mk x)) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq (ConjClasses.mk x)).symm
    obtain ⟨c, hc⟩ := isConj_iff.mp this
    change f (Quotient.out (ConjClasses.mk x)) = _
    rw [← hc, hf]
  have h : ∑ x, f x = ∑ c : ConjClasses (GL (Fin 2) F), (Nat.card c.carrier : ℂ) * f' c := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x => ConjClasses.mk x)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f' c)
      (fun x hx => by rw [← hf', (Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  have q1 : ((Nat.card F ^ 2 - 1 : ℕ) : ℂ) = (Nat.card F : ℂ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos)]; push_cast; ring
  have q2 : ((Nat.card F - 1 : ℕ) : ℂ) = (Nat.card F : ℂ) - 1 := by
    rw [Nat.cast_sub Nat.card_pos, Nat.cast_one]
  have o1 : ∑ p : Off Fˣ, f (dg p.1.1 p.1.2) =
      ∑ a : Fˣ, ∑ c : Fˣ, if a ≠ c then f (dg a c) else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun a c : Fˣ => if a ≠ c then f (dg a c) else 0),
      ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun p : Fˣ × Fˣ => f (dg p.1 p.2)).symm
  have o2 : ∑ z : OutE F E, f (mz b z.1) = ∑ z : Eˣ, if Out F z then f (mz b z) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun z : Eˣ => f (mz b z)).symm
  have s1 (p : Off Fˣ) := size_dg p.2
  have s2 (z : OutE F E) := size_mz b z.2
  rw [h, sum_classes b, ← o1, ← o2]
  simp only [cdg, cmz, hf', size_sc, size_uu, s1, s2, ← Finset.mul_sum]
  push_cast [q1, q2]
  ring

end Ext
end Arche.Lessons.FiniteLinear.Classes
