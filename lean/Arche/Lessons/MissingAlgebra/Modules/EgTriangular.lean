import Arche.Lessons.MissingAlgebra.Modules.Shared
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! Three rings of integer matrices and their rings of fractions: the certificate of
`ring.ore.eg-triangular`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.EgTriangular
open Shared Matrix

abbrev MZ := Matrix (Fin 2) (Fin 2) ℤ
abbrev MQ := Matrix (Fin 2) (Fin 2) ℚ

/-- An integer matrix as a rational one. -/
def toQ : MZ →+* MQ := (Int.castRingHom ℚ).mapMatrix

lemma toQ_apply (A : MZ) (i j : Fin 2) : toQ A i j = A i j := rfl

lemma toQ_inj : Function.Injective toQ := fun A B h => by
  ext i j
  have := congrFun (congrFun h i) j
  simpa only [toQ_apply, Int.cast_inj] using this

lemma toQ_det (A : MZ) : (toQ A).det = (A.det : ℚ) := by
  simp [Matrix.det_fin_two, toQ_apply]

lemma toQ_scalar (n : ℤ) : toQ (n • 1) = (n : ℚ) • 1 := by
  rw [map_zsmul, map_one, Int.cast_smul_eq_zsmul]

/-- Every rational matrix is `(m 1)⁻¹ A` with an integer matrix `A`. -/
lemma clear (q : MQ) : ∃ m : ℤ, m ≠ 0 ∧ ∃ A : MZ, toQ A = (m : ℚ) • q := by
  refine ⟨((∏ i, ∏ j, (q i j).den : ℕ) : ℤ), ?_, ?_⟩
  · exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => (q i j).den_nz
  have h (i j) : ∃ a : ℤ, (a : ℚ) = ((∏ i, ∏ j, (q i j).den : ℕ) : ℤ) * q i j := by
    have d : (q i j).den ∣ ∏ i, ∏ j, (q i j).den :=
      (Finset.dvd_prod_of_mem (fun j => (q i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (q i j).den) (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := d
    refine ⟨k * (q i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [mul_comm ((q i j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose A hA using h
  exact ⟨A, by ext i j; exact hA i j⟩

/-- The argument common to the three rings. The ring `S` consists of integer matrices and
contains with each its adjugate; `V` consists of rational matrices and contains the scalars; each
member of `V` is `(m 1)⁻¹ A` with `A` in `S`. -/
lemma order {S V : Type*} [Ring S] [Ring V] [Nontrivial S] (j : S →+* MZ)
    (hj : Function.Injective j) (k : V →+* MQ) (hk : Function.Injective k) (i : S →+* V)
    (h : ∀ s, k (i s) = toQ (j s)) (adj : ∀ s, ∃ t, j t = (j s).adjugate)
    (sc : ∀ q : ℚ, ∃ v, k v = q • 1)
    (fr : ∀ v, ∃ m : ℤ, m ≠ 0 ∧ ∃ s, toQ (j s) = (m : ℚ) • k v) :
    (∀ s, Regular s ↔ (j s).det ≠ 0) ∧ Fractions i := by
  have reg (s) : Regular s ↔ (j s).det ≠ 0 := by
    obtain ⟨t, ht⟩ := adj s
    constructor
    · intro r d
      have t0 : t = 0 := r.2 t (hj (by rw [map_mul, ht, mul_adjugate, d, zero_smul, map_zero]))
      rw [t0, map_zero] at ht
      have s0 : s = 0 := hj (by
        have e := congrArg adjugate ht
        rw [adjugate_adjugate _ (by simp)] at e
        rw [map_zero]
        simpa [adjugate_zero] using e.symm)
      exact one_ne_zero (r.1 1 (by rw [s0, mul_zero]))
    · intro d
      constructor
      · intro r e
        apply hj
        have : j r * (j s * (j s).adjugate) = 0 := by
          rw [← mul_assoc, ← map_mul, e, map_zero, zero_mul]
        rw [mul_adjugate, mul_smul_comm, mul_one] at this
        rw [map_zero]
        exact (smul_eq_zero.mp this).resolve_left d
      · intro r e
        apply hj
        have : ((j s).adjugate * j s) * j r = 0 := by
          rw [mul_assoc, ← map_mul, e, map_zero, mul_zero]
        rw [adjugate_mul, smul_mul_assoc, one_mul] at this
        rw [map_zero]
        exact (smul_eq_zero.mp this).resolve_left d
  refine ⟨reg, fun a b e => hj (toQ_inj (by rw [← h, ← h, e])), fun c hc => ?_, fun q => ?_⟩
  · obtain ⟨t, ht⟩ := adj c
    obtain ⟨v, hv⟩ := sc ((j c).det : ℚ)⁻¹
    have d : ((j c).det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ((reg c).mp hc)
    have e1 : toQ (j c) * toQ (j c).adjugate = ((j c).det : ℚ) • 1 := by
      rw [← map_mul, mul_adjugate, toQ_scalar]
    have e2 : toQ (j c).adjugate * toQ (j c) = ((j c).det : ℚ) • 1 := by
      rw [← map_mul, adjugate_mul, toQ_scalar]
    refine isUnit_iff_exists.mpr ⟨i t * v, hk ?_, hk ?_⟩
    · rw [map_mul, map_mul, h, h, ht, hv, ← mul_assoc, e1, mul_smul_comm, mul_one, smul_smul,
        inv_mul_cancel₀ d, one_smul, map_one]
    · rw [map_mul, map_mul, h, h, ht, hv, mul_smul_comm, mul_one, smul_mul_assoc, e2, smul_smul,
        inv_mul_cancel₀ d, one_smul, map_one]
  · obtain ⟨m, hm, s, hs⟩ := fr q
    refine ⟨s, (m : S), (reg _).mpr ?_, hk ?_⟩
    · rw [map_intCast, ← zsmul_one, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hm
    · rw [map_mul, map_intCast, map_intCast, h, hs, ← zsmul_one, smul_mul_assoc, one_mul,
        Int.cast_smul_eq_zsmul]

/-- The integer matrices whose lower left entry is divisible by `5`. -/
def R' : Subring MZ where
  carrier := {A | 5 ∣ A 1 0}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact dvd_add (hA.mul_right _) (hB.mul_left _)
  one_mem' := by simp
  add_mem' hA hB := dvd_add hA hB
  zero_mem' := dvd_zero _
  neg_mem' hA := (dvd_neg).mpr hA

/-- The triangular matrices over a commutative ring. -/
def Tri (K : Type*) [CommRing K] : Subring (Matrix (Fin 2) (Fin 2) K) where
  carrier := {A | A 1 0 = 0}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [hA, hB, zero_mul, mul_zero, add_zero]
  one_mem' := by simp
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at *
    rw [hA, hB, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by
    simp only [Set.mem_ofPred_eq, Matrix.neg_apply] at *
    rw [hA, neg_zero]

/-- The inclusion of the integer triangular matrices in the rational ones. -/
def triQ : Tri ℤ →+* Tri ℚ :=
  (toQ.comp (Tri ℤ).subtype).codRestrict (Tri ℚ) fun A => by
    change ((A.1 1 0 : ℤ) : ℚ) = 0
    rw [show A.1 1 0 = 0 from A.2, Int.cast_zero]

/-- The matrices with `a = d = 0` form a two-sided ideal. -/
def corner : TwoSidedIdeal (Tri ℚ) :=
  TwoSidedIdeal.mk' {A | A.1 0 0 = 0 ∧ A.1 1 1 = 0} ⟨rfl, rfl⟩
    (fun {A B} hA hB => by
      simp only [Set.mem_ofPred_eq, Subring.coe_add, Matrix.add_apply] at *
      rw [hA.1, hA.2, hB.1, hB.2]; simp)
    (fun {A} hA => by
      simp only [Set.mem_ofPred_eq, Subring.coe_neg, Matrix.neg_apply] at *
      rw [hA.1, hA.2]; simp)
    (fun {A B} hB => by
      have hA0 : A.1 1 0 = 0 := A.2
      have hB0 : B.1 1 0 = 0 := B.2
      simp only [Set.mem_ofPred_eq, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
      rw [hB.1, hB.2, hA0, hB0]; simp)
    (fun {A B} hA => by
      have hA0 : A.1 1 0 = 0 := A.2
      have hB0 : B.1 1 0 = 0 := B.2
      simp only [Set.mem_ofPred_eq, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
      rw [hA.1, hA.2, hA0, hB0]; simp)

/-- The matrix `e` with a single `1` in the corner. -/
def e (K : Type*) [CommRing K] : Tri K := ⟨!![0, 1; 0, 0], rfl⟩

lemma e_ne (K : Type*) [CommRing K] [Nontrivial K] : e K ≠ 0 := fun h => by
  have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  exact one_ne_zero (α := K) this

lemma eTe (K : Type*) [CommRing K] (t : Tri K) : e K * t * e K = 0 := by
  have h : t.1 1 0 = 0 := t.2
  apply Subtype.ext
  ext a b
  change ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) * t.1 * !![0, 1; 0, 0] :
    Matrix (Fin 2) (Fin 2) K) a b = 0
  rw [Matrix.eta_fin_two t.1, h]
  fin_cases a <;> fin_cases b <;> simp

/-- The rational triangular matrices are not a ring `M_n(D)`, which has no other two-sided ideals
than `0` and itself. -/
lemma not_matrix {n : ℕ} (hn : 1 ≤ n) {D : Type*} [DivisionRing D] :
    IsEmpty (Tri ℚ ≃+* Matrix (Fin n) (Fin n) D) := by
  refine ⟨fun f => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have mem (x) : x ∈ corner ↔ x.1 0 0 = 0 ∧ x.1 1 1 = 0 := TwoSidedIdeal.mem_mk' ..
  rcases eq_bot_or_eq_top (corner.comap f.symm) with h | h
  · have : f (e ℚ) ∈ corner.comap f.symm := by
      rw [TwoSidedIdeal.mem_comap, RingEquiv.symm_apply_apply, mem]; exact ⟨rfl, rfl⟩
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact e_ne ℚ (f.injective (this.trans (map_zero f).symm))
  · have : (1 : Matrix (Fin n) (Fin n) D) ∈ corner.comap f.symm := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_comap, map_one, mem] at this
    exact one_ne_zero (α := ℚ) this.1

/-- ring.ore.eg-triangular. -/
theorem egTriangular :
    -- Integer matrices.
    ((∀ A : MZ, Regular A ↔ A.det ≠ 0) ∧
      (∀ q : MQ, ∃ m : ℤ, m ≠ 0 ∧ ∃ A : MZ, q = (m : ℚ)⁻¹ • toQ A) ∧ Fractions toQ) ∧
    -- The smaller ring.
    ((∀ A : MZ, 5 • A ∈ R') ∧ Fractions (toQ.comp R'.subtype)) ∧
    -- Triangular matrices.
    (Fractions triQ ∧
      (∀ (n : ℕ) (D : Type) [DivisionRing D], 1 ≤ n →
        IsEmpty (Tri ℚ ≃+* Matrix (Fin n) (Fin n) D)) ∧
      (e ℤ ≠ 0 ∧ ∀ t, e ℤ * t * e ℤ = 0) ∧ ¬ Prime (Tri ℤ)) := by
  have five (A : MZ) : 5 • A ∈ R' := by
    change (5 : ℤ) ∣ (5 • A) 1 0
    rw [Matrix.smul_apply, nsmul_eq_mul]
    exact ⟨A 1 0, by norm_num⟩
  have whole := order (RingHom.id MZ) (fun _ _ h => h) (RingHom.id MQ) (fun _ _ h => h) toQ
    (fun _ => rfl) (fun s => ⟨s.adjugate, rfl⟩) (fun q => ⟨q • 1, rfl⟩) clear
  refine ⟨⟨whole.1, fun q => ?_, whole.2⟩, ⟨five, ?_⟩, ?_, fun n D _ hn => not_matrix hn,
    ⟨e_ne ℤ, eTe ℤ⟩, fun h => ?_⟩
  · obtain ⟨m, hm, A, hA⟩ := clear q
    exact ⟨m, hm, A, by rw [hA, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hm), one_smul]⟩
  · refine (order R'.subtype Subtype.val_injective (RingHom.id MQ) (fun _ _ h => h) _
      (fun _ => rfl) (fun s => ⟨⟨s.1.adjugate, ?_⟩, rfl⟩) (fun q => ⟨q • 1, rfl⟩)
      fun q => ?_).2
    · change (5 : ℤ) ∣ s.1.adjugate 1 0
      rw [Matrix.adjugate_fin_two]
      exact (dvd_neg).mpr s.2
    · obtain ⟨m, hm, A, hA⟩ := clear q
      refine ⟨5 * m, by omega, ⟨5 • A, five A⟩, ?_⟩
      change toQ (5 • A) = _
      rw [map_nsmul, hA, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      push_cast
      rfl
  · refine (order (Tri ℤ).subtype Subtype.val_injective (Tri ℚ).subtype Subtype.val_injective _
      (fun _ => rfl) (fun s => ⟨⟨s.1.adjugate, ?_⟩, rfl⟩)
      (fun q => ⟨⟨q • 1, ?_⟩, rfl⟩) fun q => ?_).2
    · change s.1.adjugate 1 0 = 0
      rw [Matrix.adjugate_fin_two]
      exact neg_eq_zero.mpr s.2
    · change (q • (1 : MQ)) 1 0 = 0
      simp
    · obtain ⟨m, hm, A, hA⟩ := clear q.1
      refine ⟨m, hm, ⟨A, ?_⟩, hA⟩
      have := congrFun (congrFun hA 1) 0
      rw [toQ_apply, Matrix.smul_apply, show q.1 1 0 = 0 from q.2, smul_zero] at this
      exact_mod_cast this
  · rcases h _ _ (eTe ℤ) with h | h <;> exact e_ne ℤ h

end Arche.Lessons.MissingAlgebra.Modules.EgTriangular
