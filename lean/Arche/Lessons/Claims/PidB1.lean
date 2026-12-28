import Arche.Lessons.Next.N9Grid.Equivalent
import Arche.Lessons.ModulesPid.ExtendToBasis

/-! Claims of the reading `dev.mod.grid.diagonal.six-ten-fifteen` and of its drills. -/

open Matrix Polynomial
open Arche.Lessons.ModulesPid.SmithUnique (delta Form)
open Arche.Lessons.Next.N9Grid.Equivalent (MatEquiv exists_form)

namespace Arche.Lessons.Claims.PidB1

/-! ### Row operations on (6, 10, 15) -/

/-- Rows reachable from `v` by adding integer multiples of one entry to another, both places in `S`. -/
inductive Reach (S : Finset (Fin 3)) (v : Fin 3 → ℤ) : (Fin 3 → ℤ) → Prop
  | refl : Reach S v v
  | step (w : Fin 3 → ℤ) (i j : Fin 3) (c : ℤ) : Reach S v w → i ∈ S → j ∈ S → i ≠ j →
      Reach S v (Function.update w i (w i + c * w j))

lemma Reach.dvd {S : Finset (Fin 3)} {v w : Fin 3 → ℤ} (h : Reach S v w) (p : ℤ)
    (hv : ∀ i ∈ S, p ∣ v i) : ∀ i ∈ S, p ∣ w i := by
  induction h with
  | refl => exact hv
  | step w i j c _ hi hj _ ih =>
    intro k hk
    by_cases e : k = i
    · subst e
      rw [Function.update_self]
      exact dvd_add (ih _ hk) (Dvd.dvd.mul_left (ih _ hj) _)
    · rw [Function.update_of_ne e]
      exact ih k hk

/-- m1 -/
theorem m1 :
    (∀ w, Reach {0, 1} ![6, 10, 15] w → (2 : ℤ) ∣ w 0 ∧ (2 : ℤ) ∣ w 1) ∧
    (∀ w, Reach {0, 2} ![6, 10, 15] w → (3 : ℤ) ∣ w 0 ∧ (3 : ℤ) ∣ w 2) ∧
    (∀ w, Reach {1, 2} ![6, 10, 15] w → (5 : ℤ) ∣ w 1 ∧ (5 : ℤ) ∣ w 2) ∧
    Reach Finset.univ ![6, 10, 15] ![0, 0, -1] := by
  refine ⟨fun w h => ?_, fun w h => ?_, fun w h => ?_, ?_⟩
  · have := h.dvd 2 (by simp)
    exact ⟨this 0 (by simp), this 1 (by simp)⟩
  · have := h.dvd 3 (by simp)
    exact ⟨this 0 (by simp), this 2 (by simp)⟩
  · have := h.dvd 5 (by simp)
    exact ⟨this 1 (by simp), this 2 (by simp)⟩
  · have s1 := Reach.step (S := Finset.univ) (v := ![6, 10, 15]) _ 2 0 (-1) .refl
      (by simp) (by simp) (by decide)
    have s2 := Reach.step _ 2 1 (-1) s1 (by simp) (by simp) (by decide)
    have s3 := Reach.step _ 0 2 6 s2 (by simp) (by simp) (by decide)
    have s4 := Reach.step _ 1 2 10 s3 (by simp) (by simp) (by decide)
    convert s4 using 1
    decide

/-- m2 -/
theorem m2 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    (∃ B : Matrix n n R, A * B = 1 ∧ B * A = 1) ↔ IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, isUnit_iff_exists]

/-- m3 -/
theorem m3 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (a b d u v : R) (ha : a ≠ 0) (hda : d ∣ a) (hdb : d ∣ b)
    (hd : d = u * a + v * b) :
    ∃ a' b' : R, a = d * a' ∧ b = d * b' ∧
      (!![u, v; -b', a'] : Matrix (Fin 2) (Fin 2) R).det = 1 ∧
      !![u, v; -b', a'] *ᵥ ![a, b] = ![d, 0] ∧
      (¬ a ∣ b → Multiset.card (UniqueFactorizationMonoid.factors d) <
        Multiset.card (UniqueFactorizationMonoid.factors a)) := by
  have hd0 : d ≠ 0 := fun h => ha (zero_dvd_iff.mp (h ▸ hda))
  obtain ⟨a', ea⟩ := id hda
  obtain ⟨b', eb⟩ := id hdb
  have one : u * a' + v * b' = 1 := by
    apply mul_left_cancel₀ hd0
    linear_combination -hd - u * ea - v * eb
  refine ⟨a', b', ea, eb, ?_, ?_, fun nd => ?_⟩
  · rw [det_fin_two_of]
    linear_combination one
  · ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two, ← hd]
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (-b') * ea + a' * eb
  · have a'0 : a' ≠ 0 := by
      rintro rfl
      exact ha (by simpa using ea)
    have nu : ¬ IsUnit a' := by
      intro h
      apply nd
      have : a ∣ d := by
        rw [ea]
        exact (associated_mul_unit_left d a' h).symm.dvd'
      exact this.trans hdb
    have rel := UniqueFactorizationMonoid.factors_mul hd0 a'0
    rw [← ea] at rel
    rw [Multiset.card_eq_card_of_rel rel, Multiset.card_add]
    have : UniqueFactorizationMonoid.factors a' ≠ 0 := by
      intro h
      have p := UniqueFactorizationMonoid.factors_prod a'0
      rw [h, Multiset.prod_zero] at p
      exact nu (p.isUnit isUnit_one)
    have := Multiset.card_pos.mpr this
    omega

/-! ### Explicit equivalences -/

lemma equiv_of {R : Type*} [CommRing R] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R}
    (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R) (hP : IsUnit P.det)
    (hQ : IsUnit Q.det) (h : P * A * Q = B) : MatEquiv A B :=
  ⟨((Matrix.isUnit_iff_isUnit_det P).mpr hP).unit, ((Matrix.isUnit_iff_isUnit_det Q).mpr hQ).unit, h⟩

lemma dvd_of_equiv {R : Type*} [CommRing R] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R}
    (h : MatEquiv A B) (r : R) (hr : ∀ i j, r ∣ A i j) : ∀ i j, r ∣ B i j := by
  obtain ⟨P, Q, rfl⟩ := h
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (hr _ _) _

/-- m4 -/
theorem m4 :
    MatEquiv (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ) !![1, 0; 0, 6] ∧
    ¬ MatEquiv (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) !![1, 0; 0, 4] := by
  constructor
  · refine equiv_of !![-1, 1; -3, 2] !![1, -3; 1, -2] ?_ ?_ (by decide)
    · rw [show (!![-1, 1; -3, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 by decide]; exact isUnit_one
    · rw [show (!![1, -3; 1, -2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 by decide]; exact isUnit_one
  · intro h
    have := dvd_of_equiv h 2 (by intro i j; fin_cases i <;> fin_cases j <;> simp) 0 0
    simp at this

/-- m5 -/
theorem m5 : MatEquiv (!![1, 2, 3; 3, 2, 1] : Matrix (Fin 2) (Fin 3) ℤ) !![1, 0, 0; 0, 4, 0] := by
  refine equiv_of !![1, 0; 3, -1] !![1, -2, 1; 0, 1, -2; 0, 0, 1] ?_ ?_ (by decide)
  · rw [show (!![1, 0; 3, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 by decide]
    exact isUnit_one.neg
  · rw [show (!![1, -2, 1; 0, 1, -2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 by decide]
    exact isUnit_one

/-- m6 -/
theorem m6 {R : Type*} [CommRing R] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R}
    (h : MatEquiv A B) (k : ℕ) (_hk : 1 ≤ k) (_hkm : k ≤ min m n) (x : R) :
    (∀ (r : Fin k → Fin m) (c : Fin k → Fin n), r.Injective → c.Injective →
        x ∣ (A.submatrix r c).det) ↔
    (∀ (r : Fin k → Fin m) (c : Fin k → Fin n), r.Injective → c.Injective →
        x ∣ (B.submatrix r c).det) := by
  have key : ∀ C : Matrix (Fin m) (Fin n) R,
      (∀ (r : Fin k → Fin m) (c : Fin k → Fin n), r.Injective → c.Injective →
        x ∣ (C.submatrix r c).det) ↔ delta C k ≤ Ideal.span {x} := by
    intro C
    constructor
    · intro H
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨r, c, rfl⟩
      apply Ideal.mem_span_singleton.mpr
      by_cases hr : r.Injective
      · by_cases hc : c.Injective
        · exact H r c hr hc
        · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.mp hc
          rw [det_zero_of_column_eq ne (by intro l; simp [e])]
          exact dvd_zero _
      · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.mp hr
        rw [det_zero_of_row_eq ne (by funext l; simp [e])]
        exact dvd_zero _
    · intro H r c _ _
      exact Ideal.mem_span_singleton.mp (H (Ideal.subset_span ⟨r, c, rfl⟩))
  obtain ⟨P, Q, rfl⟩ := h
  rw [key, key, Arche.Lessons.ModulesPid.SmithUnique.invariant A P Q]

/-- m7 -/
theorem m7 {K : Type*} [Field K] :
    ¬ MatEquiv (!![X, 0; 0, X] : Matrix (Fin 2) (Fin 2) K[X]) !![X, 1; 0, X] ∧
    MatEquiv (!![X, 1; 0, X] : Matrix (Fin 2) (Fin 2) K[X]) !![1, 0; 0, X ^ 2] := by
  constructor
  · intro h
    have := dvd_of_equiv h X (by intro i j; fin_cases i <;> fin_cases j <;> simp) 0 1
    simp at this
    exact not_isUnit_X (isUnit_of_dvd_one this)
  · refine equiv_of !![1, 0; X, -1] !![0, 1; 1, -X] ?_ ?_ ?_
    · simp [det_fin_two_of]
    · simp [det_fin_two_of]
    · ext i j : 1
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- m8 -/
theorem m8 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ}
    (a : Fin (n + 1) → R) :
    (∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) R, IsUnit M ∧ M 0 = a) ↔
      ∀ d : R, (∀ i, d ∣ a i) → IsUnit d := by
  constructor
  · rintro ⟨M, hM, rfl⟩ d hd
    have h := (Matrix.isUnit_iff_isUnit_det M).mp hM
    refine isUnit_of_dvd_unit ?_ h
    rw [det_succ_row_zero]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd j) _) _
  · intro H
    let A : Matrix (Fin 1) (Fin (n + 1)) R := Matrix.of fun _ j => a j
    obtain ⟨P, Q, d, hP, hQ, _, diag⟩ := Arche.Lessons.ModulesPid.Smith.byFunctionals A
    have hQd := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    have hPd := (Matrix.isUnit_iff_isUnit_det P).mp hP
    rw [det_fin_one] at hPd
    obtain ⟨p, hp⟩ := hPd
    let c : R := ↑p⁻¹ * d 0
    have row : ∀ j, (A * Q) 0 j = if j = 0 then c else 0 := by
      intro j
      have h := diag 0 j
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one, ← hp] at h
      have h' : (A * Q) 0 j = ↑p⁻¹ * (if (0 : ℕ) = j.val then d j else 0) := by
        rw [Fin.val_zero] at h
        rw [← h, Units.inv_mul_cancel_left]
      rw [h']
      by_cases e : j = 0
      · subst e; simp [c]
      · have : ¬ 0 = j.val := fun h => e (Fin.ext h.symm)
        rw [ite_eq_right this, ite_eq_right e, mul_zero]
    have ha : a = c • Q⁻¹ 0 := by
      funext j
      have h : A * Q * Q⁻¹ = A := Matrix.mul_nonsing_inv_cancel_right Q A hQd
      have e := congrFun (congrFun h 0) j
      rw [Matrix.mul_apply] at e
      simp only [row, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
      exact e.symm
    have hc : IsUnit c := H c fun i => by
      rw [ha]; exact ⟨Q⁻¹ 0 i, rfl⟩
    refine ⟨(Q⁻¹).updateRow 0 (c • Q⁻¹ 0), ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, det_updateRow_smul, updateRow_eq_self]
      exact hc.mul (Q.isUnit_nonsing_inv_det hQd)
    · rw [ha]; funext j; simp

/-- m9 -/
theorem m9 :
    (∀ (k : ℕ) (a : Fin (k + 2) → ℤ), a ≠ 0 → ∀ m : ℤ,
      (∃ M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ, M 0 = a ∧ M.det = m) ↔
        Finset.univ.gcd a ∣ m) ∧
    (!![10, 14, 35; 1, -2, 0; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := by
  refine ⟨fun k a ha m => ?_, by decide⟩
  set g := Finset.univ.gcd a with hg
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [det_succ_row_zero]
    refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    rw [hM]
    exact Finset.gcd_dvd (Finset.mem_univ j)
  · rintro ⟨q, rfl⟩
    have ne : ∃ x ∈ Finset.univ, a x ≠ 0 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp ha
      exact ⟨x, Finset.mem_univ _, hx⟩
    obtain ⟨b, hb, hb1⟩ := Finset.extract_gcd a Finset.univ_nonempty
    rw [← hg] at hb
    have b0 : b ≠ 0 := by
      intro h
      apply ha
      funext i
      rw [hb i (Finset.mem_univ i), h]
      simp
    obtain ⟨M, hM, hu⟩ := Arche.Lessons.ModulesPid.ExtendToBasis.complete b b0 hb1
    have sq : M.det * M.det = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num
    let N := M.updateRow 1 ((q * M.det) • M 1)
    have N0 : N 0 = b := by
      rw [← hM]
      exact updateRow_ne (Fin.zero_ne_one)
    have Nd : N.det = q := by
      simp only [N, det_updateRow_smul, updateRow_eq_self]
      rw [mul_assoc, sq, mul_one]
    refine ⟨N.updateRow 0 (g • N 0), ?_, ?_⟩
    · funext j
      rw [updateRow_self, N0, Pi.smul_apply, hb j (Finset.mem_univ j), smul_eq_mul]
    · rw [det_updateRow_smul, updateRow_eq_self, Nd]

/-- m10 -/
theorem m10 (d : ℤ) (hd : 1 ≤ d) :
    (∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A.det = d → B.det = d → MatEquiv A B) ↔
      ∀ e : ℤ, e ^ 2 ∣ d → e ^ 2 = 1 := by
  constructor
  · intro H e he
    have e0 : e ≠ 0 := by
      rintro rfl
      have : d = 0 := by simpa using he
      omega
    obtain ⟨q, hq⟩ := he
    have h := H !![e, 0; 0, e * q] !![1, 0; 0, d] (by rw [det_fin_two_of, hq]; ring)
      (by rw [det_fin_two_of]; ring)
    have := dvd_of_equiv h e (by intro i j; fin_cases i <;> fin_cases j <;> simp) 0 0
    simp at this
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one this) with h | h <;> rw [h] <;> norm_num
  · intro H
    have main : ∀ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = d → MatEquiv A !![1, 0; 0, d] := by
      intro A hA
      obtain ⟨P, Q, a, ha⟩ := exists_form A
      have hP := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
      have hQ := (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
      have D : P.val * A * Q.val = !![a 0, 0; 0, a 1] := by
        ext i j
        rw [ha.1]
        fin_cases i <;> fin_cases j <;> simp
      have dt : a 0 * a 1 = P.val.det * d * Q.val.det := by
        have := congrArg Matrix.det D
        rw [det_mul, det_mul, det_fin_two_of, hA] at this
        simpa using this.symm
      have chain : a 0 ∣ a 1 := ha.2 0 1 (by omega) (by simp)
      have sq : a 0 ^ 2 ∣ d := by
        have h1 : a 0 ^ 2 ∣ a 0 * a 1 := by
          rw [pow_two]; exact mul_dvd_mul_left _ chain
        rw [dt] at h1
        exact hP.dvd_mul_left.mp (hQ.dvd_mul_right.mp h1)
      have a2 : a 0 * a 0 = 1 := by rw [← pow_two]; exact H _ sq
      have adu : Associated (a 0 * a 1) d := by
        rw [dt]
        exact (associated_mul_unit_left _ _ hQ).trans (associated_unit_mul_left _ _ hP)
      obtain ⟨s, hs⟩ : ∃ s : ℤ, s * s = 1 ∧ a 1 * a 0 = s * d := by
        rcases Int.associated_iff.mp adu with h | h
        · exact ⟨1, by norm_num, by rw [mul_comm, h, one_mul]⟩
        · exact ⟨-1, by norm_num, by rw [mul_comm, h]; ring⟩
      have E : MatEquiv !![a 0, 0; 0, a 1] !![1, 0; 0, d] := by
        refine equiv_of !![a 0, 0; 0, s * a 0] 1 ?_ (by simp) ?_
        · refine IsUnit.of_mul_eq_one (!![a 0, 0; 0, s * a 0] : Matrix (Fin 2) (Fin 2) ℤ).det ?_
          rw [det_fin_two_of]
          linear_combination (a 0 * a 0 * s * s) * a2 + (s * s) * a2 + hs.1
        · rw [mul_one]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a2]
          linear_combination (s : ℤ) * hs.2 + d * hs.1
      exact MatEquiv.trans ⟨P, Q, D⟩ E
    intro A B hA hB
    exact (main A hA).trans (main B hB).symm

/-- m11 -/
theorem m11 {K : Type*} [Field K] (α β : K) :
    MatEquiv (!![X - C α, 0; 0, X - C β] : Matrix (Fin 2) (Fin 2) K[X])
      !![X - C α, 1; 0, X - C β] ↔ α ≠ β := by
  constructor
  · rintro h rfl
    have := dvd_of_equiv h (X - C α) (by intro i j; fin_cases i <;> fin_cases j <;> simp) 0 1
    simp at this
    exact not_isUnit_X_sub_C α (isUnit_of_dvd_one this)
  · intro ne
    have c0 : α - β ≠ 0 := sub_ne_zero.mpr ne
    have inv : C (α - β)⁻¹ * C (α - β) = (1 : K[X]) := by
      rw [← C_mul, inv_mul_cancel₀ c0, C_1]
    refine equiv_of !![C (α - β)⁻¹, C (α - β)⁻¹; 0, 1] !![C (α - β), -1; 0, 1] ?_ ?_ ?_
    · rw [det_fin_two_of, mul_zero, sub_zero, mul_one]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero c0))
    · rw [det_fin_two_of, mul_zero, sub_zero, mul_one]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr c0)
    · rw [C_sub] at inv
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (X - C α) * inv
      · linear_combination inv

/-! ### Drills -/

/-- dev.mod.grid.diagonal.six-ten-fifteen/bring-the-divisor -/
theorem bringTheDivisor :
    (∀ d x y : ℤ, ((!![-1, 1; x, y] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
        !![-1, 1; x, y] *ᵥ ![14, 21] = ![d, 0]) ↔ d = 7 ∧ x = -3 ∧ y = 2) ∧
    Int.gcd 14 21 = 7 := by
  refine ⟨fun d x y => ?_, by decide⟩
  rw [det_fin_two_of]
  constructor
  · rintro ⟨h1, h2⟩
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at a b
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, ?_⟩
    decide

/-- The rows `r₁, r₂` are recovered from the replaced rows with the integers `x y z w`. -/
def Undoes (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (x y z w : ℤ) : Prop :=
  ∀ r₁ r₂ : Fin n → ℤ,
    r₁ = x • (M 0 0 • r₁ + M 0 1 • r₂) + y • (M 1 0 • r₁ + M 1 1 • r₂) ∧
    r₂ = z • (M 0 0 • r₁ + M 0 1 • r₂) + w • (M 1 0 • r₁ + M 1 1 • r₂)

lemma undoes_iff (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (hn : 0 < n) (x y z w : ℤ) :
    Undoes M n x y z w ↔ !![x, y; z, w] * M = 1 := by
  have prod : !![x, y; z, w] * M = 1 ↔
      (x * M 0 0 + y * M 1 0 = 1 ∧ x * M 0 1 + y * M 1 1 = 0) ∧
      (z * M 0 0 + w * M 1 0 = 0 ∧ z * M 0 1 + w * M 1 1 = 1) := by
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [prod]
  constructor
  · intro h
    have a := h (fun _ => 1) (fun _ => 0)
    have b := h (fun _ => 0) (fun _ => 1)
    have a1 := congrFun a.1 ⟨0, hn⟩
    have a2 := congrFun a.2 ⟨0, hn⟩
    have b1 := congrFun b.1 ⟨0, hn⟩
    have b2 := congrFun b.2 ⟨0, hn⟩
    simp at a1 a2 b1 b2
    exact ⟨⟨a1.symm, b1.symm⟩, a2.symm, b2.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ r₁ r₂
    constructor <;> funext i <;> simp
    · linear_combination (-(r₁ i)) * h1 - (r₂ i) * h2
    · linear_combination (-(r₁ i)) * h3 - (r₂ i) * h4

def options : Fin 5 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 5; 0, 1], !![2, 0; 0, 1], !![0, 1; 1, 0], !![2, 1; 1, 1], !![1, 1; 1, -1]]

/-- dev.mod.grid.diagonal.six-ten-fifteen/allowed-steps -/
theorem allowedSteps :
    (∀ k : Fin 5, (∃ x y z w : ℤ, ∀ n, Undoes (options k) n x y z w) ↔ k = 0 ∨ k = 2 ∨ k = 3) ∧
    (fun k => (options k).det) = ![1, 2, -1, 1, -2] ∧
    (∀ k : Fin 5, (∃ N, N * options k = 1) ↔ ((options k).det = 1 ∨ (options k).det = -1)) ∧
    (∀ r₁ r₂ : ℤ, (r₁ + r₂) + (r₁ - r₂) = 2 * r₁ ∧ (r₁ + r₂) - (r₁ - r₂) = 2 * r₂) := by
  have dets : (fun k => (options k).det) = ![1, 2, -1, 1, -2] := by
    funext k
    fin_cases k <;> simp [options, det_fin_two_of]
  have inv : ∀ k : Fin 5, (∃ N, N * options k = 1) ↔ ((options k).det = 1 ∨ (options k).det = -1) := by
    intro k
    rw [← Int.isUnit_iff, ← Matrix.isUnit_iff_isUnit_det]
    constructor
    · rintro ⟨N, h⟩
      exact isUnit_iff_exists.mpr ⟨N, mul_eq_one_comm.mp h, h⟩
    · intro h
      obtain ⟨N, _, h2⟩ := isUnit_iff_exists.mp h
      exact ⟨N, h2⟩
  refine ⟨fun k => ?_, dets, inv, fun r₁ r₂ => by constructor <;> ring⟩
  have val : (options k).det = 1 ∨ (options k).det = -1 ↔ k = 0 ∨ k = 2 ∨ k = 3 := by
    rw [show (options k).det = ![1, 2, -1, 1, -2] k from congrFun dets k]
    revert k
    decide
  rw [← val, ← inv]
  constructor
  · rintro ⟨x, y, z, w, h⟩
    exact ⟨_, (undoes_iff _ 1 one_pos _ _ _ _).mp (h 1)⟩
  · rintro ⟨N, h⟩
    refine ⟨N 0 0, N 0 1, N 1 0, N 1 1, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun r₁ r₂ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · rw [undoes_iff _ n hn, ← Matrix.eta_fin_two N]
      exact h

/-- dev.mod.grid.diagonal.six-ten-fifteen/undo-a-step -/
theorem undoAStep (n : ℕ) (hn : 0 < n) (x y z w : ℤ) :
    (∀ r₁ r₂ : Fin n → ℤ, ∀ s₁ s₂ : Fin n → ℤ, s₁ = (2 : ℤ) • r₁ + r₂ → s₂ = r₁ + r₂ →
      r₁ = x • s₁ + y • s₂ ∧ r₂ = z • s₁ + w • s₂) ↔ x = 1 ∧ y = -1 ∧ z = -1 ∧ w = 2 := by
  have H : (∀ r₁ r₂ : Fin n → ℤ, ∀ s₁ s₂ : Fin n → ℤ, s₁ = (2 : ℤ) • r₁ + r₂ → s₂ = r₁ + r₂ →
      r₁ = x • s₁ + y • s₂ ∧ r₂ = z • s₁ + w • s₂) ↔ Undoes !![2, 1; 1, 1] n x y z w := by
    simp [Undoes]
  rw [H, undoes_iff _ n hn, ← Matrix.ext_iff]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  omega

/-! ### Diagonals -/

/-- `D` is a diagonal matrix with positive entries `a`, each dividing the next. -/
def Normal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ) : Prop :=
  MatEquiv A (diagonal a) ∧ (∀ i, 1 ≤ a i) ∧ ∀ i j, i ≤ j → a i ∣ a j

lemma normal_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {a b : Fin n → ℤ}
    (ha : Normal A a) (hb : Normal A b) : a = b := by
  have form : ∀ c : Fin n → ℤ, (∀ i j, i ≤ j → c i ∣ c j) →
      Form (diagonal c) (fun l => if h : l < n then c ⟨l, h⟩ else 0) := by
    intro c hc
    refine ⟨fun i j => ?_, fun i j ij hj => ?_⟩
    · by_cases e : i = j
      · subst e; simp
      · rw [diagonal_apply_ne _ e, ite_eq_right (fun h => e (Fin.ext h))]
    · have hj' : j < n := by simpa using hj
      simp only [hj', lt_of_le_of_lt ij hj', dite_true]
      exact hc _ _ ij
  obtain ⟨⟨P, Q, e⟩, pa, ca⟩ := ha
  obtain ⟨⟨U, V, f⟩, pb, cb⟩ := hb
  funext i
  have u := (Arche.Lessons.ModulesPid.SmithUnique.uniqueness A P Q _ (e ▸ form a ca)).2 U V _
    (f ▸ form b cb) i.val (by simp)
  simp only [i.isLt, dite_true, Fin.eta] at u
  rcases Int.associated_iff.mp (Ideal.span_singleton_eq_span_singleton.mp u) with h | h
  · exact h
  · have := pa i
    have := pb i
    omega

lemma normal_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {a : Fin n → ℤ} (ha : Normal A a)
    (b : Fin n → ℤ) : Normal A b ↔ b = a :=
  ⟨fun h => normal_unique h ha, fun h => h ▸ ha⟩

lemma equiv_int {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (P Q : Matrix (Fin n) (Fin n) ℤ)
    (hP : P.det = 1 ∨ P.det = -1) (hQ : Q.det = 1 ∨ Q.det = -1) (h : P * A * Q = B) :
    MatEquiv A B :=
  equiv_of P Q (Int.isUnit_iff.mpr hP) (Int.isUnit_iff.mpr hQ) h

lemma e46 : MatEquiv (!![4, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) !![2, 0; 0, 12] :=
  equiv_int !![-1, 1; -3, 2] !![1, -3; 1, -2] (by decide) (by decide) (by decide)

/-- dev.mod.grid.diagonal.six-ten-fifteen/two-by-two -/
theorem twoByTwo :
    (∀ a : Fin 2 → ℤ, Normal !![4, 0; 0, 6] a ↔ a = ![2, 12]) ∧
    (∀ a : Fin 2 → ℤ, Normal !![2, 4; 6, 8] a ↔ a = ![2, 4]) ∧
    (∀ a : Fin 2 → ℤ, Normal !![5, 0; 0, 6] a ↔ a = ![1, 30]) ∧
    (Finset.univ.gcd (fun p : Fin 2 × Fin 2 => (!![4, 0; 0, 6] : Matrix _ _ ℤ) p.1 p.2) = 2 ∧
     Finset.univ.gcd (fun p : Fin 2 × Fin 2 => (!![2, 4; 6, 8] : Matrix _ _ ℤ) p.1 p.2) = 2 ∧
     Finset.univ.gcd (fun p : Fin 2 × Fin 2 => (!![5, 0; 0, 6] : Matrix _ _ ℤ) p.1 p.2) = 1) ∧
    ((!![4, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ).det = 24 ∧
     (!![2, 4; 6, 8] : Matrix (Fin 2) (Fin 2) ℤ).det = -8 ∧
     (!![5, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ).det = 30) := by
  have d2 : ∀ x y : ℤ, diagonal ![x, y] = !![x, 0; 0, y] := by
    intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp
  have mk : ∀ (A : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ), MatEquiv A !![x, 0; 0, y] → 1 ≤ x →
      1 ≤ y → x ∣ y → Normal A ![x, y] := by
    intro A x y h hx hy hxy
    refine ⟨by rw [d2]; exact h, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i j ij
      fin_cases i <;> fin_cases j <;> first | exact dvd_rfl | exact hxy | exact absurd ij (by decide)
  have n1 := mk !![4, 0; 0, 6] 2 12 e46 (by norm_num) (by norm_num) (by norm_num)
  have n2 := mk !![2, 4; 6, 8] 2 4
    (equiv_int !![1, 0; 3, -1] !![1, -2; 0, 1] (by decide) (by decide) (by decide))
    (by norm_num) (by norm_num) (by norm_num)
  have n3 := mk !![5, 0; 0, 6] 1 30
    (equiv_int !![-1, 1; -6, 5] !![1, -6; 1, -5] (by decide) (by decide) (by decide))
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨normal_iff n1, normal_iff n2, normal_iff n3, by decide, by decide⟩

/-- dev.mod.grid.diagonal.six-ten-fifteen/three-on-the-diagonal -/
theorem threeOnTheDiagonal :
    (∀ a : Fin 3 → ℤ, Normal (diagonal ![6, 10, 15]) a ↔ a = ![1, 30, 30]) ∧
    Finset.univ.gcd (fun p : Fin 3 × Fin 3 => (diagonal ![6, 10, 15] : Matrix _ _ ℤ) p.1 p.2) = 1 ∧
    (∀ (r c : Fin 2 → Fin 3), StrictMono r → StrictMono c →
      ((diagonal ![6, 10, 15] : Matrix _ _ ℤ).submatrix r c).det ∈ ({0, 60, 90, 150} : Finset ℤ)) ∧
    (∀ x ∈ ({0, 60, 90, 150} : Finset ℤ), ∃ r c : Fin 2 → Fin 3, StrictMono r ∧ StrictMono c ∧
      ((diagonal ![6, 10, 15] : Matrix _ _ ℤ).submatrix r c).det = x) ∧
    Finset.gcd {0, 60, 90, 150} id = (30 : ℤ) ∧
    (diagonal ![6, 10, 15] : Matrix (Fin 3) (Fin 3) ℤ).det = 900 := by
  have n : Normal (diagonal ![6, 10, 15]) ![1, 30, 30] := by
    refine ⟨equiv_int !![1, 1, 1; 5, 6, 0; 15, 15, 14] !![-14, -5, 30; 7, 3, -15; 1, 0, -2]
      (by decide) (by decide) (by decide), by decide, by decide⟩
  refine ⟨normal_iff n, by decide, ?_, ?_, by decide, by decide⟩
  swap
  · have mono : ∀ i j : Fin 3, i < j → StrictMono ![i, j] := by
      intro i j h a b ab
      fin_cases a <;> fin_cases b <;> simp_all
    have w : ∀ i j k l : Fin 3, i < j → k < l → ∀ x : ℤ,
        ((diagonal ![6, 10, 15] : Matrix _ _ ℤ).submatrix ![i, j] ![k, l]).det = x →
        ∃ r c : Fin 2 → Fin 3, StrictMono r ∧ StrictMono c ∧
          ((diagonal ![6, 10, 15] : Matrix _ _ ℤ).submatrix r c).det = x :=
      fun i j k l h h' x e => ⟨_, _, mono i j h, mono k l h', e⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact w 0 1 0 2 (by decide) (by decide) _ (by rw [det_fin_two]; decide)
    · exact w 0 1 0 1 (by decide) (by decide) _ (by rw [det_fin_two]; decide)
    · exact w 0 2 0 2 (by decide) (by decide) _ (by rw [det_fin_two]; decide)
    · exact w 1 2 1 2 (by decide) (by decide) _ (by rw [det_fin_two]; decide)
  intro r c hr hc
  have key : ∀ r c : Fin 2 → Fin 3, r 0 < r 1 → c 0 < c 1 →
      ((diagonal ![6, 10, 15] : Matrix _ _ ℤ).submatrix r c).det ∈ ({0, 60, 90, 150} : Finset ℤ) := by
    simp only [det_fin_two, submatrix_apply]
    decide
  exact key r c (hr (by decide)) (hc (by decide))

/-- dev.mod.grid.diagonal.six-ten-fifteen/same-class -/
theorem sameClass :
    let M : Fin 5 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![!![1, 0; 0, 24], !![2, 0; 0, 12], !![3, 0; 0, 8], !![-6, 0; 0, 4], !![2, 0; 0, 6]];
    (∀ k : Fin 5, MatEquiv (M k) !![4, 0; 0, 6] ↔ k = 1 ∨ k = 3) ∧
    (fun k => Finset.univ.gcd (fun p : Fin 2 × Fin 2 => M k p.1 p.2)) = ![1, 2, 1, 2, 2] ∧
    Finset.univ.gcd (fun p : Fin 2 × Fin 2 => (!![4, 0; 0, 6] : Matrix _ _ ℤ) p.1 p.2) = 2 ∧
    (fun k => (M k).det) = ![24, 24, 24, -24, 12] ∧
    (!![4, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ).det = 24 := by
  intro M
  refine ⟨fun k => ?_, ?_, by decide, ?_, by decide⟩
  swap
  · funext k; fin_cases k <;> simp only [M] <;> decide
  swap
  · funext k; fin_cases k <;> simp [M, det_fin_two_of]
  have no : ∀ B : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j, ¬ (2 : ℤ) ∣ B i j →
      ¬ MatEquiv B !![4, 0; 0, 6] := by
    intro B i j hB h
    exact hB (dvd_of_equiv h.symm 2 (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) i j)
  have e1 : MatEquiv (!![2, 0; 0, 12] : Matrix (Fin 2) (Fin 2) ℤ) !![4, 0; 0, 6] := e46.symm
  have e3 : MatEquiv (!![-6, 0; 0, 4] : Matrix (Fin 2) (Fin 2) ℤ) !![4, 0; 0, 6] :=
    (equiv_int !![1, 2; -2, -3] !![1, 4; 1, 3] (by decide) (by decide) (by decide)).trans e1
  have n4 : ¬ MatEquiv (!![2, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) !![4, 0; 0, 6] := by
    rintro ⟨P, Q, h⟩
    have hP := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
    have hQ := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit)
    have := congrArg Matrix.det h
    rw [det_mul, det_mul, det_fin_two_of, det_fin_two_of] at this
    rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rw [hP, hQ] at this <;> norm_num at this
  fin_cases k
  · exact iff_of_false (no _ 0 0 (by simp [M])) (by decide)
  · exact iff_of_true e1 (by decide)
  · exact iff_of_false (no _ 0 0 (show ¬ (2 : ℤ) ∣ 3 by decide)) (by decide)
  · exact iff_of_true e3 (by decide)
  · exact iff_of_false n4 (by decide)

end Arche.Lessons.Claims.PidB1
