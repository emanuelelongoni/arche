import Mathlib

/-! Certificate of `dev.grp.linear.slides.turned-square/rows-that-generate`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
open Matrix
namespace Arche.Lessons.EasyPieces.RowsThatGenerate

variable {K : Type*} [Field K]

inductive RowAddReach {ι : Type*} [DecidableEq ι] :
    Matrix ι ι K → Matrix ι ι K → Prop
  | refl (A : Matrix ι ι K) : RowAddReach A A
  | rowAdd {A B : Matrix ι ι K} (h : RowAddReach A B) (i j : ι) (hij : i ≠ j) (c : K) :
      RowAddReach A (B.updateRow i (B i + c • B j))

namespace RowAddReach

lemma trans {ι : Type*} [DecidableEq ι] {A B C : Matrix ι ι K}
    (h1 : RowAddReach A B) (h2 : RowAddReach B C) : RowAddReach A C := by
  induction h2 with
  | refl => exact h1
  | rowAdd h i j hij c ih => exact RowAddReach.rowAdd ih i j hij c

lemma det_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K}
    (h : RowAddReach A B) : B.det = A.det := by
  induction h with
  | refl => rfl
  | rowAdd h i j hij c ih =>
      rw [Matrix.det_updateRow_add_smul_self _ hij c, ih]

lemma row_eq_sum_map {ι β : Type*} [DecidableEq ι] (A : Matrix ι ι K) (i : ι)
    (s : Finset β) (f : β → ι) (c : β → K) (h : ∀ b ∈ s, f b ≠ i) :
    RowAddReach A (A.updateRow i (A i + ∑ b ∈ s, c b • A (f b))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (RowAddReach.refl A : RowAddReach A A)
  | insert b s hb ih =>
      have ih' := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
      have hfb : f b ≠ i := h b (Finset.mem_insert_self b s)
      have step := RowAddReach.rowAdd ih' i (f b) (Ne.symm hfb) (c b)
      convert step using 1
      ext x y
      by_cases hx : x = i
      · subst hx
        simp only [Matrix.updateRow_apply, ite_true]
        rw [Matrix.updateRow_ne hfb]
        simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_insert hb, add_assoc]
        ring
      · simp [Matrix.updateRow_apply, hx]

end RowAddReach

lemma exists_entry_col_zero_ne_zero {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hdet : A.det ≠ 0) : ∃ i, A i 0 ≠ 0 := by
  by_contra h
  push Not at h
  apply hdet
  rw [Matrix.det_succ_column_zero A]
  simp [h]

lemma pivot_one {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (hdet : A.det ≠ 0) :
    ∃ B, RowAddReach A B ∧ B 0 0 = 1 := by
  by_cases h00 : A 0 0 = 0
  · obtain ⟨j, hj⟩ := exists_entry_col_zero_ne_zero (N := m + 1) A hdet
    have hj0 : j ≠ 0 := by
      intro h
      apply hj
      rw [h]
      exact h00
    let c : K := (A j 0)⁻¹
    refine ⟨A.updateRow 0 (A 0 + c • A j), ?_, ?_⟩
    · exact RowAddReach.rowAdd (RowAddReach.refl A) 0 j (Ne.symm hj0) c
    · rw [Matrix.updateRow_self]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, h00, inv_mul_cancel₀ hj]
  · let r1 : Fin (m + 2) := ⟨1, by omega⟩
    have hr10 : r1 ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [r1] at this
    let a : K := A 0 0
    have ha : a ≠ 0 := by simpa [a] using h00
    let b : K := A r1 0
    let c1 : K := (a - b) / a
    let B := A.updateRow r1 (A r1 + c1 • A 0)
    have hAB : RowAddReach A B :=
      RowAddReach.rowAdd (RowAddReach.refl A) r1 0 hr10 c1
    have hBa : B r1 0 = a := by
      rw [show B = A.updateRow r1 (A r1 + c1 • A 0) from rfl, Matrix.updateRow_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change b + c1 * a = a
      dsimp [c1]
      field_simp [ha]
      ring
    let c2 : K := (1 - a) / a
    refine ⟨B.updateRow 0 (B 0 + c2 • B r1), ?_, ?_⟩
    · exact RowAddReach.rowAdd hAB 0 r1 (Ne.symm hr10) c2
    · rw [Matrix.updateRow_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hBa]
      change a + c2 * a = 1
      dsimp [c2]
      field_simp [ha]
      ring

lemma clear_col {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (h00 : A 0 0 = 1) :
    ∃ B, RowAddReach A B ∧ B 0 0 = 1 ∧ ∀ i, i ≠ 0 → B i 0 = 0 := by
  classical
  have key : ∀ s : Finset (Fin (N + 1)),
      (∀ i ∈ s, i ≠ 0) →
      ∃ B, RowAddReach A B ∧ B 0 0 = 1 ∧ ∀ i ∈ s, B i 0 = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨A, RowAddReach.refl A, h00, by simp⟩
    | insert i s hi ih =>
        intro hs
        have hi0 : i ≠ 0 := hs i (Finset.mem_insert_self i s)
        have hs' : ∀ k ∈ s, k ≠ 0 := fun k hk =>
          hs k (Finset.mem_insert_of_mem hk)
        obtain ⟨B, hAB, hB00, hBs⟩ := ih hs'
        let B' := B.updateRow i (B i + (-(B i 0)) • B 0)
        have hAB' : RowAddReach A B' :=
          RowAddReach.rowAdd hAB i 0 hi0 (-(B i 0))
        refine ⟨B', hAB', ?_, ?_⟩
        · rw [show B' = B.updateRow i (B i + (-(B i 0)) • B 0) from rfl,
            Matrix.updateRow_ne (Ne.symm hi0)]
          exact hB00
        · intro k hk
          rcases Finset.mem_insert.mp hk with hki | hks
          · subst k
            rw [show B' = B.updateRow i (B i + (-(B i 0)) • B 0) from rfl,
              Matrix.updateRow_self]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [hB00]
            ring
          · have hki : k ≠ i := by
              intro h
              subst h
              exact hi hks
            rw [show B' = B.updateRow i (B i + (-(B i 0)) • B 0) from rfl,
              Matrix.updateRow_ne hki]
            exact hBs k hks
  obtain ⟨B, hAB, hB00, hB⟩ := key (Finset.univ.erase (0 : Fin (N + 1)))
    (by intro i hi; exact (Finset.mem_erase.mp hi).1)
  exact ⟨B, hAB, hB00, fun i hi => hB i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)⟩

lemma det_eq_submatrix_succ_of_col_cleared {N : ℕ}
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (h00 : B 0 0 = 1) (hcol : ∀ i, i ≠ 0 → B i 0 = 0) :
    B.det = (B.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero B]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · simp [h00]
  · intro i hi hne
    simp [hcol i hne]
  · intro hnot
    exact absurd (Finset.mem_univ 0) hnot

lemma clear_row {N : ℕ} (B : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hdet : B.det ≠ 0) (h00 : B 0 0 = 1)
    (hcol : ∀ i, i ≠ 0 → B i 0 = 0) :
    ∃ B', RowAddReach B B' ∧ B' 0 0 = 1 ∧
      (∀ j, j ≠ 0 → B' 0 j = 0) ∧ (∀ i, i ≠ 0 → B' i 0 = 0) := by
  classical
  let C : Matrix (Fin N) (Fin N) K := B.submatrix Fin.succ Fin.succ
  have hCdet : C.det ≠ 0 := by
    have hEq : B.det = C.det := det_eq_submatrix_succ_of_col_cleared B h00 hcol
    rw [← hEq]
    exact hdet
  let r : Fin N → K := fun j => B 0 (Fin.succ j)
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hCdet
  let w : Fin N → K := - (r ᵥ* C⁻¹)
  have hwC : w ᵥ* C = -r := by
    calc
      w ᵥ* C = (-(r ᵥ* C⁻¹)) ᵥ* C := rfl
      _ = -((r ᵥ* C⁻¹) ᵥ* C) := Matrix.neg_vecMul _ _
      _ = -(r ᵥ* (C⁻¹ * C)) := by rw [Matrix.vecMul_vecMul]
      _ = -(r ᵥ* 1) := by rw [Matrix.nonsing_inv_mul (A := C) hCunit]
      _ = -r := by simp
  let B' := B.updateRow 0 (B 0 + ∑ j : Fin N, w j • B (Fin.succ j))
  have hBB' : RowAddReach B B' := by
    exact RowAddReach.row_eq_sum_map B 0 Finset.univ Fin.succ w
      (by intro j _; exact Fin.succ_ne_zero j)
  refine ⟨B', hBB', ?_, ?_, ?_⟩
  · rw [show B' = B.updateRow 0 (B 0 + ∑ j : Fin N, w j • B (Fin.succ j)) from rfl,
      Matrix.updateRow_self]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h00]
    have : ∀ j : Fin N, B (Fin.succ j) 0 = 0 := fun j =>
      hcol (Fin.succ j) (Fin.succ_ne_zero j)
    simp [this]
  · intro j hj
    rw [show B' = B.updateRow 0 (B 0 + ∑ k : Fin N, w k • B (Fin.succ k)) from rfl,
      Matrix.updateRow_self]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨j', hj'⟩ := Fin.exists_succ_eq_of_ne_zero hj
    rw [← hj']
    have hsum : ∑ k : Fin N, w k * B (Fin.succ k) (Fin.succ j') = - B 0 (Fin.succ j') := by
      have h := congrFun hwC j'
      simpa [C, r, Matrix.vecMul, dotProduct] using h
    rw [hsum]
    ring
  · intro i hi
    rw [show B' = B.updateRow 0 (B 0 + ∑ k : Fin N, w k • B (Fin.succ k)) from rfl,
      Matrix.updateRow_ne hi]
    exact hcol i hi

lemma clear_first_row_col {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hdet : A.det ≠ 0) (h00 : A 0 0 = 1) :
    ∃ B, RowAddReach A B ∧ B 0 0 = 1 ∧
      (∀ j, j ≠ 0 → B 0 j = 0) ∧ (∀ i, i ≠ 0 → B i 0 = 0) := by
  obtain ⟨B, hAB, hB00, hBcol⟩ := clear_col A h00
  have hBdet : B.det ≠ 0 := by
    rw [hAB.det_eq]
    exact hdet
  obtain ⟨C, hBC, hC00, hCrow, hCcol⟩ := clear_row B hBdet hB00 hBcol
  exact ⟨C, hAB.trans hBC, hC00, hCrow, hCcol⟩

lemma lift_reach {N : ℕ} {C D : Matrix (Fin N) (Fin N) K}
    (h : RowAddReach C D) :
    ∀ (B : Matrix (Fin (N + 1)) (Fin (N + 1)) K),
      (∀ i j, B (Fin.succ i) (Fin.succ j) = C i j) →
      (∀ i, B (Fin.succ i) 0 = 0) →
      ∃ B', RowAddReach B B' ∧
        (∀ i j, B' (Fin.succ i) (Fin.succ j) = D i j) ∧
        B' 0 = B 0 ∧
        (∀ i, B' (Fin.succ i) 0 = 0) := by
  induction h with
  | refl =>
      intro B hsub hcol
      exact ⟨B, RowAddReach.refl B, hsub, rfl, hcol⟩
  | rowAdd hprev i j hij c ih =>
      intro B hsub hcol
      obtain ⟨E, hBE, hEsub, hErow, hEcol⟩ := ih B hsub hcol
      let E' := E.updateRow (Fin.succ i) (E (Fin.succ i) + c • E (Fin.succ j))
      have hsuccne : Fin.succ i ≠ Fin.succ j := by
        intro h
        exact hij (Fin.succ_injective N h)
      have hreach : RowAddReach B E' :=
        RowAddReach.rowAdd hBE (Fin.succ i) (Fin.succ j) hsuccne c
      refine ⟨E', hreach, ?_, ?_, ?_⟩
      · intro a b
        by_cases ha : a = i
        · subst a
          simp [E', Matrix.updateRow_apply, hEsub]
        · simp [E', Matrix.updateRow_apply, ha, hEsub]
      · rw [show E' = E.updateRow (Fin.succ i) (E (Fin.succ i) + c • E (Fin.succ j)) from rfl,
          Matrix.updateRow_ne (Ne.symm (Fin.succ_ne_zero i))]
        exact hErow
      · intro a
        by_cases ha : a = i
        · subst a
          simp [E', Matrix.updateRow_apply, hEcol]
        · simp [E', Matrix.updateRow_apply, ha, hEcol]

theorem reduce_diag : ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
    A.det ≠ 0 → ∃ B, RowAddReach A B ∧
      B = Matrix.diagonal (fun i : Fin (m + 1) =>
        if (i : ℕ) < m then (1 : K) else A.det) := by
  intro m
  induction m with
  | zero =>
      intro A hdet
      refine ⟨A, RowAddReach.refl A, ?_⟩
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.diagonal]
  | succ m ih =>
      intro A hdet
      obtain ⟨P, hAP, hP00⟩ := pivot_one A hdet
      have hPdet : P.det ≠ 0 := by
        rw [hAP.det_eq]
        exact hdet
      obtain ⟨B, hPB, hB00, hBrow, hBcol⟩ := clear_first_row_col P hPdet hP00
      have hAB : RowAddReach A B := hAP.trans hPB
      have hBdet : B.det ≠ 0 := by
        rw [hAB.det_eq]
        exact hdet
      let C : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
        B.submatrix Fin.succ Fin.succ
      have hBCeq : B.det = C.det :=
        det_eq_submatrix_succ_of_col_cleared B hB00 hBcol
      have hCdet : C.det ≠ 0 := by
        rw [← hBCeq]
        exact hBdet
      obtain ⟨D, hCD, hD⟩ := ih C hCdet
      obtain ⟨B', hBB', hB'sub, hB'row0, hB'col⟩ :=
        lift_reach hCD B (by intro i j; rfl)
          (fun i => hBcol (Fin.succ i) (Fin.succ_ne_zero i))
      have hAB' : RowAddReach A B' := hAB.trans hBB'
      have hCdetA : C.det = A.det := by
        rw [← hBCeq]
        exact hAB.det_eq
      refine ⟨B', hAB', ?_⟩
      ext i j
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · subst j
          rw [hB'row0]
          simp [hB00]
        · obtain ⟨j', hj'⟩ := Fin.exists_succ_eq_of_ne_zero hj
          rw [← hj']
          have h0ne : (0 : Fin (m + 2)) ≠ Fin.succ j' :=
            Ne.symm (Fin.succ_ne_zero j')
          simp [h0ne, hB'row0,
            hBrow (Fin.succ j') (Fin.succ_ne_zero j')]
      · obtain ⟨i', hi'⟩ := Fin.exists_succ_eq_of_ne_zero hi
        rw [← hi']
        by_cases hj : j = 0
        · subst j
          simp [hB'col]
        · obtain ⟨j', hj'⟩ := Fin.exists_succ_eq_of_ne_zero hj
          rw [← hj']
          by_cases hij : i' = j'
          · subst j'
            rw [hB'sub, hD]
            simp [hCdetA, Nat.succ_lt_succ_iff]
          · have hsuccne : Fin.succ i' ≠ Fin.succ j' := by
              intro h
              exact hij (Fin.succ_injective (m + 1) h)
            rw [hB'sub, hD]
            simp [hij, hsuccne]

def IsTransvectionProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι K) : Prop :=
  ∃ ts : List (Matrix ι ι K),
    (∀ t ∈ ts, ∃ i j c, i ≠ j ∧ t = Matrix.transvection i j c) ∧ ts.prod = P

lemma isTransvectionProduct_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsTransvectionProduct (1 : Matrix ι ι K) := by
  refine ⟨[], ?_, by simp⟩
  simp

namespace IsTransvectionProduct

lemma mul_transvection {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι K}
    (hQ : IsTransvectionProduct Q) {i j : ι} (hij : i ≠ j) (c : K) :
    IsTransvectionProduct (Q * Matrix.transvection i j c) := by
  classical
  obtain ⟨ts, hts, hprod⟩ := hQ
  refine ⟨ts ++ [Matrix.transvection i j c], ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht' | ht'
    · exact hts t ht'
    · simp only [List.mem_singleton] at ht'
      subst t
      exact ⟨i, j, c, hij, rfl⟩
  · rw [List.prod_append, hprod]
    simp

lemma det_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι K}
    (hP : IsTransvectionProduct P) : P.det = 1 := by
  classical
  have hmain : ∀ ts : List (Matrix ι ι K),
      (∀ t ∈ ts, ∃ i j c, i ≠ j ∧ t = Matrix.transvection i j c) →
      ts.prod.det = 1 := by
    intro ts
    induction ts with
    | nil =>
        intro _
        simp
    | cons t ts ih =>
        intro hts
        have ht : ∃ i j c, i ≠ j ∧ t = Matrix.transvection i j c :=
          hts t (by simp)
        obtain ⟨i, j, c, hij, rfl⟩ := ht
        have hts' : ∀ u ∈ ts, ∃ i j c, i ≠ j ∧ u = Matrix.transvection i j c :=
          fun u hu => hts u (by simp [hu])
        rw [List.prod_cons, Matrix.det_mul,
          Matrix.det_transvection_of_ne i j hij c, one_mul]
        exact ih hts'
  obtain ⟨ts, hts, hprod⟩ := hP
  rw [← hprod]
  exact hmain ts hts

end IsTransvectionProduct

lemma transvection_mul_eq_updateRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (i j : ι) (c : K) :
    Matrix.transvection i j c * A = A.updateRow i (A i + c • A j) := by
  ext k l
  by_cases hki : k = i
  · subst k
    rw [Matrix.updateRow_self]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hki]
    rw [Matrix.transvection_mul_apply_of_ne (i := i) (j := j) k l hki c A]

lemma RowAddReach.exists_left_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι K} (h : RowAddReach A B) :
    ∃ Q, IsTransvectionProduct Q ∧ A = Q * B := by
  induction h with
  | refl =>
      exact ⟨1, isTransvectionProduct_one, by simp⟩
  | rowAdd hprev i j hij c ih =>
      rename_i Bmid
      obtain ⟨Q, hQ, hA⟩ := ih
      let Bnext := Bmid.updateRow i (Bmid i + c • Bmid j)
      have hBinv : Bmid = Matrix.transvection i j (-c) * Bnext := by
        dsimp [Bnext]
        rw [← transvection_mul_eq_updateRow Bmid i j c]
        have hE : Matrix.transvection i j (-c) * Matrix.transvection i j c = 1 := by
          rw [Matrix.transvection_mul_transvection_same (i := i) (j := j) hij (-c) c]
          simp
        rw [← Matrix.mul_assoc, hE, one_mul]
      have hQright : IsTransvectionProduct (Q * Matrix.transvection i j (-c)) :=
        hQ.mul_transvection hij (-c)
      refine ⟨Q * Matrix.transvection i j (-c), hQright, ?_⟩
      calc
        A = Q * Bmid := hA
        _ = Q * (Matrix.transvection i j (-c) * Bnext) := by rw [hBinv]
        _ = (Q * Matrix.transvection i j (-c)) * Bnext := by rw [Matrix.mul_assoc]

lemma reach_one_implies_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (h : RowAddReach A 1) : IsTransvectionProduct A := by
  obtain ⟨Q, hQ, hA⟩ := h.exists_left_factor
  have hAQ : A = Q := by simpa using hA
  rw [hAQ]
  exact hQ

lemma reach_one_iff_det_one (m : ℕ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    RowAddReach A 1 ↔ A.det = 1 := by
  constructor
  · intro h
    have hdet := h.det_eq.symm
    simpa using hdet
  · intro hdet1
    have hdet : A.det ≠ 0 := by rw [hdet1]; exact one_ne_zero
    obtain ⟨B, hAB, hB⟩ := reduce_diag m A hdet
    have hBone : B = 1 := by
      rw [hB]
      ext i j
      simp [hdet1]
    rw [← hBone]
    exact hAB

lemma reach_fin_one_eq {A B : Matrix (Fin 1) (Fin 1) K}
    (h : RowAddReach A B) : B = A := by
  induction h with
  | refl => rfl
  | rowAdd h i j hij c ih =>
      exact absurd (Subsingleton.elim i j) hij

-- Concrete counterexamples over ℚ.

def Q2 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.diagonal (fun i : Fin 2 => if i = 0 then (2 : ℚ) else 1)

lemma Q2_det : Q2.det = 2 := by
  simp [Q2, Matrix.det_diagonal, Fin.prod_univ_two]

def Q1 : Matrix (Fin 1) (Fin 1) ℚ :=
  Matrix.diagonal (fun _ : Fin 1 => (2 : ℚ))

lemma Q1_det : Q1.det = 2 := by
  simp [Q1, Matrix.diagonal]

lemma Q2_not_reach_one : ¬ RowAddReach Q2 (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have hdet := h.det_eq
  rw [Matrix.det_one, Q2_det] at hdet
  norm_num at hdet

lemma Q2_not_transvectionProduct : ¬ IsTransvectionProduct Q2 := by
  intro h
  have hdet := h.det_eq_one
  rw [Q2_det] at hdet
  norm_num at hdet

lemma Q1_no_pivot :
    ¬ ∃ B : Matrix (Fin 1) (Fin 1) ℚ, RowAddReach Q1 B ∧ B 0 0 = 1 := by
  rintro ⟨B, hB, hB00⟩
  have hBQ : B = Q1 := reach_fin_one_eq hB
  rw [hBQ] at hB00
  have hQ : Q1 0 0 = 2 := by simp [Q1, Matrix.diagonal]
  rw [hQ] at hB00
  norm_num at hB00

theorem main :
    -- line 0: a corner entry can be made 1 whenever there are at least two rows
    (∀ (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K),
      A.det ≠ 0 → ∃ B, RowAddReach A B ∧ B 0 0 = 1) ∧
    -- line 1: the rest of the first row and first column can then be cleared
    (∀ (N : ℕ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K),
      A.det ≠ 0 → A 0 0 = 1 →
      ∃ B, RowAddReach A B ∧ B 0 0 = 1 ∧
        (∀ j, j ≠ 0 → B 0 j = 0) ∧ (∀ i, i ≠ 0 → B i 0 = 0)) ∧
    -- line 2: recurrence leaves ones and the determinant in the last corner
    (∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      A.det ≠ 0 → ∃ B, RowAddReach A B ∧
        B = Matrix.diagonal (fun i : Fin (m + 1) =>
          if (i : ℕ) < m then (1 : K) else A.det)) ∧
    -- line 4 (strong conditional): for every sequence of row additions, the
    -- original matrix is the product of the inverses of the operations used, times the result
    (∀ (m : ℕ) (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      RowAddReach A B → ∃ Q, IsTransvectionProduct Q ∧ A = Q * B) ∧
    -- line 4 when the final result is the identity
    (∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      RowAddReach A 1 → IsTransvectionProduct A) ∧
    -- the final diagonal is the identity exactly when the determinant is 1
    (∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      RowAddReach A 1 ↔ A.det = 1) ∧
    -- line 3 fails for an invertible 2x2 matrix with determinant 2
    (Q2.det = 2 ∧ Q2.det ≠ 0 ∧ Q2.det ≠ 1 ∧
      ¬ RowAddReach Q2 1 ∧ ¬ IsTransvectionProduct Q2) ∧
    -- a 1x1 matrix has no second row, so its corner cannot be changed to 1
    (Q1.det = 2 ∧
      (∀ A B : Matrix (Fin 1) (Fin 1) K, RowAddReach A B → B = A) ∧
      ¬ ∃ B : Matrix (Fin 1) (Fin 1) ℚ, RowAddReach Q1 B ∧ B 0 0 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m A hA
    exact pivot_one A hA
  · intro N A hdet h00
    exact clear_first_row_col A hdet h00
  · intro m A hA
    exact reduce_diag m A hA
  · intro m A B h
    exact h.exists_left_factor
  · intro m A h
    exact reach_one_implies_product h
  · intro m A
    exact reach_one_iff_det_one m A
  · refine ⟨Q2_det, ?_, ?_, Q2_not_reach_one, Q2_not_transvectionProduct⟩
    · rw [Q2_det]; norm_num
    · rw [Q2_det]; norm_num
  · refine ⟨Q1_det, ?_, Q1_no_pivot⟩
    intro A B h
    exact reach_fin_one_eq h

end Arche.Lessons.EasyPieces.RowsThatGenerate
