import Arche.Developments.Treatises.Planes4
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Certificates for the treatise "Elimination and rank" (`planes`), fifth part: slides, the determinant,
and the sixteen smallest tables.
-/

set_option autoImplicit false

namespace Arche.Developments.Treatises.Planes5
open Matrix
open Arche.Drills.Items.SameForm (Step Road)

section Slides
variable {K n : Type*} [Field K] [DecidableEq n]

/-- "One move is left, the first one: add to a row a multiple of another." -/
def Slide (A B : Matrix n n K) : Prop := ∃ (i j : n) (c : K), i ≠ j ∧ B = A.updateRow i (A i + c • A j)

/-- Finitely many slides, perhaps none. -/
def Slides (A B : Matrix n n K) : Prop := Relation.ReflTransGen Slide A B

variable [Fintype n]

theorem slide_eq (A : Matrix n n K) (i j : n) (c : K) :
    A.updateRow i (A i + c • A j) = transvection i j c * A := by
  ext a b
  by_cases h : a = i
  · subst h; simp
  · simp [h]

/-- "That slides keep it is clear by now." -/
theorem keep {A B : Matrix n n K} (h : Slides A B) : A.det = B.det := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨i, j, c, hij, rfl⟩ := s
    rw [ih, det_updateRow_add_smul_self _ hij]

/-- The matrices that a sequence of slides can multiply with. -/
def Good (P : Matrix n n K) : Prop := ∀ A : Matrix n n K, Slides A (P * A)

theorem Good.trans' {P Q : Matrix n n K} (hP : Good P) (hQ : Good Q) : Good (P * Q) :=
  fun A => (hQ A).trans (by rw [Matrix.mul_assoc]; exact hP _)

theorem good_transvection {i j : n} (h : i ≠ j) (c : K) : Good (transvection i j c) :=
  fun A => .single ⟨i, j, c, h, (slide_eq A i j c).symm⟩

theorem good_list (L : List (TransvectionStruct n K)) :
    Good (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil =>
    intro A
    rw [List.map_nil, List.prod_nil, Matrix.one_mul]
    exact .refl
  | cons t L ih => exact (good_transvection t.hij t.c).trans' ih

/-- Six slides move the entry at `j` of a diagonal matrix to the place `i`. -/
theorem move {i j : n} (h : i ≠ j) (D : n → K) (hj : D j ≠ 0) :
    transvection i j (D j) * (transvection j i (-(D j)⁻¹) * (transvection i j (D j) *
      (transvection i j (-1) * (transvection j i 1 * (transvection i j (-1) * diagonal D))))) =
      diagonal (Function.update (Function.update D i (D i * D j)) j 1) := by
  have h' := h.symm
  obtain ⟨M, hM⟩ : ∃ M, M = diagonal D := ⟨_, rfl⟩
  rw [← hM]
  ext a b
  by_cases ai : a = i
  · subst ai
    simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h']
    by_cases ba : b = a
    · subst ba; simp [hM, h, h']; field_simp; ring
    · have ba' := Ne.symm ba
      by_cases bj : b = j
      · subst bj; simp [hM, h]; field_simp; ring
      · simp [hM, ba', Ne.symm bj]
  · by_cases aj : a = j
    · subst aj
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
        transvection_mul_apply_of_ne _ _ _ _ h']
      by_cases ba : b = a
      · subst ba; simp [hM, h]; field_simp
      · have ba' := Ne.symm ba
        by_cases bi : b = i
        · subst bi; simp [hM, h']; field_simp; ring
        · simp [hM, ba', Ne.symm bi]
    · simp only [transvection_mul_apply_of_ne _ _ _ _ ai, transvection_mul_apply_of_ne _ _ _ _ aj]
      by_cases ba : b = a
      · subst ba; simp [hM, ai, aj]
      · simp [hM, Ne.symm ba]

/-- A diagonal matrix with `d` at `i`, `d⁻¹` at `j` and `1` elsewhere is a product of slides. -/
theorem good_pair {i j : n} (h : i ≠ j) {d : K} (hd : d ≠ 0) :
    Good (SpecialLinearGroup.diag2n h d hd).val := by
  let D : n → K := Function.update 1 j d
  have hj : D j = d := by simp [D]
  have m := move h D (by rwa [hj])
  simp only [← Matrix.mul_assoc] at m
  have e : (SpecialLinearGroup.diag2n h d hd).val * diagonal D =
      diagonal (Function.update (Function.update D i (D i * D j)) j 1) := by
    rw [SpecialLinearGroup.diag2n_coe, diagonal_mul_diagonal]
    congr 1
    ext k
    by_cases ki : k = i
    · subst ki; simp [D, h]
    · by_cases kj : k = j
      · subst kj; simp [D, ki, hd]
      · simp [D, ki, kj]
  have inv : diagonal D * diagonal (fun k => (D k)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext k
    by_cases kj : k = j
    · subst kj; simp [D, hd]
    · simp [D, kj]
  have := congrArg (· * diagonal (fun k => (D k)⁻¹)) (e.trans m.symm)
  simp only [Matrix.mul_assoc, inv, Matrix.mul_one] at this
  rw [this]
  exact (good_transvection h _).trans' ((good_transvection h.symm _).trans'
    ((good_transvection h _).trans' ((good_transvection h _).trans'
    ((good_transvection h.symm _).trans' (good_transvection h _)))))

theorem good_all [Nontrivial n] (M : SpecialLinearGroup n K) : Good M.val := by
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun M => Good M.val) M
    (fun i j h c hc => good_pair h hc) (fun i j h c => good_transvection h c) fun A B hA hB => ?_
  exact (Matrix.SpecialLinearGroup.coe_mul A B).symm ▸ hA.trans' hB

theorem slides_of_det {A B : Matrix n n K} (hA : A.det ≠ 0) (h : A.det = B.det) : Slides A B := by
  rcases subsingleton_or_nontrivial n with s | s
  · have : A = B := by
      ext i j
      have : Unique n := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
      rw [det_unique, det_unique] at h
      rwa [Subsingleton.elim i default, Subsingleton.elim j default]
    exact this ▸ .refl
  · have u : IsUnit A.det := hA.isUnit
    have d : (B * A⁻¹).det = 1 := by
      rw [det_mul, ← h, ← det_mul, mul_nonsing_inv _ u, det_one]
    have := good_all ⟨B * A⁻¹, d⟩ A
    rwa [Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one] at this

theorem independent_iff (A : Matrix n n K) : LinearIndependent K A.row ↔ A.det ≠ 0 := by
  rw [linearIndependent_row_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- "**Two tables with `n` rows and `n` columns, whose rows are independent, can be carried into each
other by slides exactly if they have the same determinant.**" -/
theorem slides (A B : Matrix n n K) (hA : LinearIndependent K A.row)
    (_hB : LinearIndependent K B.row) : Slides A B ↔ A.det = B.det :=
  ⟨keep, slides_of_det ((independent_iff A).mp hA)⟩

/-- The table with `1, …, 1, d` on its diagonal and zeros elsewhere; the `d` stands in the row `i`. -/
def last (i : n) (d : K) : Matrix n n K := diagonal (Function.update 1 i d)

/-- "Now the table has `1, …, 1, d` on its diagonal and zeros elsewhere, and its determinant
is `d`." -/
theorem to_last (A : Matrix n n K) (hA : LinearIndependent K A.row) (i : n) :
    Slides A (last i A.det) ∧ (last i A.det).det = A.det := by
  have : (last i A.det).det = A.det := by
    rw [last, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp
  exact ⟨slides_of_det ((independent_iff A).mp hA) this.symm, this⟩

omit [Fintype n] in
theorem slide_sum (A : Matrix n n K) (k : n) (c : n → K) (s : Finset n) (hk : k ∉ s) :
    Slides A (A.updateRow k (A k + ∑ i ∈ s, c i • A i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, updateRow_eq_self]
    exact .refl
  | insert a s ha ih =>
    rw [Finset.mem_insert, not_or] at hk
    refine (ih hk.2).tail ⟨k, a, c a, hk.1, ?_⟩
    rw [updateRow_self, updateRow_ne (Ne.symm hk.1), updateRow_idem, Finset.sum_insert ha]
    congr 1
    abel

/-- Tables with dependent rows: slides make one of the rows zero. -/
theorem to_zero (A : Matrix n n K) (h : A.det = 0) : ∃ B k, Slides A B ∧ B k = 0 := by
  obtain ⟨v, hv, hz⟩ := exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  refine ⟨_, k, slide_sum A k (fun i => (v k)⁻¹ * v i) (Finset.univ.erase k) (by simp), ?_⟩
  have hk : v k ≠ 0 := hk
  rw [updateRow_self]
  have one : A k = ((v k)⁻¹ * v k) • A k := by rw [inv_mul_cancel₀ hk, one_smul]
  nth_rewrite 1 [one]
  rw [Finset.add_sum_erase _ (fun i => ((v k)⁻¹ * v i) • A i) (Finset.mem_univ k)]
  ext b
  have := congrFun hz b
  simp only [vecMul, dotProduct, Pi.zero_apply] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_assoc]
  rw [← Finset.mul_sum, this, mul_zero]

/-- "Suppose that somebody has another way to give a number to any `n` rows, one that slides do not
change and that is multiplied by `c` if a row is. ... So it is the determinant, times one constant."
The constant is the value on the unit cube. Independent rows are not needed. -/
theorem only (f : Matrix n n K → K) (hs : ∀ A B, Slide A B → f A = f B)
    (hc : ∀ (A : Matrix n n K) (i : n) (c : K), f (A.updateRow i (c • A i)) = c * f A) :
    ∀ A, f A = f 1 * A.det := by
  have inv : ∀ {A B}, Slides A B → f A = f B := fun h => by
    induction h with
    | refl => rfl
    | tail _ s ih => exact ih.trans (hs _ _ s)
  intro A
  by_cases h : A.det = 0
  · obtain ⟨B, k, hB, hk⟩ := to_zero A h
    have := hc B k 0
    rw [zero_smul, ← hk, updateRow_eq_self, zero_mul] at this
    rw [inv hB, this, h, mul_zero]
  · rcases isEmpty_or_nonempty n with e | ⟨⟨i⟩⟩
    · rw [Subsingleton.elim A 1, det_one, mul_one]
    · have := hc 1 i A.det
      have e : (1 : Matrix n n K).updateRow i (A.det • (1 : Matrix n n K) i) = last i A.det := by
        ext a b
        by_cases ha : a = i
        · subst ha; simp [last, diagonal_apply, Matrix.one_apply]
        · simp [last, diagonal_apply, Matrix.one_apply, ha]
      rw [e] at this
      rw [inv (to_last A ((independent_iff A).mpr h) i).1, this, mul_comm]

end Slides

/-- "Take the three rows of our equations, `(1,1,1)`, `(1,2,-1)` and `(2,-1,1)`." -/
def block : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 2, -1; 2, -1, 1]

/-- "The same steps as before turn the crooked block into a straight one, with the edges `1`, `1` and
`7`. ... here `-7`." The first three slides are those of the elimination: the first row taken from
the second, twice the first from the third, three times the second added to the third. Then what
stands above is cleared. The determinant is `-7`. -/
theorem seven :
    (let A₁ := block.updateRow 1 (block 1 + (-1 : ℝ) • block 0)
     let A₂ := A₁.updateRow 2 (A₁ 2 + (-2 : ℝ) • A₁ 0)
     let A₃ := A₂.updateRow 2 (A₂ 2 + (3 : ℝ) • A₂ 1)
     A₃ = !![1, 1, 1; 0, 1, -2; 0, 0, -7] ∧ Slides block A₃ ∧ Slides A₃ (diagonal ![1, 1, -7])) ∧
    block.det = -7 := by
  have d : block.det = -7 := by simp [block, det_fin_three]; norm_num
  refine ⟨?_, d⟩
  intro A₁ A₂ A₃
  have h1 : Slides block A₃ :=
    ((Relation.ReflTransGen.single ⟨1, 0, -1, by decide, rfl⟩).tail
      ⟨2, 0, -2, by decide, rfl⟩).tail ⟨2, 1, 3, by decide, rfl⟩
  refine ⟨?_, h1, slides_of_det ?_ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A₃, A₂, A₁, block, updateRow_apply] <;> norm_num
  · rw [← keep h1, d]; norm_num
  · rw [← keep h1, d]; simp [det_diagonal, Fin.prod_univ_three]

/-! ### Sixteen tables -/

/-- The families when the rows move. -/
def rowFamilies (K : Type*) [Field K] (m n : ℕ) : Setoid (Matrix (Fin m) (Fin n) K) where
  r := Road
  iseqv := ⟨fun _ => .refl, Road.symm, Relation.ReflTransGen.trans⟩

/-- The families when rows and columns move. -/
def families (K : Type*) [Field K] (m n : ℕ) : Setoid (Matrix (Fin m) (Fin n) K) where
  r := Planes4.Way
  iseqv := ⟨fun _ => .refl, fun {A B} h => (Planes4.rank B A).1.mpr ((Planes4.rank A B).1.mp h).symm,
    Relation.ReflTransGen.trans⟩

/-- "There are `16` of them. When rows move they fall into `5` families, and when columns move too
into `3`." -/
theorem sixteen : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 ∧
    Nat.card (Quotient (rowFamilies (ZMod 2) 2 2)) = 5 ∧
    Nat.card (Quotient (families (ZMod 2) 2 2)) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · have h := Drills.Items.SameForm.card_classes (ZMod 2) 2 2
    rw [Drills.Items.SameForm.card_reduced_two, Nat.card_zmod] at h
    exact h
  · let f : Quotient (families (ZMod 2) 2 2) → Fin 3 := Quotient.lift
      (fun A => ⟨A.rank, Nat.lt_succ_of_le (A.rank_le_card_width.trans (by simp))⟩)
      fun A B h => Fin.ext ((Planes4.rank A B).1.mp h)
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨A⟩ ⟨B⟩ h
        exact Quotient.sound ((Planes4.rank A B).1.mpr (congrArg Fin.val h))
      · intro r
        obtain ⟨A, hA⟩ := (Lessons.Rank.NormalForm.equivalence (K := ZMod 2) (m := 2) (n := 2)
          0 0).2 ⟨r, by simp⟩
        refine ⟨Quotient.mk _ A, Fin.ext ?_⟩
        have := congrArg Fin.val hA
        change A.rank = r
        rw [← finrank_range_mulVecLin]
        exact this
    rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

/-- The fourth game, which the text only tells: "rows and columns move, but always with the same
change of both. ... Then much more stays than a number." The characteristic polynomial stays, with
the determinant and the trace among its coefficients. -/
theorem T1 {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (P : (Matrix n n K)ˣ)
    (A : Matrix n n K) : (P.val * A * (P.val)⁻¹).charpoly = A.charpoly ∧
    (P.val * A * (P.val)⁻¹).det = A.det ∧ (P.val * A * (P.val)⁻¹).trace = A.trace := by
  have h : (P.val * A * (P.val)⁻¹).charpoly = A.charpoly := charpoly_units_conj P A
  refine ⟨h, ?_, ?_⟩
  · rw [det_eq_sign_charpoly_coeff, h, ← det_eq_sign_charpoly_coeff]
  · rw [trace_mul_comm, ← Matrix.mul_assoc]; simp

end Arche.Developments.Treatises.Planes5
