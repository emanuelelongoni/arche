import Arche.Developments.Treatises.Planes3
import Arche.Lessons.Rank.NormalForm

/-!
Certificates for the treatise "Elimination and rank" (`planes`), fourth part: stamps, the rank, and
moves on rows and columns. `A.rank` is Mathlib's rank, the dimension of the space spanned by the
columns; `rowcol` compares it with the rows.
-/

set_option autoImplicit false

namespace Arche.Developments.Treatises.Planes4
open Matrix Module
open Arche.Drills.Items.SameForm (Step Road road_iff_rel)

section Stamps
variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- `A` is printed with `r` stamps: "A stamp is a column times a row." -/
def Printed (A : Matrix m n K) (r : ℕ) : Prop :=
  ∃ (u : Fin r → m → K) (w : Fin r → n → K), A = ∑ k, vecMulVec (u k) (w k)

/-- One stamp is taken away: "Choose any place that is inked. Its whole column and its whole row make
a stamp. (For numbers in general, divide by the number at that place.) Take it from the picture." -/
def Take (A B : Matrix m n K) : Prop :=
  ∃ i j, A i j ≠ 0 ∧ B = A - (A i j)⁻¹ • vecMulVec (A.col j) (A.row i)

/-- `r` stamps are taken away, one after the other. -/
inductive Takes : ℕ → Matrix m n K → Matrix m n K → Prop
  | none (A) : Takes 0 A A
  | more {r A B C} : Take A B → Takes r B C → Takes (r + 1) A C

omit [Fintype m] [Fintype n] in
theorem take_apply (A : Matrix m n K) (i : m) (j : n) (a : m) (b : n) :
    (A - (A i j)⁻¹ • vecMulVec (A.col j) (A.row i)) a b = A a b - (A i j)⁻¹ * (A a j * A i b) := rfl

omit [Fintype m] [Fintype n] in
/-- "And that row and that column are empty, and stay so." A row or a column that is empty stays
empty when more stamps are taken away. -/
theorem empty {A B : Matrix m n K} :
    (∀ i j, A i j ≠ 0 → B = A - (A i j)⁻¹ • vecMulVec (A.col j) (A.row i) →
      B i = 0 ∧ ∀ a, B a j = 0) ∧
    (Take A B → (∀ i, A i = 0 → B i = 0) ∧ ∀ j, (∀ a, A a j = 0) → ∀ a, B a j = 0) := by
  constructor
  · rintro i j h rfl
    refine ⟨funext fun b => ?_, fun a => ?_⟩
    · rw [take_apply]; simp [h]
    · rw [take_apply]; field_simp; simp
  · rintro ⟨i, j, h, rfl⟩
    refine ⟨fun a ha => funext fun b => ?_, fun b hb a => ?_⟩
    · have : ∀ b, A a b = 0 := fun b => congrFun ha b
      rw [take_apply]; simp [this]
    · rw [take_apply]; simp [hb]

omit [Fintype m] in
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  simp only [← finrank_range_mulVecLin]
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype m] in
/-- Each stamp taken away lowers the rank by exactly one. -/
theorem lowers {A B : Matrix m n K} (h : Take A B) : A.rank = B.rank + 1 := by
  classical
  obtain ⟨i, j, h, e⟩ := h
  refine le_antisymm ?_ ?_
  · have : A = B + vecMulVec ((A i j)⁻¹ • A.col j) (A.row i) := by
      rw [e, smul_vecMulVec]; abel
    calc A.rank = (B + vecMulVec ((A i j)⁻¹ • A.col j) (A.row i)).rank := by rw [← this]
      _ ≤ _ := (rank_add_le _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)
  · simp only [← finrank_range_mulVecLin]
    refine Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun eq => ?_))
    · rintro _ ⟨v, rfl⟩
      refine ⟨v - ((A i j)⁻¹ * (A.row i ⬝ᵥ v)) • Pi.single j 1, ?_⟩
      ext a
      simp [e, mulVec_sub, mulVec_smul, vecMulVec_mulVec]
      ring
    · have : A.col j ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, by simp⟩
      rw [← eq] at this
      obtain ⟨v, hv⟩ := this
      have z := (empty.1 i j h e).1
      have := congrFun hv i
      change B i ⬝ᵥ v = A i j at this
      rw [z, zero_dotProduct] at this
      exact h this.symm

omit [Fintype m] in
theorem takes_rank {r : ℕ} {A C : Matrix m n K} (h : Takes r A C) : A.rank = C.rank + r := by
  induction h with
  | none => rfl
  | more s _ ih => rw [lowers s, ih]; ring

omit [Fintype m] [Fintype n] in
theorem takes_printed {r : ℕ} {A C : Matrix m n K} (h : Takes r A C) (z : C = 0) : Printed A r := by
  induction h with
  | none => exact ⟨0, 0, by simp [z]⟩
  | @more r A B C s _ ih =>
    obtain ⟨u, w, e⟩ := ih z
    obtain ⟨i, j, -, eB⟩ := s
    refine ⟨Fin.cons ((A i j)⁻¹ • A.col j) u, Fin.cons (A.row i) w, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← e, eB, smul_vecMulVec]
    abel

theorem goes_on (r : ℕ) : ∀ A : Matrix m n K, A.rank = r → Takes r A 0 := by
  induction r with
  | zero =>
    intro A h
    by_cases z : A = 0
    · exact z ▸ .none _
    · obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
        by_contra c; push Not at c; exact z (Matrix.ext c)
      have := lowers ⟨i, j, hij, rfl⟩
      omega
  | succ r ih =>
    intro A h
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra c; push Not at c
      rw [show A = 0 from Matrix.ext c, rank_zero] at h
      omega
    have s : Take A _ := ⟨i, j, hij, rfl⟩
    exact .more s (ih _ (by have := lowers s; omega))

omit [Fintype m] in
theorem printed_le {A : Matrix m n K} {r : ℕ} (h : Printed A r) : A.rank ≤ r := by
  obtain ⟨u, w, rfl⟩ := h
  have : ∀ s : Finset (Fin r), (∑ k ∈ s, vecMulVec (u k) (w k)).rank ≤ s.card := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact (rank_add_le _ _).trans (Nat.add_le_add ih (rank_vecMulVec_le _ _))
  simpa using this Finset.univ

/-- "*However one chooses, one needs the same number of stamps, and nobody can do it with fewer.*
This number is the *rank*." (1) Whoever takes stamps away until nothing is left has taken as many as
the rank says. (2) As long as something is left there is a next stamp, and each lowers the rank by
exactly one, so one does come to the end. (3) The rank is the least number of stamps that print
`A`. -/
theorem stamps (A : Matrix m n K) :
    (∀ r, Takes r A 0 → r = A.rank) ∧
    ((A ≠ 0 → ∃ B, Take A B) ∧ (∀ B, Take A B → A.rank = B.rank + 1) ∧ Takes A.rank A 0) ∧
    IsLeast {r | Printed A r} A.rank := by
  have g := goes_on _ A rfl
  refine ⟨fun r h => ?_, ⟨fun z => ?_, fun B => lowers, g⟩, takes_printed g rfl, fun r => printed_le⟩
  · have := takes_rank h
    rw [rank_zero] at this
    omega
  · obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra c; push Not at c; exact z (Matrix.ext c)
    exact ⟨_, i, j, hij, rfl⟩

/-- For numbers `0` and `1` with `1 + 1 = 0`: "Choose some rows and some columns, and ink every place
where they cross. Two stamps on one place cancel." The product of the marks is this stamp, and every
column times a row is one. -/
theorem ink {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (∀ (S : Set m) (T : Set n) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (i : m) (j : n),
      vecMulVec (fun i => if i ∈ S then (1 : ZMod 2) else 0) (fun j => if j ∈ T then 1 else 0) i j =
        if i ∈ S ∧ j ∈ T then 1 else 0) ∧
    (∀ (u : m → ZMod 2) (w : n → ZMod 2) (i : m) (j : n),
      vecMulVec u w i j = if u i = 1 ∧ w j = 1 then 1 else 0) := by
  refine ⟨fun S T _ _ i j => ?_, fun u w i j => ?_⟩
  · by_cases h : i ∈ S <;> by_cases k : j ∈ T <;> simp [vecMulVec_apply, h, k]
  · have : ∀ a b : ZMod 2, a * b = if a = 1 ∧ b = 1 then 1 else 0 := by decide
    exact this _ _

/-- "**The rows have the same rank as the columns.**" The rank is the dimension of the space of the
columns and of that of the rows, and a table with three columns, whatever the number of its rows, has
at most three independent rows. -/
theorem rowcol (A : Matrix m n K) :
    finrank K (Submodule.span K (Set.range A.row)) = finrank K (Submodule.span K (Set.range A.col)) ∧
    A.rank = finrank K (Submodule.span K (Set.range A.col)) ∧ Aᵀ.rank = A.rank ∧
    (∀ s : Finset m, LinearIndependent K (fun i : s => A.row i) → s.card ≤ Fintype.card n) := by
  refine ⟨by rw [A.finrank_span_range_row, A.finrank_span_range_col],
    A.finrank_span_range_col.symm, A.rank_transpose, fun s h => ?_⟩
  simpa using h.fintype_card_le_finrank

end Stamps

/-! ### Moves on rows and columns -/

section Both
variable {K : Type*} [Field K] {m n : ℕ}

/-- A move on the rows or on the columns. -/
def Move (A B : Matrix (Fin m) (Fin n) K) : Prop := Step A B ∨ Step Aᵀ Bᵀ

/-- Finitely many moves, perhaps none. -/
def Way (A B : Matrix (Fin m) (Fin n) K) : Prop := Relation.ReflTransGen Move A B

theorem way_iff (A B : Matrix (Fin m) (Fin n) K) :
    Way A B ↔ ∃ (P : (Matrix (Fin m) (Fin m) K)ˣ) (Q : (Matrix (Fin n) (Fin n) K)ˣ),
      B = P.val * A * Q.val := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, 1, by simp⟩
    | tail _ s ih =>
      obtain ⟨P, Q, rfl⟩ := ih
      rcases s with s | s
      · obtain ⟨P', h⟩ := road_iff_rel.mp (.single s)
        exact ⟨P' * P, Q, by rw [← h]; simp [Matrix.mul_assoc]⟩
      · obtain ⟨P', h⟩ := road_iff_rel.mp (.single s)
        have h' := congrArg transpose h
        rw [transpose_mul, transpose_transpose, transpose_transpose] at h'
        have u : IsUnit P'.valᵀ := (isUnit_transpose _).mpr P'.isUnit
        exact ⟨P, Q * u.unit, by rw [← h']; simp [Matrix.mul_assoc]⟩
  · rintro ⟨P, Q, rfl⟩
    have h1 : Way A (P.val * A) := by
      have : Road A (P.val * A) := road_iff_rel.mpr ⟨P, rfl⟩
      generalize P.val * A = C at this
      induction this with
      | refl => exact .refl
      | tail _ s ih => exact ih.tail (.inl s)
    have h2 : Way (P.val * A) (P.val * A * Q.val) := by
      have u : IsUnit Q.valᵀ := (isUnit_transpose _).mpr Q.isUnit
      have : Road (P.val * A)ᵀ (P.val * A * Q.val)ᵀ :=
        road_iff_rel.mpr ⟨u.unit, by rw [IsUnit.unit_spec, transpose_mul (P.val * A)]⟩
      have key : ∀ C : Matrix (Fin n) (Fin m) K, Road (P.val * A)ᵀ C → Way (P.val * A) Cᵀ := by
        intro C h
        induction h with
        | refl => exact .refl
        | tail _ s ih => exact ih.tail (.inr s)
      exact key _ this
    exact h1.trans h2

/-- "`r` ones on the diagonal and nothing else." -/
def ones (K : Type*) [Field K] (m n r : ℕ) : Matrix (Fin m) (Fin n) K :=
  of fun i j => if i.val = j.val ∧ j.val < r then 1 else 0

/-- "*Two tables of the same size can be carried into each other by moves on rows and columns exactly
if they have the same rank.*" The moves are the products `P A Q` with invertible `P` and `Q`, and
"every table of rank `r` becomes the same one, `r` ones on the diagonal and nothing else." -/
theorem rank (A B : Matrix (Fin m) (Fin n) K) :
    (Way A B ↔ A.rank = B.rank) ∧
    ((∃ (P : (Matrix (Fin m) (Fin m) K)ˣ) (Q : (Matrix (Fin n) (Fin n) K)ˣ),
      B = P.val * A * Q.val) ↔ A.rank = B.rank) ∧
    Way A (ones K m n A.rank) := by
  have e : ∀ A B : Matrix (Fin m) (Fin n) K, (∃ (P : (Matrix (Fin m) (Fin m) K)ˣ)
      (Q : (Matrix (Fin n) (Fin n) K)ˣ), B = P.val * A * Q.val) ↔ A.rank = B.rank :=
    fun A B => by
      rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
      exact (Lessons.Rank.NormalForm.equivalence A B).1
  refine ⟨(way_iff A B).trans (e A B), e A B, (way_iff _ _).mpr ((e _ _).mpr ?_)⟩
  have h := (Lessons.Rank.NormalForm.realize K (Lessons.Rank.NormalForm.limits A)).symm
  unfold Lessons.Rank.NormalForm.dim at h
  rw [finrank_range_mulVecLin, finrank_range_mulVecLin] at h
  exact h

end Both
end Arche.Developments.Treatises.Planes4
