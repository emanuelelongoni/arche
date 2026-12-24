import Arche.Lessons.Varieties.Grassmannian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Vandermonde

/-! The twenty-seven lines on the surface `x₀³ + x₁³ + x₂³ + x₃³ = 0`. -/

namespace Arche.Lessons.Varieties.Lines

open MvPolynomial LinearAlgebra.Projectivization Arche.Lessons.Varieties.Shared
open Arche.Lessons.Varieties.Grassmannian (IsBasisMatrix isBasisMatrix_exists exists_minor minor)

variable {K : Type*} [Field K]

/-- The coefficients of the cube of the form `a s + b t`. -/
def cube (l : K × K) : Fin 4 → K := ![l.1 ^ 3, 3 * l.1 ^ 2 * l.2, 3 * l.1 * l.2 ^ 2, l.2 ^ 3]

/-- The determinant of two forms; it is `0` exactly for proportional forms. -/
def det2 (l m : K × K) : K := l.1 * m.2 - m.1 * l.2

theorem cube_smul (c : K) (l : K × K) : cube (c • l) = c ^ 3 • cube l := by
  ext i; fin_cases i <;> simp [cube] <;> ring

theorem cube_ne_zero {l : K × K} (h : l ≠ 0) : cube l ≠ 0 := by
  intro e
  have h0 := congrFun e 0
  have h3 := congrFun e 3
  simp [cube] at h0 h3
  exact h (Prod.ext h0 h3)

theorem proportional {l m : K × K} (hl : l ≠ 0) (h : det2 l m = 0) : ∃ c : K, m = c • l := by
  unfold det2 at h
  by_cases h1 : l.1 = 0
  · have h2 : l.2 ≠ 0 := fun h2 => hl (Prod.ext h1 h2)
    refine ⟨m.2 / l.2, Prod.ext ?_ ?_⟩
    · have : m.1 = 0 := by simpa [h1, h2] using h
      simp [this, h1]
    · simp [h2]
  · refine ⟨m.1 / l.1, Prod.ext ?_ ?_⟩
    · simp [h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination h

/-- Step 1 for four forms: the determinant is nine times the product of the differences. -/
theorem det_cubes (l : Fin 4 → K × K) :
    (Matrix.of fun i => cube (l i)).det =
      9 * ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, det2 (l i) (l j) := by
  have e : (Matrix.of fun i => cube (l i)) =
      Matrix.projVandermonde (fun i => (l i).2) (fun i => (l i).1) *
        Matrix.diagonal ![1, 3, 3, 1] := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.projVandermonde_apply]
    fin_cases j <;> simp [cube, Fin.rev] <;> ring
  rw [e, Matrix.det_mul, Matrix.det_projVandermonde, Matrix.det_diagonal, mul_comm]
  congr 1
  · simp [Fin.prod_univ_four]; norm_num
  · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      simp only [det2]; ring

/-- Forms can be added until there are four. -/
theorem add_forms [Infinite K] (d : ℕ) : ∀ r, r + d = 4 → ∀ l : Fin r → K × K, (∀ i, l i ≠ 0) →
    (∀ i j, i ≠ j → det2 (l i) (l j) ≠ 0) →
    ∃ (L : Fin 4 → K × K) (f : Fin r → Fin 4), Function.Injective f ∧ L ∘ f = l ∧
      ∀ i j, i ≠ j → det2 (L i) (L j) ≠ 0 := by
  classical
  induction d with
  | zero =>
    rintro r rfl l _ h
    exact ⟨l, id, Function.injective_id, rfl, h⟩
  | succ d ih =>
    intro r hr l h0 h
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => (l i).2 / (l i).1)
    have new : ∀ i, det2 (l i) (1, c) ≠ 0 := by
      intro i e
      simp only [det2, one_mul] at e
      by_cases h1 : (l i).1 = 0
      · exact h0 i (Prod.ext h1 (by simpa [h1] using e))
      · refine hc (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [div_eq_iff h1]; linear_combination -e
    have anti : ∀ l m : K × K, det2 l m = -det2 m l := fun l m => by simp only [det2]; ring
    obtain ⟨L, f, hf, e, hL⟩ := ih (r + 1) (by omega) (Fin.snoc l (1, c))
      (fun i => Fin.lastCases (by simp) (fun i => by simpa using h0 i) i) (by
        intro i j
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · intro _
          rw [Fin.snoc_last, Fin.snoc_castSucc, anti]
          exact neg_ne_zero.2 (new j)
        · intro _
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact new i
        · intro ne
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact h i j fun e => ne (by rw [e]))
    refine ⟨L, f ∘ Fin.castSucc, hf.comp (Fin.castSucc_injective _), ?_, hL⟩
    funext i
    have := congrFun e i.castSucc
    simpa using this

/-- Step 1. At most four forms, no two proportional, have independent cubes. -/
theorem independent [Infinite K] (h3 : (1 + 1 + 1 : K) ≠ 0) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ 4) (l : ι → K × K) (h0 : ∀ i, l i ≠ 0)
    (h : ∀ i j, i ≠ j → det2 (l i) (l j) ≠ 0) : LinearIndependent K fun i => cube (l i) := by
  let e := Fintype.equivFin ι
  obtain ⟨L, f, hf, eq, hL⟩ := add_forms (4 - Fintype.card ι) (Fintype.card ι) (by omega)
    (l ∘ e.symm) (fun i => h0 _) (fun i j ne => h _ _ fun e' => ne (e.symm.injective e'))
  have li : LinearIndependent K fun i => cube (L i) := by
    refine Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun i => cube (L i)) ?_
    rw [det_cubes]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ =>
      Finset.prod_ne_zero_iff.2 fun j hj => hL i j (Finset.mem_Ioi.1 hj).ne)
    have : (9 : K) = (1 + 1 + 1) * (1 + 1 + 1) := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have := li.comp (f ∘ e) (hf.comp e.injective)
  convert this using 2 with i
  have := congrFun eq (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at this ⊢
  rw [this]

/-- Step 2. If the cubes have the sum `0`, the sum in each class of proportional forms is `0`. -/
theorem class_sum [Infinite K] [DecidableEq K] (h3 : (1 + 1 + 1 : K) ≠ 0) (l : Fin 4 → K × K)
    (h : ∑ i, cube (l i) = 0) (i : Fin 4) (hi : l i ≠ 0) :
    ∑ j with l j ≠ 0 ∧ det2 (l i) (l j) = 0, cube (l j) = 0 := by
  classical
  let N := {j : Fin 4 // l j ≠ 0}
  let S : Setoid N :=
    { r := fun a b => det2 (l a) (l b) = 0
      iseqv := by
        refine ⟨fun a => by simp only [det2]; ring, fun {a b} e => ?_, fun {a b c} e f => ?_⟩
        · simp only [det2] at e ⊢; linear_combination -e
        · obtain ⟨x, hx⟩ := proportional a.2 e
          obtain ⟨y, hy⟩ := proportional b.2 f
          rw [hy, hx]; simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
  let rep : Quotient S → K × K := fun q => l q.out
  have li := independent h3 (ι := Quotient S)
    ((Fintype.card_quotient_le S).trans ((Fintype.card_subtype_le _).trans (by simp)))
    rep (fun q => q.out.2) (fun q q' ne e => ne (by
      have : S.r q.out q'.out := e
      rw [← q.out_eq, ← q'.out_eq]; exact Quotient.sound this))
  -- the sum of the cubes in a class is a multiple of one cube
  have mult : ∀ q : Quotient S, ∃ c : K,
      ∑ j : N with (Quotient.mk S j) = q, cube (l j) = c • cube (rep q) := by
    intro q
    have : ∀ j : N, ∃ c : K, Quotient.mk S j = q → cube (l j) = c • cube (rep q) := by
      intro j
      by_cases e : Quotient.mk S j = q
      · have : S.r q.out j := Quotient.exact (q.out_eq.trans e.symm)
        obtain ⟨c, hc⟩ := proportional q.out.2 this
        exact ⟨c ^ 3, fun _ => by rw [hc, cube_smul]⟩
      · exact ⟨0, fun e' => absurd e' e⟩
    choose c hc using this
    refine ⟨∑ j : N with (Quotient.mk S j) = q, c j, ?_⟩
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => hc j (Finset.mem_filter.1 hj).2
  choose c hc using mult
  have total : ∑ q, c q • cube (rep q) = 0 := by
    simp_rw [← hc]
    rw [Finset.sum_fiberwise, ← h]
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => l j ≠ 0) (by simp) fun j => cube (l j)]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have : l j = 0 := by simpa using hj
    rw [this]; ext i; fin_cases i <;> simp [cube]
  have zero := Fintype.linearIndependent_iff.1 li c total (Quotient.mk S ⟨i, hi⟩)
  have := hc (Quotient.mk S ⟨i, hi⟩)
  rw [zero, zero_smul] at this
  rw [← this]
  symm
  refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
  · intro j hj
    have : S.r j ⟨i, hi⟩ := Quotient.exact (Finset.mem_filter.1 hj).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2, S.symm this⟩
  · exact fun a _ b _ e => Subtype.ext e
  · intro j hj
    obtain ⟨-, h0, e⟩ := Finset.mem_filter.1 hj
    refine ⟨⟨j, h0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Quotient.sound ?_⟩, rfl⟩
    exact S.symm (show S.r ⟨i, hi⟩ ⟨j, h0⟩ from e)
  · exact fun _ _ => rfl

/-- Step 2. The forms fall into two pairs. -/
theorem pairs [Infinite K] (h3 : (1 + 1 + 1 : K) ≠ 0) (l : Fin 4 → K × K)
    (h : ∑ i, cube (l i) = 0) {i k : Fin 4} (hik : det2 (l i) (l k) ≠ 0) :
    ∃ j m : Fin 4, i ≠ j ∧ k ≠ m ∧ i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧
      (∃ c : K, c ^ 3 = -1 ∧ l i = c • l j) ∧ (∃ c : K, c ^ 3 = -1 ∧ l k = c • l m) := by
  classical
  have ni : l i ≠ 0 := fun e => hik (by simp [det2, e])
  have nk : l k ≠ 0 := fun e => hik (by simp [det2, e])
  -- each class has at least two elements
  have partner : ∀ a, l a ≠ 0 → ∃ b, a ≠ b ∧ l b ≠ 0 ∧ det2 (l a) (l b) = 0 := by
    intro a ha
    by_contra! hn
    have : (Finset.univ.filter fun j => l j ≠ 0 ∧ det2 (l a) (l j) = 0) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1⟩; by_contra ne; exact hn b (Ne.symm ne) h0 h1
      · rintro rfl; exact ⟨ha, by simp only [det2]; ring⟩
    have s := class_sum h3 l h a ha
    rw [this, Finset.sum_singleton] at s
    exact cube_ne_zero ha s
  obtain ⟨j, ij, nj, dj⟩ := partner i ni
  obtain ⟨m, km, nm, dm⟩ := partner k nk
  obtain ⟨x, hx⟩ := proportional ni dj
  obtain ⟨y, hy⟩ := proportional nk dm
  have x0 : x ≠ 0 := fun e => nj (by rw [hx, e, zero_smul])
  have y0 : y ≠ 0 := fun e => nm (by rw [hy, e, zero_smul])
  have dik' : (l i).1 * (l k).2 - (l k).1 * (l i).2 ≠ 0 := hik
  have djk : det2 (l j) (l k) ≠ 0 := by
    have : det2 (l j) (l k) = x * det2 (l i) (l k) := by rw [hx]; simp [det2]; ring
    rw [this]; exact mul_ne_zero x0 hik
  have dim : det2 (l i) (l m) ≠ 0 := by
    have : det2 (l i) (l m) = y * det2 (l i) (l k) := by rw [hy]; simp [det2]; ring
    rw [this]; exact mul_ne_zero y0 hik
  have djm : det2 (l j) (l m) ≠ 0 := by
    have : det2 (l j) (l m) = y * det2 (l j) (l k) := by rw [hy]; simp [det2]; ring
    rw [this]; exact mul_ne_zero y0 djk
  have self : ∀ a : K × K, det2 a a = 0 := fun a => by simp only [det2]; ring
  have ik : i ≠ k := fun e => hik (by rw [e, self])
  have im : i ≠ m := fun e => dim (by rw [e, self])
  have jk : j ≠ k := fun e => djk (by rw [e, self])
  have jm : j ≠ m := fun e => djm (by rw [e, self])
  have all : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = m := by
    clear * - ij km ik im jk jm
    revert i j k m; decide
  -- the sum of the two cubes in a class is zero
  have two : ∀ a b, a ≠ b → l a ≠ 0 → l b ≠ 0 → (∀ e, det2 (l a) (l e) = 0 → e = a ∨ e = b) →
      det2 (l a) (l b) = 0 → ∃ c : K, c ^ 3 = -1 ∧ l a = c • l b := by
    intro a b ab ha hb only d
    have : (Finset.univ.filter fun j => l j ≠ 0 ∧ det2 (l a) (l j) = 0) = {a, b} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.mem_insert]
      constructor
      · rintro ⟨-, h1⟩; exact only e h1
      · rintro (rfl | rfl)
        · exact ⟨ha, self _⟩
        · exact ⟨hb, d⟩
    have s := class_sum h3 l h a ha
    rw [this, Finset.sum_pair ab] at s
    obtain ⟨c, hc⟩ := proportional hb (show det2 (l b) (l a) = 0 by
      simp only [det2] at d ⊢; linear_combination -d)
    refine ⟨c, ?_, hc⟩
    have s' : (c ^ 3 + 1) • cube (l b) = 0 := by
      rw [add_smul, one_smul, ← cube_smul, ← hc]; exact s
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 s').resolve_right (cube_ne_zero hb))
  refine ⟨j, m, ij, km, ik, im, jk, jm, two i j ij ni nj ?_ dj, two k m km nk nm ?_ dm⟩
  · intro e he
    rcases all e with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd he hik
    · exact absurd he dim
  · intro e he
    have sym : ∀ a b : K × K, det2 a b = 0 → det2 b a = 0 := fun a b h => by
      simp only [det2] at h ⊢; linear_combination -h
    rcases all e with rfl | rfl | rfl | rfl
    · exact absurd (sym _ _ he) hik
    · exact absurd (sym _ _ he) djk
    · exact .inl rfl
    · exact .inr rfl

/-- The line `x_i = -ω x_j`, `x_k = -ω' x_l`. -/
def line (i j k l : Fin 4) (ω ω' : K) : Submodule K (Fin 4 → K) where
  carrier := {x | x i = -ω * x j ∧ x k = -ω' * x l}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp only [Pi.add_apply, h1, h3]; ring, by simp only [Pi.add_apply, h2, h4]; ring⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, h1]; ring,
      by simp only [Pi.smul_apply, smul_eq_mul, h2]; ring⟩

/-- `{i, j}, {k, l}` is a division of `{0, 1, 2, 3}` into two pairs with `i < j`, `k < l`. -/
abbrev Division (i j k l : Fin 4) : Prop :=
  i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

theorem Division.all {i j k l : Fin 4} (h : Division i j k l) :
    ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l := by revert i j k l; decide

/-- The point of the line with given `x_j` and `x_l`. -/
theorem Division.point {i j k l : Fin 4} (h : Division i j k l) (ω ω' a b : K) :
    ∃ x ∈ line i j k l ω ω', x i = -ω * a ∧ x j = a ∧ x k = -ω' * b ∧ x l = b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun m => if m = i then -ω * a else if m = j then a else if m = k then -ω' * b else b,
    ?_⟩
  have : ∀ P Q R S : Prop, P → Q → R → S → P ∧ Q ∧ R ∧ S := fun _ _ _ _ a b c d => ⟨a, b, c, d⟩
  simp [line, h1.ne', h2.ne', h3.symm, h4.symm, h5.symm, h6.symm]

theorem finrank_line {i j k l : Fin 4} (h : Division i j k l) (ω ω' : K) :
    Module.finrank K (line i j k l ω ω') = 2 := by
  let f : line i j k l ω ω' →ₗ[K] K × K :=
    ((LinearMap.proj j).prod (LinearMap.proj l)).comp (line i j k l ω ω').subtype
  have hf : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx1, hx2⟩ e
      have e1 : x j = 0 := congrArg Prod.fst e
      have e2 : x l = 0 := congrArg Prod.snd e
      refine Subtype.ext (funext fun a => ?_)
      rcases h.all a with rfl | rfl | rfl | rfl
      · simpa [e1] using hx1
      · exact e1
      · simpa [e2] using hx2
      · exact e2
    · rintro ⟨a, b⟩
      obtain ⟨x, hx, -, h1, -, h2⟩ := h.point ω ω' a b
      exact ⟨⟨x, hx⟩, Prod.ext h1 h2⟩
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The equation of the surface. -/
noncomputable def cubic : MvPolynomial (Fin 4) K := X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + X 3 ^ 3

theorem cubic_homogeneous : (cubic (K := K)).IsHomogeneous 3 := by
  have h : ∀ i : Fin 4, (X i ^ 3 : MvPolynomial (Fin 4) K).IsHomogeneous 3 := fun i => by
    simpa using (isHomogeneous_X K i).pow 3
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

/-- The lines of `ℙ³` that lie on the surface: two-dimensional subspaces, all of whose points are
zeros of the cubic. -/
def linesOnSurface (K : Type*) [Field K] : Set (Submodule K (Fin 4 → K)) :=
  {U | Module.finrank K U = 2 ∧ ∀ P : ℙ K (Fin 4 → K), P.submodule ≤ U → P ∈ projZeros {cubic}}

theorem mem_linesOnSurface {U : Submodule K (Fin 4 → K)} :
    U ∈ linesOnSurface K ↔ Module.finrank K U = 2 ∧ ∀ x ∈ U, ∑ i, x i ^ 3 = 0 := by
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h P hP => ?_⟩
  · by_cases x0 : x = 0
    · simp [x0]
    · have := h (Projectivization.mk K x x0) (by
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hx) cubic rfl
      rw [zeroAt_mk cubic_homogeneous] at this
      simpa [cubic, Fin.sum_univ_four] using this
  · rintro f rfl
    have := h P.rep (hP (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _))
    simpa [ZeroAt, cubic, Fin.sum_univ_four] using this

/-- The lines of the theorem lie on the surface. -/
theorem line_mem {i j k l : Fin 4} (h : Division i j k l) {ω ω' : K} (hω : ω ^ 3 = 1)
    (hω' : ω' ^ 3 = 1) : line i j k l ω ω' ∈ linesOnSurface K := by
  refine mem_linesOnSurface.2 ⟨finrank_line h ω ω', ?_⟩
  rintro x ⟨h1, h2⟩
  have : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    ext a; simpa using h.all a
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  rw [this, Finset.sum_insert (by simp [a1.ne, a3, a4]), Finset.sum_insert (by simp [a5, a6]),
    Finset.sum_insert (by simp [a2.ne]), Finset.sum_singleton, h1, h2]
  linear_combination -(x j ^ 3) * hω - x l ^ 3 * hω'

/-- A cubic form in two variables with only zeros is zero. -/
theorem coefficients [Infinite K] (l : Fin 4 → K × K)
    (h : ∀ s t : K, ∑ i, (s * (l i).1 + t * (l i).2) ^ 3 = 0) : ∑ i, cube (l i) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ i, cube (l i) := ⟨_, rfl⟩
  have ev : ∀ s t, c 0 * s ^ 3 + c 1 * s ^ 2 * t + c 2 * s * t ^ 2 + c 3 * t ^ 3 = 0 := by
    intro s t
    rw [← h s t]
    simp only [hc, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [cube]; ring
  have pol : (Polynomial.C (c 0) * Polynomial.X ^ 3 + Polynomial.C (c 1) * Polynomial.X ^ 2 +
      Polynomial.C (c 2) * Polynomial.X + Polynomial.C (c 3) : Polynomial K) = 0 := by
    refine Polynomial.funext fun s => ?_
    have := ev s 1
    simpa using this
  rw [← hc]
  ext i
  have e : ∀ n : ℕ, _ = (0 : Polynomial K).coeff n := fun n => congrArg (fun p => p.coeff n) pol
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [Polynomial.coeff_X, Polynomial.coeff_C] at e0 e1 e2 e3
  fin_cases i <;> assumption

/-- Step 3. Each line on the surface is one of those in the theorem. -/
theorem exhaust [Infinite K] (h3 : (1 + 1 + 1 : K) ≠ 0) {U : Submodule K (Fin 4 → K)}
    (hU : U ∈ linesOnSurface K) :
    ∃ i j k l, Division i j k l ∧ ∃ ω ω' : K, ω ^ 3 = 1 ∧ ω' ^ 3 = 1 ∧ U = line i j k l ω ω' := by
  obtain ⟨dimU, hU⟩ := mem_linesOnSurface.1 hU
  obtain ⟨A, hA⟩ := isBasisMatrix_exists dimU
  let f : Fin 4 → K × K := fun i => (A 0 i, A 1 i)
  have sum0 : ∑ i, cube (f i) = 0 := coefficients f fun s t => by
    have mem : s • A 0 + t • A 1 ∈ U := by
      rw [← hA.2]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    simpa [f] using hU _ mem
  -- the forms span a space of dimension two
  obtain ⟨J, hJ⟩ := exists_minor hA.1
  have d : det2 (f (J 0)) (f (J 1)) ≠ 0 := by
    rw [minor, Matrix.det_fin_two] at hJ
    intro e; apply hJ
    simp only [det2, f] at e
    simp only [Matrix.submatrix_apply, id]; linear_combination e
  obtain ⟨j, m, ij, km, ik, im, jk, jm, ⟨c, hc, ec⟩, ⟨c', hc', ec'⟩⟩ := pairs h3 f sum0 d
  -- the smaller index of a pair comes first
  have order : ∀ a b : Fin 4, a ≠ b → (∃ c : K, c ^ 3 = -1 ∧ f a = c • f b) →
      ∃ a' b', a' < b' ∧ (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧
        ∃ ω : K, ω ^ 3 = 1 ∧ f a' = -ω • f b' := by
    rintro a b ab ⟨c, hc, e⟩
    rcases lt_or_gt_of_ne ab with lt | lt
    · exact ⟨a, b, lt, .inl ⟨rfl, rfl⟩, -c, by linear_combination -hc, by rw [neg_neg, e]⟩
    · have c0 : c ≠ 0 := by rintro rfl; simp at hc
      refine ⟨b, a, lt, .inr ⟨rfl, rfl⟩, -c⁻¹, ?_, ?_⟩
      · have : (c⁻¹) ^ 3 = -1 := by rw [inv_pow, hc, inv_neg, inv_one]
        linear_combination -this
      · rw [neg_neg, e, smul_smul, inv_mul_cancel₀ c0, one_smul]
  obtain ⟨a, b, ab, pab, ω, hω, eω⟩ := order _ _ ij ⟨c, hc, ec⟩
  obtain ⟨a', b', ab', pab', ω', hω', eω'⟩ := order _ _ km ⟨c', hc', ec'⟩
  have dv : Division a b a' b' := by
    refine ⟨ab, ab', ?_⟩
    rcases pab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption
  refine ⟨a, b, a', b', dv, ω, ω', hω, hω', ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ (dimU.trans (finrank_line dv ω ω').symm)
  rw [← hA.2, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  have e1 := congrArg Prod.fst eω; have e2 := congrArg Prod.snd eω
  have e3 := congrArg Prod.fst eω'; have e4 := congrArg Prod.snd eω'
  fin_cases r
  · exact ⟨by simpa [f] using e1, by simpa [f] using e3⟩
  · exact ⟨by simpa [f] using e2, by simpa [f] using e4⟩

/-- `x³ - 1` has three different zeros. -/
theorem card_roots [IsAlgClosed K] (h3 : (1 + 1 + 1 : K) ≠ 0) :
    Nat.card {ω : K // ω ^ 3 = 1} = 3 := by
  have sep : (Polynomial.X ^ 3 - 1 : Polynomial K).Separable :=
    Polynomial.X_pow_sub_one_separable_iff.2 (by push_cast; norm_num at h3 ⊢; exact h3)
  have c := Polynomial.card_rootSet_eq_natDegree (K := K) sep (IsAlgClosed.splits _)
  have d : (Polynomial.X ^ 3 - 1 : Polynomial K).natDegree = 3 := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (1 : K))
  rw [d, ← Nat.card_eq_fintype_card] at c
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun ω => ?_)).trans c
  rw [Polynomial.mem_rootSet]
  simp [sub_eq_zero, sep.ne_zero]

/-- The three divisions. -/
def divisions : Fin 3 → Fin 4 × Fin 4 × Fin 4 × Fin 4 := ![(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]

/-- The line with the number `d` of the division and two roots of unity. -/
def family (p : Fin 3 × {ω : K // ω ^ 3 = 1} × {ω : K // ω ^ 3 = 1}) : Submodule K (Fin 4 → K) :=
  line (divisions p.1).1 (divisions p.1).2.1 (divisions p.1).2.2.1 (divisions p.1).2.2.2
    p.2.1 p.2.2

theorem isDivision (d : Fin 3) : Division (divisions d).1 (divisions d).2.1 (divisions d).2.2.1
    (divisions d).2.2.2 := by revert d; decide

/-- Different choices give different lines. -/
theorem family_injective : Function.Injective (family (K := K)) := by
  rintro ⟨d, ω, ω'⟩ ⟨e, η, η'⟩ h
  have nz : ∀ ω : {ω : K // ω ^ 3 = 1}, (ω : K) ≠ 0 := by
    rintro ⟨ω, h⟩ rfl; simp at h
  -- the division is read off from the point with `x_j = 1`, `x_l = 0`
  obtain rfl : d = e := by
    obtain ⟨x, hx, h1, h2, h3, h4⟩ := (isDivision d).point (ω : K) (ω' : K) 1 0
    have hx' : x ∈ family (e, η, η') := by rw [← h]; exact hx
    obtain ⟨g1, g2⟩ := hx'
    have := nz ω; have := nz η; have := nz η'
    fin_cases d <;> fin_cases e <;> simp_all [divisions]
  have r1 : (ω : K) = η := by
    obtain ⟨x, hx, h1, h2, h3, h4⟩ := (isDivision d).point (ω : K) (ω' : K) 1 0
    have hx' : x ∈ family (d, η, η') := by rw [← h]; exact hx
    have g := hx'.1
    simp only [h1, h2] at g
    simpa using g
  have r2 : (ω' : K) = η' := by
    obtain ⟨x, hx, h1, h2, h3, h4⟩ := (isDivision d).point (ω : K) (ω' : K) 0 1
    have hx' : x ∈ family (d, η, η') := by rw [← h]; exact hx
    have g := hx'.2
    simp only [h3, h4] at g
    simpa using g
  rw [Subtype.ext r1, Subtype.ext r2]

/-- geo.varieties.lines.proof. The lines on the surface are those of the theorem, and there are
exactly `27` of them. -/
theorem twentySeven [IsAlgClosed K] (h3 : (1 + 1 + 1 : K) ≠ 0) :
    (linesOnSurface K).ncard = 27 ∧
    linesOnSurface K = {U | ∃ i j k l, Division i j k l ∧ ∃ ω ω' : K, ω ^ 3 = 1 ∧ ω' ^ 3 = 1 ∧
      U = line i j k l ω ω'} := by
  have eq : linesOnSurface K = {U | ∃ i j k l, Division i j k l ∧ ∃ ω ω' : K, ω ^ 3 = 1 ∧
      ω' ^ 3 = 1 ∧ U = line i j k l ω ω'} := by
    ext U
    constructor
    · exact exhaust h3
    · rintro ⟨i, j, k, l, d, ω, ω', h, h', rfl⟩
      exact line_mem d h h'
  refine ⟨?_, eq⟩
  have range : linesOnSurface K = Set.range (family (K := K)) := by
    rw [eq]
    ext U
    constructor
    · rintro ⟨i, j, k, l, d, ω, ω', h, h', rfl⟩
      have : ∃ n, divisions n = (i, j, k, l) ∨ divisions n = (k, l, i, j) := by
        clear * - d; revert i j k l; decide
      obtain ⟨n, e | e⟩ := this
      · exact ⟨(n, ⟨ω, h⟩, ⟨ω', h'⟩), by simp only [family, e]⟩
      · refine ⟨(n, ⟨ω', h'⟩, ⟨ω, h⟩), ?_⟩
        simp only [family, e]
        ext x; exact and_comm
    · rintro ⟨⟨n, ω, ω'⟩, rfl⟩
      exact ⟨_, _, _, _, isDivision n, ω, ω', ω.2, ω'.2, rfl⟩
  rw [range, ← Nat.card_coe_set_eq, Nat.card_range_of_injective family_injective, Nat.card_prod,
    Nat.card_prod, card_roots h3, Nat.card_eq_fintype_card, Fintype.card_fin]

end Arche.Lessons.Varieties.Lines
