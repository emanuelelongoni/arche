import Arche.Lessons.Symmetric.Branching

/-!
# The elements of Jucys and Murphy

Certificate of `grp.symmetric.jucys-murphy.proof`. Labels run from `0`, so the element `X K j` for
`j : Fin n` belongs to the number `j + 1`.
-/
namespace Arche.Lessons.Symmetric.JucysMurphy
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational Arche.Lessons.Symmetric.Restriction
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Classification Arche.Lessons.Symmetric.Branching Finset Module Equiv
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape Tab Inc AddRow sz f strictRow addFacts
  sizeChain nextUnique tabExt)
open Representation (IsIrreducible IntertwiningMap asAlgebraHom)
open scoped MonoidAlgebra
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n k : ℕ}

/-! ### Contents -/

/-- The content of a box. -/
def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

/-- The sum of the contents of all boxes. -/
def total (a : Y) : ℤ := ∑ c ∈ a.cells, content c

/-- The content of the box of the label `x`. -/
def boxContent (t : Submodule.Numbering n) (x : Fin n) : ℤ := content (cell t x)

lemma total_fills {t : Submodule.Numbering n} {a : Shape n} (h : Fills t a) :
    total a.val = ∑ x, boxContent t x := by
  symm
  refine sum_bij (fun x _ => cell t x) (fun x _ => ?_) (fun x _ y _ e => cell_inj t e) ?_
    fun _ _ => rfl
  · exact (YoungDiagram.mem_cells _).mpr ((h _).mpr ⟨x, rfl⟩)
  · intro c hc
    obtain ⟨x, hx⟩ := (h c).mp ((YoungDiagram.mem_cells _).mp hc)
    exact ⟨x, mem_univ _, hx⟩

lemma total_step {a b : Y} {i : ℕ} (h : AddRow a b i) :
    total b = content (i, a.rowLen i) + total a := by
  unfold total
  rw [show b.cells = _ from h, sum_insert]
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  exact lt_irrefl _

/-! ### Transpositions -/

/-- The transpositions are the exchanges of `i < j`. -/
lemma sum_swaps {A : Type} [AddCommMonoid A] (g : G n → A) :
    ∑ τ ∈ univ.filter Perm.IsSwap, g τ = ∑ j, ∑ i ∈ Iio j, g (swap i j) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => swap p.2 p.1) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨j, i⟩ h
    have l : i < j := by simpa using h
    exact mem_filter.mpr ⟨mem_univ _, i, j, l.ne, rfl⟩
  · rintro ⟨j, i⟩ h ⟨j', i'⟩ h' e
    have l : i < j := by simpa using h
    have l' : i' < j' := by simpa using h'
    change swap i j = swap i' j' at e
    have moved (x : Fin n) : x = i ∨ x = j ↔ x = i' ∨ x = j' := by
      constructor
      · intro hx
        by_contra! no
        have h1 := congrArg (fun q : G n => q x) e
        simp only [swap_apply_of_ne_of_ne no.1 no.2] at h1
        rcases hx with rfl | rfl
        · rw [swap_apply_left] at h1; exact l.ne' h1
        · rw [swap_apply_right] at h1; exact l.ne h1
      · intro hx
        by_contra! no
        have h1 := congrArg (fun q : G n => q x) e
        simp only [swap_apply_of_ne_of_ne no.1 no.2] at h1
        rcases hx with rfl | rfl
        · rw [swap_apply_left] at h1; exact l'.ne h1
        · rw [swap_apply_right] at h1; exact l'.ne' h1
    have a1 := (moved i).mp (Or.inl rfl)
    have a2 := (moved j).mp (Or.inr rfl)
    have : i = i' ∧ j = j' := by
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
      · exact absurd l (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
      · exact absurd l l'.not_gt
      · exact absurd l (lt_irrefl _)
    rw [this.1, this.2]
  · intro τ hτ
    obtain ⟨x, y, ne, rfl⟩ := (mem_filter.mp hτ).2
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨⟨y, x⟩, by simpa using l, rfl⟩
    · exact ⟨⟨x, y⟩, by simpa using l, swap_comm _ _⟩

variable (K : Type) [Field K]

/-- A transposition of two labels in different rows and columns gives no tabloid of `e_t`. -/
lemma missing (t : Submodule.Numbering n) {i j : Fin n} (hr : t.row i ≠ t.row j)
    (hc : t.col i ≠ t.col j) (p : G n) (hp : p ∈ C t) :
    relabel (swap i j) t.row ≠ relabel p t.row := by
  intro eq
  have row : t.row (swap i j (p i)) = t.row i := by
    simpa [relabel] using congrFun eq (p i)
  have col := colMem.mp hp i
  have nj : p i ≠ j := fun e => hc (col.symm.trans (congrArg t.col e))
  by_cases ni : p i = i
  · rw [ni, swap_apply_left] at row
    exact hr row.symm
  rw [swap_apply_of_ne_of_ne ni nj] at row
  exact ni (t.unique _ _ row col)

/-- The coefficient of `τ{t}` in `e_t` for a transposition `τ`. -/
lemma coefficient (t : Submodule.Numbering n) {i j : Fin n} (ne : i ≠ j) :
    poly K t (relabel (swap i j) t.row) =
      (((if t.row i = t.row j then 1 else 0) - (if t.col i = t.col j then 1 else 0) : ℤ) : K) := by
  by_cases hr : t.row i = t.row j
  · have hc : t.col i ≠ t.col j := fun h => ne (t.unique _ _ hr h)
    have eq : relabel (swap i j) t.row = t.row := by
      funext x
      simpa [relabel] using swapFix t.row hr x
    rw [eq, poly_self]
    simp [hr, hc]
  by_cases hc : t.col i = t.col j
  · rw [poly_apply K t (colMem.mpr (swapFix t.col hc))]
    simp [hr, hc, ε, Perm.sign_swap ne]
  · rw [poly, alt, sum_apply, sum_eq_zero fun p hp =>
      Finsupp.single_eq_of_ne (missing t hr hc p hp)]
    simp [hr, hc]

/-- In a standard tableau the number of smaller labels in the row of `x` is the column of `x`. -/
lemma row_pairs {t : Submodule.Numbering n} (h : Std t) (x : Fin n) :
    #{y ∈ Iio x | t.row y = t.row x} = t.col x := by
  rw [← card_range (t.col x)]
  refine card_bij (fun y _ => t.col y) ?_ ?_ ?_
  · intro y hy
    obtain ⟨l, e⟩ := mem_filter.mp hy
    rw [mem_range]
    by_contra! g
    exact (mem_Iio.mp l).not_ge (std_mono h e.ge g)
  · intro y hy z hz g
    exact t.unique y z ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) g
  · intro j hj
    obtain ⟨y, e, g⟩ := t.down x _ j le_rfl (mem_range.mp hj).le
    exact ⟨y, mem_filter.mpr ⟨mem_Iio.mpr (h.1 y x e (by rw [g]; exact mem_range.mp hj)), e⟩, g⟩

lemma col_pairs {t : Submodule.Numbering n} (h : Std t) (x : Fin n) :
    #{y ∈ Iio x | t.col y = t.col x} = t.row x := by
  rw [← card_range (t.row x)]
  refine card_bij (fun y _ => t.row y) ?_ ?_ ?_
  · intro y hy
    obtain ⟨l, e⟩ := mem_filter.mp hy
    rw [mem_range]
    by_contra! g
    exact (mem_Iio.mp l).not_ge (std_mono h g e.ge)
  · intro y hy z hz g
    exact t.unique y z g ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  · intro j hj
    obtain ⟨y, e, g⟩ := t.down x j _ (mem_range.mp hj).le le_rfl
    exact ⟨y, mem_filter.mpr ⟨mem_Iio.mpr (h.2 y x g (by rw [e]; exact mem_range.mp hj)), g⟩, e⟩

/-- The pairs in rows minus the pairs in columns give the sum of the contents. -/
lemma count_pairs {t : Submodule.Numbering n} (h : Std t) (x : Fin n) :
    ∑ i ∈ Iio x, ((if t.row i = t.row x then 1 else 0) - (if t.col i = t.col x then 1 else 0) : ℤ) =
      boxContent t x := by
  rw [sum_sub_distrib, sum_boole, sum_boole, row_pairs h, col_pairs h]
  rfl

/-! ### Step 1 -/

lemma stdTab_ex (a : Shape n) : Nonempty (StdTab a) := by
  have := nontrivial_Sp ℚ a
  have h : 0 < finrank ℚ (Sp ℚ a) := finrank_pos
  rw [dim, ← card_std] at h
  exact Fintype.card_pos_iff.mp h

variable [CharZero K]

/-- The sum of all transpositions as a map of `S^a`. -/
def Z (a : Shape n) : Sp K a →ₗ[K] Sp K a := ∑ τ ∈ univ.filter Perm.IsSwap, srep K a τ

/-- `grp.symmetric.jucys-murphy.proof`, step 1. -/
theorem part_a (a : Shape n) (x : Sp K a) : Z K a x = (total a.val : K) • x := by
  have comm (p : G n) (x : Sp K a) : Z K a (srep K a p x) = srep K a p (Z K a x) := by
    simp only [Z, LinearMap.sum_apply, map_sum]
    refine sum_bij' (fun τ _ => p⁻¹ * τ * p) (fun τ _ => p * τ * p⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      obtain ⟨i, j, ne, rfl⟩ := (mem_filter.mp hτ).2
      exact ⟨p⁻¹ i, p⁻¹ j, fun e => ne (p⁻¹.injective e), by
        have := swap_apply_apply p⁻¹ i j
        rw [this, inv_inv]⟩
    · intro τ hτ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      obtain ⟨i, j, ne, rfl⟩ := (mem_filter.mp hτ).2
      exact ⟨p i, p j, fun e => ne (p.injective e), (swap_apply_apply p i j).symm⟩
    · intro τ _; group
    · intro τ _; group
    · intro τ _
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      group
  obtain ⟨c, hc⟩ := scalar K a ⟨Z K a, fun p => LinearMap.ext fun x => comm p x⟩
  have hc : ∀ x, Z K a x = c • x := hc
  obtain ⟨t⟩ := stdTab_ex a
  -- the coefficient of `{t}` in `z e_t`
  have eq := congrArg (fun x => inc K a x t.val.row) (hc (pt K t.property.1))
  simp only [map_smul, inc_pt, smul_apply, poly_self, smul_eq_mul, mul_one] at eq
  have c_eq : c = (total a.val : K) := by
    rw [← eq, Z, LinearMap.sum_apply, map_sum, sum_apply, sum_swaps, total_fills t.property.1]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [← count_pairs t.property.2, Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [inc_srep, atRow, swap_inv, inc_pt]
    exact coefficient K t.val (mem_Iio.mp hi).ne
  rw [hc, c_eq]

/-! ### Step 2 -/

/-- The element `X_{j+1}`, the sum of the transpositions `(i, j)` with `i < j`. -/
def X (j : Fin n) : K[G n] := ∑ i ∈ Iio j, MonoidAlgebra.of K (G n) (swap i j)

lemma emb_swap (h : k ≤ n) (i j : Fin k) :
    emb h (swap i j) = swap (Fin.castLE h i) (Fin.castLE h j) := by
  apply Equiv.ext
  intro x
  by_cases hx : x.val < k
  · have ex : x = Fin.castLE h ⟨x.val, hx⟩ := rfl
    rw [ex, emb_low]
    exact ((Fin.castLE_injective h).swap_apply i j _).symm
  · rw [emb_high h _ x (not_lt.mp hx), swap_apply_of_ne_of_ne]
    · rintro rfl; exact hx i.isLt
    · rintro rfl; exact hx j.isLt

section
variable {W : Type} [AddCommGroup W] [Module K W] (σ : Representation K (G n) W)

lemma X_apply (j : Fin n) (x : W) :
    asAlgebraHom σ (X K j) x = ∑ i ∈ Iio j, σ (swap i j) x := by
  simp [X, LinearMap.sum_apply]

/-- On the part that belongs to `μ` the sum of the transpositions of `S_k` is the number of (a). -/
lemma on_part (h : k ≤ n) (μ : Shape k) {x : W} (hx : x ∈ low K σ h μ) :
    ∑ τ ∈ univ.filter (Perm.IsSwap (α := Fin k)), σ (emb h τ) x = (total μ.val : K) • x := by
  refine isoPart_ind K (P := fun x => ∑ τ ∈ univ.filter (Perm.IsSwap (α := Fin k)),
    σ (emb h τ) x = (total μ.val : K) • x) (by simp) ?_ ?_ hx
  · intro x y hx hy
    simp only [map_add, sum_add_distrib, hx, hy, smul_add]
  · intro g x
    have e (τ : G k) : σ (emb h τ) (g x) = g (srep K μ τ x) :=
      (IntertwiningMap.isIntertwining _ _ g τ x).symm
    have := congrArg g (part_a K μ x)
    rw [Z, LinearMap.sum_apply, map_sum, map_smul] at this
    simp only [e]
    exact this

/-- The sum of the transpositions of `S_k` in terms of the `X`. -/
lemma stage_sum (h : k ≤ n) (x : W) :
    ∑ τ ∈ univ.filter (Perm.IsSwap (α := Fin k)), σ (emb h τ) x =
      ∑ j : Fin k, asAlgebraHom σ (X K (Fin.castLE h j)) x := by
  rw [sum_swaps]
  refine sum_congr rfl fun j _ => ?_
  rw [X_apply]
  refine sum_bij (fun i _ => Fin.castLE h i) (fun i hi => ?_) (fun i _ j _ e =>
    Fin.castLE_injective h e) (fun i hi => ?_) fun i _ => by rw [emb_swap]
  · have l : i.val < j.val := Fin.lt_def.mp (mem_Iio.mp hi)
    exact mem_Iio.mpr l
  · have l : i.val < j.val := Fin.lt_def.mp (mem_Iio.mp hi)
    exact ⟨⟨i.val, l.trans j.isLt⟩, mem_Iio.mpr l, rfl⟩
end

/-- `grp.symmetric.jucys-murphy.proof`, step 2, in terms of the shapes. -/
theorem part_b {d : Shape n} (T : Tab d) (j : Fin n) {x : Sp K d} (hx : x ∈ line K T) :
    asAlgebraHom (srep K d) (X K j) x =
      ((total (T.val (j.val + 1)) - total (T.val j.val) : ℤ) : K) • x := by
  have big := on_part K (srep K d) j.isLt _ ((mem_line K).mp hx (j.val + 1) j.isLt)
  have small := on_part K (srep K d) j.isLt.le _ ((mem_line K).mp hx j.val j.isLt.le)
  rw [stage_sum] at big small
  rw [Fin.sum_univ_castSucc] at big
  have e : ∑ i : Fin j.val, asAlgebraHom (srep K d) (X K (Fin.castLE j.isLt i.castSucc)) x =
      ∑ i : Fin j.val, asAlgebraHom (srep K d) (X K (Fin.castLE j.isLt.le i)) x := rfl
  rw [e, small] at big
  rw [Int.cast_sub, sub_smul]
  exact eq_sub_of_add_eq' big

lemma stage_content {d : Shape n} (t : StdTab d) (j : Fin n) :
    total ((chain t).val (j.val + 1)) - total ((chain t).val j.val) = boxContent t.val j := by
  have h : ((chain t).val (j.val + 1)).cells =
      insert (cell t.val j) ((chain t).val j.val).cells := by
    ext c
    rw [mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      follows_chain t _ j.isLt, follows_chain t _ j.isLt.le]
    constructor
    · rintro ⟨x, hx, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with l | l
      · exact Or.inr ⟨x, l, e⟩
      · exact Or.inl (by rw [← e, Fin.ext l])
    · rintro (e | ⟨x, hx, e⟩)
      · exact ⟨j, by omega, e.symm⟩
      · exact ⟨x, by omega, e⟩
  unfold total
  rw [h, sum_insert, add_sub_cancel_right]
  · rfl
  · rw [YoungDiagram.mem_cells, follows_chain t _ j.isLt.le]
    rintro ⟨x, hx, e⟩
    have := cell_inj t.val e
    subst this
    exact lt_irrefl _ hx

/-! ### Step 3 -/

section
variable {W U : Type} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

lemma hom_alg {G : Type} [Group G] {σ : Representation K G W} {τ : Representation K G U}
    (g : σ.IntertwiningMap τ) (y : K[G]) (x : W) :
    g (asAlgebraHom σ y x) = asAlgebraHom τ y (g x) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
  | single p c =>
    simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul,
      g.isIntertwining]
end

/-- An element that acts as `0` on all Specht modules is `0`. -/
lemma faithful (y : K[G n]) (h : ∀ (d : Shape n) x, asAlgebraHom (srep K d) y x = 0) : y = 0 := by
  let σ := Representation.leftRegular K (G n)
  have reg : asAlgebraHom σ y 1 = y :=
    (Representation.asAlgebraHom_ofMulAction_smul_eq_mul y 1).trans (mul_one y)
  obtain ⟨m, S, p, j, hS, _, hj⟩ := Induction.Support.splitSimple σ
  have zero (i : Fin m) (x) : asAlgebraHom (S i).toRepresentation y x = 0 := by
    obtain ⟨a, ⟨e⟩⟩ := exhausted K _ (hS i)
    rw [← e.apply_symm_apply x]
    refine (hom_alg K e.toIntertwiningMap y (e.symm x)).symm.trans ?_
    rw [h, map_zero]
  rw [← reg, ← hj 1, map_sum]
  exact sum_eq_zero fun i _ => by rw [← hom_alg, zero, map_zero]

/-- The elements act on each Specht module by diagonal matrices in a common basis. -/
lemma commute (i j : Fin n) : X K i * X K j = X K j * X K i := by
  apply sub_eq_zero.mp
  apply faithful K
  intro d x
  obtain ⟨b, hb⟩ := basis_ex K n d
  have onb (T : Tab d) (l : Fin n) : asAlgebraHom (srep K d) (X K l) (b T) = _ :=
    part_b K T l ((mem_line K).mpr (hb T))
  suffices asAlgebraHom (srep K d) (X K i * X K j - X K j * X K i) = 0 by rw [this]; rfl
  refine b.ext fun T => ?_
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    onb, onb, map_smul, map_smul, onb, onb, smul_smul, smul_smul, mul_comm, sub_self]
  rfl

/-- At most one box can be added on each diagonal. -/
lemma recover {a b d : Y} (hb : Inc 1 a b) (hd : Inc 1 a d)
    (e : total b - total a = total d - total a) : b = d := by
  have row {b : Y} (hb : Inc 1 a b) : ∃ i, AddRow a b i := strictRow hb.1 (by
    rintro rfl
    have := hb.2
    omega)
  have distinct {i j : ℕ} (h : i < j) :
      content (j, a.rowLen j) < content (i, a.rowLen i) := by
    have := a.rowLen_anti i j h.le
    simp only [content]
    omega
  obtain ⟨i, hi⟩ := row hb
  obtain ⟨j, hj⟩ := row hd
  rw [total_step hi, total_step hj, add_sub_cancel_right, add_sub_cancel_right] at e
  rcases lt_trichotomy i j with l | rfl | l
  · exact absurd e.symm (distinct l).ne
  · exact nextUnique hi hj
  · exact absurd e (distinct l).ne

/-- The contents determine the tableau step by step, and with it the shape. -/
theorem separates :
    Function.Injective fun (t : Σ d : Shape n, StdTab d) (j : Fin n) => boxContent t.2.val j := by
  rintro ⟨a, t⟩ ⟨b, u⟩ e
  have stages : ∀ i ≤ n, (chain t).val i = (chain u).val i := by
    intro i
    induction i with
    | zero => exact fun _ => (chain t).property.1.1.trans (chain u).property.1.1.symm
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have step := (chain t).property.1.2 i hi
      have eq := (stage_content t ⟨i, hi⟩).trans
        ((congrFun e ⟨i, hi⟩).trans (stage_content u ⟨i, hi⟩).symm)
      simp only [] at eq
      rw [prev] at step eq
      exact recover step ((chain u).property.1.2 i hi) eq
  have last : a = b := Subtype.ext (((chain t).property.2 n le_rfl).symm.trans
    ((stages n le_rfl).trans ((chain u).property.2 n le_rfl)))
  subst b
  rw [(chain_bijective _).1 (tabExt stages)]

/-- **`grp.symmetric.jucys-murphy.proof`.** Let `K` be a field of characteristic `0`.
(a) The sum of all transpositions of `S_n` acts on `S^d` as the sum of the contents of all boxes.
(b) On the line `L_T` the element `X_k` acts as the content of the box of `k` in `T`.
(c) The elements `X_1, …, X_n` commute, and different standard tableaux with `n` boxes, also of
different shapes, have different sequences of contents. -/
theorem jucys_murphy (n : ℕ) :
    (∀ (d : Shape n) (x : Sp K d),
      asAlgebraHom (srep K d) (∑ τ ∈ univ.filter Perm.IsSwap, MonoidAlgebra.of K (G n) τ) x =
        ((∑ c ∈ d.val.cells, ((c.2 : ℤ) - c.1) : ℤ) : K) • x) ∧
    (∀ (d : Shape n) (t : StdTab d) (j : Fin n), ∀ x ∈ line K (chain t),
      asAlgebraHom (srep K d) (∑ i ∈ Iio j, MonoidAlgebra.of K (G n) (swap i j)) x =
        (((t.val.col j : ℤ) - t.val.row j : ℤ) : K) • x) ∧
    (∀ i j : Fin n, X K i * X K j = X K j * X K i) ∧
    Function.Injective fun (t : Σ d : Shape n, StdTab d) (j : Fin n) =>
      ((t.2.val.col j : ℤ) - t.2.val.row j) := by
  refine ⟨fun d x => ?_, fun d t j x hx => ?_, commute K, separates⟩
  · refine Eq.trans ?_ (part_a K d x)
    simp [Z, LinearMap.sum_apply]
  · refine (part_b K (chain t) j hx).trans ?_
    rw [stage_content]
    rfl

end
end Arche.Lessons.Symmetric.JucysMurphy
