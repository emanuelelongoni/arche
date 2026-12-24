import Arche.Lessons.TableauxAndPaths.Shared
import TauCeti.RingTheory.MvPolynomial.Prime
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The hook length formula by the recursion for `n! Δ(l) / (l_1! ⋯ l_k!)`. -/

namespace Arche.Lessons.TableauxAndPaths.HookRecursion
open Finset Shared

/-! ### Step 1. The product of the hooks -/

-- `w` boxes in the current row, `d` rows below it (including empty ones).
-- `L j` counts the boxes of lower row `j`, `H c` counts the lower rows that reach column `c`.
def hookSize (w : ℕ) (H : ℕ → ℕ) (c : ℕ) := w-c + H c
def gap (w : ℕ) (L : ℕ → ℕ) (j : ℕ) := w-L j+j+1

lemma factorial_eq (n : ℕ) : ∏ i ∈ Icc 1 n, i = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

/-- The hooks of one row and the differences `l_i - l_j` together are `1, …, l_i`. -/
lemma one_row (w d : ℕ) (L H : ℕ → ℕ)
    (width : ∀ j < d, L j ≤ w) (height : ∀ c < w, H c ≤ d)
    (rows : Antitone L) (cols : Antitone H)
    (incidence : ∀ j < d, ∀ c < w, j < H c ↔ c < L j) :
    (∏ c ∈ range w, hookSize w H c) * (∏ j ∈ range d, gap w L j) = (w+d).factorial := by
  have hi : Set.InjOn (hookSize w H) ↑(range w) := by
    intro a ha b hb eq
    simp only [mem_coe, mem_range] at ha hb
    unfold hookSize at eq
    rcases le_total a b with h|h
    · have := cols h; omega
    · have := cols h; omega
  have gi : Set.InjOn (gap w L) ↑(range d) := by
    intro a ha b hb eq
    simp only [mem_coe, mem_range] at ha hb
    unfold gap at eq
    rcases le_total a b with h|h
    · have := rows h; omega
    · have := rows h; omega
  let A := (range w).image (hookSize w H)
  let B := (range d).image (gap w L)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    have hc' := mem_range.mp hc
    have hj' := mem_range.mp hj
    have := incidence j hj' c hc'
    have := width j hj'
    unfold hookSize gap at e
    omega
  have full : A ∪ B = Icc 1 (w+d) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rw [mem_Icc]
      rcases mem_union.mp hx with ha|hb
      · obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
        have h := mem_range.mp hc
        have := height c h
        unfold hookSize
        omega
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        have := mem_range.mp hj
        unfold gap
        omega
    · rw [card_union_of_disjoint dis, Nat.card_Icc, card_image_of_injOn hi,
        card_image_of_injOn gi, card_range, card_range]
      omega
  rw [← factorial_eq, ← full, prod_union dis, prod_image hi, prod_image gi]

variable {k : ℕ}

/-- `Δ(x_1, …, x_k) = ∏_{i<j} (x_i - x_j)`. -/
def Delta {R : Type*} [CommRing R] (x : Fin k → R) : R := ∏ i, ∏ j ∈ Ioi i, (x i - x j)

variable {lam : YoungDiagram}

/-- The numbers `l_i = λ_i + k - i`; here `i` runs from `0` to `k-1`. -/
def l (lam : YoungDiagram) (i : Fin k) : ℕ := lam.rowLen i + (k-1-i)

lemma row_hooks (hk : lam.colLen 0 ≤ k) (i : Fin k) :
    (∏ c ∈ range (lam.rowLen i), (h lam (i, c) : ℚ)) * ∏ j ∈ Ioi i, ((l lam i : ℚ) - l lam j) =
      (l lam i).factorial := by
  have hi := i.isLt
  have tall : ∀ c, lam.colLen c ≤ k := fun c => (lam.colLen_anti 0 c (Nat.zero_le _)).trans hk
  have main := one_row (lam.rowLen i) (k-1-i) (fun j => lam.rowLen (i+1+j))
    (fun c => lam.colLen c - (i+1)) (fun j _ => lam.rowLen_anti _ _ (by omega))
    (fun c _ => by have := tall c; omega) (fun a b le => lam.rowLen_anti _ _ (by omega))
    (fun a b le => Nat.sub_le_sub_right (lam.colLen_anti _ _ le) _)
    (fun j _ c _ => by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega)
  rw [l, ← main, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  congr 1
  · apply prod_congr rfl
    intro c hc
    have hm := YoungDiagram.mem_iff_lt_rowLen.mpr (mem_range.mp hc)
    have := h_eq hm
    have := YoungDiagram.mem_iff_lt_colLen.mp hm
    have := mem_range.mp hc
    congr 1
    unfold hookSize
    dsimp only
    omega
  · refine prod_bij' (fun j _ => (j : ℕ) - (i+1))
      (fun j hj => ⟨i+1+j, by have := mem_range.mp hj; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have := Fin.lt_def.mp (mem_Ioi.mp hj)
      exact mem_range.mpr (by omega)
    · intro j hj
      exact mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega))
    · intro j hj
      have := Fin.lt_def.mp (mem_Ioi.mp hj)
      exact Fin.ext (by dsimp only; omega)
    · intro j hj
      dsimp only
      omega
    · intro j hj
      have lt := Fin.lt_def.mp (mem_Ioi.mp hj)
      have e : (i : ℕ)+1+(j-(i+1)) = j := by omega
      have := lam.rowLen_anti i j lt.le
      rw [gap, e, sub_eq_iff_eq_add, ← Nat.cast_add]
      congr 1
      simp only [l]
      omega

/-- The product over all boxes, row by row. -/
@[to_additive by_rows_sum /-- The sum over all boxes, row by row. -/]
lemma by_rows {M : Type*} [CommMonoid M] (hk : lam.colLen 0 ≤ k) (g : ℕ × ℕ → M) :
    ∏ b ∈ lam.cells, g b = ∏ i : Fin k, ∏ c ∈ range (lam.rowLen i), g (i, c) := by
  rw [prod_sigma']
  symm
  refine prod_bij (fun s _ => ((s.1 : ℕ), s.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    exact (lam.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr (mem_range.mp (mem_sigma.mp hs).2))
  · rintro ⟨i, c⟩ _ ⟨j, d⟩ _ e
    obtain ⟨x, y⟩ := Prod.mk.inj e
    obtain rfl := Fin.ext x
    cases y
    rfl
  · rintro ⟨i, c⟩ hb
    have hm := (lam.mem_cells _).mp hb
    have := YoungDiagram.mem_iff_lt_colLen.mp hm
    have := lam.colLen_anti 0 c (Nat.zero_le _)
    exact ⟨⟨⟨i, by omega⟩, c⟩, mem_sigma.mpr ⟨mem_univ _,
      mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hm)⟩, rfl⟩

/-- Step 1. `∏ h(b) · Δ(l_1, …, l_k) = l_1! ⋯ l_k!`. -/
theorem hooks_product (hk : lam.colLen 0 ≤ k) :
    (∏ b ∈ lam.cells, (h lam b : ℚ)) * Delta (fun i : Fin k => (l lam i : ℚ)) =
      ∏ i : Fin k, ((l lam i).factorial : ℚ) := by
  rw [by_rows hk, Delta, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => row_hooks hk i

/-! ### Step 2. An identity for differences -/

section Identity
open MvPolynomial

abbrev A (k : ℕ) := MvPolynomial (Fin k) ℚ
/-- Polynomials in `x_1, …, x_k` and `t`; the variable `t` has the index `none`. -/
abbrev B (k : ℕ) := MvPolynomial (Option (Fin k)) ℚ

lemma map_Delta {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin k → R) :
    φ (Delta x) = Delta (fun i => φ (x i)) := by
  simp only [Delta, map_prod, map_sub]

/-- `Δ` changes its sign if two of the `x_i` are exchanged. -/
lemma Delta_swap {R : Type*} [CommRing R] (x : Fin k → R) {i j : Fin k} (ne : i ≠ j) :
    Delta (fun m => x (Equiv.swap i j m)) = -Delta x := by
  have v : ∀ y : Fin k → R, Delta y =
      (∏ i : Fin k, ∏ _j ∈ Ioi i, (-1 : R)) * (Matrix.vandermonde y).det := by
    intro y
    simp only [Matrix.det_vandermonde, Delta, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
  rw [v, v, show Matrix.vandermonde (fun m => x (Equiv.swap i j m)) =
    (Matrix.vandermonde x).submatrix (Equiv.swap i j) id from rfl, Matrix.det_permute,
    Equiv.Perm.sign_swap ne]
  push_cast
  ring

/-- `P(x) ↦ P(x + t e_i)`. -/
noncomputable def shift (i : Fin k) : A k →ₐ[ℚ] B k :=
  aeval fun m => X (some m) + if m = i then X none else 0

/-- `Δ` as a polynomial. -/
noncomputable def D (k : ℕ) : A k := Delta X

/-- `P(x)` as a polynomial in `x` and `t`. -/
noncomputable def incl : A k →ₐ[ℚ] B k := rename some

/-- `G = ∑ x_i Δ(x + t e_i)`. -/
noncomputable def G (k : ℕ) : B k := ∑ i, X (some i) * shift i (D k)

lemma swap_none (i j : Fin k) : Equiv.swap (some i) (some j) none = none :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

lemma swap_some (i j m : Fin k) :
    Equiv.swap (some i) (some j) (some m) = some (Equiv.swap i j m) := by
  rw [← Equiv.optionCongr_swap]; rfl

/-- `G` changes its sign if two of the `x_i` are exchanged. -/
lemma G_swap {i j : Fin k} (ne : i ≠ j) :
    rename (Equiv.swap (some i) (some j)) (G k) = -G k := by
  have hD : rename (Equiv.swap i j) (D k) = -D k := by
    have := map_Delta (rename (R := ℚ) (Equiv.swap i j)).toRingHom (X : Fin k → A k)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X] at this
    exact this.trans (Delta_swap X ne)
  have move : ∀ m, rename (Equiv.swap (some i) (some j)) (shift m (D k)) =
      -shift (Equiv.swap i j m) (D k) := by
    intro m
    rw [← map_neg, ← hD]
    change ((rename (R := ℚ) (Equiv.swap (some i) (some j))).comp (shift m)) (D k) =
      ((shift (Equiv.swap i j m)).comp (rename (Equiv.swap i j))) (D k)
    congr 1
    apply MvPolynomial.algHom_ext
    intro n
    simp only [AlgHom.comp_apply, shift, aeval_X, rename_X, map_add, swap_some,
      Equiv.apply_eq_iff_eq]
    split_ifs <;> simp [swap_none]
  rw [G, map_sum, ← sum_neg_distrib, ← Equiv.sum_comp (Equiv.swap i j)]
  apply sum_congr rfl
  intro m _
  rw [map_mul, move, Equiv.swap_apply_self, rename_X, swap_some, Equiv.swap_apply_self, mul_neg]

lemma incl_D : incl (D k) = Delta fun i => (X (some i) : B k) := by
  have := map_Delta (incl (k := k)).toRingHom (X : Fin k → A k)
  simp only [incl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X] at this
  exact this

/-- So `G` is divisible by all `x_i - x_j` and by `Δ`. -/
lemma D_dvd_G : incl (D k) ∣ G k := by
  let s : Finset (Option (Fin k) × Option (Fin k)) :=
    (univ.sigma fun i : Fin k => Ioi i).image fun p => (some p.2, some p.1)
  have e : incl (D k) = ∏ x ∈ s, (X x.2 - X x.1 : B k) := by
    rw [incl_D, Delta, prod_sigma', prod_image]
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  rw [e]
  apply prod_X_sub_X_dvd_of_forall_dvd
  · intro x hx hy
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c, d⟩, hq, e⟩ := mem_image.mp hy
    simp only [Prod.swap_prod_mk, Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have p := mem_Ioi.mp (mem_sigma.mp hp).2
    have q := mem_Ioi.mp (mem_sigma.mp hq).2
    exact lt_asymm p q
  · intro x hx
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    exact X_sub_X_dvd_of_rename_swap _ (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero two_ne_zero)
      (G_swap (mem_Ioi.mp (mem_sigma.mp hp).2).ne)

lemma sum_choose : ∑ i : Fin k, (k-1-(i : ℕ)) = k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => k-1-i), sum_range_reflect (fun i => i),
    sum_range_id, Nat.choose_two_right]

/-- `Δ` is homogeneous of the degree `k(k-1)/2`. -/
lemma D_homogeneous : (D k).IsHomogeneous (k.choose 2) := by
  have e : ∑ i : Fin k, ∑ _j ∈ Ioi i, 1 = k.choose 2 := by
    simp only [sum_const, smul_eq_mul, mul_one, Fin.card_Ioi, sum_choose]
  rw [← e]
  exact IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
    (isHomogeneous_X _ i).sub (isHomogeneous_X _ j)

/-- `G` is homogeneous, and its degree is that of `Δ` plus `1`. -/
lemma G_homogeneous : (G k).IsHomogeneous (k.choose 2 + 1) := by
  apply IsHomogeneous.sum
  intro i _
  have := IsHomogeneous.aeval (n := 1) (D_homogeneous (k := k))
    (fun m => X (some m) + if m = i then X none else 0 : Fin k → B k) (by
      intro m
      split
      · exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
      · rw [add_zero]; exact isHomogeneous_X _ _)
  rw [add_comm]
  apply (isHomogeneous_X ℚ (some i)).mul
  simpa [shift] using this

lemma D_ne : D k ≠ 0 := by
  unfold D Delta
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun _ hj =>
    (prime_X_sub_X (mem_Ioi.mp hj).ne).ne_zero

lemma incl_injective : Function.Injective (incl (k := k)) :=
  rename_injective _ (Option.some_injective _)

/-- So `G = (s + b t) Δ` with a polynomial `s` in the `x_i` and a number `b`. -/
lemma G_shape : ∃ (s : A k) (b : ℚ), G k = (incl s + C b * X none) * incl (D k) := by
  obtain ⟨Q, hQ⟩ := D_dvd_G (k := k)
  have ne : incl (D k) ≠ 0 := (map_ne_zero_iff _ incl_injective).mpr D_ne
  have deg : Q.totalDegree ≤ 1 := by
    by_cases q : Q = 0
    · simp [q]
    have a := (G_homogeneous (k := k)).totalDegree_le
    have b : (incl (D k)).totalDegree = k.choose 2 :=
      (D_homogeneous.rename_isHomogeneous).totalDegree ne
    rw [hQ, totalDegree_mul_of_isDomain ne q, b] at a
    omega
  have lin := homogeneousComponent_isHomogeneous 1 Q
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X,
    Submodule.mem_span_range_iff_exists_fun] at lin
  obtain ⟨c, hc⟩ := lin
  have e : Q = homogeneousComponent 0 Q + homogeneousComponent 1 Q := by
    have := sum_homogeneousComponent Q
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp deg with d | d
    · rw [homogeneousComponent_eq_zero 1 Q (by omega), add_zero]
      conv_lhs => rw [← this, d]
      simp
    · conv_lhs => rw [← this, d]
      simp [sum_range_succ]
  refine ⟨C (Q.coeff 0) + ∑ i, C (c (some i)) * X i, c none, ?_⟩
  rw [hQ, mul_comm]
  congr 1
  rw [e, homogeneousComponent_zero, ← hc, Fintype.sum_option]
  simp only [incl, map_add, map_sum, map_mul, rename_C, rename_X, smul_eq_C_mul]
  simp
  ring

/-- `t = 0`. -/
noncomputable def atZero : B k →ₐ[ℚ] A k := aeval fun o => o.elim 0 X

lemma atZero_incl (P : A k) : atZero (incl P) = P := by
  have : (atZero.comp incl : A k →ₐ[ℚ] A k) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [atZero, incl]
  exact DFunLike.congr_fun this P

lemma atZero_shift (i : Fin k) (P : A k) : atZero (shift i P) = P := by
  have : (atZero.comp (shift i) : A k →ₐ[ℚ] A k) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext; intro m
    simp only [atZero, shift, AlgHom.comp_apply, aeval_X, map_add, AlgHom.id_apply]
    split <;> simp
  exact DFunLike.congr_fun this P

/-- The coefficient of `t` in `P(x + t e_i)` is `∂P/∂x_i`. -/
lemma derivative (i : Fin k) (P : A k) : atZero (pderiv none (shift i P)) = pderiv i P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    have x : shift i (X m) = X (some m) + if m = i then X none else 0 := by simp [shift]
    have y : atZero (pderiv none (shift i (X m))) = pderiv i (X m : A k) := by
      rw [x]
      split
      · next h => subst h; simp [pderiv_X]
      · next h => simp [pderiv_X, h]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, atZero_shift, hp, y]

lemma derivative_incl (P : A k) : pderiv none (incl P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [incl]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    have : pderiv none (incl (X m : A k)) = 0 := by simp [incl, pderiv_X]
    rw [map_mul, Derivation.leibniz, hp, this, smul_zero, smul_zero, add_zero]

/-- `G = (x_1 + ⋯ + x_k + t k(k-1)/2) Δ`. -/
theorem G_eq : G k = (incl (∑ i, X i) + C (k.choose 2 : ℚ) * X none) * incl (D k) := by
  obtain ⟨s, b, e⟩ := G_shape (k := k)
  have hs : s = ∑ i, X i := by
    -- For `t = 0`.
    have := congrArg atZero e
    simp only [G, map_sum, map_mul, map_add, atZero_shift, atZero_incl] at this
    apply mul_right_cancel₀ (D_ne (k := k))
    simp only [atZero, aeval_X, Option.elim, mul_zero, add_zero] at this
    rw [sum_mul, ← this]
  have hb : b = k.choose 2 := by
    -- The coefficient of `t`, and Euler's identity for the homogeneous `Δ`.
    have := congrArg (fun P => atZero (pderiv none P)) e
    simp only [G, map_sum, map_mul, map_add, Derivation.leibniz, smul_eq_mul, atZero_shift,
      atZero_incl, derivative, derivative_incl] at this
    have u := (D_homogeneous (k := k)).sum_X_mul_pderiv
    apply C_injective (Fin k) ℚ
    apply mul_right_cancel₀ (D_ne (k := k))
    simp [atZero, pderiv_X] at this
    rw [mul_comm, ← this, u, nsmul_eq_mul]
    simp
  rw [e, hs, hb]

/-- Step 2. `∑ x_i Δ(x - e_i) = (x_1 + ⋯ + x_k - k(k-1)/2) Δ(x)`. -/
theorem difference_identity (x : Fin k → ℚ) :
    ∑ i, x i * Delta (Function.update x i (x i - 1)) =
      (∑ i, x i - k.choose 2) * Delta x := by
  -- Now put `t = -1`.
  let v : B k →ₐ[ℚ] ℚ := aeval fun o => o.elim (-1) x
  have a : ∀ i, v (shift i (D k)) = Delta (Function.update x i (x i - 1)) := by
    intro i
    refine (map_Delta ((v.comp (shift i)).toRingHom) X).trans (congrArg Delta ?_)
    funext m
    change v (shift i (X m)) = _
    by_cases h : m = i
    · subst h; simp [v, shift]; ring
    · simp [v, shift, h]
  have b : v (incl (D k)) = Delta x := by
    refine (map_Delta ((v.comp incl).toRingHom) X).trans (congrArg Delta ?_)
    funext m
    change v (incl (X m)) = _
    simp [v, incl]
  have c := congrArg v (G_eq (k := k))
  simp only [G, map_sum, map_mul, map_add, a, b] at c
  simp only [v, incl, aeval_X, rename_X, Option.elim, algHom_C, Algebra.algebraMap_self,
    RingHom.id_apply] at c
  rw [c]
  ring

end Identity

/-! ### Step 3. The recursion -/

/-- `F(λ)`, written with the hooks. -/
noncomputable def F (lam : YoungDiagram) : ℚ :=
  lam.card.factorial / ∏ b ∈ lam.cells, (h lam b : ℚ)

/-- `F(λ) = n! Δ(l) / (l_1! ⋯ l_k!)`, for every `k` that is at least the number of parts. -/
lemma F_eq (hk : lam.colLen 0 ≤ k) : F lam =
    lam.card.factorial * Delta (fun i : Fin k => (l lam i : ℚ)) /
      ∏ i : Fin k, ((l lam i).factorial : ℚ) := by
  have p : ∏ b ∈ lam.cells, (h lam b : ℚ) ≠ 0 := prod_ne_zero_iff.mpr fun b hb =>
    Nat.cast_ne_zero.mpr (h_pos ((lam.mem_cells b).mp hb)).ne'
  have q : ∏ i : Fin k, ((l lam i).factorial : ℚ) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [F, div_eq_div_iff p q, ← hooks_product hk]
  ring

/-- `∑ l_i = n + k(k-1)/2`. -/
lemma sum_l (hk : lam.colLen 0 ≤ k) : ∑ i : Fin k, l lam i = lam.card + k.choose 2 := by
  have := by_rows_sum hk (fun _ => 1)
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
  simp only [l, sum_add_distrib, sum_choose, ← this]

lemma rowLen_remove {b : ℕ × ℕ} (hb : b ∈ corners lam) (j : ℕ) :
    (remove lam b).rowLen j = if j = b.1 then lam.rowLen j - 1 else lam.rowLen j := by
  obtain ⟨m, r, -⟩ := mem_corners.mp hb
  have m' := YoungDiagram.mem_iff_lt_rowLen.mp m
  have r' := mt YoungDiagram.mem_iff_lt_rowLen.mpr r
  have key : ∀ c, c < (remove lam b).rowLen j ↔ c < lam.rowLen j ∧ ¬ (j = b.1 ∧ c = b.2) := by
    intro c
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_remove hb, YoungDiagram.mem_iff_lt_rowLen, ne_eq,
      Prod.ext_iff]
  split
  · next e =>
    subst e
    apply eq_of_forall_lt_iff
    intro c
    rw [key]
    omega
  · next e =>
    apply eq_of_forall_lt_iff
    intro c
    rw [key]
    simp [e]

/-- If a box can be removed from row `i`, then `F(μ) = (n-1)! l_i Δ(l - e_i) / (l_1! ⋯ l_k!)`. -/
lemma F_remove (hk : lam.colLen 0 ≤ k) {b : ℕ × ℕ} (hb : b ∈ corners lam) (i : Fin k)
    (hi : (i : ℕ) = b.1) : F (remove lam b) =
      (lam.card-1).factorial * ((l lam i : ℚ) * Delta (Function.update
        (fun j : Fin k => (l lam j : ℚ)) i (l lam i - 1))) /
        ∏ j : Fin k, ((l lam j).factorial : ℚ) := by
  have pos : 0 < lam.rowLen i := by
    have := YoungDiagram.mem_iff_lt_rowLen.mp (mem_corners.mp hb).1
    rw [hi]; omega
  have col : (remove lam b).colLen 0 ≤ k := by
    by_contra! q
    have := ((mem_remove hb).mp (YoungDiagram.mem_iff_lt_colLen.mpr q)).1
    have := YoungDiagram.mem_iff_lt_colLen.mp this
    omega
  have li : l (remove lam b) i = l lam i - 1 := by
    simp only [l, rowLen_remove hb, hi, ite_true]
    rw [hi] at pos
    omega
  have lj : ∀ j, j ≠ i → l (remove lam b) j = l lam j := by
    intro j ne
    have : (j : ℕ) ≠ b.1 := fun e => ne (Fin.ext (e.trans hi.symm))
    simp only [l, rowLen_remove hb, this, ite_false]
  have lpos : 0 < l lam i := by unfold l; omega
  have vec : (fun j : Fin k => (l (remove lam b) j : ℚ)) =
      Function.update (fun j : Fin k => (l lam j : ℚ)) i (l lam i - 1) := by
    funext j
    by_cases e : j = i
    · subst e
      rw [Function.update_self, li, Nat.cast_sub lpos, Nat.cast_one]
    · rw [Function.update_of_ne e, lj j e]
  have facts : ∏ j : Fin k, ((l lam j).factorial : ℚ) =
      l lam i * ∏ j : Fin k, ((l (remove lam b) j).factorial : ℚ) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc, li,
      ← Nat.cast_mul, Nat.mul_factorial_pred lpos.ne']
    congr 1
    exact prod_congr rfl fun j hj => by rw [lj j (mem_erase.mp hj).1]
  have q : ∏ j : Fin k, ((l (remove lam b) j).factorial : ℚ) ≠ 0 := prod_ne_zero_iff.mpr
    fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have lne : (l lam i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr lpos.ne'
  have n : (remove lam b).card = lam.card - 1 := by have := card_remove hb; omega
  rw [F_eq col, vec, facts, n]
  field_simp

/-- If no box can be removed from row `i`, the expression is `0`: either `l_i - 1 = l_{i+1}`, or
`i = k` and `l_k = 0`. -/
lemma no_corner (hk : lam.colLen 0 ≤ k) (i : Fin k) (e : lam.rowLen i ≤ lam.rowLen (i+1)) :
    (l lam i : ℚ) * Delta (Function.update (fun j : Fin k => (l lam j : ℚ)) i (l lam i - 1)) =
      0 := by
  have hi := i.isLt
  have e' := lam.rowLen_anti i (i+1) (by omega)
  by_cases last : (i : ℕ)+1 < k
  · let j : Fin k := ⟨i+1, last⟩
    have lt : i < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have eq : l lam i = l lam j + 1 := by simp only [l, j]; omega
    have : Delta (Function.update (fun j : Fin k => (l lam j : ℚ)) i (l lam i - 1)) = 0 := by
      refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_Ioi.mpr lt) ?_)
      rw [Function.update_self, Function.update_of_ne lt.ne', eq]
      push_cast
      ring
    rw [this, mul_zero]
  · have z : lam.rowLen (i+1) = 0 := by
      by_contra q
      have := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero q))
      omega
    have : l lam i = 0 := by unfold l; omega
    rw [this, Nat.cast_zero, zero_mul]

/-- Step 3. `F(λ) = ∑ F(μ)` over all `μ ⋖ λ`, for `n ≥ 1`. -/
theorem F_recursion (hn : 1 ≤ lam.card) : F lam = ∑ b ∈ corners lam, F (remove lam b) := by
  obtain ⟨k, hk⟩ : ∃ k, lam.colLen 0 ≤ k := ⟨_, le_rfl⟩
  let term : Fin k → ℚ := fun i => (lam.card-1).factorial * ((l lam i : ℚ) * Delta
    (Function.update (fun j : Fin k => (l lam j : ℚ)) i (l lam i - 1))) /
      ∏ j : Fin k, ((l lam j).factorial : ℚ)
  have rows : ∑ b ∈ corners lam, F (remove lam b) = ∑ i, term i := by
    have row : ∀ b ∈ corners lam, b.1 < k := fun b hb => by
      have := YoungDiagram.mem_iff_lt_colLen.mp (mem_corners.mp hb).1
      have := lam.colLen_anti 0 b.2 (Nat.zero_le _)
      omega
    refine sum_bij_ne_zero (fun b hb _ => ⟨b.1, row b hb⟩) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨i, c⟩ ha _ ⟨j, d⟩ hb _ e
      obtain rfl : i = j := congrArg Fin.val e
      rcases le_total c d with le | le
      · exact (corner_max ha (mem_corners.mp hb).1 ⟨le_rfl, le⟩).symm
      · exact corner_max hb (mem_corners.mp ha).1 ⟨le_rfl, le⟩
    · intro i _ ne
      have can : lam.rowLen (i+1) < lam.rowLen i := by
        by_contra! q
        exact ne (by simp only [term, no_corner hk i q, mul_zero, zero_div])
      have hb : ((i : ℕ), lam.rowLen i - 1) ∈ corners lam := by
        simp only [mem_corners, YoungDiagram.mem_iff_lt_rowLen]
        omega
      exact ⟨_, hb, by rw [F_remove hk hb i rfl]; exact ne, rfl⟩
    · intro b hb _
      exact F_remove hk hb _ rfl
  have total : (∑ i : Fin k, (l lam i : ℚ)) - k.choose 2 = lam.card := by
    rw [← Nat.cast_sum, sum_l hk]
    push_cast
    ring
  simp only [rows, term, ← sum_div, ← mul_sum]
  rw [difference_identity, total, F_eq hk, ← mul_assoc, ← Nat.cast_mul, mul_comm (Nat.factorial _),
    Nat.mul_factorial_pred (by omega)]

/-- comb.tableaux.hook.proof-by-a-recursion. `f^λ = n! / ∏ h(b)`, because both sides satisfy
the same recursion. -/
theorem certificate (lam : YoungDiagram) :
    (f lam : ℚ) = lam.card.factorial / ∏ b ∈ lam.cells, (h lam b : ℚ) :=
  (f_unique F (by simp [F, YoungDiagram.card]) (fun _ hn => F_recursion hn) lam).symm

end Arche.Lessons.TableauxAndPaths.HookRecursion
