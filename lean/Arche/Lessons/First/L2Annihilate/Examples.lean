import Arche.Lessons.First.L2Annihilate.Submodules
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Projections, recurrences, and the powers of an invertible matrix over a finite field. -/

namespace Arche.Lessons.First.L2Annihilate.Examples
open Polynomial Module
open Submodules (low)

section Projection
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The space splits: `v = Pv + (v - Pv)`, and the image and the kernel meet in `0`. -/
lemma splits {P : End K V} (h : P * P = P) :
    (∀ v, v = P v + (v - P v) ∧ P v ∈ LinearMap.range P ∧ v - P v ∈ LinearMap.ker P) ∧
    IsCompl (LinearMap.range P) (LinearMap.ker P) ∧
    (∀ u ∈ LinearMap.range P, P u = u) ∧ ∀ w ∈ LinearMap.ker P, P w = 0 := by
  have hP (v : V) : P (P v) = P v := LinearMap.congr_fun h v
  have parts (v : V) : v = P v + (v - P v) ∧ P v ∈ LinearMap.range P ∧
      v - P v ∈ LinearMap.ker P :=
    ⟨by abel, ⟨v, rfl⟩, by rw [LinearMap.mem_ker, map_sub, hP, sub_self]⟩
  refine ⟨parts, ⟨?_, ?_⟩, ?_, fun w hw => hw⟩
  · rw [Submodule.disjoint_def]
    rintro v ⟨u, rfl⟩ hv
    rw [← hP u]; exact hv
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [(parts v).1]
    exact Submodule.add_mem_sup (parts v).2.1 (parts v).2.2
  · rintro _ ⟨u, rfl⟩
    exact hP u

/-- Conversely, the identity on `U` and `0` on a complement `W` give `P² = P`. -/
lemma of_complement {P : End K V} {U W : Submodule K V} (hUW : IsCompl U W)
    (hU : ∀ u ∈ U, P u = u) (hW : ∀ w ∈ W, P w = 0) : P * P = P := by
  ext v
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (hUW.sup_eq_top ▸ Submodule.mem_top : v ∈ U ⊔ W)
  simp [hU u hu, hW w hw]

/-- A polynomial of degree less than `2` that vanishes at `P`, when `P` is not a number. -/
lemma no_shorter [Nontrivial V] {P : End K V} (h : P * P = P) (h0 : P ≠ 0) (h1 : P ≠ 1)
    {q : K[X]} (hq : q.degree < 2) (hqP : aeval P q = 0) : q = 0 := by
  have e := low P (d := 2) hq
  rw [hqP, Fin.sum_univ_two] at e
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one] at e
  -- on the image and on the kernel, which are not `0`
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra! H; exact h0 (LinearMap.ext H)
  obtain ⟨w, hw⟩ : ∃ w, w - P w ≠ 0 := by
    by_contra! H; exact h1 (LinearMap.ext fun w => (sub_eq_zero.mp (H w)).symm)
  have hP (v : V) : P (P v) = P v := LinearMap.congr_fun h v
  have c0 : q.coeff 0 = 0 := by
    have := LinearMap.congr_fun e (w - P w)
    simp only [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      map_sub P, hP, sub_self, smul_zero, add_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_right hw
  have c1 : q.coeff 1 = 0 := by
    have := LinearMap.congr_fun e (P v)
    simp only [LinearMap.zero_apply, LinearMap.smul_apply, hP, c0, zero_smul, zero_add] at this
    exact (smul_eq_zero.mp this.symm).resolve_right hv
  ext i
  match i with
  | 0 => simpa using c0
  | 1 => simpa using c1
  | i + 2 =>
    rw [coeff_zero]
    exact coeff_eq_zero_of_degree_lt (hq.trans_le (by exact_mod_cast Nat.le_add_left 2 i))

/-- The equations of a projection. -/
lemma equations {P : End K V} (h : P * P = P) :
    aeval P (X ^ 2 - X : K[X]) = 0 ∧ (X ^ 2 - X : K[X]) = X * (X - 1) ∧
    (Nontrivial V →
      (P = 0 → minpoly K P = X) ∧ (P = 1 → minpoly K P = X - 1) ∧
      (P ≠ 0 → P ≠ 1 → minpoly K P = X ^ 2 - X ∧ P - 1 ≠ 0 ∧ P * (P - 1) = 0)) := by
  have zero : aeval P (X ^ 2 - X : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, pow_two, h, sub_self]
  refine ⟨zero, by ring, fun _ => ⟨?_, ?_, fun h0 h1 => ⟨?_, sub_ne_zero.mpr h1, ?_⟩⟩⟩
  · rintro rfl; exact minpoly.zero K _
  · rintro rfl; exact minpoly.one K _
  · have hd : (X ^ 2 - X : K[X]).degree = 2 := by compute_degree!
    have hm : (X ^ 2 - X : K[X]).Monic := by monicity!
    refine (minpoly.unique' K _ hm zero fun q hq => or_iff_not_imp_right.mpr fun hqP => ?_).symm
    exact no_shorter h h0 h1 (hd ▸ hq) (not_not.mp hqP)
  · rw [mul_sub, h, mul_one, sub_self]

/-- In a basis made of a basis of the image and one of the kernel, the matrix of `P` is diagonal
with ones and zeros. -/
lemma diagonal {P : End K V} (h : P * P = P) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (b : Basis ι K (LinearMap.range P))
    (c : Basis κ K (LinearMap.ker P)) :
    ∃ e : Basis (ι ⊕ κ) K V, (∀ i, e (.inl i) = b i) ∧ (∀ j, e (.inr j) = c j) ∧
      LinearMap.toMatrix e e P = Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => 0) := by
  obtain ⟨-, compl, one, zero⟩ := splits h
  let e := (b.prod c).map (Submodule.prodEquivOfIsCompl _ _ compl)
  have hl (i : ι) : e (.inl i) = b i := by simp [e]
  have hr (j : κ) : e (.inr j) = c j := by simp [e]
  refine ⟨e, hl, hr, ?_⟩
  ext x (j | j)
  · rw [LinearMap.toMatrix_apply, hl, one _ (b j).2, ← hl, e.repr_self, Matrix.diagonal_apply,
      Finsupp.single_apply]
    by_cases hx : x = .inl j
    · subst hx; simp
    · simp [hx]
  · rw [LinearMap.toMatrix_apply, hr, zero _ (c j).2, map_zero, Matrix.diagonal_apply]
    by_cases hx : x = .inr j
    · subst hx; simp
    · simp [hx]

/-- The trace counts the dimension of the image. -/
lemma trace_eq [FiniteDimensional K V] {P : End K V} (h : P * P = P) :
    LinearMap.trace K V P = (finrank K (LinearMap.range P) : K) := by
  obtain ⟨e, -, -, he⟩ := diagonal h (finBasis K _) (finBasis K _)
  rw [LinearMap.trace_eq_matrix_trace K e, he, Matrix.trace_diagonal]
  simp

/-- `lin.annihilate.eg-projection`. -/
theorem projection (P : End K V) :
    (P * P = P ↔ ∃ U W : Submodule K V, IsCompl U W ∧ (∀ u ∈ U, P u = u) ∧ ∀ w ∈ W, P w = 0) ∧
    (P * P = P →
      ((∀ v, v = P v + (v - P v) ∧ P v ∈ LinearMap.range P ∧ v - P v ∈ LinearMap.ker P) ∧
        IsCompl (LinearMap.range P) (LinearMap.ker P) ∧
        (∀ u ∈ LinearMap.range P, P u = u) ∧ ∀ w ∈ LinearMap.ker P, P w = 0) ∧
      (aeval P (X ^ 2 - X : K[X]) = 0 ∧ (X ^ 2 - X : K[X]) = X * (X - 1) ∧
        (Nontrivial V →
          (P = 0 → minpoly K P = X) ∧ (P = 1 → minpoly K P = X - 1) ∧
          (P ≠ 0 → P ≠ 1 → minpoly K P = X ^ 2 - X ∧ P - 1 ≠ 0 ∧ P * (P - 1) = 0))) ∧
      (FiniteDimensional K V →
        (∀ (m n : ℕ) (b : Basis (Fin m) K (LinearMap.range P))
          (c : Basis (Fin n) K (LinearMap.ker P)),
          ∃ e : Basis (Fin m ⊕ Fin n) K V, (∀ i, e (.inl i) = b i) ∧ (∀ j, e (.inr j) = c j) ∧
            LinearMap.toMatrix e e P = Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => 0)) ∧
        LinearMap.trace K V P = (finrank K (LinearMap.range P) : K))) :=
  ⟨⟨fun h => ⟨_, _, (splits h).2⟩, fun ⟨_, _, hUW, hU, hW⟩ => of_complement hUW hU hW⟩,
    fun h => ⟨splits h, equations h, fun _ => ⟨fun _ _ => diagonal h, trace_eq h⟩⟩⟩

end Projection

section Recurrence
variable {K : Type*} [Field K]

/-- The shift, `(Sx)_m = x_{m+1}`. -/
def shift (K : Type*) [Field K] : End K (ℕ → K) where
  toFun x m := x (m + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_pow (i : ℕ) (x : ℕ → K) (m : ℕ) : (shift K ^ i) x m = x (m + i) := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift K ^ i) x (m + 1) = _
    rw [ih]; congr 1; ring

/-- `f = tᵏ + a_{k-1}t^{k-1} + ⋯ + a₀`. -/
noncomputable def poly {k : ℕ} (a : Fin k → K) : K[X] := X ^ k + ∑ i : Fin k, C (a i) * X ^ (i : ℕ)

lemma sum_degree {k : ℕ} (a : Fin k → K) : (∑ i : Fin k, C (a i) * X ^ (i : ℕ) : K[X]).degree < (k : WithBot ℕ) :=
  degree_sum_fin_lt a

lemma poly_monic {k : ℕ} (a : Fin k → K) : (poly a).Monic := monic_X_pow_add (sum_degree a)

lemma poly_degree {k : ℕ} (a : Fin k → K) : (poly a).degree = k := by
  rw [poly, degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact sum_degree a

/-- The kernel `W` of `f(S)`. -/
noncomputable def sols {k : ℕ} (a : Fin k → K) : Submodule K (ℕ → K) :=
  LinearMap.ker (aeval (shift K) (poly a))

/-- The equation `f(S)x = 0` is the recurrence. -/
lemma mem_sols {k : ℕ} (a : Fin k → K) (x : ℕ → K) :
    x ∈ sols a ↔ ∀ m, x (m + k) = -∑ i, a i * x (m + i) := by
  rw [sols, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun m => ?_
  have : aeval (shift K) (poly a) x m = x (m + k) + ∑ i, a i * x (m + i) := by
    simp [poly, LinearMap.sum_apply, shift_pow, Finset.sum_apply]
  rw [this, Pi.zero_apply, eq_neg_iff_add_eq_zero]

/-- The solution with the first terms `c`, by recursion. -/
def sol {k : ℕ} (a c : Fin k → K) (m : ℕ) : K :=
  if h : m < k then c ⟨m, h⟩ else -∑ i : Fin k, a i * sol a c (m - k + i)
termination_by m
decreasing_by have := i.2; omega

lemma sol_first {k : ℕ} (a c : Fin k → K) (i : Fin k) : sol a c i = c i := by
  rw [sol, dite_eq_left i.2]

lemma sol_mem {k : ℕ} (a c : Fin k → K) : sol a c ∈ sols a := by
  rw [mem_sols]
  intro m
  rw [sol, dite_eq_right (by omega), Nat.add_sub_cancel]

/-- The first `k` terms decide all others. -/
lemma decided {k : ℕ} (a : Fin k → K) {x y : ℕ → K} (hx : x ∈ sols a) (hy : y ∈ sols a)
    (h : ∀ i : Fin k, x i = y i) : x = y := by
  rw [mem_sols] at hx hy
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m k with hm | hm
    · exact h ⟨m, hm⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [hx, hy]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [ih _ (by omega)])

/-- The first `k` terms are coordinates on `W`. -/
noncomputable def coordinates {k : ℕ} (a : Fin k → K) : sols a ≃ₗ[K] (Fin k → K) :=
  LinearEquiv.ofBijective
    ({ toFun := fun x i => (x : ℕ → K) i, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : sols a →ₗ[K] (Fin k → K))
    ⟨fun x y h => Subtype.ext (decided a x.2 y.2 fun i => congrFun h i),
      fun c => ⟨⟨sol a c, sol_mem a c⟩, funext fun i => sol_first a c i⟩⟩

lemma dimension {k : ℕ} (a : Fin k → K) : finrank K (sols a) = k := by
  rw [(coordinates a).finrank_eq, finrank_fin_fun]

instance {k : ℕ} (a : Fin k → K) : FiniteDimensional K (sols a) :=
  Module.Finite.equiv (coordinates a).symm

/-- `S` commutes with `f(S)`, so it maps `W` into itself. -/
lemma shift_mem {k : ℕ} (a : Fin k → K) : ∀ x ∈ sols a, shift K x ∈ sols a := by
  intro x hx
  have comm : aeval (shift K) (poly a) * shift K = shift K * aeval (shift K) (poly a) := by
    simpa using congrArg (aeval (shift K)) (mul_comm (poly a) X)
  have := LinearMap.congr_fun comm x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero] at this
  exact this

/-- `S` on `W`. -/
noncomputable def on {k : ℕ} (a : Fin k → K) : End K (sols a) := (shift K).restrict (shift_mem a)

lemma on_pow {k : ℕ} (a : Fin k → K) (i : ℕ) (x : sols a) :
    ((on a ^ i) x : ℕ → K) = (shift K ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl

/-- The images of the solution that begins with `k - 1` zeros and a `1`. -/
lemma staircase {k : ℕ} {e : ℕ → K} (zeros : ∀ i, i < k - 1 → e i = 0) (one : e (k - 1) = 1)
    {i : ℕ} (hi : i < k) :
    (shift K ^ i) e (k - 1 - i) = 1 ∧ ∀ m, m < k - 1 - i → (shift K ^ i) e m = 0 := by
  constructor
  · rw [shift_pow, Nat.sub_add_cancel (by omega), one]
  · intro m hm
    rw [shift_pow, zeros _ (by omega)]

/-- So `e, Se, …, S^{k-1}e` are independent: the last coefficient that is not `0` would show. -/
lemma independent {k : ℕ} {e : ℕ → K} (zeros : ∀ i, i < k - 1 → e i = 0) (one : e (k - 1) = 1) :
    LinearIndependent K fun i : Fin k => (shift K ^ (i : ℕ)) e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra! H
  obtain ⟨i₀, hi₀⟩ := H
  obtain ⟨i, hi, top⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_max_image id
    ⟨i₀, by simpa using hi₀⟩
  have hgi : g i ≠ 0 := by simpa using hi
  have term := congrFun hg (k - 1 - i)
  rw [Finset.sum_apply, Finset.sum_eq_single i, Pi.smul_apply, (staircase zeros one i.2).1,
    smul_eq_mul, mul_one] at term
  · exact hgi term
  · intro j _ hj
    by_cases h0 : g j = 0
    · simp [h0]
    · have : j < i := lt_of_le_of_ne (top j (by simpa using h0)) hj
      have hij : (j : ℕ) < i := this
      rw [Pi.smul_apply, (staircase zeros one j.2).2 _ (by omega), smul_zero]
  · simp

lemma power_mem {k : ℕ} (a : Fin k → K) {e : ℕ → K} (he : e ∈ sols a) (i : ℕ) :
    (shift K ^ i) e ∈ sols a := on_pow a i ⟨e, he⟩ ▸ ((on a ^ i) ⟨e, he⟩).2

/-- Independent, and as many as the dimension, so a basis of `W`. -/
lemma spans {k : ℕ} (a : Fin k → K) {e : ℕ → K} (he : e ∈ sols a)
    (zeros : ∀ i, i < k - 1 → e i = 0) (one : e (k - 1) = 1) :
    Submodule.span K (Set.range fun i : Fin k => (shift K ^ (i : ℕ)) e) = sols a := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact power_mem a he i
  · rw [finrank_span_eq_card (independent zeros one), dimension, Fintype.card_fin]

/-- The minimal polynomial of `S` on `W` is `f`, and so is the characteristic polynomial. -/
lemma smallest {k : ℕ} (a : Fin k → K) (hk : 1 ≤ k) :
    minpoly K (on a) = poly a ∧ (on a).charpoly = poly a := by
  have value (q : K[X]) (x : sols a) : (aeval (on a) q x : ℕ → K) = aeval (shift K) q x := by
    simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul, on_pow]
  have vanishes : aeval (on a) (poly a) = 0 := by
    ext x : 2
    rw [value]; exact x.2
  let c : Fin k → K := fun i => if (i : ℕ) = k - 1 then 1 else 0
  have he : sol a c ∈ sols a := sol_mem a c
  have zeros : ∀ i, i < k - 1 → sol a c i = 0 := fun i hi => by
    rw [sol_first a c ⟨i, by omega⟩]; exact ite_eq_right hi.ne
  have one : sol a c (k - 1) = 1 := by
    rw [sol_first a c ⟨k - 1, by omega⟩]; exact ite_eq_left rfl
  have hmin : poly a = minpoly K (on a) := by
    refine minpoly.unique' K _ (poly_monic a) vanishes fun q hq => or_iff_not_imp_right.mpr ?_
    intro hqS
    rw [poly_degree] at hq
    -- a relation between `e, Se, …`
    have relation : ∑ i : Fin k, q.coeff i • (shift K ^ (i : ℕ)) (sol a c) = 0 := by
      have := value q ⟨_, he⟩
      rw [not_not.mp hqS, low (shift K) hq, LinearMap.sum_apply] at this
      simpa using this.symm
    have := Fintype.linearIndependent_iff.mp (independent zeros one) _ relation
    ext i
    rcases lt_or_ge i k with hi | hi
    · simpa using this ⟨i, hi⟩
    · rw [coeff_zero]
      exact coeff_eq_zero_of_degree_lt (hq.trans_le (by exact_mod_cast hi))
  refine ⟨hmin.symm, ?_⟩
  -- the minimal polynomial divides the characteristic one, and both are monic of degree `k`
  refine (eq_of_monic_of_dvd_of_natDegree_le (poly_monic a) (on a).charpoly_monic ?_ ?_)
  · rw [hmin]; exact LinearMap.minpoly_dvd_charpoly _
  · rw [LinearMap.charpoly_natDegree, dimension, natDegree_eq_of_degree_eq_some (poly_degree a)]

/-- The coefficients of `t² - 5t + 6`. -/
def numbers : Fin 2 → ℚ := ![6, -5]

lemma mem_numbers (x : ℕ → ℚ) : x ∈ sols numbers ↔ ∀ m, x (m + 2) = 5 * x (m + 1) - 6 * x m := by
  rw [mem_sols]
  refine forall_congr' fun m => ?_
  simp only [numbers, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, add_zero]
  constructor <;> intro h <;> linarith

/-- The numbers of the example. -/
lemma example_numbers :
    poly numbers = X ^ 2 - 5 * X + 6 ∧ poly numbers = (X - 2) * (X - 3) ∧
    (fun m => 2 ^ m) ∈ sols numbers ∧ (fun m => 3 ^ m) ∈ sols numbers ∧
    End.HasEigenvector (shift ℚ) 2 (fun m => 2 ^ m) ∧ End.HasEigenvector (shift ℚ) 3 (fun m => 3 ^ m) ∧
    LinearIndependent ℚ ![fun m : ℕ => (2 : ℚ) ^ m, fun m => 3 ^ m] ∧
    Submodule.span ℚ (Set.range ![fun m : ℕ => (2 : ℚ) ^ m, fun m => 3 ^ m]) = sols numbers ∧
    (∀ x ∈ sols numbers, x 0 = 0 → x 1 = 1 → x = fun m => 3 ^ m - 2 ^ m) ∧
    (fun m => 3 ^ m - 2 ^ m) ∈ sols numbers ∧
    (List.range 5).map (fun m => (3 : ℚ) ^ m - 2 ^ m) = [0, 1, 5, 19, 65] := by
  have form : poly numbers = X ^ 2 - 5 * X + 6 := by
    simp only [poly, numbers, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, C_neg]
    rw [show (C 6 : ℚ[X]) = 6 from rfl, show (C 5 : ℚ[X]) = 5 from rfl]; ring
  have two : (fun m => 2 ^ m) ∈ sols numbers := (mem_numbers _).mpr fun m => by ring
  have three : (fun m => 3 ^ m) ∈ sols numbers := (mem_numbers _).mpr fun m => by ring
  have diff : (fun m => 3 ^ m - 2 ^ m) ∈ sols numbers := (mem_numbers _).mpr fun m => by ring
  have eigen (l : ℚ) : End.HasEigenvector (shift ℚ) l (fun m => l ^ m) := by
    refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, fun h => ?_⟩
    · funext m; exact pow_succ' l m
    · simpa using congrFun h 0
  -- eigenvectors that belong to different numbers
  have indep : LinearIndependent ℚ ![fun m : ℕ => (2 : ℚ) ^ m, fun m => 3 ^ m] := by
    refine End.eigenvectors_linearIndependent' (shift ℚ) ![2, 3] ?_ _ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i; fin_cases i
      · exact eigen 2
      · exact eigen 3
  refine ⟨form, form.trans (by ring), two, three, eigen 2, eigen 3, indep, ?_, ?_, diff, ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact two
      · exact three
    · rw [finrank_span_eq_card indep, dimension, Fintype.card_fin]
  · intro x hx h0 h1
    refine decided numbers hx diff fun i => ?_
    fin_cases i
    · simpa using h0
    · norm_num [h1]
  · norm_num [List.range_succ]

/-- `lin.annihilate.eg-recurrence`. -/
theorem recurrence {k : ℕ} (hk : 1 ≤ k) (a : Fin k → K) :
    ((∀ x, aeval (shift K) (poly a) x = 0 ↔ ∀ m, x (m + k) = -∑ i, a i * x (m + i)) ∧
      sols a = LinearMap.ker (aeval (shift K) (poly a)) ∧
      (∀ c : Fin k → K, ∃! x, x ∈ sols a ∧ ∀ i : Fin k, x i = c i) ∧
      finrank K (sols a) = k ∧ ∀ x ∈ sols a, shift K x ∈ sols a) ∧
    ((∃! e, e ∈ sols a ∧ (∀ i, i < k - 1 → e i = 0) ∧ e (k - 1) = 1) ∧
      (∀ e ∈ sols a, (∀ i, i < k - 1 → e i = 0) → e (k - 1) = 1 →
        (∀ i < k, (shift K ^ i) e (k - 1 - i) = 1 ∧
          ∀ m, m < k - 1 - i → (shift K ^ i) e m = 0) ∧
        LinearIndependent K (fun i : Fin k => (shift K ^ (i : ℕ)) e) ∧
        Submodule.span K (Set.range fun i : Fin k => (shift K ^ (i : ℕ)) e) = sols a) ∧
      minpoly K (on a) = poly a ∧ (on a).charpoly = poly a) ∧
    (poly numbers = X ^ 2 - 5 * X + 6 ∧ poly numbers = (X - 2) * (X - 3) ∧
      (∀ x, x ∈ sols numbers ↔ ∀ m, x (m + 2) = 5 * x (m + 1) - 6 * x m) ∧
      End.HasEigenvector (shift ℚ) 2 (fun m => 2 ^ m) ∧ End.HasEigenvector (shift ℚ) 3 (fun m => 3 ^ m) ∧
      LinearIndependent ℚ ![fun m : ℕ => (2 : ℚ) ^ m, fun m => 3 ^ m] ∧
      Submodule.span ℚ (Set.range ![fun m : ℕ => (2 : ℚ) ^ m, fun m => 3 ^ m]) = sols numbers ∧
      (∀ x, (x ∈ sols numbers ∧ x 0 = 0 ∧ x 1 = 1) ↔ x = fun m => 3 ^ m - 2 ^ m) ∧
      (List.range 5).map (fun m => (3 : ℚ) ^ m - 2 ^ m) = [0, 1, 5, 19, 65]) := by
  have free (c : Fin k → K) : ∃! x, x ∈ sols a ∧ ∀ i : Fin k, x i = c i :=
    ⟨sol a c, ⟨sol_mem a c, sol_first a c⟩,
      fun y hy => decided a hy.1 (sol_mem a c) fun i => (hy.2 i).trans (sol_first a c i).symm⟩
  obtain ⟨n1, n2, -, -, n5, n6, n7, n8, n9, n10, n11⟩ := example_numbers
  refine ⟨⟨mem_sols a, rfl, free, dimension a, shift_mem a⟩, ⟨?_, ?_, smallest a hk⟩,
    n1, n2, mem_numbers, n5, n6, n7, n8, fun x => ⟨fun h => n9 x h.1 h.2.1 h.2.2, ?_⟩, n11⟩
  · obtain ⟨e, ⟨he, first⟩, only⟩ := free fun i => if (i : ℕ) = k - 1 then 1 else 0
    refine ⟨e, ⟨he, fun i hi => (first ⟨i, by omega⟩).trans (ite_eq_right hi.ne),
      (first ⟨k - 1, by omega⟩).trans (ite_eq_left rfl)⟩, fun y ⟨hy, zeros, one⟩ => only y ⟨hy, ?_⟩⟩
    intro i
    split_ifs with h
    · rw [h, one]
    · exact zeros i (by omega)
  · exact fun e he zeros one => ⟨fun i hi => staircase zeros one hi, independent zeros one,
      spans a he zeros one⟩
  · rintro rfl
    exact ⟨n10, by norm_num, by norm_num⟩

end Recurrence

section FiniteField
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- Step 1. The powers are polynomials in `A`, of which there are at most `qᵈ ≤ qⁿ`, and `0` is not
among the powers. -/
lemma few_powers (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) :
    (Set.range fun i : ℕ => A ^ i).Finite ∧
      (Set.range fun i : ℕ => A ^ i).ncard ≤ Fintype.card K ^ n - 1 := by
  classical
  let d := (minpoly K A).natDegree
  have monic : (minpoly K A).Monic := minpoly.monic (Matrix.isIntegral A)
  have hd : d ≤ n := by
    have := natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A) A.charpoly_monic.ne_zero
    rwa [A.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  -- every polynomial in `A` is `c₀ + c₁A + ⋯ + c_{d-1}A^{d-1}`
  let value : (Fin d → K) → Matrix (Fin n) (Fin n) K := fun c => ∑ i, c i • A ^ (i : ℕ)
  have reduce (p : K[X]) : aeval A p ∈ Finset.univ.image value := by
    have small : (p %ₘ minpoly K A).degree < d := by
      rw [← degree_eq_natDegree monic.ne_zero]; exact degree_modByMonic_lt _ monic
    rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K A), low A small]
    exact Finset.mem_image_of_mem value (Finset.mem_univ fun i : Fin d => (p %ₘ _).coeff i)
  have count : (Finset.univ.image value).card ≤ Fintype.card K ^ n :=
    Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right Fintype.card_pos hd)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have sub : (Set.range fun i : ℕ => A ^ i) ⊆ ((Finset.univ.image value).erase 0 : Finset _) := by
    rintro _ ⟨i, rfl⟩
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨(hA.pow i).ne_zero, by simpa using reduce (X ^ i)⟩
  refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (by simpa using reduce 0)]
  exact Nat.sub_le_sub_right count 1

/-- Step 2. Two of the first `qⁿ` powers are equal. -/
lemma power_one (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) :
    ∃ m, 1 ≤ m ∧ m ≤ Fintype.card K ^ n - 1 ∧ A ^ m = 1 ∧ A⁻¹ = A ^ (m - 1) := by
  classical
  obtain ⟨fin, few⟩ := few_powers hn hA
  have pos : 0 < Fintype.card K ^ n := pow_pos Fintype.card_pos n
  obtain ⟨i, hi, j, hj, hij, h⟩ : ∃ i ∈ Finset.range (Fintype.card K ^ n),
      ∃ j ∈ Finset.range (Fintype.card K ^ n), i ≠ j ∧ A ^ i = A ^ j := by
    refine Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := fin.toFinset) ?_
      fun i _ => by simp
    rw [Finset.card_range, ← Set.ncard_eq_toFinset_card _ fin]
    omega
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm h.symm (by omega)
  rw [Finset.mem_range] at hi hj
  have one : A ^ (j - i) = 1 := by
    apply (hA.pow i).mul_left_cancel
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, h]
  refine ⟨j - i, by omega, by omega, one, Matrix.inv_eq_right_inv ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel (by omega), one]

/-- The matrix of part (c). -/
def small : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

/-- Step 3. The powers of the matrix. -/
lemma small_powers : IsUnit small ∧ small ^ 2 = !![1, 1; 1, 0] ∧ small ^ 2 = small + 1 ∧
    IsLeast {m | 1 ≤ m ∧ small ^ m = 1} 3 := by
  have sq : small ^ 2 = small + 1 := by decide
  have cube : small ^ 3 = 1 := by
    have two : small + small = 0 := by decide
    rw [pow_succ, sq, add_mul, one_mul, ← pow_two, sq, add_right_comm, two, zero_add]
  refine ⟨IsUnit.of_pow_eq_one cube (by norm_num), by decide, sq, ⟨by norm_num, cube⟩, ?_⟩
  rintro m ⟨h1, hm⟩
  by_contra! h
  interval_cases m
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

/-- Step 3. The invertible matrices, counted by their columns `u` and `v`. -/
lemma count : Fintype.card {u : Fin 2 → ZMod 2 // u ≠ 0} = 3 ∧
    (∀ u : Fin 2 → ZMod 2, u ≠ 0 →
      Fintype.card {v : Fin 2 → ZMod 2 // ¬∃ c : ZMod 2, v = c • u} = 2) ∧
    Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ = 6 := by
  have first : Fintype.card {u : Fin 2 → ZMod 2 // u ≠ 0} = 3 := by decide
  have second : ∀ u : Fin 2 → ZMod 2, u ≠ 0 →
      Fintype.card {v : Fin 2 → ZMod 2 // ¬∃ c : ZMod 2, v = c • u} = 2 := by decide
  refine ⟨first, second, ?_⟩
  -- invertible: the first column is not `0`, and the second is not a multiple of it
  have unit (u v : Fin 2 → ZMod 2) : IsUnit (!![u 0, v 0; u 1, v 1]) ↔
      u ≠ 0 ∧ ¬∃ c : ZMod 2, v = c • u := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    revert u v; decide
  have same {u u' v v' : Fin 2 → ZMod 2} (h1 : u' = u) (h2 : v' = v) (a : u' ≠ 0) (b : u ≠ 0)
      (c : ¬∃ c : ZMod 2, v' = c • u') (d : ¬∃ c : ZMod 2, v = c • u) :
      (⟨⟨u', a⟩, ⟨v', c⟩⟩ : Σ u : {u : Fin 2 → ZMod 2 // u ≠ 0},
        {v : Fin 2 → ZMod 2 // ¬∃ c : ZMod 2, v = c • u.1}) = ⟨⟨u, b⟩, ⟨v, d⟩⟩ := by
    subst h1 h2; rfl
  let e : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ ≃
      Σ u : {u : Fin 2 → ZMod 2 // u ≠ 0}, {v : Fin 2 → ZMod 2 // ¬∃ c : ZMod 2, v = c • u.1} :=
    { toFun := fun P =>
        have h := (unit (fun i => P.1 i 0) (fun i => P.1 i 1)).mp
          (by rw [← Matrix.eta_fin_two]; exact P.isUnit)
        ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
      invFun := fun p => ((unit p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2⟩).unit
      left_inv := fun P => Units.ext (Matrix.eta_fin_two P.1).symm
      right_inv := by
        rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        have h1 : (fun i => !![u 0, v 0; u 1, v 1] i 0) = u := by ext i; fin_cases i <;> rfl
        have h2 : (fun i => !![u 0, v 0; u 1, v 1] i 1) = v := by ext i; fin_cases i <;> rfl
        exact same h1 h2 _ _ _ _ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun u _ => second u.1 u.2, Finset.sum_const, Finset.card_univ, first]
  rfl

/-- `x.lin.annihilate.finite-field.solution`. -/
theorem finite_field :
    (∀ (n : ℕ), 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) K, IsUnit A →
      ((Set.range fun i : ℕ => A ^ i).Finite ∧
        (Set.range fun i : ℕ => A ^ i).ncard ≤ Fintype.card K ^ n - 1) ∧
      ∃ m, 1 ≤ m ∧ m ≤ Fintype.card K ^ n - 1 ∧ A ^ m = 1 ∧ A⁻¹ = A ^ (m - 1)) ∧
    (IsUnit small ∧ small ^ 2 = !![1, 1; 1, 0] ∧ small ^ 2 = small + 1 ∧
      IsLeast {m | 1 ≤ m ∧ small ^ m = 1} 3 ∧ 3 = Fintype.card (ZMod 2) ^ 2 - 1 ∧
      Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ = 6 ∧ 3 ∣ 6) := by
  obtain ⟨s1, s2, s3, s4⟩ := small_powers
  exact ⟨fun n hn A hA => ⟨few_powers hn hA, power_one hn hA⟩, s1, s2, s3, s4,
    by rw [ZMod.card]; norm_num, count.2.2, by norm_num⟩

end FiniteField

end Arche.Lessons.First.L2Annihilate.Examples
