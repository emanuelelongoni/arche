import Arche.Lessons.Control.Decay
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! # The feedback can prescribe the eigenvalues (`ana.control.poles.proof`) -/
open Matrix Polynomial Set
open scoped Topology
noncomputable section
namespace Arche.Lessons.Control.Poles
open Shared Kalman Hautus
variable {n m : ℕ}

/-- The matrix with the one column `b`. -/
def one (b : V n) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => b i

lemma one_rows (A : Matrix (Fin n) (Fin n) ℝ) (b : V n) : Controllable A (one b) ↔
    ∀ y : V n, (∀ k < n, y ⬝ᵥ A ^ k *ᵥ b = 0) → y = 0 := by
  rw [controllable_iff_rows]
  have : ∀ (y : V n) (k : ℕ), y ᵥ* (A ^ k * one b) = 0 ↔ y ⬝ᵥ A ^ k *ᵥ b = 0 := by
    intro y k
    have e : ∀ j, (y ᵥ* (A ^ k * one b)) j = y ⬝ᵥ A ^ k *ᵥ b := fun j => by
      rw [← vecMul_vecMul, dotProduct_mulVec]; rfl
    exact ⟨fun h => by rw [← e 0, h]; rfl, fun h => funext fun j => (e j).trans h⟩
  simp only [this]

/-! ### Step 1: one input -/
section one
variable {A : Matrix (Fin n) (Fin n) ℝ} {b q : V n}

/-- The row vector `q` with `qAᵏb = 0` for `k < n-1` and `qAⁿ⁻¹b = 1`. -/
lemma exists_q (hn : 0 < n) (h : Controllable A (one b)) :
    ∃ q : V n, ∀ k < n, q ⬝ᵥ A ^ k *ᵥ b = if k = n - 1 then 1 else 0 := by
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => (A ^ (k : ℕ) *ᵥ b) i
  have u : IsUnit Q := by
    rw [← Matrix.vecMul_injective_iff_isUnit]
    intro x y hxy
    refine sub_eq_zero.mp ((one_rows A b).mp h (x - y) fun k hk => ?_)
    have := congrFun hxy ⟨k, hk⟩
    rw [sub_dotProduct, sub_eq_zero]
    exact this
  refine ⟨Pi.single ⟨n - 1, by omega⟩ 1 ᵥ* Q⁻¹, fun k hk => ?_⟩
  have e : (Pi.single ⟨n - 1, by omega⟩ 1 ᵥ* Q⁻¹) ᵥ* Q = Pi.single (⟨n - 1, by omega⟩ : Fin n) (1:ℝ) := by
    rw [vecMul_vecMul, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u), vecMul_one]
  have := congrFun e ⟨k, hk⟩
  rw [Pi.single_apply] at this
  simp only [Fin.mk.injEq] at this
  exact this

variable (hq : ∀ k < n, q ⬝ᵥ A ^ k *ᵥ b = if k = n - 1 then 1 else 0)
include hq

/-- The rows `q, qA, …, qAⁿ⁻¹` are linearly independent. -/
lemma rows_independent {g : ℝ[X]} (hd : g.natDegree < n) (hg : q ᵥ* aeval A g = 0) : g = 0 := by
  by_contra ne
  have e : q ᵥ* aeval A g ⬝ᵥ A ^ (n - 1 - g.natDegree) *ᵥ b = g.leadingCoeff := by
    rw [aeval_eq_sum_range, vecMul_sum, sum_dotProduct,
      Finset.sum_eq_single_of_mem g.natDegree (by simp)]
    · rw [vecMul_smul, smul_dotProduct, ← dotProduct_mulVec, mulVec_mulVec, ← pow_add,
        hq _ (by omega), ite_eq_left (by omega)]
      simp
    · intro i hi hne
      have : i < g.natDegree := lt_of_le_of_ne (by simpa [Nat.lt_succ_iff] using hi) hne
      rw [vecMul_smul, smul_dotProduct, ← dotProduct_mulVec, mulVec_mulVec, ← pow_add,
        hq _ (by omega), ite_eq_right (by omega), smul_zero]
  rw [hg, zero_dotProduct] at e
  exact ne (leadingCoeff_eq_zero.mp e.symm)

/-- The rows do not notice the feedback. -/
lemma feedback_pow (f : V n) : ∀ k < n, q ᵥ* (A + vecMulVec b f) ^ k = q ᵥ* A ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [pow_succ, ← vecMul_vecMul, ih (by omega), vecMul_add, vecMul_vecMul, ← pow_succ,
      vecMul_vecMulVec, ← dotProduct_mulVec, hq k (by omega), ite_eq_right (by omega), zero_smul, add_zero]

lemma feedback_poly (f : V n) {g : ℝ[X]} (hd : g.natDegree < n) :
    q ᵥ* aeval (A + vecMulVec b f) g = q ᵥ* aeval A g := by
  rw [aeval_eq_sum_range' hd, aeval_eq_sum_range' hd, vecMul_sum, vecMul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [vecMul_smul, vecMul_smul, feedback_pow hq f i (Finset.mem_range.mp hi)]

/-- Only `qAⁿ` notices the feedback. -/
lemma feedback_last (hn : 0 < n) (f : V n) :
    q ᵥ* (A + vecMulVec b f) ^ n = q ᵥ* A ^ n + f := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, ← vecMul_vecMul, feedback_pow hq f k (by omega), vecMul_add, vecMul_vecMul,
    ← pow_succ, vecMul_vecMulVec, ← dotProduct_mulVec, hq k (by omega), ite_eq_left (by omega), one_smul]
omit hq

lemma sub_lt {p r : ℝ[X]} (hn : 0 < n) (hp : p.Monic) (hr : r.Monic) (dp : p.natDegree = n)
    (dr : r.natDegree = n) : (p - r).natDegree < n := by
  by_cases z : p - r = 0
  · rw [z]; simpa using hn
  · rw [natDegree_lt_iff_degree_lt z]
    have := degree_sub_lt_left (p := p) (q := r)
      (by rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hr.ne_zero, dp, dr])
      hp.ne_zero (by rw [hp.leadingCoeff, hr.leadingCoeff])
    rwa [degree_eq_natDegree hp.ne_zero, dp] at this

/-- Step 1: for one input the characteristic polynomial can be prescribed (Ackermann). -/
lemma oneInput (h : Controllable A (one b)) {p : ℝ[X]} (hp : p.Monic) (dp : p.natDegree = n) :
    ∃ f : V n, (A + vecMulVec b f).charpoly = p := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    refine ⟨0, ?_⟩
    rw [hp.natDegree_eq_zero.mp dp]
    exact (charpoly_monic _).natDegree_eq_zero.mp (by simp)
  obtain ⟨q, hq⟩ := exists_q hn h
  let f : V n := -(q ᵥ* aeval A p)
  refine ⟨f, ?_⟩
  let r := p - X ^ n
  have hr : r.natDegree < n := sub_lt hn hp (monic_X_pow n) dp (natDegree_X_pow n)
  have pr : p = X ^ n + r := by simp [r]
  have zero : q ᵥ* aeval (A + vecMulVec b f) p = 0 := by
    have e : q ᵥ* aeval A p = q ᵥ* A ^ n + q ᵥ* aeval A r := by
      conv_lhs => rw [pr]
      rw [map_add, vecMul_add, map_pow, aeval_X]
    conv_lhs => rw [pr]
    rw [map_add, vecMul_add, map_pow, aeval_X, feedback_last hq hn, feedback_poly hq f hr]
    simp only [f]
    rw [e]; abel
  have dc : (A + vecMulVec b f).charpoly.natDegree = n := by simp
  have small := sub_lt hn (charpoly_monic (A + vecMulVec b f)) hp dc dp
  refine sub_eq_zero.mp (rows_independent hq small ?_)
  rw [← feedback_poly hq f small, map_sub, vecMul_sub, aeval_self_charpoly, vecMul_zero, zero,
    sub_zero]
end one

/-! ### Step 2: several inputs -/
section several
variable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}

/-- A space that contains the columns of `B` and is mapped to itself by `A` is everything. -/
lemma whole (h : Controllable A B) (S : Submodule ℝ (V n)) (hB : ∀ u, B *ᵥ u ∈ S)
    (hA : ∀ x ∈ S, A *ᵥ x ∈ S) : S = ⊤ := by
  have pw : ∀ (k : ℕ) u, (A ^ k * B) *ᵥ u ∈ S := by
    intro k
    induction k with
    | zero => intro u; rw [pow_zero, Matrix.one_mul]; exact hB u
    | succ k ih =>
      intro u
      rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
      exact hA _ (ih u)
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨c, rfl⟩ := (rank_iff_surjective A B).mp h x
  have e : K A B *ᵥ c = ∑ k : Fin n, (A ^ (k : ℕ) * B) *ᵥ fun j => c (k, j) := by
    funext i
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
    rfl
  rw [e]
  exact S.sum_mem fun k _ => pw k _

/-- The chain `x_{k+1} = A x_k + B u_k` of linearly independent vectors. -/
lemma chain (h : Controllable A B) {w : V m} (hw : B *ᵥ w ≠ 0) (k : ℕ) (hk : k + 1 ≤ n) :
    ∃ (x : ℕ → V n) (u : ℕ → V m), x 0 = B *ᵥ w ∧ (∀ i < k, x (i + 1) = A *ᵥ x i + B *ᵥ u i) ∧
      LinearIndependent ℝ (fun i : Fin (k + 1) => x i) := by
  induction k with
  | zero =>
    refine ⟨fun _ => B *ᵥ w, fun _ => 0, rfl, by simp, ?_⟩
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact linearIndependent_unique_iff.mpr hw
  | succ k ih =>
    obtain ⟨x, u, x0, step, ind⟩ := ih (by omega)
    let S := Submodule.span ℝ (range fun i : Fin (k + 1) => x i)
    have inS : ∀ i ≤ k, x i ∈ S := fun i hi =>
      Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, A *ᵥ x k + B *ᵥ c ∉ S := by
      by_contra all
      push Not at all
      have Axk : A *ᵥ x k ∈ S := by simpa using all 0
      have hB : ∀ c, B *ᵥ c ∈ S := fun c => by simpa using S.sub_mem (all c) Axk
      have Ax : ∀ i ≤ k, A *ᵥ x i ∈ S := fun i hi => by
        rcases hi.lt_or_eq with lt | rfl
        · rw [eq_sub_of_add_eq (step i lt).symm]
          exact S.sub_mem (inS _ lt) (hB _)
        · exact Axk
      have top := whole h S hB fun y hy => by
        have : S ≤ S.comap A.mulVecLin := Submodule.span_le.mpr (by
          rintro _ ⟨i, rfl⟩
          exact Ax i (Nat.lt_succ_iff.mp i.isLt))
        exact this hy
      have dim : Module.finrank ℝ S = k + 1 := by
        rw [finrank_span_eq_card ind, Fintype.card_fin]
      rw [top, finrank_top, Module.finrank_fin_fun] at dim
      omega
    refine ⟨Function.update x (k + 1) (A *ᵥ x k + B *ᵥ c), Function.update u k c, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), x0]
    · intro i hi
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with lt | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), step i lt]
      · rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega)]
    · have ini : Fin.init (fun i : Fin (k + 1 + 1) =>
          Function.update x (k + 1) (A *ᵥ x k + B *ᵥ c) (i : ℕ)) = fun i : Fin (k + 1) => x i := by
        funext i
        simp only [Fin.init, Fin.val_castSucc]
        exact Function.update_of_ne (by omega) _ _
      rw [linearIndependent_finSucc', ini]
      refine ⟨ind, ?_⟩
      simp only [Fin.val_last, Function.update_self]
      exact hc

/-- Step 2: several inputs can be reduced to one (Heymann). -/
lemma heymann (hn : 0 < n) (h : Controllable A B) :
    ∃ (w : V m) (F₁ : Matrix (Fin m) (Fin n) ℝ), Controllable (A + B * F₁) (one (B *ᵥ w)) := by
  obtain ⟨w, hw⟩ : ∃ w, B *ᵥ w ≠ 0 := by
    by_contra all
    push Not at all
    have t := whole h ⊥ (fun u => by simp [all u]) (fun x hx => by
      rw [(Submodule.mem_bot ℝ).mp hx, mulVec_zero]; exact Submodule.zero_mem _)
    have := congrArg (fun S : Submodule ℝ (V n) => Module.finrank ℝ S) t
    simp only [finrank_bot, finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨x, u, x0, step, ind⟩ := chain h hw (n - 1) (by omega)
  have ind' : LinearIndependent ℝ (fun i : Fin n => x i) := by
    have := ind.comp (Fin.cast (by omega : n = n - 1 + 1)) (Fin.cast_injective _)
    exact this
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let β := basisOfLinearIndependentOfCardEqFinrank ind' (by simp)
  have hβ : ∀ i : Fin n, β i = x i := fun i => by simp [β]
  let F₁ := LinearMap.toMatrix' (β.constr ℝ fun i : Fin n => if (i : ℕ) + 1 < n then u i else 0)
  have hF : ∀ i, i + 1 < n → F₁ *ᵥ x i = u i := fun i hi => by
    have := β.constr_basis ℝ (fun i : Fin n => if (i : ℕ) + 1 < n then u i else 0) ⟨i, by omega⟩
    rw [hβ] at this
    simp only [F₁, LinearMap.toMatrix'_mulVec]
    rw [this, ite_eq_left hi]
  refine ⟨w, F₁, (one_rows _ _).mpr fun y hy => ?_⟩
  have pw : ∀ k < n, (A + B * F₁) ^ k *ᵥ (B *ᵥ w) = x k := by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero, one_mulVec, x0]
    | succ k ih =>
      intro hk
      rw [pow_succ', ← mulVec_mulVec, ih (by omega), add_mulVec, ← mulVec_mulVec, hF k hk,
        step k (by omega)]
  have z : ∀ v : V n, y ⬝ᵥ v = 0 := fun v => by
    rw [← β.sum_repr v, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dotProduct_smul, hβ, ← pw i i.isLt, hy i i.isLt, smul_zero]
  exact dotProduct_eq_zero _ z

lemma place (h : Controllable A B) {p : ℝ[X]} (hp : p.Monic) (dp : p.natDegree = n) :
    ∃ F : Matrix (Fin m) (Fin n) ℝ, (A + B * F).charpoly = p := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    refine ⟨0, ?_⟩
    rw [hp.natDegree_eq_zero.mp dp]
    exact (charpoly_monic _).natDegree_eq_zero.mp (by simp)
  obtain ⟨w, F₁, h₁⟩ := heymann hn h
  obtain ⟨f, hf⟩ := oneInput h₁ hp dp
  refine ⟨F₁ + vecMulVec w f, ?_⟩
  rw [← hf, Matrix.mul_add, mul_vecMulVec, add_assoc]
end several

/-! ### Step 3: the converse, and stability -/
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

lemma charpoly_cx (M : Matrix (Fin n) (Fin n) ℝ) : (cx M).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

lemma root_of_row {M : Matrix (Fin n) (Fin n) ℂ} {l : ℂ} {y : Fin n → ℂ} (ne : y ≠ 0)
    (h : y ᵥ* M = l • y) : M.charpoly.IsRoot l := by
  rw [IsRoot, eval_charpoly]
  refine exists_vecMul_eq_zero_iff.mp ⟨y, ne, ?_⟩
  rw [vecMul_sub, h, scalar_apply, ← smul_one_eq_diagonal, vecMul_smul, vecMul_one, sub_self]

lemma fixed_eigenvalue (h : ¬ Controllable A B) :
    ∃ l : ℂ, ∀ F : Matrix (Fin m) (Fin n) ℝ, (cx (A + B * F)).charpoly.IsRoot l := by
  obtain ⟨l, y, ne, hA, hB⟩ := not_not.mp (mt ((hautus A B).1.out 1 2).mpr h)
  refine ⟨l, fun F => root_of_row ne ?_⟩
  have e : cx (A + B * F) = cx A + cx B * cx F := by
    rw [← cx_mul]; ext i j; simp
  rw [e, vecMul_add, ← vecMul_vecMul, hB, zero_vecMul, add_zero, hA]

lemma stable_of_charpoly {M : Matrix (Fin n) (Fin n) ℝ} (h : M.charpoly = (X + C 1) ^ n) :
    Stable M := by
  intro z hz
  change (cx M).charpoly.IsRoot z at hz
  rw [charpoly_cx, h, IsRoot, Polynomial.map_pow, eval_pow] at hz
  have := eq_zero_of_pow_eq_zero hz
  simp only [Polynomial.map_add, map_X, eval_add, eval_X, map_one] at this
  rw [eq_neg_of_add_eq_zero_left this]; simp

/-- `ana.control.poles.proof`: controllable pairs are those for which the characteristic polynomial
can be prescribed; a controllable pair has a feedback for which all solutions tend to `0`. -/
theorem poles :
    (Controllable A B ↔ ∀ p : ℝ[X], p.Monic → p.natDegree = n →
      ∃ F : Matrix (Fin m) (Fin n) ℝ, (A + B * F).charpoly = p) ∧
    (Controllable A B → ∃ F : Matrix (Fin m) (Fin n) ℝ, Stable (A + B * F) ∧
      ∀ x : ℝ → V n, (∀ t, 0 ≤ t → HasDerivWithinAt x ((A + B * F) *ᵥ x t) (Ici 0) t) →
        Filter.Tendsto x Filter.atTop (𝓝 0)) := by
  refine ⟨⟨fun h p hp dp => place h hp dp, fun h => ?_⟩, fun h => ?_⟩
  · by_contra nc
    obtain ⟨l, hl⟩ := fixed_eigenvalue A B nc
    obtain ⟨c, hc⟩ : ∃ c : ℝ, l - c ≠ 0 := by
      by_cases z : l = 0
      · exact ⟨1, by simp [z]⟩
      · exact ⟨0, by simpa using z⟩
    obtain ⟨F, hF⟩ := h ((X - C c) ^ n) ((monic_X_sub_C c).pow n) (by simp [natDegree_pow])
    have := hl F
    rw [charpoly_cx, hF, IsRoot, Polynomial.map_pow, eval_pow] at this
    refine pow_ne_zero n hc ?_
    simpa using this
  · obtain ⟨F, hF⟩ := place h ((monic_X_add_C (1:ℝ)).pow n) (by simp [natDegree_pow])
    have st := stable_of_charpoly hF
    refine ⟨F, st, fun x hx => (Decay.tendsto_zero st (x 0)).congr' ?_⟩
    exact (Filter.eventually_ge_atTop 0).mono fun t ht => (Decay.freeDeriv _ hx t ht).symm

end Arche.Lessons.Control.Poles
