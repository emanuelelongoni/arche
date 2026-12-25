import Arche.Lessons.First.G1Between.Sides
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

/-!
A closed path crosses a hyperplane an even number of times, and Pasch's statement about a triangle.
-/

namespace Arche.Lessons.First.G1Between.Polygon

open Arche.Lessons.First.G1Affine.Frames Sides

variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X]

/-- The sign `ε = 1` or `ε = -1` that says on which side of `{f = 0}` the point lies. -/
def sign (f : X →ᵃ[K] K) (P : X) : ℤ := if 0 < f P then 1 else -1

omit [IsStrictOrderedRing K] in
theorem sign_mul_self (f : X →ᵃ[K] K) (P : X) : sign f P * sign f P = 1 := by
  unfold sign; split_ifs <;> rfl

open Classical in
/-- The idea: `[P, Q]` meets the hyperplane exactly when the product of the signs is `-1`. -/
theorem sign_mul_sign {f : X →ᵃ[K] K} {P Q : X} (hP : f P ≠ 0) (hQ : f Q ≠ 0) :
    sign f P * sign f Q = if (segment K P Q ∩ {R | f R = 0}).Nonempty then -1 else 1 := by
  simp only [meets_iff hP hQ, DifferentSides, sign]
  rcases hP.lt_or_gt with h | h <;> rcases hQ.lt_or_gt with h' | h' <;>
    simp [h, h', h.not_gt, h'.not_gt]

/-- In `(ε_1 ε_2)(ε_2 ε_3) ... (ε_n ε_1)` every `ε_i` occurs exactly twice. -/
theorem prod_cyclic (e : ℕ → ℤ) (n : ℕ) (hc : e (n + 1) = e 1) :
    ∏ i ∈ Finset.Icc 1 n, e i * e (i + 1) = ∏ i ∈ Finset.Icc 1 n, e i * e i := by
  have shift : ∀ m, e 1 * ∏ i ∈ Finset.Icc 1 m, e (i + 1) =
      (∏ i ∈ Finset.Icc 1 m, e i) * e (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ih]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  by_cases h0 : e 1 = 0
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨le_rfl, hn⟩) h0, zero_mul, zero_mul]
  · congr 1
    refine mul_left_cancel₀ h0 ?_
    rw [shift n, hc, mul_comm]

/-- Step 1: part (a). -/
theorem even_crossings {H : Set X} (hH : IsWall K H) (n : ℕ) (P : ℕ → X)
    (hP : ∀ i, 1 ≤ i → i ≤ n → P i ∉ H) (hc : P (n + 1) = P 1) :
    Even {i | 1 ≤ i ∧ i ≤ n ∧ (segment K (P i) (P (i + 1)) ∩ H).Nonempty}.ncard := by
  classical
  obtain ⟨f, -, rfl⟩ := hH
  have hP' : ∀ i ∈ Finset.Icc 1 n, f (P i) ≠ 0 ∧ f (P (i + 1)) ≠ 0 := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    refine ⟨hP i h1 h2, ?_⟩
    rcases h2.eq_or_lt with rfl | h
    · rw [hc]; exact hP 1 le_rfl h1
    · exact hP (i + 1) (by omega) h
  have hset : {i | 1 ≤ i ∧ i ≤ n ∧ (segment K (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty} =
      ((Finset.Icc 1 n).filter fun i =>
        (segment K (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty : Finset ℕ) := by
    ext i; simp [and_assoc]
  rw [hset, Set.ncard_coe_finset]
  set m := ((Finset.Icc 1 n).filter fun i =>
    (segment K (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty).card with hm
  -- `(-1)^m` is the product of the `ε_i ε_{i+1}`
  have h1 : (-1 : ℤ) ^ m = ∏ i ∈ Finset.Icc 1 n, sign f (P i) * sign f (P (i + 1)) := by
    rw [Finset.prod_congr rfl fun i hi => sign_mul_sign (hP' i hi).1 (hP' i hi).2,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [prod_cyclic (fun i => sign f (P i)) n (by simp only [hc])] at h1
  simp only [sign_mul_self, Finset.prod_const_one] at h1
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A hyperplane `Q + U` of a space of dimension `n` is given by one affine function: `V / U` has the
dimension 1, and `f(R)` is the class of `R - Q` in it. -/
theorem exists_function {n : ℕ} (hd : HasDim K V n) {H : Set X} (hH : IsHyperplane K n H) :
    ∃ f : X →ᵃ[K] K, (∃ A B, f A ≠ f B) ∧ H = {P | f P = 0} := by
  obtain ⟨Q, U, rfl, hU⟩ := hH
  have := hd.1
  have h1 : Module.finrank K (V ⧸ U) = Module.finrank K K := by
    have := U.finrank_quotient_add_finrank
    rw [hd.2] at this
    rw [Module.finrank_self]
    omega
  let e : (V ⧸ U) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ h1
  let L : V →ₗ[K] K := e.toLinearMap ∘ₗ U.mkQ
  have hL : ∀ v, L v = 0 ↔ v ∈ U := fun v => by simp [L]
  let f : X →ᵃ[K] K :=
    { toFun := fun R => L (R -ᵥ Q)
      linear := L
      map_vadd' := fun R v => by rw [vadd_vsub_assoc, map_add]; rfl }
  have hf : ∀ R, f R = L (R -ᵥ Q) := fun _ => rfl
  refine ⟨f, ?_, Set.ext fun R => ?_⟩
  · -- a vector outside `U`
    obtain ⟨v, hv⟩ : ∃ v, v ∉ U := by
      by_contra h
      push Not at h
      rw [(Submodule.eq_top_iff' (p := U)).2 h, finrank_top, hd.2] at hU
      omega
    refine ⟨v +ᵥ Q, Q, ?_⟩
    rw [hf, hf, vadd_vsub, vsub_self, map_zero]
    exact fun h => hv ((hL v).1 h)
  · change R ∈ flat Q U ↔ f R = 0
    rw [hf, hL]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [vadd_vsub]
    · exact fun h => ⟨_, h, (vsub_vadd _ _).symm⟩

/-- Step 2, without the condition that `A`, `B`, `C` are not on one line (see the remark). -/
theorem triangle (hd : HasDim K V 2) (A B C : X) {l : Set X} (hl : IsHyperplane K 2 l)
    (hA : A ∉ l) (hB : B ∉ l) (hC : C ∉ l) :
    (¬ (segment K A B ∩ l).Nonempty ∧ ¬ (segment K B C ∩ l).Nonempty ∧
      ¬ (segment K C A ∩ l).Nonempty) ∨
    {i : Fin 3 | (segment K (![A, B, C] i) (![B, C, A] i) ∩ l).Nonempty}.ncard = 2 := by
  classical
  -- the closed path `A, B, C, A`
  let P : ℕ → X := fun i => if i = 2 then B else if i = 3 then C else A
  have h := even_crossings (K := K) (exists_function hd hl) 3 P
    (fun i h1 h3 => by interval_cases i <;> simpa [P]) (by simp [P])
  have h3 : {i | 1 ≤ i ∧ i ≤ 3 ∧ (segment K (P i) (P (i + 1)) ∩ l).Nonempty} =
      (fun i : Fin 3 => (i : ℕ) + 1) ''
        {i : Fin 3 | (segment K (![A, B, C] i) (![B, C, A] i) ∩ l).Nonempty} := by
    ext i
    constructor
    · rintro ⟨h1, h2, h⟩
      refine ⟨⟨i - 1, by omega⟩, ?_, by simp only; omega⟩
      interval_cases i <;> simpa [P] using h
    · rintro ⟨j, hj, rfl⟩
      refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      fin_cases j <;> simpa [P] using hj
  rw [h3, Set.ncard_image_of_injective _ fun i j h => Fin.ext (Nat.succ_injective h)] at h
  -- an even number that is at most 3 is 0 or 2
  set S := {i : Fin 3 | (segment K (![A, B, C] i) (![B, C, A] i) ∩ l).Nonempty} with hS
  have hle : S.ncard ≤ 3 := by simpa using Set.ncard_le_ncard (Set.subset_univ S)
  obtain ⟨k, hk⟩ := h
  have h02 : S.ncard = 0 ∨ S.ncard = 2 := by omega
  refine h02.imp_left fun h0 => ?_
  have he : S = ∅ := (Set.ncard_eq_zero).1 h0
  have hn : ∀ i, i ∉ S := fun i => by simp [he]
  exact ⟨hn 0, hn 1, hn 2⟩

/-- Certifies `geo.between.polygon.proof`. -/
theorem polygon :
    -- (a) `P_1, ..., P_n` lie outside the hyperplane `H`, and `P_{n+1} = P_1`
    (∀ H : Set X, IsWall K H → ∀ (n : ℕ) (P : ℕ → X), 2 ≤ n →
      (∀ i, 1 ≤ i → i ≤ n → P i ∉ H) → P (n + 1) = P 1 →
      Even {i | 1 ≤ i ∧ i ≤ n ∧ (segment K (P i) (P (i + 1)) ∩ H).Nonempty}.ncard) ∧
    -- (b) the space is a plane, `A`, `B`, `C` do not lie on one line, and the line `Q + U` contains
    -- none of them
    (HasDim K V 2 → ∀ A B C : X,
      (¬ ∃ (Q : X) (U : Submodule K V), Module.finrank K U = 1 ∧
        A ∈ flat Q U ∧ B ∈ flat Q U ∧ C ∈ flat Q U) →
      ∀ (Q : X) (U : Submodule K V), Module.finrank K U = 1 →
        A ∉ flat Q U → B ∉ flat Q U → C ∉ flat Q U →
        -- none of the segments `[A, B]`, `[B, C]`, `[C, A]` meets the line, or exactly two do
        (¬ (segment K A B ∩ flat Q U).Nonempty ∧ ¬ (segment K B C ∩ flat Q U).Nonempty ∧
          ¬ (segment K C A ∩ flat Q U).Nonempty) ∨
        {i : Fin 3 | (segment K (![A, B, C] i) (![B, C, A] i) ∩ flat Q U).Nonempty}.ncard = 2) :=
  ⟨fun _ hH n P _ hP hc => even_crossings hH n P hP hc, fun hd A B C _ Q U hU hA hB hC =>
    triangle hd A B C ⟨Q, U, rfl, by omega⟩ hA hB hC⟩

end Arche.Lessons.First.G1Between.Polygon
