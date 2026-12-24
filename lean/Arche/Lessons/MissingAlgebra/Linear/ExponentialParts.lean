import Mathlib
import Arche.Lessons.Operator.JordanChevalley
import Arche.Lessons.Operator.Jordan

namespace Arche.Lessons.MissingAlgebra.Linear.ExponentialParts
open Module Matrix
open Arche.Lessons.Operator.Diagonal (Diag)
open Arche.Lessons.Operator.JordanChevalley (Pair decomposition)
open Arche.Lessons.Operator.Chains (Idx)
open scoped Nat Matrix.Norms.Operator

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
lemma app (f g : End ℂ V) (v : V) : (f * g) v = f (g v) := rfl

/-- Operators as matrices in a basis. -/
def mat : End ℂ V ≃ₐ[ℂ] Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
  LinearMap.toMatrixAlgEquiv (finBasis ℂ V)

/-- The exponential of an operator, computed in a basis. The lemma `series` characterises it without
a basis. -/
def expo (T : End ℂ V) : End ℂ V := mat.symm (NormedSpace.exp (mat T))

/-- `e^T` is the sum of the series of `T^k / k!`: each coordinate converges. -/
lemma series (T : End ℂ V) (f : Dual ℂ V) (v : V) :
    HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) * f ((T ^ k) v)) (f (expo T v)) := by
  let ψ : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => f (mat.symm M v)
      map_add' := fun A B => by rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun a A => by
        rw [map_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (mat T)).map ψ
    ψ.continuous_of_finiteDimensional
  have e : (fun k : ℕ => ((k ! : ℂ)⁻¹) * f ((T ^ k) v)) =
      ψ ∘ fun k => ((k ! : ℂ)⁻¹) • mat T ^ k := by
    ext k
    change _ = ψ _
    rw [map_smul, smul_eq_mul]
    change _ = _ * f (mat.symm (mat T ^ k) v)
    rw [← map_pow, AlgEquiv.symm_apply_apply]
  rw [e]; exact h

/-- Two operators with the same coordinates are equal. -/
lemma sep {S T : End ℂ V} (h : ∀ (f : Dual ℂ V) v, f (S v) = f (T v)) : S = T := by
  ext v
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  exact fun f => by rw [map_sub, h, sub_self]

lemma expo_add {A B : End ℂ V} (h : Commute A B) : expo (A + B) = expo A * expo B := by
  unfold expo
  rw [map_add, Matrix.exp_add_of_commute _ _ (h.map mat), map_mul]

lemma expo_zero : expo (0 : End ℂ V) = 1 := by
  unfold expo; rw [map_zero, NormedSpace.exp_zero, map_one]

/-- `e^A` is invertible with the inverse `e^{-A}`. -/
lemma expo_unit (A : End ℂ V) : IsUnit (expo A) := by
  have a : expo A * expo (-A) = 1 := by
    rw [← expo_add (Commute.refl A).neg_right, add_neg_cancel, expo_zero]
  have b : expo (-A) * expo A = 1 := by
    rw [← expo_add (Commute.refl A).neg_left, neg_add_cancel, expo_zero]
  exact ⟨⟨_, _, a, b⟩, rfl⟩

lemma expo_comm {A B : End ℂ V} (h : Commute A B) : Commute A (expo B) := by
  have := ((h.map mat).exp_right).map mat.symm
  rwa [AlgEquiv.symm_apply_apply] at this

/-- Step 1, the value on an eigenvector. -/
lemma expo_eigen {D : End ℂ V} {v : V} {a : ℂ} (h : D v = a • v) :
    expo D v = Complex.exp a • v := by
  have pow (k : ℕ) : (D ^ k) v = a ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', app, ih, map_smul, h, smul_smul, pow_succ]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  have s := series D f v
  have t : HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) * f ((D ^ k) v)) (Complex.exp a * f v) := by
    have := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right (f v)
    rw [← Complex.exp_eq_exp_ℂ] at this
    convert this using 2 with k
    rw [pow, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [map_sub, s.unique t, map_smul, smul_eq_mul, sub_self]

/-- Step 1. The exponential of a diagonalisable operator is diagonalisable. -/
lemma expo_diag {D : End ℂ V} (h : Diag D) : Diag (expo D) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun i => (hb i).elim fun a ha => ⟨_, expo_eigen ha⟩⟩

/-- The factor `P = 1 + N/2 + N²/6 + ⋯`, cut off at `r` terms. -/
def factor (N : End ℂ V) (r : ℕ) : End ℂ V :=
  ∑ k ∈ Finset.range r, (((k + 1)! : ℂ)⁻¹) • N ^ k

/-- Step 2, the finite series. -/
lemma expo_nil {N : End ℂ V} {r : ℕ} (h : N ^ r = 0) : expo N - 1 = N * factor N r := by
  have big (k : ℕ) (hk : r ≤ k) : N ^ k = 0 := pow_eq_zero_of_le hk h
  have fin : expo N = ∑ k ∈ Finset.range (r + 1), ((k ! : ℂ)⁻¹) • N ^ k := by
    apply sep
    intro f v
    refine (series N f v).unique ?_
    have : f ((∑ k ∈ Finset.range (r + 1), ((k ! : ℂ)⁻¹) • N ^ k) v) =
        ∑ k ∈ Finset.range (r + 1), ((k ! : ℂ)⁻¹) * f ((N ^ k) v) := by
      rw [LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [this]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [big k (by simp at hk; omega), LinearMap.zero_apply, map_zero, mul_zero]
  rw [fin, Finset.sum_range_succ', factor, Finset.mul_sum]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, pow_succ']

omit [FiniteDimensional ℂ V] in
lemma factor_comm (N : End ℂ V) (r : ℕ) : Commute N (factor N r) :=
  Commute.sum_right _ _ _ fun k _ => ((Commute.refl N).pow_right k).smul_right _

omit [FiniteDimensional ℂ V] in
/-- Step 2. `P = 1 + Q` with a nilpotent `Q`, so `P` is invertible. -/
lemma factor_unit {N : End ℂ V} {r : ℕ} (h : N ^ r = 0) : IsUnit (factor N (r + 1)) := by
  have split : factor N (r + 1) =
      1 + N * ∑ k ∈ Finset.range r, (((k + 1 + 1)! : ℂ)⁻¹) • N ^ k := by
    rw [factor, Finset.sum_range_succ', add_comm, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, pow_succ']
  have c : Commute N (∑ k ∈ Finset.range r, (((k + 1 + 1)! : ℂ)⁻¹) • N ^ k) :=
    Commute.sum_right _ _ _ fun k _ => ((Commute.refl N).pow_right k).smul_right _
  rw [split]
  exact (c.isNilpotent_mul_right ⟨r, h⟩).isUnit_one_add

/-- Steps 1 to 3 for a commuting pair: the exponential of a sum splits, and the second part is
`e^D P N` with invertible `e^D` and `P`. -/
lemma parts {D N : End ℂ V} (c : Commute D N) (hD : Diag D) (hN : IsNilpotent N) :
    Pair (expo (D + N)) (expo D, expo D * (expo N - 1)) ∧
      ∃ P : End ℂ V, IsUnit P ∧ Commute N P ∧ Commute D P ∧ expo N - 1 = N * P ∧
        ∃ r, P = factor N r := by
  obtain ⟨r, hr⟩ := hN
  have hr' : N ^ (r + 1) = 0 := by rw [pow_succ, hr, zero_mul]
  have e := expo_nil hr'
  have cDP : Commute D (factor N (r + 1)) :=
    Commute.sum_right _ _ _ fun k _ => (c.pow_right k).smul_right _
  have cDE : Commute D (expo N - 1) := (expo_comm c).sub_right (Commute.one_right _)
  have cEE : Commute (expo D) (expo N - 1) := (expo_comm cDE.symm).symm
  refine ⟨⟨?_, ?_, expo_diag hD, ?_⟩, _, factor_unit hr, factor_comm N _, cDP, e, _, rfl⟩
  · rw [expo_add c, mul_sub, mul_one, add_sub_cancel]
  · exact (Commute.refl _).mul_right cEE
  · -- The power `r` of a product of commuting operators contains `N ^ r = 0`.
    refine cEE.isNilpotent_mul_left ?_
    rw [e]
    exact (factor_comm N _).isNilpotent_mul_right ⟨r, hr⟩

/-- The uniqueness of the splitting, cited from `lin.operator.jordan-chevalley`. -/
lemma unique (T : End ℂ V) {p q : End ℂ V × End ℂ V} (hp : Pair T p) (hq : Pair T q) : p = q :=
  (decomposition T (IsAlgClosed.splits _)).1.unique hp hq

/-- Step 4. An operator is diagonalisable iff its nilpotent part is zero. -/
lemma diag_iff {T D N : End ℂ V} (h : Pair T (D, N)) : Diag T ↔ N = 0 := by
  constructor
  · intro d
    have : Pair T (T, 0) := ⟨(add_zero T).symm, Commute.zero_right _, d, IsNilpotent.zero⟩
    exact congrArg Prod.snd (unique T h this)
  · rintro rfl
    have e : T = D := by simpa using h.1
    rw [e]; exact h.2.2.1

/-- A decomposition of the space into Jordan blocks of `T`, in the form of `lin.operator.jordan`:
`v i, (T - z i) (v i), …` is a basis of block `i`, of size `m i`. -/
structure Blocks (T : End ℂ V) (I : Type) where
  z : I → ℂ
  m : I → ℕ
  v : I → V
  pos : ∀ i, 0 < m i
  stop : ∀ i, ((T - z i • 1) ^ m i) (v i) = 0
  b : Basis (Idx m) ℂ V
  hb : ∀ i j, b ⟨i, j⟩ = ((T - z i • 1) ^ j.val) (v i)

lemma exists_blocks (T : End ℂ V) : ∃ (I : Type) (_ : Fintype I), Nonempty (Blocks T I) := by
  obtain ⟨I, fI, z, m, v, pos, stop, b, hb⟩ :=
    Arche.Lessons.Operator.Jordan.blocks T (IsAlgClosed.splits _)
  exact ⟨I, fI, ⟨⟨z, m, v, pos, stop, b, fun i j => (hb i j).1⟩⟩⟩

/-- The number of blocks of size `k` for the eigenvalue `a`. -/
def number {T : End ℂ V} {I : Type} [Fintype I] (B : Blocks T I) (a : ℂ) (k : ℕ) : ℕ :=
  by classical exact (Finset.univ.filter fun i => B.z i = a ∧ B.m i = k).card

omit [FiniteDimensional ℂ V] in
/-- The number does not depend on the decomposition: it is a difference of ranks. -/
lemma number_eq {T : End ℂ V} {I J : Type} [Fintype I] [Fintype J] (A : Blocks T I)
    (B : Blocks T J) (a : ℂ) {k : ℕ} (hk : 1 ≤ k) : number A a k = number B a k := by
  classical
  have split {L : Type} [Fintype L] (C : Blocks T L) :
      (∑ i, if C.z i = a ∧ (k - 1) + 1 ≤ C.m i then 1 else 0) =
        number C a k + ∑ i, if C.z i = a ∧ k + 1 ≤ C.m i then 1 else 0 := by
    rw [number, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (by congr) fun i _ => ?_
    by_cases h : C.z i = a
    · simp only [h, true_and]; split_ifs <;> omega
    · simp [h]
  have ranks {L : Type} [Fintype L] (C : Blocks T L) (l : ℕ) :=
    Arche.Lessons.Operator.Jordan.blockCount T C.z C.m C.v C.stop C.b C.hb a l
  have a1 := split A
  have b1 := split B
  rw [ranks A, ranks A] at a1
  rw [ranks B, ranks B] at b1
  omega

omit [FiniteDimensional ℂ V] in
/-- A chain `v, S v, …, S^(m-1) v` with nonzero last member and `S^m v = 0` is independent. -/
lemma chain {S : End ℂ V} {v : V} {m : ℕ} (last : (S ^ (m - 1)) v ≠ 0) (stop : (S ^ m) v = 0) :
    LinearIndependent ℂ fun j : Fin m => (S ^ j.val) v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    -- Apply `S^(m-1-j)`: the earlier coefficients are zero and the later vectors vanish.
    have h := congrArg (S ^ (m - 1 - j.val)) hc
    rw [map_sum, map_zero, Finset.sum_eq_single j] at h
    · rw [map_smul, ← app, ← pow_add,
        show m - 1 - j.val + j.val = m - 1 by omega] at h
      exact (smul_eq_zero.mp h).resolve_right last
    · intro i _ ne
      rcases lt_or_gt_of_ne ne with l | l
      · rw [ih i l, zero_smul, map_zero]
      · rw [map_smul, ← app, ← pow_add,
          show m - 1 - j.val + i.val = (m - 1 - j.val + i.val - m) + m by
            have := Fin.lt_def.mp l; omega,
          pow_add, app, stop, map_zero, smul_zero]
    · simp

/-- Step 5. On each block of `T` the diagonalisable part is the eigenvalue, and the vectors
`v, S v, S² v, …` with `S = e^T - e^z` again form a basis of the block. So the blocks of `T` are the
blocks of `e^T`, with the same sizes. -/
lemma transfer {D N : End ℂ V} (c : Commute D N) (hD : Diag D) (hN : IsNilpotent N) {I : Type}
    [Fintype I] (B : Blocks (D + N) I) :
    ∃ B' : Blocks (expo (D + N)) I, (∀ i, B'.z i = Complex.exp (B.z i)) ∧ ∀ i, B'.m i = B.m i := by
  classical
  -- The operator that is `z i` on block `i` is the diagonalisable part, by uniqueness.
  have next (i) (j : Fin (B.m i)) : (D + N) (B.b ⟨i, j⟩) - B.z i • B.b ⟨i, j⟩ =
      ((D + N - B.z i • 1) ^ (j.val + 1)) (B.v i) := by
    rw [pow_succ', app, ← B.hb]; simp
  let D' : End ℂ V := B.b.constr ℂ fun x => B.z x.1 • B.b x
  have hD' (x) : D' (B.b x) = B.z x.1 • B.b x := by simp [D']
  have chainD' (i) (k : ℕ) : D' (((D + N - B.z i • 1) ^ k) (B.v i)) =
      B.z i • ((D + N - B.z i • 1) ^ k) (B.v i) := by
    by_cases hk : k < B.m i
    · have := hD' ⟨i, ⟨k, hk⟩⟩
      rwa [B.hb] at this
    · have z : ((D + N - B.z i • 1) ^ k) (B.v i) = 0 := by
        rw [show k = (k - B.m i) + B.m i by omega, pow_add, app, B.stop, map_zero]
      rw [z, map_zero, smul_zero]
  have step (i) (k : ℕ) : (D + N - D') (((D + N - B.z i • 1) ^ k) (B.v i)) =
      ((D + N - B.z i • 1) ^ (k + 1)) (B.v i) := by
    rw [LinearMap.sub_apply, chainD', pow_succ', app]; simp
  have steps (i) (l k : ℕ) : ((D + N - D') ^ l) (((D + N - B.z i • 1) ^ k) (B.v i)) =
      ((D + N - B.z i • 1) ^ (k + l)) (B.v i) := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ', app, ih, step]; rfl
  have other : Pair (D + N) (D', D + N - D') := by
    refine ⟨by simp, ?_, Arche.Lessons.Operator.Diagonal.reindex B.b fun x => ⟨_, hD' x⟩, ⟨∑ i, B.m i, ?_⟩⟩
    · apply B.b.ext
      rintro ⟨i, j⟩
      change D' ((D + N - D') (B.b ⟨i, j⟩)) = (D + N - D') (D' (B.b ⟨i, j⟩))
      rw [hD', map_smul, B.hb, step, chainD']
    · apply B.b.ext
      rintro ⟨i, j⟩
      have le : B.m i ≤ ∑ i, B.m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [B.hb, steps, show j.val + ∑ i, B.m i = (j.val + ∑ i, B.m i - B.m i) + B.m i by omega,
        pow_add, app, B.stop, map_zero, LinearMap.zero_apply]
  have same : D = D' ∧ N = D + N - D' := by
    have := unique (D + N) (p := (D, N)) ⟨rfl, c, hD, hN⟩ other
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  obtain ⟨-, P, uP, cNP, cDP, eP, r, hP⟩ := parts c hD hN
  -- On the eigenspace of `D` for `z` we have `e^T - e^z = e^z P N`.
  have act (a : ℂ) (w : V) (hw : D w = a • w) :
      (expo (D + N) - Complex.exp a • 1) w = Complex.exp a • (P * N) w := by
    have h1 : D (expo N w) = a • expo N w := by
      have := LinearMap.congr_fun (expo_comm c) w
      change D (expo N w) = expo N (D w) at this
      rw [this, hw, map_smul]
    have h2 : expo N w = w + (P * N) w := by
      have := LinearMap.congr_fun eP w
      rw [cNP.eq, LinearMap.sub_apply, one_apply_eq_self] at this
      rw [← this]; abel
    rw [expo_add c, LinearMap.sub_apply, app, expo_eigen h1, h2, smul_add]
    simp
  have cDQ : Commute D (P * N) := cDP.mul_right c
  have acts (a : ℂ) (w : V) (hw : D w = a • w) (k : ℕ) :
      ((expo (D + N) - Complex.exp a • 1) ^ k) w = Complex.exp a ^ k • (P ^ k) ((N ^ k) w) := by
    have pow : (P ^ k) ((N ^ k) w) = ((P * N) ^ k) w := by rw [cNP.symm.mul_pow]; rfl
    rw [pow]
    clear pow
    induction k with
    | zero => simp
    | succ k ih =>
      have e : D (((P * N) ^ k) w) = a • ((P * N) ^ k) w := by
        have := LinearMap.congr_fun (cDQ.pow_right k) w
        change D (((P * N) ^ k) w) = ((P * N) ^ k) (D w) at this
        rw [this, hw, map_smul]
      rw [pow_succ', app, ih, map_smul, act a _ e, smul_smul, pow_succ (P * N) k,
        ← pow_succ, (Commute.refl (P * N)).pow_left k |>.eq]
      rfl
  have eig (i) : D (B.v i) = B.z i • B.v i := by
    have := chainD' i 0
    rw [← same.1] at this; simpa using this
  have nil (i) (k : ℕ) : (N ^ k) (B.v i) = ((D + N - B.z i • 1) ^ k) (B.v i) := by
    have := steps i k 0
    rw [← same.2] at this; simpa using this
  -- The new chain in block `i` ends at the same length.
  let x (i : I) (k : ℕ) : V := ((expo (D + N) - Complex.exp (B.z i) • 1) ^ k) (B.v i)
  have stop (i) : x i (B.m i) = 0 := by
    change ((expo (D + N) - Complex.exp (B.z i) • 1) ^ B.m i) (B.v i) = 0
    rw [acts _ _ (eig i), nil, B.stop, map_zero, smul_zero]
  have last (i) : x i (B.m i - 1) ≠ 0 := by
    change ((expo (D + N) - Complex.exp (B.z i) • 1) ^ (B.m i - 1)) (B.v i) ≠ 0
    rw [acts _ _ (eig i), nil, ← B.hb i ⟨B.m i - 1, Nat.sub_lt (B.pos i) one_pos⟩]
    refine smul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) fun h => ?_
    exact B.b.ne_zero _ (((Module.End.isUnit_iff _).mp (uP.pow (B.m i - 1))).1 (h.trans (map_zero _).symm))
  -- The block is mapped to itself.
  let U (i : I) : Submodule ℂ V := Submodule.span ℂ (Set.range fun j : Fin (B.m i) => B.b ⟨i, j⟩)
  have inN (i) (w) (hw : w ∈ U i) : N w ∈ U i := by
    refine (Submodule.span_le (p := (U i).comap N)).mpr ?_ hw
    rintro _ ⟨j, rfl⟩
    change N (B.b ⟨i, j⟩) ∈ U i
    rw [show N (B.b ⟨i, j⟩) = _ from LinearMap.congr_fun same.2 _, B.hb, step]
    by_cases h : j.val + 1 < B.m i
    · rw [← B.hb i ⟨j.val + 1, h⟩]; exact Submodule.subset_span ⟨_, rfl⟩
    · rw [show j.val + 1 = B.m i by omega, B.stop]; exact Submodule.zero_mem _
  have inNk (i) (k : ℕ) (w) (hw : w ∈ U i) : (N ^ k) w ∈ U i := by
    induction k with
    | zero => exact hw
    | succ k ih => rw [pow_succ', app]; exact inN i _ ih
  have inP (i) (w) (hw : w ∈ U i) : P w ∈ U i := by
    rw [hP, factor, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (inNk i k w hw)
  have inPk (i) (k : ℕ) (w) (hw : w ∈ U i) : (P ^ k) w ∈ U i := by
    induction k with
    | zero => exact hw
    | succ k ih => rw [pow_succ', app]; exact inP i _ ih
  have vin (i) : B.v i ∈ U i := by
    have : B.b ⟨i, ⟨0, B.pos i⟩⟩ = B.v i := by rw [B.hb]; simp
    exact this ▸ Submodule.subset_span ⟨_, rfl⟩
  have xin (i) (k) : x i k ∈ U i := by
    change ((expo (D + N) - Complex.exp (B.z i) • 1) ^ k) (B.v i) ∈ U i
    rw [acts _ _ (eig i)]
    exact Submodule.smul_mem _ _ (inPk i k _ (inNk i k _ (vin i)))
  -- `m` independent vectors in a space of dimension `m` span it.
  have full (i) : Submodule.span ℂ (Set.range fun j : Fin (B.m i) => x i j.val) = U i := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact xin i _
    · rw [finrank_span_eq_card (chain (last i) (stop i)),
        show finrank ℂ (U i) = _ from finrank_span_eq_card (B.b.linearIndependent.comp
          (fun j : Fin (B.m i) => (⟨i, j⟩ : Idx B.m)) fun a b h => by simpa using h)]
  have top : ⊤ ≤ Submodule.span ℂ (Set.range fun y : Idx B.m => x y.1 y.2.val) := by
    rw [← B.b.span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have h : B.b ⟨i, j⟩ ∈ U i := Submodule.subset_span ⟨j, rfl⟩
    rw [← full i] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨i, j⟩, rfl⟩
  exact ⟨⟨fun i => Complex.exp (B.z i), B.m, B.v, B.pos, stop,
    basisOfTopLeSpanOfCardEqFinrank _ top (finrank_eq_card_basis B.b).symm,
    fun i j => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩, fun _ => rfl, fun _ => rfl⟩

/-- lin.further.exponential-parts.proof. The first clause says that `expo` is the sum of the series.
Then parts (a), (b) and (c). In (a) the pair is the only splitting of `e^T`. In (c) the two
decompositions into blocks are arbitrary. -/
theorem exponentialParts (T D N : End ℂ V) (hT : T = D + N) (c : D * N = N * D) (hD : Diag D)
    (hN : IsNilpotent N) :
    (∀ (A : End ℂ V) (f : Dual ℂ V) (v : V),
      HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) * f ((A ^ k) v)) (f (expo A v))) ∧
    (expo T = expo D + expo D * (expo N - 1) ∧ Commute (expo D) (expo D * (expo N - 1)) ∧
      Diag (expo D) ∧ IsNilpotent (expo D * (expo N - 1)) ∧
      ∀ p, Pair (expo T) p → p = (expo D, expo D * (expo N - 1))) ∧
    (Diag T ↔ Diag (expo T)) ∧
    ((∃ (I : Type) (_ : Fintype I), Nonempty (Blocks T I)) ∧
      (∃ (I : Type) (_ : Fintype I), Nonempty (Blocks (expo T) I)) ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq ℂ] (B : Blocks T I)
        (B' : Blocks (expo T) J) (a : ℂ) (k : ℕ), a ≠ 0 → 1 ≤ k →
        (Finset.univ.filter fun j => B'.z j = a ∧ B'.m j = k).card =
          (Finset.univ.filter fun i => Complex.exp (B.z i) = a ∧ B.m i = k).card) := by
  subst hT
  obtain ⟨pair, P, uP, -, -, eP, -⟩ := parts c hD hN
  refine ⟨series, ⟨pair.1, pair.2.1, pair.2.2.1, pair.2.2.2, fun p hp => unique _ hp pair⟩, ?_,
    exists_blocks _, exists_blocks _, ?_⟩
  · -- Step 4.
    rw [diag_iff (T := D + N) ⟨rfl, c, hD, hN⟩, diag_iff pair, eP, (expo_unit D).mul_right_eq_zero,
      uP.mul_left_eq_zero]
  · -- Step 5.
    intro I J _ _ _ B B' a k _ hk
    obtain ⟨E, hz, hm⟩ := transfer c hD hN B
    have h := number_eq B' E a hk
    unfold number at h
    simp only [hz, hm] at h
    convert h

end
end Arche.Lessons.MissingAlgebra.Linear.ExponentialParts
