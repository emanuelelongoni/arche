import Arche.Lessons.Varieties.Shared
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Tuple.Sort

/-! The Plücker relations. The number of rows is `m + 1`, so `k = m + 1 ≥ 1`. -/

namespace Arche.Lessons.Varieties.Grassmannian

open MvPolynomial Matrix LinearAlgebra.Projectivization Arche.Lessons.Varieties.Shared

variable {K : Type*} [Field K] {k m n : ℕ}

/-- The determinant of the columns `J 0, J 1, …` of `A`. -/
def minor (A : Matrix (Fin k) (Fin n) K) (J : Fin k → Fin n) : K := (A.submatrix id J).det

/-- The rows of `A` are a basis of `U`. -/
def IsBasisMatrix (A : Matrix (Fin k) (Fin n) K) (U : Submodule K (Fin n → K)) : Prop :=
  LinearIndependent K A.row ∧ Submodule.span K (Set.range A.row) = U

/-- The sign changes when two indices are exchanged; the value is `0` when two are equal. -/
def Alternating (p : (Fin k → Fin n) → K) : Prop :=
  (∀ J a b, a ≠ b → p (J ∘ Equiv.swap a b) = -p J) ∧ ∀ J a b, a ≠ b → J a = J b → p J = 0

/-- The Plücker relations. -/
def Relations (p : (Fin (m + 1) → Fin n) → K) : Prop :=
  ∀ (i : Fin m → Fin n) (j : Fin (m + 2) → Fin n),
    ∑ l : Fin (m + 2), (-1) ^ (l : ℕ) * p (Fin.snoc i (j l)) * p (j ∘ l.succAbove) = 0

theorem minor_alternating (A : Matrix (Fin k) (Fin n) K) : Alternating (minor A) := by
  refine ⟨fun J a b h => ?_, fun J a b h e => ?_⟩
  · have := det_permute' (Equiv.swap a b) (A.submatrix id J)
    rw [Equiv.Perm.sign_swap h] at this
    simpa [minor, submatrix_submatrix] using this
  · exact det_zero_of_column_eq h fun r => by simp [e]

theorem Alternating.perm {p : (Fin k → Fin n) → K} (hp : Alternating p) (σ : Equiv.Perm (Fin k))
    (J : Fin k → Fin n) : p (J ∘ σ) = (Equiv.Perm.sign σ : ℤ) * p J := by
  induction σ using Equiv.Perm.swap_induction_on' generalizing J with
  | one => simp
  | mul_swap f a b h ih =>
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hp.1 _ _ _ h, ih, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap h]
    simp

theorem Alternating.not_injective {p : (Fin k → Fin n) → K} (hp : Alternating p)
    {J : Fin k → Fin n} (h : ¬ Function.Injective J) : p J = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, e, ne⟩ := h
  exact hp.2 J a b ne e

/-- An alternating family is determined by its values at increasing indices. -/
theorem Alternating.ext {p q : (Fin k → Fin n) → K} (hp : Alternating p) (hq : Alternating q)
    (h : ∀ J : Fin k ↪o Fin n, p J = q J) : p = q := by
  funext J
  by_cases inj : Function.Injective J
  · have mono := (Tuple.monotone_sort J).strictMono_of_injective
      (inj.comp (Tuple.sort J).injective)
    have := h (OrderEmbedding.ofStrictMono _ mono)
    simp only [OrderEmbedding.coe_ofStrictMono] at this
    rw [hp.perm, hq.perm] at this
    refine mul_left_cancel₀ ?_ this
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort J)) with e | e <;> simp [e]
  · rw [hp.not_injective inj, hq.not_injective inj]

theorem minor_mul (B : Matrix (Fin k) (Fin k) K) (A : Matrix (Fin k) (Fin n) K)
    (J : Fin k → Fin n) : minor (B * A) J = B.det * minor A J := by
  rw [minor, minor, ← det_mul]; rfl

/-- Independent rows have a minor different from `0`: expand `det (A B) = 1` in the columns. -/
theorem exists_minor {A : Matrix (Fin k) (Fin n) K} (hA : LinearIndependent K A.row) :
    ∃ J, minor A J ≠ 0 := by
  by_contra! h
  have inj : LinearMap.ker A.vecMulLinear = ⊥ :=
    LinearMap.ker_eq_bot.2 (vecMul_injective_iff.2 hA)
  obtain ⟨g, hg⟩ := A.vecMulLinear.exists_leftInverse_of_injective inj
  let B : Matrix (Fin n) (Fin k) K := of fun j => g (Pi.single j 1)
  have hB : A * B = 1 := by
    ext r s
    have h1 : g (A r) = Pi.single r 1 := by
      have := LinearMap.congr_fun hg (Pi.single r 1)
      simpa [Matrix.row] using this
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    have h2 := congrFun h1 s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h3 : ∀ x : Fin n, (fun j => if x = j then (1 : K) else 0) = Pi.single x 1 := fun x => by
      ext j; simp [Pi.single_apply, eq_comm]
    simp only [h3] at h2
    simp only [B, of_apply]
    rw [h2, Pi.single_apply]
    simp [eq_comm]
  have h0 : (A * B).det = 0 := by
    have e : (A * B)ᵀ = fun r => ∑ j, B j r • Aᵀ j := by
      ext r s
      simp [Matrix.mul_apply, mul_comm]
    rw [← det_transpose, e]
    change detRowAlternating.toMultilinearMap (fun r => ∑ j, B j r • Aᵀ j) = 0
    rw [MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [MultilinearMap.map_smul_univ]
    have : detRowAlternating.toMultilinearMap (fun i => Aᵀ (J i)) = minor A J :=
      det_transpose (A.submatrix id J)
    rw [this, h J, smul_zero]
  rw [hB, det_one] at h0
  exact one_ne_zero h0

theorem exists_increasing {p : (Fin k → Fin n) → K} (hp : Alternating p) (h : ∃ J, p J ≠ 0) :
    ∃ J : Fin k ↪o Fin n, p J ≠ 0 := by
  by_contra! h0
  obtain ⟨J, hJ⟩ := h
  exact hJ (congrFun (hp.ext (q := 0) ⟨by simp, by simp⟩ h0) J)

/-- Step 1. Another basis multiplies all determinants by the same factor. -/
theorem change {A A' : Matrix (Fin k) (Fin n) K} {U : Submodule K (Fin n → K)}
    (hA : IsBasisMatrix A U) (hA' : IsBasisMatrix A' U) :
    ∃ c : K, c ≠ 0 ∧ ∀ J, minor A' J = c * minor A J := by
  have h : ∀ r, ∃ b : Fin k → K, b ᵥ* A = A' r := fun r => by
    have : A' r ∈ Submodule.span K (Set.range A.row) := by
      rw [hA.2, ← hA'.2]; exact Submodule.subset_span ⟨r, rfl⟩
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
    exact ⟨b, by rw [← hb]; ext j; simp [vecMul, dotProduct, Matrix.row]⟩
  choose B hB using h
  have e : A' = of B * A := by
    ext r j
    rw [← hB r]; rfl
  have key : ∀ J, minor A' J = (of B).det * minor A J := fun J => by rw [e, minor_mul]
  refine ⟨_, fun h0 => ?_, key⟩
  obtain ⟨J, hJ⟩ := exists_minor hA'.1
  exact hJ (by rw [key, h0, zero_mul])

/-- Step 1. The basis of `U` with the identity matrix in the columns `J` has as its entries
quotients of the coordinates. -/
theorem normalised {A : Matrix (Fin k) (Fin n) K} {J : Fin k → Fin n} (h : minor A J ≠ 0)
    (r : Fin k) (j : Fin n) :
    ((A.submatrix id J)⁻¹ * A) r j = minor A (Function.update J r j) / minor A J := by
  have hu : IsUnit (A.submatrix id J).det := isUnit_iff_ne_zero.2 h
  have e := congrFun (det_smul_inv_mulVec_eq_cramer (A.submatrix id J) (fun i => A i j) hu) r
  rw [cramer_apply] at e
  have e2 : (A.submatrix id J).updateCol r (fun i => A i j) =
      A.submatrix id (Function.update J r j) := by
    ext a b
    by_cases hb : b = r
    · subst hb; simp
    · simp [hb]
  rw [e2] at e
  rw [eq_div_iff h, mul_comm]
  exact e

theorem span_mul {A : Matrix (Fin k) (Fin n) K} {B C : Matrix (Fin k) (Fin k) K}
    (h : C * B = 1) :
    Submodule.span K (Set.range (B * A).row) = Submodule.span K (Set.range A.row) := by
  have le : ∀ (B : Matrix (Fin k) (Fin k) K) (A : Matrix (Fin k) (Fin n) K),
      Submodule.span K (Set.range (B * A).row) ≤ Submodule.span K (Set.range A.row) := by
    intro B A
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨B r, ?_⟩
    ext j
    simp [Matrix.mul_apply, Matrix.row]
  refine le_antisymm (le B A) ?_
  have := le C (B * A)
  rwa [← Matrix.mul_assoc, h, Matrix.one_mul] at this

/-- Step 1. Proportional coordinates belong to the same subspace. -/
theorem determines {A A' : Matrix (Fin k) (Fin n) K} {U U' : Submodule K (Fin n → K)}
    (hA : IsBasisMatrix A U) (hA' : IsBasisMatrix A' U') {c : K} (hc : c ≠ 0)
    (h : ∀ J : Fin k ↪o Fin n, minor A' J = c * minor A J) : U = U' := by
  have alt : Alternating fun J => c * minor A J :=
    ⟨fun J a b ne => by simp [(minor_alternating A).1 J a b ne],
      fun J a b ne e => by simp [(minor_alternating A).2 J a b ne e]⟩
  have all := congrFun ((minor_alternating A').ext alt h)
  obtain ⟨J, hJ⟩ := exists_minor hA.1
  have hJ' : minor A' J ≠ 0 := by rw [all]; exact mul_ne_zero hc hJ
  have e : (A.submatrix id J)⁻¹ * A = (A'.submatrix id J)⁻¹ * A' := by
    ext r j
    rw [normalised hJ, normalised hJ', all, all, mul_div_mul_left _ _ hc]
  rw [← hA.2, ← hA'.2, ← span_mul (A := A) (mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJ)), e,
    span_mul (mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJ'))]

/-- Step 2. The coordinates of a subspace satisfy the relations. -/
theorem relations (A : Matrix (Fin (m + 1)) (Fin n) K) : Relations (minor A) := by
  intro i j
  -- the vector identity, coordinate by coordinate: a determinant with a repeated row
  have vec : ∀ r, ∑ l : Fin (m + 2), (-1) ^ (l : ℕ) * A r (j l) * minor A (j ∘ l.succAbove) = 0 := by
    intro r
    let D : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
      of (Fin.cons (fun l => A r (j l)) fun r' l => A r' (j l))
    have h0 : D.det = 0 := det_zero_of_row_eq (Fin.succ_ne_zero r).symm (by ext l; simp [D])
    rw [det_succ_row_zero] at h0
    exact h0
  -- the linear map `v ↦ det (v_{i_1}, …, v_{i_{k-1}}, v)`
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    of fun r => Fin.snoc (fun s => A r (i s)) 0
  have lin : ∀ x, cramer B (fun r => A r x) (Fin.last m) = minor A (Fin.snoc i x) := by
    intro x
    rw [cramer_apply, minor]
    congr 1
    ext r s
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simp
    · simp [B, (Fin.castSucc_lt_last s).ne]
  have v0 : ∑ l : Fin (m + 2), ((-1) ^ (l : ℕ) * minor A (j ∘ l.succAbove)) •
      (fun r => A r (j l)) = 0 := by
    ext r
    rw [Finset.sum_apply, Pi.zero_apply, ← vec r]
    exact Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have := congrFun (congrArg (cramer B) v0) (Fin.last m)
  rw [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Pi.smul_apply, lin, smul_eq_mul]; ring

/-- The number of indices of `J` that do not occur in `J₀`. -/
noncomputable def outside (J₀ J : Fin k → Fin n) : ℕ := by
  classical exact ∑ s, if J s ∈ Set.range J₀ then 0 else 1

/-- Step 3, the induction on the number of indices outside `J₀`. -/
theorem unique {p q : (Fin (m + 1) → Fin n) → K} (hp : Alternating p) (hq : Alternating q)
    (rp : Relations p) (rq : Relations q) {J₀ : Fin (m + 1) → Fin n} (p0 : p J₀ = 1)
    (q0 : q J₀ = 1) (h : ∀ r j, p (Function.update J₀ r j) = q (Function.update J₀ r j)) :
    p = q := by
  classical
  have inj0 : Function.Injective J₀ := by
    by_contra hn
    exact one_ne_zero (p0.symm.trans (hp.not_injective hn))
  -- at most one index outside, in the order `(j, 1, …, r̂, …, k)`
  have one : ∀ (r : Fin (m + 1)) j, p (Fin.cons j (J₀ ∘ r.succAbove)) = q (Fin.cons j (J₀ ∘ r.succAbove)) := by
    intro r j
    have inj : Function.Injective (Fin.cons r r.succAbove : Fin (m + 1) → Fin (m + 1)) :=
      Fin.cons_injective_iff.2 ⟨by rintro ⟨x, hx⟩; exact Fin.succAbove_ne r x hx,
        Fin.succAbove_right_injective⟩
    let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
    have e : (Fin.cons j (J₀ ∘ r.succAbove) : Fin (m + 1) → Fin n) =
        Function.update J₀ r j ∘ σ := by
      funext x
      refine Fin.cases ?_ (fun x => ?_) x
      · simp [σ]
      · simp [σ, Fin.succAbove_ne]
    rw [e, hp.perm, hq.perm, h]
  have main : ∀ d J, outside J₀ J = d → p J = q J := by
    intro d
    induction d with
    | zero =>
      intro J hJ
      by_cases inj : Function.Injective J
      · have mem : ∀ s, ∃ t, J₀ t = J s := fun s => by
          have := (Finset.sum_eq_zero_iff.1 hJ) s (Finset.mem_univ _)
          by_contra hn
          simp [Set.mem_range, hn] at this
        choose f hf using mem
        have finj : Function.Injective f := fun a b e => inj (by rw [← hf, ← hf, e])
        let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
        have e : J = J₀ ∘ σ := funext fun s => (hf s).symm
        rw [e, hp.perm, hq.perm, p0, q0]
      · rw [hp.not_injective inj, hq.not_injective inj]
    | succ d ih =>
      intro J hJ
      obtain ⟨s, hs⟩ : ∃ s, J s ∉ Set.range J₀ := by
        by_contra! hn
        simp only [outside, hn, ite_true, Finset.sum_const_zero] at hJ
        omega
      -- we may assume that the index outside is the last one
      suffices H : p (J ∘ Equiv.swap s (Fin.last m)) = q (J ∘ Equiv.swap s (Fin.last m)) by
        rw [hp.perm, hq.perm] at H
        refine mul_left_cancel₀ ?_ H
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap s (Fin.last m))) with e | e <;>
          simp [e]
      have cnt : outside J₀ (J ∘ Equiv.swap s (Fin.last m)) = d + 1 := by
        rw [← hJ]
        exact Equiv.sum_comp (Equiv.swap s (Fin.last m))
          (fun s => if J s ∈ Set.range J₀ then 0 else 1)
      have lst : (J ∘ Equiv.swap s (Fin.last m)) (Fin.last m) = J s := by simp
      generalize J ∘ Equiv.swap s (Fin.last m) = L at cnt lst ⊢
      rw [← lst] at hs
      rw [← Fin.snoc_init_self L] at cnt ⊢
      generalize L (Fin.last m) = j at *
      generalize (Fin.init L : Fin m → Fin n) = J' at *
      have cnt' : ∀ x, x ∈ Set.range J₀ → outside J₀ (Fin.snoc J' x : Fin (m + 1) → Fin n) = d := by
        intro x hx
        simp only [outside, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hs, hx,
          ite_true, ite_false] at cnt ⊢
        omega
      have R := rp J' (Fin.cons j J₀)
      have S := rq J' (Fin.cons j J₀)
      rw [Fin.sum_univ_succ] at R S
      have c0 : (Fin.cons j J₀ : Fin (m + 2) → Fin n) ∘ Fin.succAbove 0 = J₀ := by
        funext x; simp
      have cs : ∀ r : Fin (m + 1), (Fin.cons j J₀ : Fin (m + 2) → Fin n) ∘ r.succ.succAbove =
          Fin.cons j (J₀ ∘ r.succAbove) := by
        intro r; funext x
        refine Fin.cases ?_ (fun x => ?_) x <;> simp
      simp only [c0, cs, Fin.cons_zero, Fin.cons_succ, p0, q0, one, Fin.val_zero, pow_zero,
        one_mul, mul_one] at R S
      rw [Finset.sum_congr rfl fun r _ => by rw [ih _ (cnt' (J₀ r) ⟨r, rfl⟩)]] at R
      exact add_right_cancel (R.trans S.symm)
  exact funext fun J => main _ J rfl

/-- Step 3. A family that satisfies the relations comes from a subspace. -/
theorem realise {p : (Fin (m + 1) → Fin n) → K} (hp : Alternating p) (h0 : ∃ J, p J ≠ 0)
    (rp : Relations p) : ∃ U A, IsBasisMatrix A U ∧ ∀ J, p J = minor A J := by
  classical
  obtain ⟨J₀, h0⟩ := h0
  have inj0 : Function.Injective J₀ := by
    by_contra hn
    exact h0 (hp.not_injective hn)
  let M : Matrix (Fin (m + 1)) (Fin n) K := of fun r j => p (Function.update J₀ r j) / p J₀
  have id0 : M.submatrix id J₀ = 1 := by
    ext r s
    by_cases e : r = s
    · subst e; simp [M, h0]
    · have : p (Function.update J₀ r (J₀ s)) = 0 :=
        hp.2 _ r s e (by simp [Ne.symm e])
      simp [M, this, e]
  have m0 : minor M J₀ = 1 := by rw [minor, id0, det_one]
  let P := fun J => p J / p J₀
  have hP : Alternating P :=
    ⟨fun J a b ne => by simp [P, hp.1 J a b ne, neg_div],
      fun J a b ne e => by simp [P, hp.2 J a b ne e]⟩
  have rP : Relations P := fun i j => by
    have := congrArg (· / (p J₀ * p J₀)) (rp i j)
    simp only [zero_div, Finset.sum_div] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => by simp only [P]; field_simp
  have PM : P = minor M := unique hP (minor_alternating M) rP (relations M) (div_self h0) m0 (by
    intro r j
    have := normalised (A := M) (J := J₀) (by rw [m0]; exact one_ne_zero) r j
    rw [id0, inv_one, Matrix.one_mul, m0, div_one] at this
    exact this)
  -- the first basis vector is multiplied by `p J₀`
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) K := diagonal (Function.update 1 0 (p J₀))
  have hD : D.det = p J₀ := by
    rw [det_diagonal, Fin.prod_univ_succ]
    simp
  have eq : ∀ J, p J = minor (D * M) J := fun J => by
    rw [minor_mul, hD, ← PM]; simp only [P]; field_simp
  refine ⟨_, D * M, ⟨?_, rfl⟩, eq⟩
  have li := linearIndependent_rows_of_det_ne_zero
    (A := (D * M).submatrix id J₀) (by change minor (D * M) J₀ ≠ 0; rwa [← eq])
  exact LinearIndependent.of_comp (LinearMap.funLeft K K J₀) li

theorem isBasisMatrix_exists {U : Submodule K (Fin n → K)} (hU : Module.finrank K U = k) :
    ∃ A : Matrix (Fin k) (Fin n) K, IsBasisMatrix A U := by
  let b := Module.finBasisOfFinrankEq K U hU
  refine ⟨of fun r => (b r : Fin n → K), ?_, ?_⟩
  · exact b.linearIndependent.map' U.subtype U.ker_subtype
  · have : Set.range (of fun r => (b r : Fin n → K)).row = U.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]

theorem IsBasisMatrix.finrank {A : Matrix (Fin k) (Fin n) K} {U : Submodule K (Fin n → K)}
    (h : IsBasisMatrix A U) : Module.finrank K U = k := by
  rw [← h.2, finrank_span_eq_card h.1, Fintype.card_fin]

/-- The coordinates with increasing indices, as a vector. -/
def coords (A : Matrix (Fin k) (Fin n) K) : (Fin k ↪o Fin n) → K := fun J => minor A J

theorem coords_ne_zero {A : Matrix (Fin k) (Fin n) K} (h : LinearIndependent K A.row) :
    coords A ≠ 0 := by
  obtain ⟨J, hJ⟩ := exists_increasing (minor_alternating A) (exists_minor h)
  exact fun e => hJ (congrFun e J)

/-- The quadric in `ℙ⁵`; the variable for `(a, b)` is `x a b`. -/
def Quadric (x : Fin 4 → Fin 4 → K) : Prop :=
  x 0 1 * x 2 3 - x 0 2 * x 1 3 + x 0 3 * x 1 2 = 0

/-- For `k = 2`, `n = 4` all relations say the same. -/
theorem relations_iff {p : (Fin 2 → Fin 4) → K} (hp : Alternating p) :
    Relations (m := 1) p ↔ Quadric fun a b => p ![a, b] := by
  have sw : ∀ a b, p ![b, a] = -p ![a, b] := fun a b => by
    rw [← hp.1 _ 0 1 (by decide)]
    congr 1; funext x; fin_cases x <;> rfl
  have dg : ∀ a, p ![a, a] = 0 := fun a => hp.2 _ 0 1 (by decide) rfl
  have term : ∀ (i : Fin 1 → Fin 4) (j : Fin 3 → Fin 4),
      ∑ l : Fin 3, (-1) ^ (l : ℕ) * p (Fin.snoc i (j l)) * p (j ∘ l.succAbove) =
      p ![i 0, j 0] * p ![j 1, j 2] - p ![i 0, j 1] * p ![j 0, j 2] +
        p ![i 0, j 2] * p ![j 0, j 1] := by
    intro i j
    have e1 : ∀ x, (Fin.snoc i x : Fin 2 → Fin 4) = ![i 0, x] := fun x => by
      funext y; fin_cases y <;> rfl
    have e2 : j ∘ Fin.succAbove 0 = ![j 1, j 2] := by funext y; fin_cases y <;> rfl
    have e3 : j ∘ Fin.succAbove 1 = ![j 0, j 2] := by funext y; fin_cases y <;> rfl
    have e4 : j ∘ Fin.succAbove 2 = ![j 0, j 1] := by funext y; fin_cases y <;> rfl
    rw [Fin.sum_univ_three, e1, e1, e1, e2, e3, e4]
    simp; ring
  constructor
  · intro h
    have := h ![0] ![1, 2, 3]
    rw [term] at this
    simpa [Quadric] using this
  · intro h i j
    rw [term]
    unfold Quadric at h
    generalize i 0 = a; generalize j 0 = b; generalize j 1 = c; generalize j 2 = d
    have s10 := sw 0 1; have s20 := sw 0 2; have s30 := sw 0 3
    have s21 := sw 1 2; have s31 := sw 1 3; have s32 := sw 2 3
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dg, s10, s20, s30, s21, s31, s32] <;>
      first | ring1 | linear_combination h | linear_combination -h

/-- Every vector of six coordinates belongs to an alternating family. -/
theorem extend (x : (Fin 2 ↪o Fin 4) → K) :
    ∃ p : (Fin 2 → Fin 4) → K, Alternating p ∧ ∀ J : Fin 2 ↪o Fin 4, p J = x J := by
  classical
  let e : Fin 4 → Fin 4 → K := fun a b =>
    if h : a < b then x (OrderEmbedding.ofStrictMono ![a, b] (by
      intro i j; fin_cases i <;> fin_cases j <;> simp [h])) else 0
  refine ⟨fun J => e (J 0) (J 1) - e (J 1) (J 0), ⟨?_, ?_⟩, ?_⟩
  · intro J a b ne
    fin_cases a <;> fin_cases b <;> simp at ne ⊢
  · intro J a b ne h
    fin_cases a <;> fin_cases b <;> simp at ne h ⊢ <;> simp [h]
  · intro J
    have lt : J 0 < J 1 := J.strictMono (by decide)
    simp only [e, lt, dite_eq_left, not_lt_of_gt lt, dite_eq_right, not_false_eq_true, sub_zero]
    congr 1
    ext i; fin_cases i <;> rfl

theorem card_increasing : Fintype.card (Fin k ↪o Fin n) = n.choose k := by
  classical
  let f : (Fin k ↪o Fin n) → {s : Finset (Fin n) // s ∈ Finset.powersetCard k Finset.univ} :=
    fun J => ⟨Finset.univ.map J.toEmbedding, by simp [Finset.mem_powersetCard]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro J J' h
      have h := congrArg (fun s => (s.1 : Set (Fin n))) h
      simp only [f, Finset.coe_map, Finset.coe_univ, Set.image_univ] at h
      exact OrderEmbedding.range_inj_of_wellFoundedLT.1 h
    · rintro ⟨s, hs⟩
      have hs' := (Finset.mem_powersetCard.1 hs).2
      refine ⟨s.orderEmbOfFin hs', Subtype.ext ?_⟩
      apply Finset.coe_injective
      simp [f]
  rw [Fintype.card_of_bijective hf, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The six coordinates of a line with increasing indices. -/
def pair (a b : Fin 4) (h : a < b) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![a, b] (by intro i j; fin_cases i <;> fin_cases j <;> simp [h])

/-- The quadratic form `x₁₂x₃₄ - x₁₃x₂₄ + x₁₄x₂₃`. -/
noncomputable def quadricForm : MvPolynomial (Fin 2 ↪o Fin 4) K :=
  X (pair 0 1 (by decide)) * X (pair 2 3 (by decide)) -
    X (pair 0 2 (by decide)) * X (pair 1 3 (by decide)) +
    X (pair 0 3 (by decide)) * X (pair 1 2 (by decide))

theorem quadricForm_homogeneous : (quadricForm (K := K)).IsHomogeneous 2 :=
  (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))).add
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))

/-- The zeros of the quadratic form are the coordinates of lines. -/
theorem quadric_iff {x : (Fin 2 ↪o Fin 4) → K} (hx : x ≠ 0) :
    eval x quadricForm = 0 ↔ ∃ U A, IsBasisMatrix A U ∧ x = coords A := by
  obtain ⟨p, hp, e⟩ := extend x
  have E : eval x quadricForm = 0 ↔ Relations (m := 1) p := by
    rw [relations_iff hp]
    simp only [quadricForm, map_add, map_sub, map_mul, eval_X, ← e]
    rfl
  rw [E]
  constructor
  · intro h
    obtain ⟨J, hJ⟩ : ∃ J, x J ≠ 0 := by by_contra! h0; exact hx (funext h0)
    obtain ⟨U, A, hA, eq⟩ := realise (m := 1) hp ⟨J, by rwa [e]⟩ h
    exact ⟨U, A, hA, funext fun J => by rw [← e, eq]; rfl⟩
  · rintro ⟨U, A, -, rfl⟩
    rw [hp.ext (minor_alternating A) e]
    exact relations (m := 1) A

/-- The `k`-dimensional subspaces of `K^n`. -/
abbrev Subspaces (K : Type*) [Field K] (k n : ℕ) :=
  {U : Submodule K (Fin n → K) // Module.finrank K U = k}

/-- The point `p(U)`. -/
noncomputable def point (U : Subspaces K k n) : ℙ K ((Fin k ↪o Fin n) → K) :=
  Projectivization.mk K (coords (isBasisMatrix_exists U.2).choose)
    (coords_ne_zero (isBasisMatrix_exists U.2).choose_spec.1)

theorem point_eq (U : Subspaces K k n) {A : Matrix (Fin k) (Fin n) K} (hA : IsBasisMatrix A U.1) :
    point U = Projectivization.mk K (coords A) (coords_ne_zero hA.1) := by
  obtain ⟨c, hc, h⟩ := change hA (isBasisMatrix_exists U.2).choose_spec
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, funext fun J => (h J).symm⟩

theorem point_injective : Function.Injective (point : Subspaces K k n → _) := by
  intro U U' h
  obtain ⟨A, hA⟩ := isBasisMatrix_exists U.2
  obtain ⟨A', hA'⟩ := isBasisMatrix_exists U'.2
  rw [point_eq U hA, point_eq U' hA', eq_comm, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  exact Subtype.ext (determines hA hA' c.ne_zero fun J => (congrFun hc J).symm)

theorem range_point : Set.range (point : Subspaces K 2 4 → _) = projZeros {quadricForm} := by
  ext P
  induction P using Projectivization.ind with | h x hx => ?_
  have : Projectivization.mk K x hx ∈ projZeros {quadricForm} ↔ eval x quadricForm = 0 := by
    simp only [projZeros, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    exact zeroAt_mk quadricForm_homogeneous x hx
  rw [this]
  constructor
  · rintro ⟨U, h⟩
    obtain ⟨A, hA⟩ := isBasisMatrix_exists U.2
    have q := (quadric_iff (coords_ne_zero hA.1)).2 ⟨U.1, A, hA, rfl⟩
    rw [point_eq U hA] at h
    rw [← zeroAt_mk quadricForm_homogeneous _ (coords_ne_zero hA.1), h,
      zeroAt_mk quadricForm_homogeneous] at q
    exact q
  · intro h
    obtain ⟨U, A, hA, rfl⟩ := (quadric_iff hx).1 h
    exact ⟨⟨U, hA.finrank⟩, point_eq _ hA⟩

/-- geo.varieties.grassmannian.proof. Part (a): the factor, the point `p(U)`, its projective space
and that it determines `U`. Part (b): the relations. Then the case `k = 2`, `n = 4`. -/
theorem grassmannian (K : Type*) [Field K] (m n : ℕ) :
    ((∀ (U : Submodule K (Fin n → K)) (A A' : Matrix (Fin (m + 1)) (Fin n) K),
        IsBasisMatrix A U → IsBasisMatrix A' U → ∃ c : K, c ≠ 0 ∧ ∀ J, minor A' J = c * minor A J) ∧
      (∀ (U : Subspaces K (m + 1) n) (A : Matrix (Fin (m + 1)) (Fin n) K)
        (hA : IsBasisMatrix A U.1),
        point U = Projectivization.mk K (coords A) (coords_ne_zero hA.1)) ∧
      Fintype.card (Fin (m + 1) ↪o Fin n) = n.choose (m + 1) ∧
      Function.Injective (point : Subspaces K (m + 1) n → _)) ∧
    (∀ p : (Fin (m + 1) → Fin n) → K, Alternating p → (∃ J, p J ≠ 0) →
      ((∃ U A, IsBasisMatrix A U ∧ ∀ J, p J = minor A J) ↔ Relations p)) ∧
    (∀ p : (Fin 2 → Fin 4) → K, Alternating p → (Relations (m := 1) p ↔
      p ![0, 1] * p ![2, 3] - p ![0, 2] * p ![1, 3] + p ![0, 3] * p ![1, 2] = 0)) ∧
    Set.range (point : Subspaces K 2 4 → _) = projZeros {quadricForm} := by
  refine ⟨⟨fun U A A' => change, fun U A => point_eq U, card_increasing, point_injective⟩,
    fun p hp h0 => ⟨?_, realise hp h0⟩, fun p hp => relations_iff hp, range_point⟩
  rintro ⟨U, A, -, e⟩
  rw [funext e]
  exact relations A

end Arche.Lessons.Varieties.Grassmannian
