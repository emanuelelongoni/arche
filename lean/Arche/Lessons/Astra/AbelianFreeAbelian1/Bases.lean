import Mathlib

namespace Arche.Lessons.Astra.AbelianFreeAbelian1.Bases
open Matrix Module Set
variable {n m : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def FormsBasis {F : Type*} [AddCommGroup F] (v : Fin m → F) : Prop :=
  ∃ b : Basis (Fin m) ℤ F, ∀ i, b i = v i

private lemma criterion (M : Mat n) : FormsBasis M.col ↔
    LinearIndependent ℤ M.col ∧ Function.Surjective M.mulVec := by
  have hs : Function.Surjective M.mulVec ↔ Submodule.span ℤ (range M.col) = ⊤ := by
    rw [← M.range_mulVecLin, LinearMap.range_eq_top]
    rfl
  rw [hs]
  constructor
  · rintro ⟨b, hb⟩
    rw [← funext hb]
    exact ⟨b.linearIndependent, b.span_eq⟩
  · rintro ⟨hi, ht⟩
    exact ⟨Basis.mk hi ht.ge, Basis.mk_apply _ _⟩

universe u
def Statement : Prop :=
  (∀ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ), FormsBasis M.col ↔
    ∃ h : m = n, (h ▸ M : Mat n).det = 1 ∨ (h ▸ M : Mat n).det = -1) ∧
  (∀ {n : ℕ} {F : Type u} [AddCommGroup F] (b : Basis (Fin n) ℤ F) (M : Mat n),
    FormsBasis (fun j => ∑ i, M i j • b i) ↔ M.det = 1 ∨ M.det = -1) ∧
  (∀ {n : ℕ} (M : Mat n), LinearIndependent ℤ M.col ↔ M.det ≠ 0) ∧
  (let M : Mat 2 := !![2,0; 0,1]
   M.det = 2 ∧ LinearIndependent ℤ M.col ∧ ¬ FormsBasis M.col)

private lemma finish (square : ∀ {n : ℕ} (M : Mat n), FormsBasis M.col ↔ IsUnit M.det) :
    Statement := by
  have li : ∀ {n : ℕ} (M : Mat n), LinearIndependent ℤ M.col ↔ M.det ≠ 0 :=
    fun M => linearIndependent_col_iff.trans nonsingular_iff_det_ne_zero
  refine ⟨?_, ?_, @li, ?_⟩
  · intro n m M
    constructor
    · rintro ⟨b, hb⟩
      have h : m = n := by simpa using (finrank_eq_card_basis b).symm
      subst m
      exact ⟨rfl, Int.isUnit_iff.mp ((square M).mp ⟨b,hb⟩)⟩
    · rintro ⟨rfl, h⟩
      exact (square M).mpr (Int.isUnit_iff.mpr h)
  · intro n F inst b M
    rw [← Int.isUnit_iff, ← square]
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨c.map b.equivFun, fun i => ?_⟩
      rw [Basis.map_apply, hc, ← b.equivFun.apply_symm_apply (M.col i),
        Basis.equivFun_symm_apply]
      rfl
    · rintro ⟨c,hc⟩
      refine ⟨c.map b.equivFun.symm, fun i => ?_⟩
      rw [Basis.map_apply, hc, Basis.equivFun_symm_apply]
      rfl
  · dsimp only
    rw [square, li, det_fin_two, Int.isUnit_iff]
    norm_num

theorem integer_inverse : Statement := by
  apply finish
  intro n M
  rw [criterion, ← mulVec_injective_iff]
  constructor
  · rintro ⟨_, hs⟩
    choose cols h using fun j => hs ((1 : Mat n).col j)
    let P : Mat n := Matrix.of fun i j => cols j i
    have he : M * P = 1 := by
      ext i j
      exact congrFun (h j) i
    apply isUnit_iff_dvd_one.mpr
    exact ⟨P.det, by rw [← det_mul, he, det_one]⟩
  · intro hd
    let N := M.det • M.adjugate
    have sq : M.det * M.det = 1 := by rcases Int.isUnit_iff.mp hd with h|h <;> simp [h]
    have h1 : M * N = 1 := by
      unfold N; rw [Matrix.mul_smul, mul_adjugate, smul_smul, sq, one_smul]
    have h2 : N * M = 1 := by
      unfold N; rw [Matrix.smul_mul, adjugate_mul, smul_smul, sq, one_smul]
    constructor
    · intro x y h
      simpa only [mulVec_mulVec, h2, one_mulVec] using congrArg N.mulVec h
    · exact fun y => ⟨N *ᵥ y, by rw [mulVec_mulVec, h1, one_mulVec]⟩

private lemma primes (M : Mat n) (h : Function.Surjective M.mulVec) : IsUnit M.det := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hn
  let : Fact p.Prime := ⟨hp⟩
  let ρ := Int.castRingHom (ZMod p)
  let A := ρ.mapMatrix M
  have hs : Function.Surjective A.mulVecLin := by
    intro y
    obtain ⟨x,hx⟩ := h (fun i => (y i).val)
    refine ⟨ρ ∘ x, ?_⟩
    funext i
    change (M.map ρ *ᵥ ρ ∘ x) i = _
    rw [← ρ.map_mulVec M x, hx]
    simp [ρ]
  have hi : LinearIndependent (ZMod p) A.col :=
    mulVec_injective_iff.mp (LinearMap.injective_iff_surjective.mpr hs)
  have he : A.det ≠ 0 := nonsingular_iff_det_ne_zero.mp (linearIndependent_col_iff.mp hi)
  apply he
  rw [show A.det = ρ M.det from (ρ.map_det M).symm]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)

private abbrev L (M : Mat n) := Submodule.span ℤ (range M.col)
private lemma mem (M : Mat n) (i : Fin n) : M.col i ∈ L M :=
  Submodule.subset_span (mem_range_self i)

private def addCol (M : Mat n) (i j : Fin n) (q : ℤ) :=
  M.updateCol i (fun k => M k i + q • M k j)

private lemma add_le (M : Mat n) (i j : Fin n) (q : ℤ) :
    L (addCol M i j q) ≤ L M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  by_cases h : k = i
  · subst k
    have he : (addCol M i j q).col i = M.col i + q • M.col j := by
      ext; simp [addCol]
    rw [he]
    exact (L M).add_mem (mem M i) ((L M).smul_mem q (mem M j))
  · have he : (addCol M i j q).col k = M.col k := by
      ext; simp [addCol, updateCol_ne h]
    rw [he]
    exact mem M k

private lemma add_eq (M : Mat n) {i j : Fin n} (h : i ≠ j) (q : ℤ) :
    L (addCol M i j q) = L M := by
  apply le_antisymm (add_le ..)
  have he : addCol (addCol M i j q) i j (-q) = M := by
    ext a b
    by_cases hb : b = i
    · subst b; simp [addCol, updateCol_ne h.symm]
    · simp [addCol, updateCol_ne hb]
  have hl := add_le (addCol M i j q) i j (-q)
  rw [he] at hl
  exact hl

private def Clear (k : ℕ) (M : Mat n) := ∀ i j : Fin n, i.val < k → i < j → M i j = 0
private def weight (k : Fin n) (M : Mat n) := ∑ j, (M k j).natAbs

private lemma euclid (k : Fin n) (M : Mat n) (hc : Clear k.val M) :
    ∃ A : Mat n, Clear k.val A ∧ L A = L M ∧ A.det = M.det ∧
      ∀ i j, k ≤ i → k ≤ j → A k i ≠ 0 → A k j ≠ 0 → i = j := by
  by_cases bad : ∃ i j, k ≤ i ∧ k ≤ j ∧ i ≠ j ∧ M k j ≠ 0 ∧
      (M k j).natAbs ≤ (M k i).natAbs
  · obtain ⟨i,j,hi,hj,hij,hz,hle⟩ := bad
    let q := -(M k i / M k j)
    let A := addCol M i j q
    have hA : Clear k.val A := by
      intro a b ha hab
      by_cases hb : b = i
      · subst b
        simp [A, addCol, hc a i ha hab, hc a j ha (by omega)]
      · rw [show A a b = M a b from updateCol_ne hb, hc a b ha hab]
    have hw : weight k A < weight k M := by
      have hh : (A k i).natAbs < (M k i).natAbs := by
        have he : A k i = M k i % M k j := by
          simp [A, addCol, q, Int.emod_def, mul_comm, sub_eq_add_neg]
        rw [he]
        have hn := Int.emod_nonneg (M k i) hz
        have ht := Int.emod_lt_abs (M k i) hz
        rw [← Int.natCast_natAbs] at ht
        omega
      apply Finset.sum_lt_sum _ ⟨i, Finset.mem_univ _, hh⟩
      intro b _
      by_cases hb : b = i
      · exact hb.symm ▸ hh.le
      · rw [show A k b = M k b from updateCol_ne hb]
    obtain ⟨B,hB,hL,hd,hu⟩ := euclid k A hA
    exact ⟨B,hB,hL.trans (add_eq M hij q), hd.trans (det_updateCol_add_smul_self M hij q),hu⟩
  · refine ⟨M,hc,rfl,rfl,?_⟩
    intro i j hi hj h1 h2
    by_contra h
    rcases le_total (M k j).natAbs (M k i).natAbs with hle|hle
    · exact bad ⟨i,j,hi,hj,h,h2,hle⟩
    · exact bad ⟨j,i,hj,hi,(Ne.symm h),h1,hle⟩
termination_by weight k M

private lemma advance (k : Fin n) (M : Mat n) (hc : Clear k.val M) (hd : IsUnit M.det) :
    ∃ B : Mat n, Clear (k.val+1) B ∧ L B = L M ∧ IsUnit B.det := by
  obtain ⟨A,hA,hL,he,hu⟩ := euclid k M hc
  have hdA : IsUnit A.det := he.symm ▸ hd
  by_cases hp : ∃ p, k < p ∧ A k p ≠ 0
  · obtain ⟨p,hp,hz⟩ := hp
    let σ := Equiv.swap k p
    refine ⟨A.submatrix id σ, ?_, ?_, ?_⟩
    · intro i j hi hij
      change A i (σ j) = 0
      by_cases h : i = k
      · subst i
        by_contra hne
        have hkj : k ≤ σ j := by
          by_cases hj : j = p
          · simp [σ,hj]
          · simpa [σ,Equiv.swap_apply_of_ne_of_ne hij.ne' hj] using hij.le
        have e := hu p (σ j) hp.le hkj hz hne
        exact hij.ne (σ.injective ((Equiv.swap_apply_left k p).trans e))
      · apply hA i _ (by omega)
        by_cases hj : j = p
        · simp [σ,hj]; omega
        by_cases hj' : j = k
        · simp [σ,hj']; omega
        · simpa [σ,Equiv.swap_apply_of_ne_of_ne hj' hj] using hij
    · have hl : (A.submatrix id σ).col = A.col ∘ σ := rfl
      unfold L at *
      rw [hl, σ.surjective.range_comp, hL]
    · rw [det_permute', show Equiv.Perm.sign σ = -1 from Equiv.Perm.sign_swap hp.ne]
      simpa using hdA
  · refine ⟨A,?_,hL,hdA⟩
    intro i j hi hij
    by_cases h : i = k
    · subst i; exact by_contradiction fun hn => hp ⟨j,hij,hn⟩
    · exact hA i j (by omega) hij

-- Nonvanishing of every pivot can be checked at the end, since later swaps
-- and additions never touch earlier pivots.
private lemma triangular (M : Mat n) (hd : IsUnit M.det) :
    ∃ T : Mat n, T.IsLowerTriangular ∧ L T = L M ∧ ∀ j, IsUnit (T j j) := by
  have stages (k : ℕ) (hk : k ≤ n) : ∃ A : Mat n, Clear k A ∧ L A = L M ∧ IsUnit A.det := by
    induction k with
    | zero => exact ⟨M,fun _ _ h => by omega,rfl,hd⟩
    | succ k ih =>
      obtain ⟨A,hA,hL,hu⟩ := ih (by omega)
      obtain ⟨B,hB,hL',hu'⟩ := advance ⟨k,hk⟩ A hA hu
      exact ⟨B,hB,hL'.trans hL,hu'⟩
  obtain ⟨T,hT,hL,hu⟩ := stages n le_rfl
  have ht : T.IsLowerTriangular := fun i j hij => hT i j i.isLt hij
  refine ⟨T,ht,hL,fun j => isUnit_iff_dvd_one.mpr ?_⟩
  rw [T.det_of_isLowerTriangular ht] at hu
  exact dvd_trans (Finset.dvd_prod_of_mem (fun i => T i i) (Finset.mem_univ j))
    (isUnit_iff_dvd_one.mp hu)

private lemma back (T : Mat n) (ht : T.IsLowerTriangular) (hu : ∀ j, IsUnit (T j j)) :
    L T = ⊤ := by
  let b := Pi.basisFun ℤ (Fin n)
  let rec all (j : Fin n) : b j ∈ L T := by
    have higher : ∀ i : Fin n, j < i → b i ∈ L T := by
      intro i h
      exact all i
    have hs : (∑ i ∈ Finset.univ.erase j, T i j • b i) ∈ L T := by
      apply Submodule.sum_mem
      intro i hi
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with h|h
      · have e : T i j = 0 := ht h
        rw [e, zero_smul]
        exact (L T).zero_mem
      · exact (L T).smul_mem _ (higher i h)
    have he : (∑ i, T i j • b i) = T.col j := by
      change (∑ i, T.col j i • b i) = T.col j
      rw [← b.equivFun_symm_apply]
      simp [b]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he
    have hh := (L T).sub_mem (mem T j) hs
    rw [← he, add_sub_cancel_right] at hh
    rcases Int.isUnit_iff.mp (hu j) with h|h
    · simpa [h] using hh
    · simpa [h] using (L T).neg_mem hh
  termination_by n - j.val
  decreasing_by omega
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact all j

private lemma overQ (M : Mat n) (h : M.det ≠ 0) : LinearIndependent ℤ M.col := by
  let ρ := Int.castRingHom ℚ
  let A := ρ.mapMatrix M
  have hd : A.det ≠ 0 := by
    rw [show A.det = ρ M.det from (ρ.map_det M).symm]
    simpa [ρ] using h
  have hi : Function.Injective A.mulVec :=
    mulVec_injective_iff.mpr (linearIndependent_col_iff.mpr (nonsingular_iff_det_ne_zero.mpr hd))
  apply mulVec_injective_iff.mp
  intro x y hxy
  have he : ρ ∘ x = ρ ∘ y := by
    apply hi
    funext i
    change (M.map ρ *ᵥ ρ ∘ x) i = (M.map ρ *ᵥ ρ ∘ y) i
    rw [← ρ.map_mulVec M x, ← ρ.map_mulVec M y, hxy]
  funext i
  simpa [ρ] using congrFun he i

theorem primes_and_column_operations : Statement := by
  apply finish
  intro n M
  rw [criterion]
  constructor
  · exact fun h => primes M h.2
  · intro h
    obtain ⟨T,ht,hL,hu⟩ := triangular M h
    refine ⟨overQ M h.ne_zero, ?_⟩
    change Function.Surjective M.mulVecLin
    rw [← LinearMap.range_eq_top, range_mulVecLin]
    exact hL.symm.trans (back T ht hu)

theorem worked_example :
    let M : Mat 2 := !![3,1;5,2]
    let T := (addCol M 0 1 (-3)).submatrix id (Equiv.swap 0 1)
    M.det = 1 ∧ T = !![1,0;2,-1] ∧
    - M.col 0 + (3 : ℤ) • M.col 1 = ![0,1] ∧
    (2 : ℤ) • M.col 0 - (5 : ℤ) • M.col 1 = ![1,0] ∧
    M.adjugate = !![2,-1;-5,3] := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [addCol, updateCol_apply, Equiv.swap_apply_def]
  · ext i; fin_cases i <;> norm_num
  · ext i; fin_cases i <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two]

end Arche.Lessons.Astra.AbelianFreeAbelian1.Bases
