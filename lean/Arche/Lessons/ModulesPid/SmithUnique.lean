import Mathlib

open Module Submodule Set
namespace Arche.Lessons.ModulesPid.SmithUnique
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

open Matrix
variable {m n k : ℕ}
abbrev Mat (R : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) R

-- Ordered selections allow repetitions, which only add zero determinants.
def delta (A : Mat R m n) (k : ℕ) : Ideal R :=
  Ideal.span {x | ∃ (r : Fin k → Fin m) (c : Fin k → Fin n), (A.submatrix r c).det = x}

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma rows (P : Mat R m m) (A : Mat R m n) : delta (P * A) k ≤ delta A k := by
  apply Ideal.span_le.mpr
  rintro _ ⟨r,c,rfl⟩
  let D := (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap
  let g (i : Fin k) (j : Fin m) := P (r i) j • (fun l => A j (c l))
  have eq : ((P * A).submatrix r c).det = D (fun i => ∑ j, g i j) := by
    change D _ = _
    congr 1
    funext i l
    simp [g, Finset.sum_apply, Matrix.mul_apply]
  rw [eq, D.map_sum g]
  apply Ideal.sum_mem
  intro t _
  rw [show (fun i => g i (t i)) = (fun i => P (r i) (t i) • (fun l => A (t i) (c l))) from rfl,
    D.map_smul_univ (fun i => P (r i) (t i)) (fun i l => A (t i) (c l))]
  exact Submodule.smul_mem _ _ (Ideal.subset_span ⟨t,c,rfl⟩)

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma transposed (A : Mat R m n) : delta Aᵀ k = delta A k := by
  have aux {a b} (B : Mat R a b) : delta Bᵀ k ≤ delta B k := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r,c,rfl⟩
    exact Ideal.subset_span ⟨c,r, by rw [← transpose_submatrix, det_transpose]⟩
  exact le_antisymm (aux A) (by simpa using aux Aᵀ)

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma invariant (A : Mat R m n) (P : (Mat R m m)ˣ) (Q : (Mat R n n)ˣ) :
    delta (P.val * A * Q.val) k = delta A k := by
  have aux (B : Mat R m n) (U : Mat R m m) (V : Mat R n n) :
      delta (U * B * V) k ≤ delta B k := by
    rw [← transposed, transpose_mul]
    exact (rows _ _).trans (by rw [transposed]; exact rows _ _)
  exact le_antisymm (aux _ _ _) (by
    simpa [← Matrix.mul_assoc, Matrix.mul_assoc] using aux (P.val * A * Q.val) P⁻¹.val Q⁻¹.val)

def Form (A : Mat R m n) (a : ℕ → R) : Prop :=
  (∀ i j, A i j = if i.val = j.val then a j.val else 0) ∧
  ∀ i j, i ≤ j → j < min m n → a i ∣ a j

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma diagonalIdeal {A : Mat R m n} {a : ℕ → R} (h : Form A a) (hk : k ≤ min m n) :
    delta A k = Ideal.span {∏ i ∈ Finset.range k, a i} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨r,c,rfl⟩
    by_cases hc : Function.Injective c
    · rw [Matrix.det_apply']
      apply Ideal.sum_mem
      intro σ _
      apply Ideal.mul_mem_left
      rw [Ideal.mem_span_singleton]
      by_cases good : ∀ i, (r (σ i)).val = (c i).val
      · simp only [submatrix_apply, h.1, good, ite_true]
        let t := Tuple.sort c
        have mono : StrictMono (c ∘ t) :=
          (Tuple.monotone_sort c).strictMono_of_injective (hc.comp t.injective)
        have lower (i : Fin k) : i.val ≤ (c (t i)).val := by
          cases k with
          | zero => exact Fin.elim0 i
          | succ k =>
           induction i using Fin.induction with
           | zero => exact Nat.zero_le _
           | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (mono i.castSucc_lt_succ))
        rw [← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp t (fun i => a (c i).val)]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
          h.2 _ _ (lower i) (lt_min (by rw [← good]; exact Fin.isLt _) (Fin.isLt _))
      push Not at good
      obtain ⟨i,hi⟩ := good
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h.1,hi])]
      exact dvd_zero _
    unfold Function.Injective at hc
    push Not at hc
    obtain ⟨i,j,e,ne⟩ := hc
    rw [det_zero_of_column_eq ne (by intro l; simp [e])]
    exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem]
    let r : Fin k → Fin m := Fin.castLE (le_trans hk (min_le_left _ _))
    let c : Fin k → Fin n := Fin.castLE (le_trans hk (min_le_right _ _))
    have eq : A.submatrix r c = Matrix.diagonal (fun i : Fin k => a i.val) := by
      ext i j
      simp [r,c,h.1, diagonal_apply, Fin.ext_iff]
      split <;> simp_all
    exact Ideal.subset_span ⟨r,c, by rw [eq, det_diagonal, Fin.prod_univ_eq_prod_range]⟩

omit [IsPrincipalIdealRing R] in
/-- mod.pid.smith-unique.proof. Prefix ideals and entry ideals in every diagonalisation. -/
theorem uniqueness (A : Mat R m n) (P : (Mat R m m)ˣ) (Q : (Mat R n n)ˣ)
    (a : ℕ → R) (ha : Form (P.val * A * Q.val) a) :
    (∀ l ≤ min m n, delta A l = Ideal.span {∏ i ∈ Finset.range l, a i}) ∧
    ∀ (U : (Mat R m m)ˣ) (V : (Mat R n n)ˣ) (b : ℕ → R), Form (U.val * A * V.val) b →
      ∀ l < min m n, Ideal.span {a l} = Ideal.span {b l} := by
  have formula (l) (hl : l ≤ min m n) :=
    (invariant (k := l) A P Q).symm.trans (diagonalIdeal ha hl)
  refine ⟨formula, ?_⟩
  intro U V b hb l hl
  have assoc (i) (hi : i ≤ min m n) : Associated (∏ j ∈ Finset.range i, a j)
      (∏ j ∈ Finset.range i, b j) :=
    Ideal.span_singleton_eq_span_singleton.mp ((formula i hi).symm.trans
      ((invariant A U V).symm.trans (diagonalIdeal hb hi)))
  have prev := assoc l hl.le
  have next := assoc (l+1) hl
  rw [Finset.prod_range_succ, Finset.prod_range_succ] at next
  by_cases z : (∏ j ∈ Finset.range l, a j) = 0
  · have vanish (v : ℕ → R) (chain : ∀ i j, i ≤ j → j < min m n → v i ∣ v j)
        (hz : (∏ j ∈ Finset.range l, v j) = 0) : v l = 0 := by
      obtain ⟨i,hi,zero⟩ := Finset.prod_eq_zero_iff.mp hz
      have d := chain i l (Finset.mem_range.mp hi).le hl
      rwa [zero, zero_dvd_iff] at d
    rw [vanish a ha.2 z, vanish b hb.2 (prev.eq_zero_iff.mp z)]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.of_mul_left next prev z)
end Arche.Lessons.ModulesPid.SmithUnique
