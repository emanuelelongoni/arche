import Mathlib
import Arche.Lessons.Inequalities.Majorisation

noncomputable section
namespace Arche.Lessons.Inequalities.SchurHorn
open Matrix Majorisation Finset ComplexConjugate
variable {n : ℕ}
abbrev C (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
variable {A : C n}
def wt (U : C n) : M n := of fun i j => Complex.normSq (U i j)
def diagR (A : C n) : V n := fun i => (A i i).re

lemma weights (U : unitaryGroup (Fin n) ℂ) :
    wt U ∈ doublyStochastic ℝ (Fin n) := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => Complex.normSq_nonneg _,?_,?_⟩
  · intro i
    have e := congrArg (fun B : C n => (B i i).re) (Unitary.coe_mul_star_self U)
    simpa [star_eq_conjTranspose,Matrix.mul_apply,Complex.re_sum,Complex.mul_conj,wt] using e
  · intro i
    have e := congrArg (fun B : C n => (B i i).re) (Unitary.coe_star_mul_self U)
    simpa [star_eq_conjTranspose,Matrix.mul_apply,Complex.re_sum,mul_comm,Complex.mul_conj,wt] using e

lemma entries (h : A.IsHermitian) (i k : Fin n) :
    A i k = ∑ j, h.eigenvectorUnitary.val i j * (h.eigenvalues j : ℂ) *
      conj (h.eigenvectorUnitary.val k j) := by
  have e : A = h.eigenvectorUnitary.val * diagonal (Complex.ofReal ∘ h.eigenvalues) *
      h.eigenvectorUnitary.valᴴ := h.spectral_theorem
  simpa [Matrix.mul_apply,diagonal_apply] using congrArg (fun B : C n => B i k) e

lemma diagonalEq (h : A.IsHermitian) : wt h.eigenvectorUnitary *ᵥ h.eigenvalues = diagR A := by
  funext i
  unfold diagR
  rw [entries h,Complex.re_sum]
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  rw [mul_right_comm,Complex.mul_conj]
  simp [wt]

/-- lin.inequalities.schur-horn.proof (a). The squared moduli give the averaging matrix. -/
theorem schur (h : A.IsHermitian) : Maj (diagR A) h.eigenvalues :=
  partialSums (jensen ⟨_,weights _,diagonalEq h⟩)

def basis (i : Fin n) : V n := Pi.single i 1
def rot (j l : Fin n) (φ : ℝ) : M n := of fun i =>
  if i = j then Real.cos φ • basis j + Real.sin φ • basis l
  else if i = l then (-Real.sin φ) • basis j + Real.cos φ • basis l
  else basis i

lemma orth (j l : Fin n) (ne : j ≠ l) (φ : ℝ) :
    rot j l φ * (rot j l φ)ᵀ = 1 := by
  ext i k
  change rot j l φ i ⬝ᵥ rot j l φ k = _
  unfold rot
  change (if i = j then _ else _) ⬝ᵥ (if k = j then _ else _) = _
  split_ifs <;> subst_vars <;>
    simp_all [basis,Matrix.one_apply,dotProduct_add,dotProduct_smul,
      Pi.single_apply,Ne.symm,eq_comm] <;> nlinarith [Real.sin_sq_add_cos_sq φ]

lemma fixed (R B : M n) (i j : Fin n) (h : R i = basis j) :
    (R * B * Rᵀ) i i = B j j := by
  change (R i ᵥ* B) ⬝ᵥ R i = _
  rw [h]
  simp [basis]

lemma turn (B : M n) (j l : Fin n) (ne : j ≠ l) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ R : M n, R * Rᵀ = 1 ∧ diag (R * B * Rᵀ) = mix (diag B) j l t := by
  let f := fun φ => (rot j l φ * B * (rot j l φ)ᵀ) j j
  have cr : Continuous (rot j l) := by
    apply continuous_matrix
    intro i k
    unfold rot
    by_cases a : i = j <;> by_cases b : i = l <;> simp [a,b,ne.symm] <;> fun_prop
  have cf : Continuous f := by unfold f; fun_prop
  have z : f 0 = B j j := fixed _ _ _ _ (by funext k; simp [rot])
  have p : f (Real.pi/2) = B l l := fixed _ _ _ _ (by funext k; simp [rot])
  have between : mix (diag B) j l t j ∈ Set.uIcc (f 0) (f (Real.pi/2)) := by
    rw [z,p]
    simp only [mix,Equiv.swap_apply_left,diag_apply]
    exact (convex_uIcc _ _ ) Set.left_mem_uIcc Set.right_mem_uIcc ht.1
      (sub_nonneg.mpr ht.2) (by ring)
  obtain ⟨φ,_,e⟩ := intermediate_value_uIcc cf.continuousOn between
  let R := rot j l φ
  have hr := orth j l ne φ
  refine ⟨R,hr,?_⟩
  let w := diag (R * B * Rᵀ)
  let v := mix (diag B) j l t
  have total : ∑ i, w i = ∑ i, v i := by
    have tr : trace (R * B * Rᵀ) = trace B := by
      rw [trace_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp hr,Matrix.one_mul]
    change trace _ = _
    rw [tr]
    unfold v mix
    rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp (Equiv.swap j l) (diag B)]
    unfold trace
    ring
  have rest (i) (hi : i ≠ l) : w i = v i := by
    by_cases a : i = j
    · subst i; exact e
    unfold v mix
    rw [Equiv.swap_apply_of_ne_of_ne a hi]
    change (R * B * Rᵀ) i i = _
    rw [fixed R B i i (by funext k; simp [R,rot,a,hi]),diag_apply]
    ring
  funext i
  by_cases a : i = l
  · subst i
    rw [← add_sum_erase _ _ (mem_univ l),← add_sum_erase _ v (mem_univ l)] at total
    exact add_right_cancel (total.trans (congrArg (v l + ·)
      (sum_congr rfl fun k hk => (rest k (mem_erase.mp hk).1).symm)))
  exact rest i a

lemma preserve (B R : M n) (hs : B.IsSymm) (hr : R * Rᵀ = 1) :
    (R * B * Rᵀ).IsSymm ∧ (R * B * Rᵀ).charpoly = B.charpoly := by
  constructor
  · simp [IsSymm,transpose_mul,hs.eq,Matrix.mul_assoc]
  rw [charpoly_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp hr,Matrix.one_mul]

lemma realise {m : ℕ} {y x : V n} (h : Path m y x) (B : M n) (hs : B.IsSymm) (hd : diag B = y) :
    ∃ F : M n, F.IsSymm ∧ diag F = x ∧ F.charpoly = B.charpoly := by
  induction h generalizing B with
  | done p =>
    let P : M n := of fun i => basis (p i)
    have hp : P * Pᵀ = 1 := by
      ext i k
      change basis (p i) ⬝ᵥ basis (p k) = _
      simp [basis,Pi.single_apply,Matrix.one_apply,eq_comm]
    obtain ⟨s,c⟩ := preserve B P hs hp
    exact ⟨_,s,by rw [← hd]; funext i; exact fixed P B i (p i) rfl,c⟩
  | @step m y x j l t ne ht _ ih =>
    obtain ⟨R,hr,d⟩ := turn B j l ne t ht
    obtain ⟨s,c⟩ := preserve B R hs hr
    rw [hd] at d
    obtain ⟨F,u,v,w⟩ := ih _ s d
    exact ⟨F,u,v,w.trans c⟩

/-- lin.inequalities.schur-horn.proof (b). Characteristic polynomial records multiplicity. -/
theorem horn {d lam : V n} (h : Maj d lam) :
    ∃ B : M n, B.IsSymm ∧ diag B = d ∧ B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i)) := by
  obtain ⟨B,s,e,c⟩ := realise (transfers h) (diagonal lam) (by simp [IsSymm]) (by simp)
  exact ⟨B,s,e,c.trans (charpoly_diagonal _)⟩

/-- lin.inequalities.schur-horn.proof. Both directions, with unordered eigenvalues. -/
theorem schurHorn (n : ℕ) :
    (∀ {A : C n} (h : A.IsHermitian), Maj (diagR A) h.eigenvalues) ∧
    ∀ {d lam : V n}, Maj d lam →
      ∃ B : M n, B.IsSymm ∧ diag B = d ∧
        B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i)) :=
  ⟨schur, horn⟩
end Arche.Lessons.Inequalities.SchurHorn
