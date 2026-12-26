import Arche.Lessons.Next.C4Numeric.FewEigenvalues

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Few

open Module Arche.Lessons.Optimisation.Conjugate Arche.Lessons.Next.C4Numeric.FewEigenvalues
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Worst (A : Module.End ℝ E) (d : ℕ) : Prop :=
  (∀ b, ∃ x r p, Run A b x r p) ∧
  (∀ b x r p, Run A b x r p →
    ∃ k ≤ d, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ A (x k) = b) ∧
  (∃ b, ∀ x r p, Run A b x r p → (∀ i < d, r i ≠ 0) ∧ r d = 0 ∧ A (x d) = b)

omit [FiniteDimensional ℝ E] in
private lemma exists_run (A : Module.End ℝ E) (b : E) : ∃ x r p, Run A b x r p := by
  let step : E × E × E → E × E × E := fun ⟨x, r, p⟩ =>
    let α := ‖r‖^2 / ⟪p,A p⟫
    let r' := r - α • A p
    (x + α • p, r', r' + (‖r'‖^2/‖r‖^2) • p)
  let u : ℕ → E × E × E := Nat.rec (0, b, b) (fun _ z => step z)
  exact ⟨fun i => (u i).1, fun i => (u i).2.1, fun i => (u i).2.2,
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩⟩

private lemma certify {A : Module.End ℝ E} {d : ℕ}
    (sym : A.IsSymmetric) (S : Finset ℝ) (size : S.card ≤ d+1)
    (bounds : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 7)
    (spec : ∀ t x, x ≠ 0 → A x = t • x → t ∈ S)
    (a : E) (outside : a ∉ K A (A a) d) : Worst A (d+1) := by
  have sub : eigs A ⊆ S := by
    intro t ht
    obtain ⟨x, hx, ne⟩ := (mem_eigs.mp ht).exists_hasEigenvector
    exact spec t x ne (Module.End.mem_eigenspace_iff.mp hx)
  have sp : spectrumIn A 1 7 := fun t ht => bounds t (sub (mem_eigs.mpr ht))
  have pos := positive sym sp one_pos
  have inj : Function.Injective A := by
    intro x y he
    by_contra hn
    have h := pos _ (sub_ne_zero.mpr hn)
    simp [map_sub, he] at h
  have halt := fun (z : E) => (fewEigenvalues sym
    (fun t ht => one_pos.trans_le (sp t ht).1) (show A z = A z from rfl)).2
  have card := (Finset.card_le_card sub).trans size
  refine ⟨exists_run A, ?_, A a, ?_⟩
  · intro b x r p run
    obtain ⟨z, rfl⟩ := LinearMap.injective_iff_surjective.mp inj b
    obtain ⟨k, hk, live, done, hit⟩ := halt z x r p run
    exact ⟨k, hk.trans card, live, done, congrArg A hit⟩
  · intro x r p run
    obtain ⟨k, hk, live, done, hit⟩ := halt a x r p run
    have eq : k = d+1 := by
      apply le_antisymm (hk.trans card)
      by_contra! h
      apply outside
      have mem := (invariant sym pos run live).mem
      rw [hit] at mem
      exact inc (Nat.le_of_lt_succ h) mem
    subst k
    exact ⟨live, done, congrArg A hit⟩

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def entries : Fin 6 → ℝ := ![1, 1, 2, 2, 2, 5]
def D : Module.End ℝ (V 6) := Matrix.toEuclideanLin (Matrix.diagonal entries)

private lemma coord (x : V 6) (i : Fin 6) : D x i = entries i * x i :=
  Matrix.mulVec_diagonal entries x i

private lemma six : Worst D 3 := by
  let a : V 6 := WithLp.toLp 2 (fun _ => 1)
  have hs : D.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_diagonal_iff.mpr (fun _ => by simp [IsSelfAdjoint]))
  refine certify (d := 2) hs {1,2,5} (by norm_num) ?_ ?_ a ?_
  · norm_num
  · intro t x ne eq
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact ne (by ext i; exact h i)
    have h := congrArg (fun z : V 6 => z i) eq
    simp only [coord, PiLp.smul_apply, smul_eq_mul] at h
    rw [← mul_right_cancel₀ hi h]
    fin_cases i <;> norm_num [entries]
  · intro mem
    obtain ⟨c, hc⟩ := splitK (k := 1) mem
    obtain ⟨b, hb⟩ := splitK (k := 0) hc
    simp [K] at hb
    have q (i : Fin 6) := congrArg (fun z : V 6 => z i) hb
    have x := q 0
    have y := q 2
    have z := q 5
    norm_num [coord, a, entries] at x y z
    linarith

def seven : Module.End ℝ (V 1000) :=
  Matrix.toEuclideanLin ((7 : ℝ) • (1 : Matrix (Fin 1000) (Fin 1000) ℝ))

private lemma thousand : Worst seven 1 := by
  have act (x : V 1000) : seven x = (7 : ℝ) • x := by
    ext i
    simp [seven, Matrix.toEuclideanLin]
  have hs : seven.IsSymmetric := by
    intro x y
    rw [act, act, real_inner_smul_left, real_inner_smul_right]
  obtain ⟨a, ha⟩ := exists_ne (0 : V 1000)
  refine certify (d := 0) hs {7} (by simp) ?_ ?_ a (by simpa [K] using ha)
  · norm_num
  · intro t x ne eq
    rw [act] at eq
    exact Finset.mem_singleton.mpr (smul_left_injective ℝ ne eq.symm)

def modified (v : V 1000) : Module.End ℝ (V 1000) :=
  Matrix.toEuclideanLin (1 + (3 : ℝ) • Matrix.vecMulVec v.ofLp v.ofLp)

private lemma action (v x : V 1000) : modified v x = x + (3 * ⟪v,x⟫) • v := by
  ext i
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [modified, Matrix.toEuclideanLin, Matrix.vecMulVec_mulVec,
    mul_assoc, mul_comm, mul_left_comm]

private lemma rank_one (v : V 1000) (hv : ‖v‖ = 1) : Worst (modified v) 2 := by
  have unit : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hs : (modified v).IsSymmetric := by
    intro x y
    rw [action, action, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x v]
    ring
  have nv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  let : Fact (finrank ℝ (V 1000) = 999 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have dim : finrank ℝ (↥(ℝ ∙ v)ᗮ) = 999 :=
    Submodule.finrank_orthogonal_span_singleton (n := 999) nv
  obtain ⟨w, hw, nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (ℝ ∙ v)ᗮ ≠ ⊥ by intro h; rw [h] at dim; simp at dim)
  have vw : ⟪v,w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  refine certify (d := 1) hs {1,4} (by norm_num) (by norm_num) ?_ (v+w) ?_
  · intro t x ne eq
    rw [action] at eq
    by_cases h : ⟪v,x⟫ = 0
    · simp [h] at eq
      have ht : t = 1 := smul_left_injective ℝ ne (eq.symm.trans (one_smul ℝ x).symm)
      simp [ht]
    · have h' := congrArg (fun z : V 1000 => ⟪v,z⟫) eq
      simp only [inner_add_right, real_inner_smul_right, unit] at h'
      have ht : t = 4 := mul_right_cancel₀ h (by linarith)
      simp [ht]
  · intro mem
    obtain ⟨c, hc⟩ := splitK (k := 0) mem
    simp [K] at hc
    rw [action, action, unit, vw] at hc
    have e := congrArg (fun z : V 1000 => ⟪v,z⟫) hc
    have f := congrArg (fun z : V 1000 => ⟪w,z⟫) hc
    have wv : ⟪w,v⟫ = 0 := by rw [real_inner_comm, vw]
    simp only [inner_add_right, real_inner_smul_right, unit, vw, wv, inner_zero_right] at e f
    have hc' : c = -1/4 := by linarith
    rw [hc', real_inner_self_eq_norm_sq] at f
    linarith [sq_pos_of_pos (norm_pos_iff.mpr nw)]

theorem steps_needed :
    Worst D 3 ∧ Worst seven 1 ∧ ∀ v : V 1000, ‖v‖ = 1 → Worst (modified v) 2 :=
  ⟨six, thousand, rank_one⟩

end
end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Few
