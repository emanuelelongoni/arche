import Arche.Lessons.Optimisation.Conjugate

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Third
open Arche.Lessons.Optimisation.Conjugate
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Module.End ℝ E} {b : E} {x r p : ℕ → E}

theorem always (s : A.IsSymmetric) (pos : ∀ t, A.HasEigenvalue t → 0 < t)
    (run : Run A b x r p) (live : ∀ i < 3, r i ≠ 0) :
    x 3 ∈ K A b 3 ∧ (∀ v ∈ K A b 3, obj A b (x 3) ≤ obj A b v) ∧
    (Module.finrank ℝ E = 3 → K A b 3 = ⊤ ∧ A (x 3) = b) := by
  let S := (Module.End.finite_hasEigenvalue A).toFinset
  have mem (t : ℝ) : t ∈ S ↔ A.HasEigenvalue t := by simp [S]
  have SN : S.Nonempty := by
    have ne : Nontrivial E := ⟨⟨r 0, 0, live 0 (by decide)⟩⟩
    let i : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
    exact ⟨_, (mem _).mpr (s.hasEigenvalue_eigenvalues rfl i)⟩
  have sp : spectrumIn A (S.min' SN) (S.max' SN) := fun t ht =>
    ⟨S.min'_le _ ((mem t).mpr ht), S.le_max' _ ((mem t).mpr ht)⟩
  have hm := pos _ ((mem _).mp (S.min'_mem SN))
  have opt := best s sp hm run live
  refine ⟨opt.1, opt.2, fun dim => ?_⟩
  have growth (i : ℕ) (hi : i < 3) : Module.finrank ℝ (K A b i) < Module.finrank ℝ (K A b (i+1)) := by
    have hi' := invariant s (positive s sp hm) run (k := i) (fun j hj => live j (hj.trans hi))
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (inc (Nat.le_succ _)) (fun le => ?_)
    have h := hi'.orth _ (le hi'.rm)
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_pos (norm_pos_iff.mpr (live i hi)) 2).ne' h
  have top : K A b 3 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h0 := growth 0 (by decide)
    have h1 := growth 1 (by decide)
    have h2 := growth 2 (by decide)
    have h3 := (K A b 3).finrank_le
    have low : 3 ≤ Module.finrank ℝ (K A b 3) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt
        (Nat.succ_le_of_lt (lt_of_le_of_lt
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h0)) h1)) h2)
    exact le_antisymm h3 (by rw [dim]; exact low)
  have orth := (invariant s (positive s sp hm) run live).orth (r 3) (by simp [top])
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at orth
  have res := (invariant s (positive s sp hm) run live).res
  exact ⟨top, (sub_eq_zero.mp (orth.symm.trans res).symm).symm⟩

abbrev V := EuclideanSpace ℝ (Fin 4)

def T : Module.End ℝ V where
  toFun v := !₂[v 0 - v 1, 2*v 1 - v 0 - v 2, 2*v 2 - v 1 - v 3, 2*v 3 - v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

lemma symmT : T.IsSymmetric := by
  intro u v
  simp [T, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

lemma posT (t : ℝ) (ht : T.HasEigenvalue t) : 0 < t := by
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have e : ⟪v,T v⟫ = (v 0-v 1)^2 + (v 1-v 2)^2 + (v 2-v 3)^2 + (v 3)^2 := by
    simp [T, PiLp.inner_apply, Fin.sum_univ_succ]
    ring
  rw [Module.End.mem_eigenspace_iff.mp hv.1, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at e
  by_contra! h
  have le := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖v‖)
  rw [e] at le
  have a : v 3 = 0 := by nlinarith [sq_nonneg (v 0-v 1), sq_nonneg (v 1-v 2), sq_nonneg (v 2-v 3)]
  have b : v 2 = 0 := by rw [a] at le; nlinarith [sq_nonneg (v 0-v 1), sq_nonneg (v 1-v 2)]
  have c : v 1 = 0 := by rw [a,b] at le; nlinarith [sq_nonneg (v 0-v 1)]
  have d : v 0 = 0 := by rw [a,b,c] at le; nlinarith
  apply hv.2
  ext i
  fin_cases i <;> simp [a,b,c,d]

def X : ℕ → V
  | 0 => 0
  | 1 => !₂[1,0,0,0]
  | 2 => !₂[2,1,0,0]
  | 3 => !₂[3,2,1,0]
  | _ => !₂[4,3,2,1]

def R : ℕ → V
  | 0 => !₂[1,0,0,0]
  | 1 => !₂[0,1,0,0]
  | 2 => !₂[0,0,1,0]
  | 3 => !₂[0,0,0,1]
  | _ => 0

def P : ℕ → V
  | 0 => !₂[1,0,0,0]
  | 1 => !₂[1,1,0,0]
  | 2 => !₂[1,1,1,0]
  | 3 => !₂[1,1,1,1]
  | _ => 0

set_option maxHeartbeats 1500000 in
lemma runT : Run T (R 0) X R P := by
  refine ⟨⟨rfl,rfl,rfl⟩, ?_⟩
  intro i hi
  have b : i < 4 := by
    by_contra! h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm] at hi
    exact hi rfl
  interval_cases i <;>
    norm_num [X,R,P,T, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_succ] <;>
    repeat' first | constructor | ext j; fin_cases j <;> norm_num

theorem counterexample :
    T.IsSymmetric ∧ (∀ t, T.HasEigenvalue t → 0 < t) ∧ R 0 ≠ 0 ∧
    Run T (R 0) X R P ∧ (∀ i < 3, R i ≠ 0) ∧
    (¬ ∃ c : ℝ, X 3 - X 2 = c • (R 0 - T (X 2))) ∧ T (X 3) ≠ R 0 := by
  have live : ∀ i < 3, R i ≠ 0 := by
    intro i hi e
    have := congrArg (fun v : V => v ⟨i, by omega⟩) e
    interval_cases i <;> norm_num [R] at this
  refine ⟨symmT, posT, live 0 (by decide), runT, live, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have := congrArg (fun v : V => v 0) hc
    norm_num [X,R,T] at this
  · intro h
    have := congrArg (fun v : V => v 3) h
    norm_num [X,R,T] at this

theorem where_is_third :
    (∀ (A : Module.End ℝ E) (b : E) (x r p : ℕ → E), A.IsSymmetric →
      (∀ t, A.HasEigenvalue t → 0 < t) → Run A b x r p → (∀ i < 3, r i ≠ 0) →
      x 3 ∈ K A b 3 ∧ (∀ v ∈ K A b 3, obj A b (x 3) ≤ obj A b v) ∧
      (Module.finrank ℝ E = 3 → K A b 3 = ⊤ ∧ A (x 3) = b)) ∧
    T.IsSymmetric ∧ (∀ t, T.HasEigenvalue t → 0 < t) ∧ R 0 ≠ 0 ∧
    Run T (R 0) X R P ∧ (∀ i < 3, R i ≠ 0) ∧
    (¬ ∃ c : ℝ, X 3 - X 2 = c • (R 0 - T (X 2))) ∧ T (X 3) ≠ R 0 :=
  ⟨fun _ _ _ _ _ => always, counterexample⟩

end
end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Third
