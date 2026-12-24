import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-! Paths of invertible matrices: x.top.bundles.circle.solution, step 3. -/

noncomputable section
open Matrix Set Topology unitInterval
namespace Arche.Lessons.VectorBundles.MatrixPaths

variable {K : Type*} [RCLike K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The invertible matrices, as a subset of all matrices. -/
def Inv (K n : Type*) [RCLike K] [Fintype n] [DecidableEq n] : Set (Matrix n n K) :=
  {A | A.det ≠ 0}

/-- Adding `s c` times a row to another row, with `s` from `0` to `1`, is a path. -/
lemma row {A : Matrix n n K} (hA : A ∈ Inv K n) {i j : n} (h : i ≠ j) (c : K) :
    JoinedIn (Inv K n) A (transvection i j c * A) := by
  refine ⟨⟨⟨fun s : I => transvection i j (((s : ℝ) : K) * c) * A, ?_⟩, by simp, by simp⟩, ?_⟩
  · unfold transvection
    refine Continuous.mul (continuous_const.add ?_) continuous_const
    refine continuous_matrix fun a b => ?_
    simp only [Matrix.single_apply]
    split_ifs
    · exact (RCLike.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const
    · exact continuous_const
  · intro s
    change det (transvection i j (((s : ℝ) : K) * c) * A) ≠ 0
    rw [det_mul, det_transvection_of_ne _ _ h, one_mul]
    exact hA

/-- The same for columns. -/
lemma col {A : Matrix n n K} (hA : A ∈ Inv K n) {i j : n} (h : i ≠ j) (c : K) :
    JoinedIn (Inv K n) A (A * transvection i j c) := by
  have hA' : Aᵀ ∈ Inv K n := by change det _ ≠ 0; rwa [det_transpose]
  have := (row hA' h.symm c).map (f := Matrix.transpose)
    (Continuous.matrix_transpose continuous_id).continuousOn
  have e : (transvection j i c * Aᵀ)ᵀ = A * transvection i j c := by
    rw [transpose_mul, transpose_transpose]
    simp [transvection]
  rw [e, transpose_transpose] at this
  refine this.mono ?_
  rintro _ ⟨B, hB, rfl⟩
  change det _ ≠ 0
  rwa [det_transpose]

/-- Six changes of rows move the entry with the number `j` of a diagonal matrix to the place `i`. -/
lemma move {i j : n} (h : i ≠ j) (D : n → K) (hD : ∀ a, D a ≠ 0) :
    transvection i j (D j) * (transvection j i (-(D j)⁻¹) * (transvection i j (D j) *
      (transvection i j (-1) * (transvection j i 1 * (transvection i j (-1) * diagonal D))))) =
      diagonal (Function.update (Function.update D i (D i * D j)) j 1) := by
  have hj := hD j
  have h' := h.symm
  obtain ⟨M, hM⟩ : ∃ M, M = diagonal D := ⟨_, rfl⟩
  rw [← hM]
  ext a b
  by_cases ai : a = i
  · subst ai
    simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h']
    by_cases ba : b = a
    · subst ba; simp [hM, h, h']; field_simp; ring
    · have ba' := Ne.symm ba
      by_cases bj : b = j
      · subst bj; simp [hM, h]; field_simp; ring
      · simp [hM, ba', Ne.symm bj]
  · by_cases aj : a = j
    · subst aj
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
        transvection_mul_apply_of_ne _ _ _ _ h']
      by_cases ba : b = a
      · subst ba; simp [hM, h]; field_simp
      · have ba' := Ne.symm ba
        by_cases bi : b = i
        · subst bi; simp [hM, h']; field_simp; ring
        · simp [hM, ba', Ne.symm bi]
    · simp only [transvection_mul_apply_of_ne _ _ _ _ ai, transvection_mul_apply_of_ne _ _ _ _ aj]
      by_cases ba : b = a
      · subst ba; simp [hM, ai, aj]
      · simp [hM, Ne.symm ba]

lemma step {i j : n} (h : i ≠ j) (D : n → K) (hD : ∀ a, D a ≠ 0) :
    JoinedIn (Inv K n) (diagonal D)
      (diagonal (Function.update (Function.update D i (D i * D j)) j 1)) := by
  have h0 : diagonal D ∈ Inv K n := by
    change det _ ≠ 0
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ => hD a
  rw [← move h D hD]
  have j1 := row h0 h (-1)
  have j2 := row j1.target_mem h.symm 1
  have j3 := row j2.target_mem h (-1)
  have j4 := row j3.target_mem h (D j)
  have j5 := row j4.target_mem h.symm (-(D j)⁻¹)
  exact (((((j1.trans j2).trans j3).trans j4).trans j5).trans (row j5.target_mem h (D j)))

/-- The diagonal matrix with the entries `d` at `i` and `1` elsewhere. -/
def one (i : n) (d : K) : Matrix n n K := diagonal (Function.update 1 i d)

lemma det_one' (i : n) (d : K) : (one i d).det = d := by
  rw [one, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp

lemma diag (i : n) (D : n → K) (hD : ∀ a, D a ≠ 0) :
    JoinedIn (Inv K n) (diagonal D) (one i (∏ a, D a)) := by
  have key : ∀ s : Finset n, i ∉ s → ∀ D : n → K, (∀ a, D a ≠ 0) → (∀ a, a ∉ s → a ≠ i → D a = 1) →
      JoinedIn (Inv K n) (diagonal D) (one i (∏ a, D a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ D hD h1
      have e : D = Function.update (1 : n → K) i (∏ a, D a) := by
        have hp : ∏ a, D a = D i := Finset.prod_eq_single i (fun a _ ha => h1 a (by simp) ha)
          (by simp)
        ext a
        by_cases ha : a = i
        · subst ha; simp [hp]
        · simp [ha, h1 a (by simp) ha]
      rw [one, ← e]
      refine JoinedIn.refl ?_
      change det _ ≠ 0
      rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ => hD a
    | insert j s hj ih =>
      intro hi D hD h1
      simp only [Finset.mem_insert, not_or] at hi
      obtain ⟨hij, his⟩ := hi
      have st := step hij D hD
      set D' := Function.update (Function.update D i (D i * D j)) j 1 with hD'
      have r := ih his D' (fun a => by
        by_cases aj : a = j
        · subst aj; simp [hD']
        · by_cases ai : a = i
          · subst ai; simp [hD', aj, hD]
          · simp [hD', aj, ai, hD]) (fun a ha ai => by
        by_cases aj : a = j
        · subst aj; simp [hD']
        · simp only [hD', ne_eq, aj, not_false_eq_true, Function.update_of_ne, ai]
          exact h1 a (by simp [aj, ha]) ai)
      have e : ∏ a, D' a = ∏ a, D a := by
        have := congrArg det (move hij D hD)
        simpa [det_mul, det_transvection_of_ne, hij, Ne.symm hij, det_diagonal, hD'] using this.symm
      rw [e] at r
      exact st.trans r
  exact key (Finset.univ.erase i) (by simp) D hD (fun a ha ai => absurd (by simp [ai]) ha)

/-- Every invertible matrix can be joined to the diagonal matrix with the entries
`det A, 1, …, 1`. -/
theorem reduce (i : n) (A : Matrix n n K) (hA : A.det ≠ 0) :
    JoinedIn (Inv K n) A (one i A.det) := by
  obtain ⟨L, L', D, e⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have rows : ∀ (L : List (TransvectionStruct n K)) (B : Matrix n n K), B ∈ Inv K n →
      JoinedIn (Inv K n) B ((L.map TransvectionStruct.toMatrix).prod * B) := by
    intro L
    induction L with
    | nil => intro B hB; simpa using JoinedIn.refl hB
    | cons t L ih =>
      intro B hB
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      exact (ih B hB).trans (row (ih B hB).target_mem t.hij t.c)
  have cols : ∀ (L : List (TransvectionStruct n K)) (B : Matrix n n K), B ∈ Inv K n →
      JoinedIn (Inv K n) B (B * (L.map TransvectionStruct.toMatrix).prod) := by
    intro L
    induction L with
    | nil => intro B hB; simpa using JoinedIn.refl hB
    | cons t L ih =>
      intro B hB
      rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
      have c := col hB t.hij t.c
      exact c.trans (ih _ c.target_mem)
  have hd : A.det = ∏ a, D a := by rw [e]; simp
  have hD : ∀ a, D a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp (hd ▸ hA) a (Finset.mem_univ a)
  have dg := diag i D hD
  have r := rows L _ dg.source_mem
  have c := cols L' _ r.target_mem
  rw [← e] at c
  rw [hd]
  exact (r.trans c).symm.trans dg

lemma scalar (i : n) {c d : K} (h : JoinedIn {z : K | z ≠ 0} c d) :
    JoinedIn (Inv K n) (one i c) (one i d) := by
  refine (h.map (f := one i) ?_).mono ?_
  · unfold one
    exact ((continuous_const.update i continuous_id).matrix_diagonal).continuousOn
  · rintro _ ⟨z, hz, rfl⟩
    change det _ ≠ 0
    rwa [det_one']

/-- x.top.bundles.circle.solution, step 3, for complex matrices. -/
theorem complex_joined [Nonempty n] (A B : Matrix n n ℂ) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    JoinedIn (Inv ℂ n) A B := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have p : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0
  exact (reduce i A hA).trans ((scalar i (p.joinedIn _ hA _ hB)).trans (reduce i B hB).symm)

/-- x.top.bundles.circle.solution, step 3, for real matrices. -/
theorem real_joined [Nonempty n] (A B : Matrix n n ℝ) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    JoinedIn (Inv ℝ n) A B ↔ (0 < A.det ↔ 0 < B.det) := by
  constructor
  · rintro ⟨γ, hγ⟩
    -- the determinant is continuous and not zero along the path
    let f : I → ℝ := fun s => (γ s).det
    have cf : Continuous f := γ.continuous.matrix_det
    have f0 : f 0 = A.det := by simp [f]
    have f1 : f 1 = B.det := by simp [f]
    rw [← f0, ← f1]
    have nz : ∀ s, f s ≠ 0 := hγ
    constructor
    · intro h
      by_contra h'
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge cf ⟨1, not_lt.mp h'⟩ ⟨0, h.le⟩
      exact nz s hs
    · intro h
      by_contra h'
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge cf ⟨0, not_lt.mp h'⟩ ⟨1, h.le⟩
      exact nz s hs
  · intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    have seg : JoinedIn {z : ℝ | z ≠ 0} A.det B.det := by
      rcases lt_or_gt_of_ne hA with a | a
      · have b : B.det < 0 := lt_of_le_of_ne (not_lt.mp fun b => absurd (h.mpr b) a.not_gt) hB
        exact ((convex_Iio (0:ℝ)).isPathConnected ⟨_, a⟩ |>.joinedIn _ a _ b).mono
          fun z hz => ne_of_lt hz
      · exact ((convex_Ioi (0:ℝ)).isPathConnected ⟨_, a⟩ |>.joinedIn _ a _ (h.mp a)).mono
          fun z hz => ne_of_gt hz
    exact (reduce i A hA).trans ((scalar i seg).trans (reduce i B hB).symm)

end Arche.Lessons.VectorBundles.MatrixPaths
