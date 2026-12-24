import Arche.Lessons.Cooperation.CakeShared
import Arche.Lessons.Simplicial.FairDivision

/-! Three persons divide a cake into three intervals without envy, by the theorem on persons who
prefer pieces. -/

namespace Arche.Lessons.Cooperation.EnvyFreeIntervals
open MeasureTheory Set Filter Topology unitInterval CakeShared
open Simplicial.Brouwer Simplicial.FairDivision

/-- The divisions of `[0,1]` into three intervals from left to right, given by their lengths. -/
abbrev Division := Δ (Person 2)

lemma lengths (x : Division) :
    0 ≤ x.val 0 ∧ 0 ≤ x.val 1 ∧ 0 ≤ x.val 2 ∧ x.val 0 + x.val 1 + x.val 2 = 1 :=
  ⟨x.2.1 0, x.2.1 1, x.2.1 2, (Fin.sum_univ_three _).symm.trans x.2.2⟩

/-- The first cutting point. -/
def cut₁ (x : Division) : I := ⟨x.val 0, by obtain ⟨_, _, _, _⟩ := lengths x; constructor <;> linarith⟩

/-- The second cutting point. -/
def cut₂ (x : Division) : I :=
  ⟨x.val 0 + x.val 1, by obtain ⟨_, _, _, _⟩ := lengths x; constructor <;> linarith⟩

lemma cut_le (x : Division) : cut₁ x ≤ cut₂ x :=
  Subtype.coe_le_coe.mp (le_add_of_nonneg_right (lengths x).2.1)

/-- The closed intervals `J_0, J_1, J_2` of the lengths `x_0, x_1, x_2`. -/
def closedPiece (x : Division) : Fin 3 → Set I :=
  ![Icc 0 (cut₁ x), Icc (cut₁ x) (cut₂ x), Icc (cut₂ x) 1]

/-- The same intervals, each cutting point given to its left neighbour only. -/
def share (x : Division) : Fin 3 → Set I :=
  ![Icc 0 (cut₁ x), Ioc (cut₁ x) (cut₂ x), Ioc (cut₂ x) 1]

lemma continuous_cut₁ : Continuous cut₁ :=
  ((continuous_apply (0 : Fin 3)).comp continuous_subtypeVal).subtype_mk _

lemma continuous_cut₂ : Continuous cut₂ :=
  (((continuous_apply (0 : Fin 3)).comp continuous_subtypeVal).add
    ((continuous_apply (1 : Fin 3)).comp continuous_subtypeVal)).subtype_mk _

section Worth
variable (μ : Measure I) [IsFiniteMeasure μ] [NullSingletonClass μ]

omit [IsFiniteMeasure μ] in
lemma worth_zero : μ.real (Iic 0) = 0 := by
  have : (Iic 0 : Set I) = {0} := by ext x; simp
  rw [this]; simp [measureReal_def]

omit [NullSingletonClass μ] in
lemma worth_Ioc {s t : I} (h : s ≤ t) :
    μ.real (Ioc s t) = μ.real (Iic t) - μ.real (Iic s) := by
  rw [worth_diff μ h]; ring

lemma worth_Icc {s t : I} (h : s ≤ t) :
    μ.real (Icc s t) = μ.real (Iic t) - μ.real (Iic s) := by
  rw [← worth_Ioc μ h, measureReal_def, measureReal_def, measure_congr Ioc_ae_eq_Icc]

/-- The worth of the three intervals as differences of `F(t) = μ([0,t])`. -/
lemma worth_piece (x : Division) (i : Fin 3) : μ.real (closedPiece x i) =
    ![μ.real (Iic (cut₁ x)) - μ.real (Iic 0), μ.real (Iic (cut₂ x)) - μ.real (Iic (cut₁ x)),
      μ.real (Iic 1) - μ.real (Iic (cut₂ x))] i := by
  fin_cases i
  exacts [worth_Icc μ (cut₁ x).2.1, worth_Icc μ (cut_le x), worth_Icc μ (cut₂ x).2.2]

/-- Giving the cutting points to one neighbour changes no measure. -/
lemma worth_share (x : Division) (i : Fin 3) :
    μ.real (share x i) = μ.real (closedPiece x i) := by
  rw [worth_piece]
  fin_cases i
  exacts [worth_Icc μ (cut₁ x).2.1, worth_Ioc μ (cut_le x), worth_Ioc μ (cut₂ x).2.2]

/-- The worth of a piece depends continuously on the division. -/
lemma continuous_piece (i : Fin 3) : Continuous fun x => μ.real (closedPiece x i) := by
  have F := worth_continuous μ
  have F₁ := F.comp continuous_cut₁
  have F₂ := F.comp continuous_cut₂
  simp only [worth_piece]
  fin_cases i
  exacts [F₁.sub continuous_const, F₂.sub F₁, continuous_const.sub F₂]

/-- A piece of length `0` is a point and is worth `0`. -/
lemma empty_piece (x : Division) (i : Fin 3) (h : x.val i = 0) : μ.real (closedPiece x i) = 0 := by
  rw [worth_piece]
  fin_cases i
  · have : cut₁ x = 0 := Subtype.ext h
    change μ.real (Iic (cut₁ x)) - _ = 0
    rw [this, sub_self]
  · have : cut₂ x = cut₁ x := Subtype.ext (by
      change x.val 0 + x.val 1 = x.val 0
      have : x.val 1 = 0 := h
      rw [this, add_zero])
    change μ.real (Iic (cut₂ x)) - μ.real (Iic (cut₁ x)) = 0
    rw [this, sub_self]
  · have : cut₂ x = 1 := Subtype.ext (by
      change x.val 0 + x.val 1 = 1
      have h2 : x.val 2 = 0 := h
      have := (lengths x).2.2.2
      linarith)
    change _ - μ.real (Iic (cut₂ x)) = 0
    rw [this, sub_self]

/-- One of the three pieces is worth a third or more. -/
lemma sum_pieces (total : μ univ = 1) (x : Division) :
    μ.real (closedPiece x 0) + μ.real (closedPiece x 1) + μ.real (closedPiece x 2) = 1 := by
  have all : (Iic 1 : Set I) = univ := eq_univ_of_forall fun x => x.2.2
  have one : μ.real (Iic 1) = 1 := by rw [all, measureReal_def, total, ENNReal.toReal_one]
  rw [worth_piece, worth_piece, worth_piece]
  change (_ - _) + (_ - _) + (_ - _) = (1 : ℝ)
  rw [one, worth_zero]; ring

end Worth

/-- Person `j` likes piece `i` best if it is worth most. -/
def best (μ : Fin 3 → Measure I) (j i : Person 2) (x : Division) : Prop :=
  ∀ k, (μ j).real (closedPiece x k) ≤ (μ j).real (closedPiece x i)

lemma share_disjoint (x : Division) : Pairwise fun i j => Disjoint (share x i) (share x j) := by
  have a : Disjoint (share x 0) (share x 1) := Set.disjoint_left.mpr fun y h h' =>
    absurd h'.1 (not_lt.mpr h.2)
  have b : Disjoint (share x 0) (share x 2) := Set.disjoint_left.mpr fun y h h' =>
    absurd h'.1 (not_lt.mpr (h.2.trans (cut_le x)))
  have c : Disjoint (share x 1) (share x 2) := Set.disjoint_left.mpr fun y h h' =>
    absurd h'.1 (not_lt.mpr h.2)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | assumption | (apply Disjoint.symm; assumption)

lemma share_cover (x : Division) (y : I) : ∃ i, y ∈ share x i := by
  rcases le_or_gt y (cut₁ x) with h | h
  · exact ⟨0, y.2.1, h⟩
  · rcases le_or_gt y (cut₂ x) with h' | h'
    · exact ⟨1, h, h'⟩
    · exact ⟨2, h', y.2.2⟩

/-- comb.cooperation.envy-free.proof-by-continuity: three persons divide `[0,1]` without envy, and
the shares can be chosen as intervals. -/
theorem envy_free_intervals (μ : Fin 3 → Measure I) (total : ∀ i, μ i univ = 1)
    (point : ∀ i t, μ i {t} = 0) :
    ∃ A : Fin 3 → Set I, (∀ i, (A i).OrdConnected) ∧ (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = univ ∧
      (∀ i j, μ i (A j) ≤ μ i (A i)) ∧ ∀ i, 1 / 3 ≤ (μ i).real (A i) := by
  have : ∀ i, IsFiniteMeasure (μ i) := fun i => ⟨by rw [total i]; exact ENNReal.one_lt_top⟩
  have : ∀ i, NullSingletonClass (μ i) := fun i => ⟨point i⟩
  -- Step 1: the preferences satisfy the conditions
  have someBest : ∀ j x, ∃ i, best μ j i x := fun j x =>
    Finite.exists_max fun i => (μ j).real (closedPiece x i)
  have positive : ∀ j i x, best μ j i x → 0 < x.val i := by
    intro j i x h
    refine lt_of_le_of_ne (x.2.1 i) fun e => ?_
    have zero := empty_piece (μ j) x i e.symm
    have sum := sum_pieces (μ j) (total j) x
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    linarith
  have closed : ∀ j i (x : ℕ → Division) z, (∀ k, best μ j i (x k)) → Tendsto x atTop (𝓝 z) →
      best μ j i z := fun j i x z h lim k =>
    le_of_tendsto_of_tendsto' (((continuous_piece (μ j) k).tendsto z).comp lim)
      (((continuous_piece (μ j) i).tendsto z).comp lim) fun n => h n k
  -- Step 2: the division
  obtain ⟨z, π, hπ⟩ := fair (best μ) someBest positive closed
  have cover : (⋃ i, share z (π i)) = univ := eq_univ_of_forall fun y => by
    obtain ⟨i, hi⟩ := share_cover z y
    exact mem_iUnion.mpr ⟨π.symm i, by rwa [Equiv.apply_symm_apply]⟩
  have conn : ∀ i, (share z i).OrdConnected := by
    intro i; fin_cases i
    exacts [ordConnected_Icc, ordConnected_Ioc, ordConnected_Ioc]
  have meas : ∀ i, MeasurableSet (share z i) := by
    intro i; fin_cases i
    exacts [measurableSet_Icc, measurableSet_Ioc, measurableSet_Ioc]
  refine ⟨fun i => share z (π i), fun i => conn _, fun i => meas _,
    fun i j hij => share_disjoint z (π.injective.ne hij), cover, without_envy total cover ?_⟩
  intro i j
  rw [worth_share, worth_share]
  exact hπ i (π j)

end Arche.Lessons.Cooperation.EnvyFreeIntervals
