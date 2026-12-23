import Arche.Lessons.Cooperation.CakeShared
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-! Three persons divide a cake without envy: the procedure of Selfridge and Conway. The persons
`1, 2, 3` of the text are `0, 1, 2` here. -/

namespace Arche.Lessons.Cooperation.Trimming
open MeasureTheory Set unitInterval CakeShared

/-- `S` is divided into the three disjoint Borel sets `X 0`, `X 1`, `X 2`. -/
structure Cut (S : Set I) (X : Fin 3 → Set I) : Prop where
  meas : ∀ i, MeasurableSet (X i)
  disj : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  union : ∀ x, x ∈ S ↔ ∃ i, x ∈ X i

lemma Cut.sub {S : Set I} {X : Fin 3 → Set I} (h : Cut S X) (i : Fin 3) : X i ⊆ S :=
  fun x hx => (h.union x).mpr ⟨i, hx⟩

/-- The parts may be named in another order. -/
lemma Cut.perm {S : Set I} {X : Fin 3 → Set I} (h : Cut S X) (ρ : Equiv.Perm (Fin 3)) :
    Cut S (X ∘ ρ) :=
  ⟨fun i => h.meas _, fun _ _ hij => h.disj _ _ (ρ.injective.ne hij), fun x =>
    (h.union x).trans ⟨fun ⟨i, hi⟩ => ⟨ρ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨ρ i, hi⟩⟩⟩

section StepOne
variable (μ : Measure I) [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- Step 1: a Borel set contains a Borel set of each smaller worth. -/
lemma take {S : Set I} (hS : MeasurableSet S) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ μ.real S) :
    ∃ T ⊆ S, MeasurableSet T ∧ μ.real T = c := by
  have val : ∀ t : I, (μ.restrict S).real (Iic t) = μ.real (S ∩ Iic t) := fun t => by
    rw [measureReal_restrict_apply measurableSet_Iic, inter_comm]
  have cont : Continuous fun t : I => μ.real (S ∩ Iic t) :=
    (worth_continuous (μ.restrict S)).congr val
  have start : μ.real (S ∩ Iic 0) = 0 := by
    have : S ∩ Iic 0 ⊆ {0} := fun x hx => le_antisymm hx.2 x.2.1
    refine le_antisymm ((measureReal_mono this).trans ?_) measureReal_nonneg
    simp [measureReal_def]
  have stop : S ∩ Iic 1 = S := inter_eq_left.mpr fun x _ => x.2.2
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) cont.continuousOn
    ⟨start.le.trans h0, by simpa only [stop] using h1⟩
  exact ⟨S ∩ Iic t, inter_subset_left, hS.inter measurableSet_Iic, ht⟩

/-- Step 1, second claim: take away a third of the worth twice. -/
lemma thirds {S : Set I} (hS : MeasurableSet S) :
    ∃ X, Cut S X ∧ ∀ i, μ.real (X i) = μ.real S / 3 := by
  have pos : 0 ≤ μ.real S := measureReal_nonneg
  obtain ⟨T, hT, mT, vT⟩ := take μ hS (c := μ.real S / 3) (by linarith) (by linarith)
  have rest := measureReal_sdiff hT mT (μ := μ)
  obtain ⟨U, hU, mU, vU⟩ := take μ (hS.diff mT) (c := μ.real S / 3) (by linarith) (by linarith)
  have rest' := measureReal_sdiff hU mU (μ := μ)
  refine ⟨![T, U, (S \ T) \ U], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    exacts [mT, mU, (hS.diff mT).diff mU]
  · have a : Disjoint T U := Set.disjoint_left.mpr fun x h h' => (hU h').2 h
    have b : Disjoint T ((S \ T) \ U) := Set.disjoint_left.mpr fun x h h' => h'.1.2 h
    have c : Disjoint U ((S \ T) \ U) := Set.disjoint_left.mpr fun x h h' => h'.2 h
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | assumption | (apply Disjoint.symm; assumption)
  · intro x
    simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    change x ∈ S ↔ x ∈ T ∨ x ∈ U ∨ x ∈ (S \ T) \ U
    constructor
    · intro h
      by_cases h1 : x ∈ T
      · exact Or.inl h1
      · by_cases h2 : x ∈ U
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨⟨h, h1⟩, h2⟩)
    · rintro (h | h | h)
      exacts [hT h, (hU h).1, h.1.1]
  · intro i; fin_cases i
    · exact vT
    · exact vU
    · change μ.real ((S \ T) \ U) = _
      linarith

end StepOne

/-- Three persons choose one after the other: `a` a part with the largest value of `u`, then `b`
the one with the larger value of `v` among the others, and `c` takes the last part. -/
lemma pick (u v : Fin 3 → ℝ) {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) :
    ∃ τ : Equiv.Perm (Fin 3), (∀ j, u j ≤ u (τ a)) ∧ v (τ c) ≤ v (τ b) := by
  obtain ⟨m, hm⟩ := Finite.exists_max u
  have h1 : Equiv.swap a m a = m := Equiv.swap_apply_left a m
  rcases le_total (v (Equiv.swap a m c)) (v (Equiv.swap a m b)) with h | h
  · exact ⟨Equiv.swap a m, by rwa [h1], h⟩
  · refine ⟨(Equiv.swap b c).trans (Equiv.swap a m), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ab ac, h1]; exact hm
    · rwa [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Person `1` of the text comes last in the first round, and person `2` prefers the first part. -/
lemma order (τ : Equiv.Perm (Fin 3)) (h : τ 1 ≤ τ 0) :
    τ 0 ≠ 0 ∧ τ 1 ≠ 2 := by revert τ; decide

lemma three : ∀ h k : Fin 3, h ≠ 0 → k ≠ 0 → h ≠ k → ∀ l, l = h ∨ l = k ∨ l = 0 := by decide

lemma other : ∀ h : Fin 3, h ≠ 0 → ∃ k : Fin 3, k ≠ 0 ∧ h ≠ k := by decide

variable (μ : Fin 3 → Measure I) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]

/-- Step 2: the cake without the trimmings `R`. -/
lemma first_round (total : (μ 0).real univ = 1) :
    ∃ (P : Fin 3 → Set I) (R : Set I), Cut Rᶜ P ∧ MeasurableSet R ∧
      (∀ i j, (μ i).real (P j) ≤ (μ i).real (P i)) ∧ (μ 0).real (P 0) = 1 / 3 ∧
      ∃ h, h ≠ 0 ∧ (μ 0).real (P h ∪ R) = 1 / 3 := by
  -- person 0 cuts, and the parts are named by their worth for person 1
  obtain ⟨X₀, cut₀, eq₀⟩ := thirds (μ 0) MeasurableSet.univ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin 3), Monotone ((fun i => -(μ 1).real (X₀ i)) ∘ ρ) :=
    ⟨_, Tuple.monotone_sort _⟩
  obtain ⟨X, rfl⟩ : ∃ X, X = X₀ ∘ ρ := ⟨_, rfl⟩
  have cut := cut₀.perm ρ
  have eq : ∀ i, (μ 0).real ((X₀ ∘ ρ) i) = 1 / 3 := fun i => by
    rw [Function.comp_apply, eq₀, total]
  have xy : (μ 1).real ((X₀ ∘ ρ) 1) ≤ (μ 1).real ((X₀ ∘ ρ) 0) :=
    neg_le_neg_iff.mp (hρ (by decide : (0 : Fin 3) ≤ 1))
  have yz : (μ 1).real ((X₀ ∘ ρ) 2) ≤ (μ 1).real ((X₀ ∘ ρ) 1) :=
    neg_le_neg_iff.mp (hρ (by decide : (1 : Fin 3) ≤ 2))
  generalize X₀ ∘ ρ = X at cut eq xy yz
  -- person 1 trims the best part
  obtain ⟨X', sub, mX', vX'⟩ := take (μ 1) (cut.meas 0) measureReal_nonneg xy
  let D : Fin 3 → Set I := Function.update X 0 X'
  have D0 : D 0 = X' := Function.update_self _ _ _
  have Dne : ∀ i, i ≠ 0 → D i = X i := fun i hi => Function.update_of_ne hi _ _
  have Dsub : ∀ i, D i ⊆ X i := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [D0]; exact sub
    · rw [Dne i hi]
  have cutD : Cut (X 0 \ X')ᶜ D := by
    refine ⟨fun i => ?_, fun i j hij => (cut.disj i j hij).mono (Dsub i) (Dsub j), fun x => ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · rw [D0]; exact mX'
      · rw [Dne i hi]; exact cut.meas i
    · constructor
      · intro hx
        obtain ⟨i, hi⟩ := (cut.union x).mp (mem_univ x)
        rcases eq_or_ne i 0 with rfl | h
        · exact ⟨0, by rw [D0]; by_contra h'; exact hx ⟨hi, h'⟩⟩
        · exact ⟨i, by rw [Dne i h]; exact hi⟩
      · rintro ⟨i, hi⟩ hx
        rcases eq_or_ne i 0 with rfl | h
        · rw [D0] at hi; exact hx.2 hi
        · exact Set.disjoint_left.mp (cut.disj i 0 h) (Dsub i hi) hx.1
  -- person 2 chooses first, then person 1 takes `X'` or else `Y`, and person 0 the last part
  obtain ⟨τ, best, prefer⟩ := pick (fun i => (μ 2).real (D i)) (fun i => -((i : ℕ) : ℝ))
    (a := 2) (b := 1) (c := 0) (by decide) (by decide)
  have prefer' : τ 1 ≤ τ 0 := by
    have : ((τ 1 : ℕ) : ℝ) ≤ ((τ 0 : ℕ) : ℝ) := neg_le_neg_iff.mp prefer
    exact_mod_cast this
  obtain ⟨t0, t1⟩ := order τ prefer'
  have third : (μ 0).real (D (τ 0)) = 1 / 3 := by rw [Dne _ t0, eq]
  refine ⟨D ∘ τ, X 0 \ X', cutD.perm τ, (cut.meas 0).diff mX', ?_, third, τ.symm 0, ?_, ?_⟩
  · intro i j
    simp only [Function.comp_apply]
    generalize τ j = l
    fin_cases i
    · change (μ 0).real (D l) ≤ (μ 0).real (D (τ 0))
      rw [third, ← eq l]; exact measureReal_mono (Dsub l)
    · change (μ 1).real (D l) ≤ (μ 1).real (D (τ 1))
      have d0 : (μ 1).real (D 0) = (μ 1).real (X 1) := by rw [D0, vX']
      have d1 : (μ 1).real (D 1) = (μ 1).real (X 1) := by rw [Dne 1 (by decide)]
      have d2 : (μ 1).real (D 2) ≤ (μ 1).real (X 1) := by rw [Dne 2 (by decide)]; exact yz
      have own : (μ 1).real (D (τ 1)) = (μ 1).real (X 1) := by
        generalize τ 1 = m at t1
        fin_cases m
        exacts [d0, d1, absurd rfl t1]
      rw [own]
      fin_cases l
      exacts [d0.le, d1.le, d2]
    · exact best l
  · intro e
    exact t0 (by simpa using (congrArg τ e).symm)
  · rw [Function.comp_apply, Equiv.apply_symm_apply, D0, union_sdiff_cancel sub, eq]

/-- Step 3: the trimmings are divided by person `k`; person `h` chooses first, then person `0`. -/
lemma second_round {P : Fin 3 → Set I} {R : Set I} (cut : Cut Rᶜ P) (mR : MeasurableSet R)
    (good : ∀ i j, (μ i).real (P j) ≤ (μ i).real (P i)) (own : (μ 0).real (P 0) = 1 / 3)
    {h k : Fin 3} (h0 : h ≠ 0) (k0 : k ≠ 0) (hk : h ≠ k)
    (free : (μ 0).real (P h ∪ R) = 1 / 3) :
    ∃ A, Cut univ A ∧ ∀ i j, (μ i).real (A j) ≤ (μ i).real (A i) := by
  obtain ⟨S, cutS, eq⟩ := thirds (μ k) mR
  obtain ⟨τ, best, next⟩ := pick (fun i => (μ h).real (S i)) (fun i => (μ 0).real (S i)) h0 hk
  have apart : ∀ i j, Disjoint (P i) (S j) := fun i j =>
    Set.disjoint_left.mpr fun x hx hy => cut.sub i hx (cutS.sub j hy)
  have add : ∀ i j, (μ i).real (P j ∪ S (τ j)) = (μ i).real (P j) + (μ i).real (S (τ j)) :=
    fun i j => measureReal_union (apart _ _) (cutS.meas _)
  refine ⟨fun i => P i ∪ S (τ i), ⟨fun i => (cut.meas i).union (cutS.meas _), ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact ((cut.disj i j hij).union_right (apart _ _)).union_left
      ((apart _ _).symm.union_right (cutS.disj _ _ (τ.injective.ne hij)))
  · refine fun x => ⟨fun _ => ?_, fun _ => mem_univ x⟩
    by_cases hx : x ∈ R
    · obtain ⟨i, hi⟩ := (cutS.union x).mp hx
      exact ⟨τ.symm i, Or.inr (by rwa [Equiv.apply_symm_apply])⟩
    · obtain ⟨i, hi⟩ := (cut.union x).mp hx
      exact ⟨i, Or.inl hi⟩
  · intro i j
    rcases three h k h0 k0 hk i with rfl | rfl | rfl
    · -- person `h` has no envy in either round
      rw [add, add]; exact add_le_add (good _ _) (best _)
    · -- for person `k` all parts of `R` are worth the same
      rw [add, add, eq, eq]; exact add_le_add_left (good _ _) _
    · rcases three h k h0 k0 hk j with rfl | rfl | rfl
      · calc _ ≤ (μ 0).real (P j ∪ R) :=
              measureReal_mono (union_subset_union_right _ (cutS.sub _))
          _ = (μ 0).real (P 0) := by rw [free, own]
          _ ≤ _ := measureReal_mono subset_union_left
      · rw [add, add]; exact add_le_add (good _ _) next
      · exact le_rfl

/-- comb.cooperation.envy-free.proof-by-trimming: three persons divide `[0,1]` without envy. -/
theorem envy_free (μ : Fin 3 → Measure I) (total : ∀ i, μ i univ = 1)
    (point : ∀ i t, μ i {t} = 0) :
    ∃ A : Fin 3 → Set I, (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = univ ∧
      (∀ i j, μ i (A j) ≤ μ i (A i)) ∧ ∀ i, 1 / 3 ≤ (μ i).real (A i) := by
  have : ∀ i, IsFiniteMeasure (μ i) := fun i => ⟨by rw [total i]; exact ENNReal.one_lt_top⟩
  have : ∀ i, NullSingletonClass (μ i) := fun i => ⟨point i⟩
  obtain ⟨P, R, cut, mR, good, own, h, h0, free⟩ :=
    first_round μ (by rw [measureReal_def, total 0, ENNReal.toReal_one])
  obtain ⟨k, k0, hk⟩ := other h h0
  obtain ⟨A, cutA, fair⟩ := second_round μ cut mR good own h0 k0 hk free
  have cover : (⋃ i, A i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ((cutA.union x).mp (mem_univ x))
  exact ⟨A, cutA.meas, fun i j => cutA.disj i j, cover, without_envy total cover fair⟩

end Arche.Lessons.Cooperation.Trimming
