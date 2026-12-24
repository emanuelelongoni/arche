import Arche.Lessons.ConservationLaws.Jump
import Arche.Lessons.ConservationLaws.Pieces

/-!
# A weak solution is not determined by its initial values

The certificate of `ana.conservation.false-unique.witness`: a jump and a fan for the same step, and three
jumps that start from the zero function.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws.FalseUnique
noncomputable section

/-- The step: `0` for `x < 0` and `1` for `x > 0`. -/
def step (x : ℝ) : ℝ := if x < 0 then 0 else 1

/-- The jump `x = t/2` from `0` to `1`. -/
def jumpSol (p : ℝ × ℝ) : ℝ := if p.1 < p.2 / 2 then 0 else 1

/-- The fan between `0` and `1`. -/
def fanSol (p : ℝ × ℝ) : ℝ := if p.1 ≤ 0 then 0 else if p.1 ≤ p.2 then p.1 / p.2 else 1

/-- Something from nothing: `-1` for `-t/2 < x < 0`, `1` for `0 < x < t/2`, and `0` for `|x| > t/2`. -/
def three (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ -(p.2 / 2) then 0 else if p.1 < 0 then -1 else if p.1 < p.2 / 2 then 1 else 0

/-! ### Measurability and bounds -/

lemma step_measurable : Measurable step :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma step_abs (x : ℝ) : |step x| ≤ 1 := by unfold step; split_ifs <;> simp

lemma jumpSol_measurable : Measurable jumpSol :=
  Measurable.ite (measurableSet_lt measurable_fst (measurable_snd.div_const 2))
    measurable_const measurable_const

lemma jumpSol_abs (p : ℝ × ℝ) : |jumpSol p| ≤ 1 := by unfold jumpSol; split_ifs <;> simp

lemma fanSol_measurable : Measurable fanSol :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (measurable_fst.div measurable_snd) measurable_const)

lemma fanSol_abs (p : ℝ × ℝ) : |fanSol p| ≤ 1 := by
  unfold fanSol
  split_ifs with h1 h2
  · simp
  · have h0 : 0 < p.1 := not_le.mp h1
    rw [abs_of_nonneg (div_nonneg h0.le (h0.le.trans h2))]
    exact div_le_one_of_le₀ h2 (h0.le.trans h2)
  · simp

lemma three_measurable : Measurable three :=
  Measurable.ite (measurableSet_le measurable_fst (measurable_snd.div_const 2).neg) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst (measurable_snd.div_const 2))
        measurable_const measurable_const))

lemma three_abs (p : ℝ × ℝ) : |three p| ≤ 1 := by unfold three; split_ifs <;> simp

lemma o_pos : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst

lemma o_low : IsOpen {p : ℝ × ℝ | -(p.2/2) < p.1} :=
  isOpen_lt (continuous_snd.div_const 2).neg continuous_fst

lemma o_mid : IsOpen {p : ℝ × ℝ | p.2/2 < p.1} := isOpen_lt (continuous_snd.div_const 2) continuous_fst

lemma o_high : IsOpen {p : ℝ × ℝ | p.1 < p.2/2} := isOpen_lt continuous_fst (continuous_snd.div_const 2)

/-! ### One straight line -/

/-- The jump condition for one line `x = σt` between two pieces `g₁` and `g₂` inside an open set `O`. -/
lemma line {u g₁ g₂ φ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} {σ a b : ℝ} (hO : IsOpen O) (hU : O ⊆ Upper)
    (hσ : ∀ t > 0, (σ * t, t) ∈ O)
    (h₁ : Piece u g₁ (leftOf (fun t => σ * t) O)) (h₂ : Piece u g₂ (rightOf (fun t => σ * t) O))
    (e₁ : ∀ t > 0, g₁ (σ * t, t) = a) (e₂ : ∀ t > 0, g₂ (σ * t, t) = b)
    (speed : σ * (b - a) = burgers b - burgers a) (hφ : Test O φ) :
    pair O u (fun p => burgers (u p)) φ = 0 := by
  have ds : ∀ t, deriv (fun t => σ * t) t = σ := fun t => by
    simp
  refine (Jump.jump (I := Ioi 0) (um := fun _ => a) (up := fun _ => b) burgers_smooth isOpen_Ioi
    (by fun_prop : ContDiff ℝ 1 fun t => σ * t).contDiffOn hO (fun p hp => hU hp) hσ
    h₁.contDiffOn h₂.contDiffOn (fun t ht => h₁.limit ht (e₁ t ht))
    (fun t ht => h₂.limit ht (e₂ t ht))).mpr ⟨?_, fun t _ => ?_⟩ φ hφ
  · rintro p (hp | hp)
    · exact h₁.equation p hp
    · exact h₂.equation p hp
  · simp only [ds]; exact speed

/-- A finite partition of the test function reduces the weak form to open sets that meet one line each. -/
lemma weak_of_lines {ι : Type*} {O : ι → Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} (hu : Measurable u)
    (bu : ∀ p, |u p| ≤ 1) (hu₀ : Measurable u₀) (bu₀ : ∀ x, |u₀ x| ≤ 1) (hO : ∀ i, IsOpen (O i))
    (hU : ∀ i, O i ⊆ Upper) (hc : Upper ⊆ ⋃ i, O i)
    (h : ∀ i φ, Test (O i) φ → pair (O i) u (fun p => burgers (u p)) φ = 0) {c : ℝ}
    (h0 : ∀ t > 0, ∃ S, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (c * t) ∧
      ∀ x ∉ S, u (x, t) = u₀ x) : IsWeakSolution burgers u₀ u := by
  refine weak_of_initial (M := 1) (C := 1) burgers_smooth.continuous hu (fun p _ => bu p) hu₀ bu₀
    (fun φ hφ => local_global_eq hO hc (fun φ hφ => burgers_integrable hu (fun p _ => bu p) hφ)
      (fun i φ hφ => ?_) hφ)
    (initial_mean (B := 1 + 1) (fun t _ x => (abs_sub _ _).trans (add_le_add (bu _) (bu₀ x))) h0)
  have hφ' : Test (O i) φ := hφ.mono inter_subset_left
  rw [pair_restrict isOpen_Upper.measurableSet (hU i) hφ']
  exact h i φ hφ'

/-! ### Two solutions for a step -/

theorem jump_weak : IsWeakSolution burgers step jumpSol := by
  refine weak_of_lines (ι := Unit) (O := fun _ => Upper) (c := 1/2) jumpSol_measurable jumpSol_abs
    step_measurable step_abs (fun _ => isOpen_Upper) (fun _ => Subset.rfl) (fun p hp => by simpa using hp)
    (fun _ φ hφ => ?_) fun t ht => ⟨Icc 0 (t/2), measurableSet_Icc, ?_, fun x hx => ?_⟩
  · have cs : Continuous fun t : ℝ => 1/2 * t := by fun_prop
    refine line (σ := 1/2) (a := 0) (b := 1) isOpen_Upper Subset.rfl (fun t ht => ht)
      (Piece.const (isOpen_leftOf (I := univ) cs.continuousOn isOpen_Upper fun _ _ => trivial)
        leftOf_subset fun p hp => ?_)
      (Piece.const (isOpen_rightOf (I := univ) cs.continuousOn isOpen_Upper fun _ _ => trivial)
        rightOf_subset fun p hp => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num [burgers]) hφ
    · have := hp.2
      exact ite_eq_left (by linarith)
    · have := hp.2
      exact ite_eq_right (by linarith)
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp only [jumpSol, step]
    rcases lt_or_ge x 0 with h | h
    · rw [ite_eq_left h, ite_eq_left (by linarith)]
    · have : t/2 < x := not_le.mp fun h' => hx ⟨h, h'⟩
      rw [ite_eq_right h.not_gt, ite_eq_right this.le.not_gt]

theorem fan_weak : IsWeakSolution burgers step fanSol := by
  have o1 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < p.2} :=
    isOpen_Upper.inter (isOpen_lt continuous_fst continuous_snd)
  have o2 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1} :=
    isOpen_Upper.inter o_pos
  refine weak_of_lines (ι := Bool) (c := 1)
    (O := fun i => if i then {p | 0 < p.2 ∧ p.1 < p.2} else {p | 0 < p.2 ∧ 0 < p.1})
    fanSol_measurable fanSol_abs step_measurable step_abs (fun i => ?_) (fun i => ?_) (fun p hp => ?_)
    (fun i φ hφ => ?_) fun t ht => ⟨Icc 0 t, measurableSet_Icc, ?_, fun x hx => ?_⟩
  · cases i <;> simpa
  · cases i <;> exact fun p hp => hp.1
  · have hp' : 0 < p.2 := hp
    refine mem_iUnion.mpr ?_
    rcases lt_or_ge p.1 p.2 with h | h
    · exact ⟨true, hp', h⟩
    · exact ⟨false, hp', hp'.trans_le h⟩
  · have cs : ∀ σ : ℝ, Continuous fun t : ℝ => σ * t := fun σ => by fun_prop
    cases i
    · -- the line `x = t`
      refine line (σ := 1) (a := 1) (b := 1) (g₁ := fan) (g₂ := fun _ => 1) o2 (fun p hp => hp.1)
        (fun t ht => ⟨ht, by simpa using ht⟩)
        (Piece.fan (isOpen_leftOf (I := univ) (cs 1).continuousOn o2 fun _ _ => trivial)
          (fun p hp => hp.1.1) fun p hp => ?_)
        (Piece.const (isOpen_rightOf (I := univ) (cs 1).continuousOn o2 fun _ _ => trivial)
          (fun p hp => hp.1.1) fun p hp => ?_)
        (fun t ht => by simp [fan, (show (0:ℝ) < t from ht).ne']) (fun _ _ => rfl) (by simp) hφ
      · have h1 := hp.1.2; have h2 := hp.2
        simp only [fanSol]
        rw [ite_eq_right h1.not_ge, ite_eq_left (by linarith)]; rfl
      · have h1 := hp.1.2; have h2 := hp.2
        simp only [fanSol]
        rw [ite_eq_right h1.not_ge, ite_eq_right (by linarith)]
    · -- the line `x = 0`
      refine line (σ := 0) (a := 0) (b := 0) (g₁ := fun _ => 0) (g₂ := fan) o1 (fun p hp => hp.1)
        (fun t ht => ⟨ht, by simpa using ht⟩)
        (Piece.const (isOpen_leftOf (I := univ) (cs 0).continuousOn o1 fun _ _ => trivial)
          (fun p hp => hp.1.1) fun p hp => ?_)
        (Piece.fan (isOpen_rightOf (I := univ) (cs 0).continuousOn o1 fun _ _ => trivial)
          (fun p hp => hp.1.1) fun p hp => ?_)
        (fun _ _ => rfl) (fun t ht => by simp [fan]) (by simp) hφ
      · have h2 := hp.2
        exact ite_eq_left (by linarith)
      · have h1 := hp.1.2; have h2 := hp.2
        simp only [fanSol]
        rw [ite_eq_right (by linarith), ite_eq_left h1.le]; rfl
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp only [fanSol, step]
    rcases lt_or_ge x 0 with h | h
    · rw [ite_eq_left h, ite_eq_left h.le]
    · have h' : t < x := not_le.mp fun h' => hx ⟨h, h'⟩
      rw [ite_eq_right h.not_gt, ite_eq_right (ht.trans h').not_ge, ite_eq_right h'.not_ge]

/-! ### Something from nothing -/

theorem zero_weak : IsWeakSolution burgers (fun _ => 0) (fun _ => 0) :=
  ⟨measurable_const, ⟨0, by simp⟩, fun φ _ => by simp [pair, burgers]⟩

theorem three_weak : IsWeakSolution burgers (fun _ => 0) three := by
  let O : Fin 3 → Set (ℝ × ℝ) := ![{p | 0 < p.2 ∧ p.1 < 0},
    {p | 0 < p.2 ∧ -(p.2/2) < p.1 ∧ p.1 < p.2/2}, {p | 0 < p.2 ∧ 0 < p.1}]
  have o0 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < 0} :=
    isOpen_Upper.inter (isOpen_lt continuous_fst continuous_const)
  have o1 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ -(p.2/2) < p.1 ∧ p.1 < p.2/2} :=
    isOpen_Upper.inter (o_low.inter o_high)
  have o2 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1} :=
    isOpen_Upper.inter o_pos
  have cs : ∀ σ : ℝ, Continuous fun t : ℝ => σ * t := fun σ => by fun_prop
  refine weak_of_lines (ι := Fin 3) (O := O) (c := 1) three_measurable three_abs measurable_const (by simp)
    (fun i => ?_) (fun i => ?_) (fun p hp => ?_) (fun i φ hφ => ?_)
    fun t ht => ⟨Icc (-(t/2)) (t/2), measurableSet_Icc, ?_, fun x hx => ?_⟩
  · fin_cases i
    exacts [o0, o1, o2]
  · fin_cases i <;> exact fun p hp => hp.1
  · have hp' : 0 < p.2 := hp
    refine mem_iUnion.mpr ?_
    rcases lt_trichotomy p.1 0 with h | h | h
    · exact ⟨0, hp', h⟩
    · exact ⟨1, hp', by rw [h]; linarith, by rw [h]; linarith⟩
    · exact ⟨2, hp', h⟩
  · have L := fun {A} (σ : ℝ) (oA : IsOpen A) =>
      isOpen_leftOf (V := A) (I := univ) (cs σ).continuousOn oA fun _ _ => trivial
    have R := fun {A} (σ : ℝ) (oA : IsOpen A) =>
      isOpen_rightOf (V := A) (I := univ) (cs σ).continuousOn oA fun _ _ => trivial
    fin_cases i
    · -- the jump from `0` to `-1`
      refine line (σ := -1/2) (a := 0) (b := -1) o0 (fun p hp => hp.1)
        (fun t ht => ⟨ht, by have : (0:ℝ) < t := ht; simp only; linarith⟩)
        (Piece.const (L _ o0) (fun p hp => hp.1.1) fun p hp => ?_)
        (Piece.const (R _ o0) (fun p hp => hp.1.1) fun p hp => ?_)
        (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num [burgers]) hφ
      · have h2 := hp.2
        exact ite_eq_left (by linarith)
      · have h1 := hp.1.2; have h2 := hp.2
        simp only [three]
        rw [ite_eq_right (by linarith), ite_eq_left h1]
    · -- the jump from `-1` to `1`
      refine line (σ := 0) (a := -1) (b := 1) o1 (fun p hp => hp.1)
        (fun t ht => ⟨ht, by have : (0:ℝ) < t := ht; simp only; constructor <;> linarith⟩)
        (Piece.const (L _ o1) (fun p hp => hp.1.1) fun p hp => ?_)
        (Piece.const (R _ o1) (fun p hp => hp.1.1) fun p hp => ?_)
        (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num [burgers]) hφ
      · have h1 := hp.1.2.1; have h2 := hp.2
        simp only [three]
        rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      · have h1 := hp.1.2; have h2 := hp.2
        simp only [three]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h1.2]
    · -- the jump from `1` to `0`
      refine line (σ := 1/2) (a := 1) (b := 0) o2 (fun p hp => hp.1)
        (fun t ht => ⟨ht, by have : (0:ℝ) < t := ht; simp only; linarith⟩)
        (Piece.const (L _ o2) (fun p hp => hp.1.1) fun p hp => ?_)
        (Piece.const (R _ o2) (fun p hp => hp.1.1) fun p hp => ?_)
        (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num [burgers]) hφ
      · have h0 := hp.1.1; have h1 := hp.1.2; have h2 := hp.2
        simp only [three]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
      · have h0 := hp.1.1; have h1 := hp.1.2; have h2 := hp.2
        simp only [three]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp only [three]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ⟨(not_le.mp h1).le, by linarith⟩ hx
    · exact absurd ⟨(not_le.mp h1).le, h3.le⟩ hx
    · rfl

/-! ### The claim is false -/

/-- Functions that differ at all points of a nonempty open set are not equal almost everywhere. -/
lemma not_ae {u v : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hU : O ⊆ Upper) (hne : O.Nonempty)
    (h : ∀ p ∈ O, u p ≠ v p) : ¬ u =ᵐ[volume.restrict Upper] v := by
  intro e
  have e' := (ae_restrict_iff' isOpen_Upper.measurableSet).mp e
  refine (hO.measure_pos volume hne).ne' (measure_mono_null (fun p hp => ?_) (ae_iff.mp e'))
  exact fun h' => h p hp (h' (hU hp))

theorem step_two : ¬ jumpSol =ᵐ[volume.restrict Upper] fanSol := by
  refine not_ae (O := {p | 0 < p.2 ∧ p.2/2 < p.1 ∧ p.1 < p.2}) (isOpen_Upper.inter
    (o_mid.inter (isOpen_lt continuous_fst continuous_snd)))
    (fun p hp => hp.1) ⟨(3/4, 1), by norm_num, by norm_num, by norm_num⟩ fun p hp => ?_
  obtain ⟨h0, h1, h2⟩ := hp
  simp only [jumpSol, fanSol]
  rw [ite_eq_right h1.le.not_gt, ite_eq_right (by linarith), ite_eq_left h2.le]
  exact ((div_lt_one h0).mpr h2).ne'

theorem zero_two : ¬ three =ᵐ[volume.restrict Upper] fun _ => 0 := by
  refine not_ae (O := {p | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < p.2/2}) (isOpen_Upper.inter
    (o_pos.inter o_high))
    (fun p hp => hp.1) ⟨(1/4, 1), by norm_num, by norm_num, by norm_num⟩ fun p hp => ?_
  obtain ⟨h0, h1, h2⟩ := hp
  simp only [three]
  rw [ite_eq_right (by linarith), ite_eq_right h1.not_gt, ite_eq_left h2]
  exact one_ne_zero

/-- ana.conservation.false-unique.witness. The claim that there is at most one weak solution up to a null set
is false, and the two pairs of solutions refute it. -/
theorem false_unique :
    (IsWeakSolution burgers step jumpSol ∧ IsWeakSolution burgers step fanSol ∧
      ¬ jumpSol =ᵐ[volume.restrict Upper] fanSol) ∧
    (IsWeakSolution burgers (fun _ => 0) (fun _ => 0) ∧ IsWeakSolution burgers (fun _ => 0) three ∧
      ¬ three =ᵐ[volume.restrict Upper] fun _ => 0) ∧
    ¬ ∀ (f u₀ : ℝ → ℝ), ContDiff ℝ 1 f → Measurable u₀ → (∃ C, ∀ x, |u₀ x| ≤ C) →
      ∀ u v, IsWeakSolution f u₀ u → IsWeakSolution f u₀ v → u =ᵐ[volume.restrict Upper] v :=
  ⟨⟨jump_weak, fan_weak, step_two⟩, ⟨zero_weak, three_weak, zero_two⟩, fun h => step_two
    (h burgers step burgers_smooth step_measurable ⟨1, step_abs⟩ _ _ jump_weak fan_weak)⟩

end
end Arche.Lessons.ConservationLaws.FalseUnique
