import Arche.Lessons.ModularForms.Poisson

namespace Arche.Lessons.Astra.AnaTransform1.Period
open MeasureTheory Matrix Complex UnitAddTorus Set
open Arche.Lessons.ModularForms Arche.Lessons.ModularForms.Poisson
open scoped Real
noncomputable section

variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Z (n : ℕ) := Fin n → ℤ

def Dominated (g : V n → ℂ) : Prop :=
  ∀ R : ℝ, ∃ M : Z n → ℝ, Summable M ∧ ∀ m s, ‖s‖ ≤ R → ‖g (s + r m)‖ ≤ M m

def total (g : V n → ℂ) (s : V n) := ∑' m : Z n, g (s + r m)

def periodize (g : V n → ℂ) (t : UnitAddTorus (Fin n)) :=
  total g (Function.surjInv projOpen.surjective t)

/-- Descend through the same quotient as ModularForms.Poisson.H_proj. -/
lemma liftTotal (g : V n → ℂ) (s : V n) : periodize g (proj s) = total g s := by
  let u := Function.surjInv projOpen.surjective (proj s)
  have e : proj u = proj s := Function.surjInv_eq projOpen.surjective _
  have d (i) : ∃ k : ℤ, u i = s i + k := by
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem).mp (congrFun e i))
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using d
  change total g u = _
  rw [show u = s + r k from funext hk]
  unfold total
  rw [← (Equiv.addLeft k).tsum_eq (fun m => g (s + r m))]
  refine tsum_congr fun m => congrArg g ?_
  ext i
  simp [r, add_assoc]

variable {g : V n → ℂ}

lemma cont (hg : Continuous g) (hd : Dominated g) : Continuous (periodize g) := by
  rw [projOpen.isQuotientMap.continuous_iff]
  simp only [Function.comp_def, liftTotal]
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨M,hM,b⟩ := hd (‖s‖+1)
  have o : IsOpen {x : V n | ‖x‖ < ‖s‖ + 1} := isOpen_lt continuous_norm continuous_const
  exact (continuousOn_tsum (fun m => (hg.comp (continuous_id.add_const (r m))).continuousOn)
    hM fun m x hx => b m x (le_of_lt hx)).continuousAt (o.mem_nhds (by simp))

lemma absSum (hd : Dominated g) (s : V n) : Summable fun m : Z n => ‖g (s + r m)‖ := by
  obtain ⟨M,hM,b⟩ := hd ‖s‖
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => b m s le_rfl) hM

lemma normCube (s : V n) (hs : s ∈ cube 0) : ‖s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have hi := hs i
  simp at hi
  rw [Real.norm_of_nonneg hi.1.le]
  exact hi.2

lemma onCube (hg : Continuous g) (m : Z n) : IntegrableOn g (cube m) := by
  refine (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi (fun i => isCompact_Icc (a := (m i : ℝ)) (b := m i + 1)))).mono_set ?_
  exact fun s hs i _ => ⟨(hs i).1.le, (hs i).2⟩

lemma integrate (hg : Continuous g) (hd : Dominated g) :
    Integrable g ∧ (∫ s in cube (0 : Z n), total g s) = ∫ s, g s := by
  obtain ⟨M,hM,b⟩ := hd 1
  have fin : volume (cube (0 : Z n)) ≠ ⊤ := by
    intro q
    have := cube_vol (n := n)
    simp [Measure.real, q] at this
  have pre (m : Z n) : (fun s => s + r m) ⁻¹' cube m = cube 0 := by
    ext s
    simp [cube]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨a,b'⟩ <;> constructor <;> linarith
  have im (m : Z n) : IntegrableOn (fun s => g (s + r m)) (cube 0) :=
    onCube (hg.comp (continuous_id.add_const (r m))) 0
  have sm : Summable fun m : Z n => ∫ s in cube (0 : Z n), ‖g (s + r m)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) hM
    refine (setIntegral_mono_on (im m).norm (integrableOn_const fin) (cube_meas 0)
      (fun s hs => b m s (normCube s hs))).trans ?_
    rw [setIntegral_const, cube_vol, one_smul]
  have all : Integrable g := by
    have u : (⋃ m : Z n, cube m) = univ := by
      ext s
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨_, (cube_iff _ s).mpr rfl⟩
    rw [← integrableOn_univ, ← u]
    apply integrableOn_iUnion_of_summable_integral_norm (onCube hg)
    refine sm.congr fun m => ?_
    have e := (measurePreserving_add_right (volume : Measure (V n)) (r m)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun s => ‖g s‖) (cube m)
    rw [pre] at e
    exact e
  exact ⟨all, (integral_tsum_of_summable_integral_norm im sm).symm.trans (tiles _ all)⟩

lemma coeff (hg : Continuous g) (hd : Dominated g) (k : Z n) :
    mFourierCoeff (periodize g) k =
    ∫ s, cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) * g s := by
  let w (s : V n) := cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) * g s
  have hw : Continuous w := by unfold w; fun_prop
  have dw : Dominated w := by
    intro R
    obtain ⟨M,hM,b⟩ := hd R
    exact ⟨M,hM,fun m s hs => by simpa only [w, norm_mul, char_norm, one_mul] using b m s hs⟩
  have dom : {x : V n | ∀ i, x i ∈ Ioc ((0 : V n) i) ((0 : V n) i + 1)} =
      cube 0 := by ext; simp [cube]
  rw [mFourierCoeff_eq_integral _ _ 0, dom, ← (integrate hw dw).2]
  change ∫ s in cube 0, mFourier (-k) (proj s) • periodize g (proj s) = _
  apply setIntegral_congr_fun (cube_meas _)
  intro s _
  simp only [liftTotal, char, total, smul_eq_mul, ← tsum_mul_left, w, char_shift]

end
end Arche.Lessons.Astra.AnaTransform1.Period

