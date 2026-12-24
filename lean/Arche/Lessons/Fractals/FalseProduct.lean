import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Fractals.FalseProduct
noncomputable section

abbrev Bits := ℕ → Fin 2

def blocked (p i : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k % 2 = p ∧ k.factorial ≤ i ∧ i < (k+1).factorial

def allowed (p : ℕ) : Set Bits :=
  {a | ∀ i, i = 0 ∨ blocked p i → a i = 0}

def thin (p : ℕ) := Real.ofDigits '' allowed p

private lemma compact (p : ℕ) : IsCompact (thin p) := by
  have hc : IsClosed (allowed p) := by
    simp only [allowed, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  exact hc.isCompact.image Real.continuous_ofDigits

def piece (p k : ℕ) (u : Fin k.factorial → Fin 2) :=
  Real.ofDigits '' {a ∈ allowed p | ∀ i : Fin k.factorial, a i = u i}

private lemma small {p k : ℕ} (hk : 1 ≤ k) (hp : k % 2 = p)
    (u : Fin k.factorial → Fin 2) :
    ediam (piece p k u) ≤ ENNReal.ofReal ((2:ℝ)⁻¹ ^ (k+1).factorial) := by
  apply ediam_le
  rintro _ ⟨a, ⟨ha, hua⟩, rfl⟩ _ ⟨b, ⟨hb, hub⟩, rfl⟩
  rw [edist_le_ofReal (by positivity), Real.dist_eq, inv_pow]
  refine (Real.abs_ofDigits_sub_ofDigits_le (x := a) (y := b) (n := (k+1).factorial) ?_).trans (by norm_num)
  · intro i hi
    by_cases h : i < k.factorial
    · exact (hua ⟨i,h⟩).trans (hub ⟨i,h⟩).symm
    · have e : blocked p i := ⟨k,hk,hp,le_of_not_gt h,hi⟩
      exact (ha i (.inr e)).trans (hb i (.inr e)).symm

private lemma zeroDim (p : ℕ) (hp : p ≤ 1) : dimH (thin p) = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply dimH_le
  intro s hs
  by_contra! h
  have sp : 0 < (s : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp h)
  let k := fun n : ℕ => 2*n+2+p
  have kt : Tendsto (fun n => k n + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; dsimp [k]; omega) tendsto_id
  have rt := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).comp
    (tendsto_atTop_mono (fun n => Nat.self_le_factorial (k n+1)) kt)
  have rt' : Tendsto (fun n => ENNReal.ofReal ((2:ℝ)⁻¹ ^ (k n+1).factorial))
      atTop (𝓝 0) := by simpa [Function.comp_def] using ENNReal.tendsto_ofReal rt
  have cov := hausdorffMeasure_le_liminf_sum (s:ℝ) (thin p) _ rt'
    (fun n => piece p (k n))
    (Eventually.of_forall fun n => small (by dsimp [k]; omega) (by dsimp [k]; omega))
    (Eventually.of_forall fun n => by
      rintro _ ⟨a,ha,rfl⟩
      exact mem_iUnion.mpr ⟨fun i => a i, a, ⟨ha,fun _ => rfl⟩,rfl⟩)
  let q := (2:ℝ)⁻¹ ^ (s:ℝ)
  have qt : Tendsto (fun n => 2 * q ^ (k n+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := q) (by unfold q; positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) sp)).comp kt).const_mul 2
  rw [hs] at cov
  suffices (∞ : ℝ≥0∞) ≤ 0 from not_le_of_gt ENNReal.zero_lt_top this
  refine cov.trans (liminf_le_of_le (h := fun b hb => ?_))
  apply ge_of_tendsto (show Tendsto (fun n => ENNReal.ofReal (2 * q ^ (k n+1)))
      atTop (𝓝 0) by simpa using ENNReal.tendsto_ofReal qt)
  filter_upwards [hb, qt.eventually (gt_mem_nhds zero_lt_one)] with n hn hq
  refine hn.trans ((Finset.sum_le_card_nsmul _ _ _
    (fun i _ => ENNReal.rpow_le_rpow (small (k := k n) (p := p)
      (by dsimp [k]; omega) (by dsimp [k]; omega) i) sp.le)).trans ?_)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ENNReal.ofReal_rpow_of_nonneg (by positivity) sp.le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_pow_comm (by norm_num),
    Nat.factorial_succ, pow_mul, ← mul_pow]
  exact pow_le_of_le_one (by positivity) hq.le (Nat.factorial_ne_zero _)

private lemma separate (i : ℕ) (a : blocked 0 i) (b : blocked 1 i) : False := by
  obtain ⟨k,_,hk,ak,bk⟩ := a
  obtain ⟨l,_,hl,al,bl⟩ := b
  rcases lt_trichotomy k l with h|h|h
  · exact bk.not_ge ((Nat.factorial_le h).trans al)
  · omega
  · exact bl.not_ge ((Nat.factorial_le h).trans ak)

def add (z : ℝ × ℝ) := z.1 + z.2

private lemma fills : Icc (0:ℝ) (1/2) ⊆ add '' (thin 0 ×ˢ thin 1) := by
  classical
  intro x hx
  obtain ⟨d,_,hd⟩ := Real.ofDigits_SurjOn (b := 2) (by decide)
    (show 2*x ∈ Icc 0 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let t : Bits := fun i => Nat.casesOn i 0 d
  have ht : Real.ofDigits t = x := by
    rw [Real.ofDigits_eq_sum_add_ofDigits t 1]
    change _ + _ * Real.ofDigits d = x
    rw [hd]
    norm_num [Real.ofDigitsTerm,t]
    ring
  let a : Bits := fun i => if blocked 0 i then 0 else t i
  let b : Bits := fun i => if blocked 0 i then t i else 0
  have ha : a ∈ allowed 0 := by
    rintro i (rfl|hi)
    · simp [a,t]
    · simp [a,hi]
  have hb : b ∈ allowed 1 := by
    rintro i (rfl|hi)
    · simp [b,t]
    · exact ite_eq_right (show ¬ blocked 0 i from fun h => separate i h hi)
  refine ⟨(Real.ofDigits a,Real.ofDigits b), ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩, ?_⟩
  change Real.ofDigits a + Real.ofDigits b = x
  rw [← ht, Real.ofDigits, Real.ofDigits, Real.ofDigits,
    ← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm]
  exact tsum_congr fun i => by by_cases h : blocked 0 i <;> simp [Real.ofDigitsTerm,a,b,h]

/-- The product as a set of the Euclidean plane. -/
def plane (A B : Set ℝ) : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (A ×ˢ B)

private lemma large : 1 ≤ dimH (thin 0 ×ˢ thin 1) := by
  have lip : LipschitzWith 2 add := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (dist_add_add_le x.1 x.2 y.1 y.2).trans ?_
    simp only [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have interval : dimH (Icc (0:ℝ) (1/2)) = 1 := by
    simpa using Real.dimH_of_nonempty_interior (s := Icc (0:ℝ) (1/2))
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr (by norm_num))
  exact interval.ge.trans ((dimH_mono fills).trans (lip.dimH_image_le _))

/-- ana.fractals.false-product.witness. Complementary factorial blocks, in the Euclidean plane. -/
theorem witness :
    IsCompact (thin 0) ∧ IsCompact (thin 1) ∧ dimH (thin 0) = 0 ∧ dimH (thin 1) = 0 ∧
    1 ≤ dimH (plane (thin 0) (thin 1)) ∧
    ¬ ∀ A B : Set ℝ, IsCompact A → IsCompact B → dimH (plane A B) = dimH A + dimH B := by
  have z0 := zeroDim 0 (by decide)
  have z1 := zeroDim 1 (by decide)
  have big : 1 ≤ dimH (plane (thin 0) (thin 1)) := by
    have h := (WithLp.prod_lipschitzWith_ofLp 2 ℝ ℝ).dimH_image_le (plane (thin 0) (thin 1))
    rw [plane, image_preimage_eq _ (WithLp.ofLp_surjective 2)] at h
    exact large.trans h
  refine ⟨compact _, compact _, z0, z1, big, fun h => ?_⟩
  rw [h _ _ (compact 0) (compact 1), z0, z1, add_zero] at big
  exact not_lt_of_ge big one_pos

end
end Arche.Lessons.Fractals.FalseProduct
