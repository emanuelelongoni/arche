import Arche.Lessons.Fractals.Box
import Arche.Lessons.Fractals.Cantor

open Set Metric Filter
open scoped Topology ENNReal NNReal
open Arche.Lessons.Fractals Box Words
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Boxes

theorem compare_dimensions (E : Set ℝ) (hb : Bornology.IsBounded E)
    (_hne : E.Nonempty) (l : lowerBox E = ((1/3:ℝ) : EReal))
    (_u : upperBox E = ((1/3:ℝ) : EReal)) : dimH E ≠ ENNReal.ofReal (1/2) := by
  intro eq
  have h := dim_le_lower (fun _ hd => covers_of_bounded hb hd)
  rw [l,eq,EReal.coe_ennreal_ofReal,EReal.coe_le_coe_iff] at h
  norm_num at h

def HasBox {X : Type*} [MetricSpace X] (E : Set X) (d : ℝ) : Prop :=
  lowerBox E = (d:EReal) ∧ upperBox E = (d:EReal)

lemma positive {X : Type*} [MetricSpace X] {E : Set X} (hne : E.Nonempty)
    (fin : ∀ δ, 0 < δ → ∃ n, Covers δ E n) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < N δ E := by
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨U,cov,_⟩ := covers_N (fin δ hd)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,_⟩ := mem_iUnion.mp (cov hx)
  exact lt_of_le_of_lt (Nat.zero_le _) i.isLt

lemma sandwich {X : Type*} [MetricSpace X] {E : Set X} {d : ℝ}
    (a : (d:EReal) ≤ lowerBox E) (b : upperBox E ≤ d) : HasBox E d :=
  ⟨le_antisymm ((lower_le_upper _).trans b) a,le_antisymm b (a.trans (lower_le_upper _))⟩

lemma ten {X : Type*} [MetricSpace X] (E : Finset X) (h : E.card = 10) :
    HasBox (E : Set X) 0 := by
  have cover (δ : ℝ) : Covers δ (E : Set X) 10 := by
    rw [← h,← Fintype.card_coe]
    refine covers_of_index (fun i : E => ({i.val} : Set X)) ?_ (by simp)
    exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩
  have ne : (E : Set X).Nonempty := Finset.card_pos.mp (by omega)
  refine sandwich (by simpa [lowerBox] using le_liminf_of_le (h := ratio_nonneg (E : Set X)))
    (upper_le (K := 10) (by norm_num) ?_ (positive ne (fun δ _ => ⟨_,cover δ⟩)))
  exact Eventually.of_forall fun δ => by simpa using (show (N δ (E : Set X) : ℝ) ≤ 10 by
    exact_mod_cast N_le (cover δ))

open Cantor

lemma cantor_bound (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1) :
    (N δ cantorSet : ℝ) ≤ 2 * δ ^ (-(s:ℝ)) := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_inv_iff₀).mpr ⟨hd,hu⟩)
    (by norm_num : (1:ℝ) < 3)
  let U (w : words Bool (n+1)) := point '' {a | pre a (n+1) = w.val}
  have cov : cantorSet ⊆ ⋃ i, U i := by
    rw [← range_point]
    rintro _ ⟨a,rfl⟩
    exact mem_iUnion.mpr ⟨⟨_,mem_words.mpr (length_pre a (n+1))⟩,a,rfl,rfl⟩
  have small (i) : ediam (U i) ≤ ENNReal.ofReal δ := by
    refine ediam_le ?_
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [edist_dist,Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have eq : pre a (n+1) = pre b (n+1) := ha.trans hb.symm
    exact (near eq).trans (by simpa using (one_div_le_one_div_of_le (by positivity) hn'.le))
  have b := N_le (covers_of_index U cov small)
  rw [Fintype.card_coe,card_words,Fintype.card_bool] at b
  refine le_trans (show (N δ cantorSet : ℝ) ≤ 2^(n+1) by exact_mod_cast b) ?_
  have t := Real.rpow_le_rpow (by positivity) hn s_pos.le
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),Real.rpow_mul (by norm_num),
    three_rpow,Real.rpow_natCast,Real.inv_rpow hd.le] at t
  rw [Real.rpow_neg hd.le,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left t (by norm_num)

lemma cantor_box : HasBox cantorSet (Real.log 2 / Real.log 3) := by
  have fin (δ) (hd : 0 < δ) := covers_of_bounded isCompact_cantorSet.isBounded hd
  have ne : cantorSet.Nonempty := by rw [← range_point]; exact range_nonempty _
  apply sandwich
  · have h := dim_le_lower fin
    rw [Cantor.cantor.2.2,EReal.coe_ennreal_ofReal,max_eq_left (by positivity)] at h
    exact h
  · refine upper_le (K := 2) (by norm_num) ?_ (positive ne fin)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ hp hu
    exact cantor_bound δ hp (le_of_lt hu)

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Boxes
end
