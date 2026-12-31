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

def Q := range ((↑) : ℚ → ℝ) ∩ Icc (0:ℝ) 1
def square := {z : ℂ | z.re ∈ Q ∧ z.im ∈ Q}

lemma square_cover (δ : ℝ) (hp : 0 < δ) :
    Covers δ square (N (δ/2) (Icc (0:ℝ) 1) ^ 2) := by
  obtain ⟨U,hU,d⟩ := covers_N (covers_of_bounded (isBounded_Icc (0:ℝ) 1)
    (show 0 < δ/2 by positivity))
  let n := N (δ/2) (Icc (0:ℝ) 1)
  let V (p : Fin n × Fin n) := {z : ℂ | z.re ∈ U p.1 ∧ z.im ∈ U p.2}
  have c : square ⊆ ⋃ p, V p := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hz.1.2)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hU hz.2.2)
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  have a (i) (x y : ℝ) (hx : x ∈ U i) (hy : y ∈ U i) : |x-y| ≤ δ/2 := by
    have h := (edist_le_ediam_of_mem hx hy).trans (d i)
    rwa [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have b (p) : ediam (V p) ≤ ENNReal.ofReal δ := by
    refine ediam_le ?_
    intro z hz w hw
    rw [edist_dist,dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [Complex.sub_re,Complex.sub_im]
    linarith [a p.1 _ _ hz.1 hw.1,a p.2 _ _ hz.2 hw.2]
  simpa [n,sq] using covers_of_index V c b

lemma square_inside : (interior (closure square)).Nonempty := by
  have sub : Ioo (0:ℝ) 1 ⊆ closure Q :=
    (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
      (closure_mono (fun x hx => ⟨hx.2,Ioo_subset_Icc_self hx.1⟩))
  let W := (Complex.re ⁻¹' Ioo 0 1) ∩ (Complex.im ⁻¹' Ioo 0 1)
  have op : IsOpen W :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have ne : W.Nonempty := ⟨⟨1/2,1/2⟩,by norm_num [W]⟩
  refine ne.mono (interior_maximal ?_ op)
  let f := fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)
  have fc : Continuous f := by
    have eq : f = fun p => (p.1:ℂ) + p.2 * Complex.I := by
      funext p; apply Complex.ext <;> simp [f]
    rw [eq]; fun_prop
  have contain : f '' (Q ×ˢ Q) ⊆ square := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp
  intro z hz
  apply closure_mono contain
  apply image_closure_subset_closure_image fc
  refine ⟨(z.re,z.im),?_,rfl⟩
  rw [closure_prod_eq]
  exact ⟨sub hz.1,sub hz.2⟩

lemma square_box : HasBox square 2 := by
  have fin (δ) (h : 0 < δ) := Exists.intro _ (square_cover δ h)
  have ne : square.Nonempty := by
    have z : (0:ℝ) ∈ Q := ⟨⟨0,by simp⟩,by simp⟩
    exact ⟨0,z,z⟩
  apply sandwich
  · have lower := dim_le_lower (E := closure square) fun δ hd => by
      obtain ⟨n,hn⟩ := fin δ hd
      obtain ⟨U,hU,d⟩ := hn
      refine ⟨n,fun i => closure (U i),?_,fun i => (ediam_closure _).trans_le (d i)⟩
      rw [← closure_iUnion_of_finite]
      exact closure_mono hU
    rw [Real.dimH_of_nonempty_interior square_inside,(box_closure square).1] at lower
    rw [Complex.finrank_real_complex,Nat.cast_ofNat,← ENNReal.ofReal_ofNat 2,
      EReal.coe_ennreal_ofReal,max_eq_left (by norm_num)] at lower
    exact lower
  · refine upper_le (K := 9) (by norm_num) ?_ (positive ne fin)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ hp hu
    have hp : 0 < δ := hp
    have hu : δ < 1 := hu
    have d := (N_interval (show 0 < δ/2 by positivity)).2
    have c : (N (δ/2) (Icc (0:ℝ) 1):ℝ) ≤ 3/δ := d.trans (by field_simp; linarith)
    have h := N_le (square_cover δ hp)
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) c 2).trans_eq ?_
    rw [Real.rpow_neg hp.le,Real.rpow_two]
    ring

theorem box_dimensions :
    (∀ {X : Type*} [MetricSpace X] (E : Finset X), E.card = 10 → HasBox (E : Set X) 0) ∧
    HasBox Q 1 ∧ HasBox square 2 ∧
    HasBox cantorSet (Real.log 2 / Real.log 3) ∧
    (Real.log 2 / Real.log 3) * (Real.log 3 / Real.log 2) = 1 := by
  refine ⟨@ten,?_,square_box,cantor_box,?_⟩
  · simpa [HasBox,Q] using Box.rationals.2
  · have a := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have b := Real.log_pos (by norm_num : (1:ℝ) < 3)
    field_simp

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Boxes
end
