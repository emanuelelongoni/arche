import Mathlib
import Arche.Lessons.Packing.Density
import Arche.Lessons.Packing.FalseLattice

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped LinearAlgebra.Projectivization
namespace Arche.Lessons.Packing.MinkowskiHlawka
open Density
variable {n p : ℕ}

abbrev std (n : ℕ) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
abbrev Z (n : ℕ) := Submodule.span ℤ (range (std n))
abbrev b (n : ℕ) : Module.Basis (Fin n) ℤ (Z n) := (std n).restrictScalars ℤ

lemma stdVol (n : ℕ) : ZLattice.covolume (Z n) = 1 := by
  rw [ZLattice.covolume_eq_det_mul_measureReal (Z n) volume (b n) (std n),
    show Subtype.val ∘ ⇑(b n) = ⇑(std n) from funext fun i => (std n).restrictScalars_apply ℤ i,
    Module.Basis.det_self,abs_one,one_mul, measureReal_def,
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (std n) volume)]
  simp [std, OrthonormalBasis.volume_parallelepiped]

def red (p n : ℕ) : Z n →ₗ[ℤ] (Fin n → ZMod p) where
  toFun x i := ((b n).equivFun x i : ZMod p)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp [zsmul_eq_mul]

lemma surj (p n : ℕ) : Function.Surjective (red p n) := by
  intro y
  choose z hz using fun i => ZMod.intCast_surjective (y i)
  refine ⟨(b n).equivFun.symm z,?_⟩
  ext i
  change ((b n).equivFun ((b n).equivFun.symm z) i : ZMod p) = _
  rw [LinearEquiv.apply_symm_apply,hz]

variable [Fact p.Prime]
abbrev Line (p n : ℕ) [Fact p.Prime] := ℙ (ZMod p) (Fin n → ZMod p)
def lat (l : Line p n) : Submodule ℤ (Space n) :=
  ((l.submodule.restrictScalars ℤ).comap (red p n)).map (Z n).subtype

lemma sub (l : Line p n) : lat l ≤ Z n := Submodule.map_subtype_le _ _

lemma belongs (l : Line p n) (x : Z n) : x.val ∈ lat l ↔ red p n x ∈ l.submodule := by
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [← show y = x from Subtype.ext he]
  · exact fun h => ⟨x,h,rfl⟩

instance disc (l : Line p n) : DiscreteTopology (lat l) :=
  isDiscrete_iff_discreteTopology.mp <| (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology (Z n))).mono
    (show (lat l : Set (Space n)) ⊆ Z n from sub l)

instance full (l : Line p n) : IsZLattice ℝ (lat l) := by
  constructor
  apply top_unique
  rw [← (std n).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : (p:ℝ) • std n i ∈ lat l := by
    rw [← (std n).restrictScalars_apply ℤ i]
    change (p:ℝ) • (b n i).val ∈ lat l
    rw [Nat.cast_smul_eq_nsmul]
    change (p • b n i).val ∈ lat l
    rw [belongs,map_nsmul,show p • red p n (b n i) = 0 by ext; simp [nsmul_eq_mul]]
    exact l.submodule.zero_mem
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simpa [inv_smul_smul₀ hp] using
    (Submodule.span ℝ (lat l : Set (Space n))).smul_mem (p:ℝ)⁻¹ (Submodule.subset_span h)

lemma index (l : Line p n) (hn : 1 ≤ n) : ZLattice.covolume (lat l) = (p:ℝ)^(n-1) := by
  have hi := ZLattice.covolume_div_covolume_eq_relIndex' _ _ (sub l)
  rw [stdVol,div_one] at hi
  let H := l.submodule.toAddSubgroup
  have he : (lat l).toAddSubgroup.relIndex (Z n).toAddSubgroup =
      (H.comap (red p n).toAddMonoidHom).index := by
    unfold AddSubgroup.relIndex
    congr 1
    ext x
    exact belongs l x
  rw [he,H.index_comap_of_surjective (surj p n)] at hi
  have hc : Nat.card H = p := by
    change Nat.card l.submodule = _
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), l.finrank_submodule,
      Nat.card_eq_fintype_card,ZMod.card,pow_one]
  have h := H.index_mul_card
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin] at h
  have eq : H.index = p^(n-1) := by
    apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
    rw [h,← pow_succ,Nat.sub_add_cancel hn]
  rw [hi,eq,Nat.cast_pow]

lemma enough (hn : 1 ≤ n) : p^(n-1) ≤ Nat.card (Line p n) := by
  rw [Projectivization.card_of_finrank _ _ (show Module.finrank (ZMod p)
    (Fin n → ZMod p) = n by simp),Nat.card_eq_fintype_card,ZMod.card]
  exact Finset.single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

lemma coord (x : Z n) (i : Fin n) : ((b n).equivFun x i : ℝ) = x.val i := by
  simpa [std,b] using! (std n).restrictScalars_repr_apply ℤ x i

lemma residue (x : Z n) (hx : x.val ≠ 0) (hr : ‖x.val‖ < p) : red p n x ≠ 0 := by
  intro he
  apply hx
  ext i
  have hz : ((b n).equivFun x i : ZMod p) = 0 := congrFun he i
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hi := (PiLp.norm_apply_le x.val i).trans_lt hr
  rw [Real.norm_eq_abs,← coord] at hi
  have hb : |(b n).equivFun x i| < (p:ℤ) := by exact_mod_cast hi
  have : (b n).equivFun x i = 0 := by
    by_contra hn
    exact (not_le.mpr hb) (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd))
  rw [← coord,this]
  simp

lemma uniqueLine (x : Z n) (hx : red p n x ≠ 0) (l : Line p n) (h : x.val ∈ lat l) :
    Projectivization.mk _ _ hx = l := by
  apply Projectivization.submodule_injective
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Projectivization.submodule_mk]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((belongs l x).mp h)
  · rw [Projectivization.finrank_submodule,Projectivization.finrank_submodule]

lemma misses (hn : 1 ≤ n) {R : ℝ} (hr : R < p)
    (hc : (cut (Z n : Set (Space n)) R).ncard < 2*p^(n-1)) :
    ∃ l : Line p n, ∀ x ∈ lat l, x ≠ 0 → R < ‖x‖ := by
  by_contra! h
  choose x hmem hne hnorm using h
  let f (z : Bool × Line p n) := if z.1 then x z.2 else -x z.2
  have hf (z) : f z ∈ lat z.2 ∧ f z ≠ 0 ∧ ‖f z‖ ≤ R := by
    rcases z with ⟨_|_,l⟩ <;> simp [f,hmem,hne,hnorm]
  let g : Bool × Line p n → cut (Z n : Set (Space n)) R := fun z =>
    ⟨f z,sub _ (hf z).1,by simpa using (hf z).2.2⟩
  have inj : Function.Injective g := by
    rintro ⟨i,l⟩ ⟨j,m⟩ he
    have e : f (i,l) = f (j,m) := congrArg Subtype.val he
    let y : Z n := ⟨f (i,l),sub l (hf (i,l)).1⟩
    have hy := residue (p := p) y (hf (i,l)).2.1 ((hf (i,l)).2.2.trans_lt hr)
    have hl := uniqueLine y hy l (hf (i,l)).1
    have hm := uniqueLine y hy m (by change f (i,l) ∈ lat m; rw [e]; exact (hf (j,m)).1)
    have := hl.symm.trans hm
    clear hm
    subst m
    cases i <;> cases j <;> simp [f] at e ⊢
    all_goals
      apply hne l
      ext k
      have hh := congrArg (fun u : Space n => u k) e
      simp only [PiLp.neg_apply,PiLp.zero_apply] at hh ⊢
      linarith
  have hc' : IsClosed (Z n : Set (Space n)) :=
    (show IsClosed ((Z n).toAddSubgroup : Set (Space n)) from AddSubgroup.isClosed_of_discreteTopology)
  have hf' : (cut (Z n : Set (Space n)) R).Finite :=
    ((isCompact_closedBall _ _).inter_left hc').finite
      ((isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology (Z n))).mono inter_subset_left)
  let := hf'.fintype
  have H := Nat.card_le_card_of_injective g inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_coe_set_eq] at H
  exact hc.not_ge ((Nat.mul_le_mul_left 2 (enough (p := p) hn)).trans H)

def scale (L : Submodule ℤ (Space n)) (r : ℝ) (hr : 0 < r) :=
  ZLattice.comap ℝ L (LinearEquiv.smulOfNeZero ℝ (Space n) r hr.ne').toContinuousLinearEquiv.toLinearMap

variable (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]

instance scaleDisc (r : ℝ) (hr : 0 < r) : DiscreteTopology (scale L r hr) := by
  unfold scale
  infer_instance

instance scaleFull (r : ℝ) (hr : 0 < r) : IsZLattice ℝ (scale L r hr) := by
  unfold scale
  infer_instance

lemma scaleVol (r : ℝ) (hr : 0 < r) :
    ZLattice.covolume (scale L r hr) = ZLattice.covolume L / r^n := by
  let := ZLattice.module_free ℝ L
  let := ZLattice.module_finite ℝ L
  let b₁ := Module.Free.chooseBasis ℤ L
  let b₀ := b₁.ofZLatticeBasis ℝ
  let e := LinearEquiv.smulOfNeZero ℝ (Space n) r hr.ne'
  let b₂ : Module.Basis _ ℤ (scale L r hr) := b₁.ofZLatticeComap ℝ L e
  have he : Subtype.val ∘ ⇑b₂ = fun i => r⁻¹ • (Subtype.val ∘ ⇑b₁) i :=
    funext fun i => b₁.ofZLatticeComap_apply ℝ L e i
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume b₂ b₀,
    ZLattice.covolume_eq_det_mul_measureReal L volume b₁ b₀,he,
    b₀.det.map_smul_univ (fun _ => r⁻¹) (Subtype.val ∘ ⇑b₁)]
  simp only [Finset.prod_const, Finset.card_univ, ← Module.finrank_eq_card_chooseBasisIndex,
    ZLattice.rank ℝ L, finrank_euclideanSpace, Fintype.card_fin,smul_eq_mul,abs_mul,abs_pow,
    abs_inv,abs_of_pos hr]
  ring

lemma asymptotic [NeZero n] :
    Tendsto (ratio (L : Set (Space n))) atTop (𝓝 (V n / ZLattice.covolume L)) := by
  have hc : IsClosed (L : Set (Space n)) :=
    (show IsClosed (L.toAddSubgroup : Set (Space n)) from AddSubgroup.isClosed_of_discreteTopology)
  have hf (R) : (cut (L : Set (Space n)) R).Finite :=
    ((isCompact_closedBall _ _).inter_left hc).finite
      ((isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L)).mono inter_subset_left)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (FalseLattice.shifted L 0) (FalseLattice.shifted L 1)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    apply div_le_div_of_nonneg_right _ (pow_nonneg hR _)
    apply Nat.cast_le.mpr
    exact ncard_le_ncard (inter_subset_inter (Subset.rfl) (closedBall_subset_closedBall
      (by simpa using Nat.floor_le hR))) (hf _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    apply div_le_div_of_nonneg_right _ (pow_nonneg hR _)
    apply Nat.cast_le.mpr
    exact ncard_le_ncard (inter_subset_inter (Subset.rfl) (closedBall_subset_closedBall
      (by linarith [Nat.lt_floor_add_one (R+1)]))) (hf _)

def existsFree (n : ℕ) (r : ℝ) : Prop :=
  ∃ (M : Submodule ℤ (Space n)) (_d : DiscreteTopology M) (_l : IsZLattice ℝ M),
    ZLattice.covolume M = 1 ∧ ∀ x ∈ M, x ≠ 0 → r < ‖x‖

lemma avoid (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hv : V n * r^n < 2) : existsFree n r := by
  let : NeZero n := ⟨by omega⟩
  let t (j : ℕ) := ((j:ℝ)^(n-1))^((n:ℝ)⁻¹)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (n:ℝ)⁻¹)).comp
      ((tendsto_pow_atTop (by omega : n-1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have ta := ((asymptotic (Z n)).comp (ht.atTop_mul_const hr)).mul_const (r^n)
  rw [stdVol,div_one] at ta
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ta.eventually (gt_mem_nhds hv)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r^n))))
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes N
  let : Fact p.Prime := ⟨hpr⟩
  have pos : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have tp : 0 < t p := by unfold t; positivity
  have eq : t p ^ n = (p:ℝ)^(n-1) := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  obtain ⟨hc,hh⟩ := hN p hp
  have lt : t p * r < p := by
    apply (pow_lt_pow_iff_left₀ (by positivity) pos.le (by omega : n ≠ 0)).mp
    rw [mul_pow,eq]
    exact (mul_lt_mul_of_pos_left hh (pow_pos pos (n-1))).trans_eq
      (by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)])
  have hcard : (cut (Z n : Set (Space n)) (t p*r)).ncard < 2*p^(n-1) := by
    change ratio (Z n : Set (Space n)) (t p*r) * r^n < 2 at hc
    rw [ratio,mul_pow,eq] at hc
    field_simp at hc
    rw [mul_comm 2]
    exact_mod_cast hc
  obtain ⟨l,hl⟩ := misses (by omega : 1 ≤ n) lt hcard
  refine ⟨scale (lat l) _ tp,inferInstance,inferInstance,?_,?_⟩
  · rw [scaleVol,index l (by omega),eq,div_self (by positivity)]
  intro x hx hn
  change t p • x ∈ lat l at hx
  have h := hl _ hx (smul_ne_zero tp.ne' hn)
  rw [norm_smul,Real.norm_of_nonneg tp.le] at h
  exact lt_of_mul_lt_mul_left h tp.le

/-- geo.packing.minkowski-hlawka.proof. Avoid the entire closed ball, including its boundary. -/
theorem minkowski (hn : 2 ≤ n) (r : ℝ) (hr : 0 ≤ r)
    (hv : volume.real (closedBall (0 : Space n) r) < 2) : existsFree n r := by
  rw [vol _ hr,mul_comm] at hv
  rcases hr.eq_or_lt with he|hp
  · subst r
    exact ⟨Z n,inferInstance,inferInstance,stdVol n,fun _ _ h => norm_pos_iff.mpr h⟩
  exact avoid hn hp hv

/-- geo.packing.minkowski-hlawka.proof. Density consequence for every real target. -/
theorem good (hn : 2 ≤ n) (η : ℝ) (hη : η < 2 / (2:ℝ)^n) :
    ∃ (M : Submodule ℤ (Space n)) (_d : DiscreteTopology M) (_l : IsZLattice ℝ M),
      Packing (M : Set (Space n)) ∧ η < upperDensity (M : Set (Space n)) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hη (by positivity : 0 < 2 / (2:ℝ)^n))
  obtain ⟨hu₁,hu₂⟩ := max_lt_iff.mp hu
  have hp := V_pos (n := n)
  let r := (u * 2^n / V n)^((n:ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have he : r^n = u * 2^n / V n := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  obtain ⟨M,hd,hl,hc,h⟩ := avoid hn hr (by
    rw [he,mul_div_cancel₀ _ hp.ne']
    exact (lt_div_iff₀ (by positivity)).mp hu')
  have ht : 0 < r/2 := by positivity
  refine ⟨scale M _ ht,inferInstance,inferInstance,?_,?_⟩
  · intro x hx y hy hne
    have hm : (r/2) • (x-y) ∈ M := by rw [smul_sub]; exact M.sub_mem hx hy
    have hb := h _ hm (smul_ne_zero ht.ne' (sub_ne_zero.mpr hne))
    rw [norm_smul,Real.norm_of_nonneg ht.le,← dist_eq_norm] at hb
    nlinarith
  · rw [upperDensity,(asymptotic _).limsup_eq,scaleVol,hc,div_pow,he]
    convert hu₁ using 1
    field_simp

/-- geo.packing.minkowski-hlawka.proof. Both the ball and density conclusions. -/
theorem minkowskiHlawka (n : ℕ) (hn : 2 ≤ n) :
    (∀ r : ℝ, 0 ≤ r → volume.real (closedBall (0 : Space n) r) < 2 → existsFree n r) ∧
    (∀ η : ℝ, η < 2 / (2:ℝ)^n →
      ∃ (M : Submodule ℤ (Space n)) (_d : DiscreteTopology M) (_l : IsZLattice ℝ M),
        Packing (M : Set (Space n)) ∧ η < upperDensity (M : Set (Space n))) :=
  ⟨minkowski hn,good hn⟩

end Arche.Lessons.Packing.MinkowskiHlawka
