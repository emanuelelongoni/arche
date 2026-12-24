import Arche.Lessons.VectorFields.Squares
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix
namespace Arche.Lessons.VectorFields.Charts
open Squares

/-- The determinant of two vectors in the plane. -/
def det2 (a b : P) : ℝ := a.1*b.2-a.2*b.1

lemma det_eq (L : P →L[ℝ] P) : L.det = det2 (L (1,0)) (L (0,1)) := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,det2]
  ring

lemma det_fderiv (h : P → P) (p : P) : (fderiv ℝ h p).det = det2 (ds h p) (dt h p) := det_eq _

/-- The open disc of radius `η`. -/
def disc (c : P) (η : ℝ) : Set P := {q | (q.1-c.1)^2+(q.2-c.2)^2 < η^2}

lemma disc_open (c : P) (η : ℝ) : IsOpen (disc c η) :=
  isOpen_lt (by fun_prop) continuous_const

lemma disc_small (c : P) {W : Set P} (hW : W ∈ 𝓝 c) :
    ∃ r > 0, ∀ η, 0 < η → η ≤ r → disc c η ⊆ W := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r,hr,fun η h0 h1 q hq => h ?_⟩
  replace hq : (q.1-c.1)^2+(q.2-c.2)^2 < η^2 := hq
  have a : |q.1-c.1| < η := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.2-c.2)]) h0.le
  have b : |q.2-c.2| < η := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.1-c.1)]) h0.le
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact (max_lt a b).trans_le h1

/-- `U` is a neighbourhood of `p` that `h` maps bijectively to the disc of radius `η`, and
the sign of the determinant is constant on `U`. -/
structure Chart (h : P → P) (p : P) (η : ℝ) (U : Set P) : Prop where
  isOpen : IsOpen U
  mem : p ∈ U
  inj : InjOn h U
  image : h '' U = disc (h p) η
  diff : ∀ q ∈ U, DifferentiableAt ℝ h q
  sign : ∀ q ∈ U, SignType.sign (det2 (ds h q) (dt h q)) = SignType.sign (det2 (ds h p) (dt h p))

/-- The inverse function theorem, with discs of all small radii. -/
lemma chart {h : P → P} {p : P} (hd : ContDiffAt ℝ 1 h p) (hj : det2 (ds h p) (dt h p) ≠ 0)
    {N : Set P} (hN : N ∈ 𝓝 p) :
    ∃ r > 0, ∀ η, 0 < η → η ≤ r → ∃ U ⊆ N, Chart h p η U := by
  have hj' : (fderiv ℝ h p).det ≠ 0 := by rwa [det_fderiv]
  let L := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hj'
  have hL : HasFDerivAt h (L : P →L[ℝ] P) p := by
    simpa [L] using (hd.differentiableAt (by simp)).hasFDerivAt
  let φ := hd.toOpenPartialHomeomorph h hL (by simp)
  have hφ : (φ : P → P) = h := hd.toOpenPartialHomeomorph_coe hL (by simp)
  have hp : p ∈ φ.source := hd.mem_toOpenPartialHomeomorph_source hL (by simp)
  have c1 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 h q := hd.eventually (by simp)
  have cd : ContinuousAt (fun q => det2 (ds h q) (dt h q)) p := by
    have := (hd.fderiv_right (m := 0) (by simp)).continuousAt
    unfold det2 ds dt
    fun_prop
  have sg : ∀ᶠ q in 𝓝 p, SignType.sign (det2 (ds h q) (dt h q)) =
      SignType.sign (det2 (ds h p) (dt h p)) := by
    rcases lt_or_gt_of_ne hj with h0 | h0
    · filter_upwards [cd.eventually_lt continuousAt_const h0] with q hq
      rw [sign_neg hq,sign_neg h0]
    · filter_upwards [continuousAt_const.eventually_lt cd h0] with q hq
      rw [sign_pos hq,sign_pos h0]
  obtain ⟨O,hO,oo,op⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hN (φ.open_source.mem_nhds hp)) (c1.and sg))
  have oi : IsOpen (h '' O) := by
    rw [← hφ]
    exact φ.isOpen_image_of_subset_source oo fun q hq => (hO hq).1.2
  obtain ⟨r,hr,hs⟩ := disc_small (h p) (oi.mem_nhds (mem_image_of_mem h op))
  have ch : ContinuousOn h O := fun q hq => (hO hq).2.1.continuousAt.continuousWithinAt
  refine ⟨r,hr,fun η h0 h1 => ⟨O ∩ h ⁻¹' disc (h p) η,fun q hq => (hO hq.1).1.1,
    ch.isOpen_inter_preimage oo (disc_open _ _),⟨op,by simp [disc,h0.ne',sq_pos_iff]⟩,?_,?_,
    fun q hq => (hO hq.1).2.1.differentiableAt (by simp),fun q hq => (hO hq.1).2.2⟩⟩
  · intro x hx y hy e
    exact φ.injOn (hO hx.1).1.2 (hO hy.1).1.2 (by rw [hφ]; exact e)
  · rw [image_inter_preimage]
    exact inter_eq_right.mpr (hs η h0 h1)

/-- Disjoint charts of a common radius around finitely many points. -/
lemma charts {h : P → P} {S : Set P} (fin : S.Finite)
    (hd : ∀ p ∈ S, ContDiffAt ℝ 1 h p) (hj : ∀ p ∈ S, det2 (ds h p) (dt h p) ≠ 0)
    {N : P → Set P} (hN : ∀ p ∈ S, N p ∈ 𝓝 p) :
    ∃ r > 0, ∀ η, 0 < η → η ≤ r → ∃ U : P → Set P, S.PairwiseDisjoint U ∧
      ∀ p ∈ S, U p ⊆ N p ∧ Chart h p η (U p) := by
  obtain ⟨D,hD,dis⟩ := fin.t2_separation
  have ex (p : P) : ∃ r > 0, p ∈ S → ∀ η, 0 < η → η ≤ r → ∃ U ⊆ N p ∩ D p, Chart h p η U := by
    by_cases hp : p ∈ S
    · obtain ⟨r,hr,k⟩ := chart (hd p hp) (hj p hp)
        (inter_mem (hN p hp) ((hD p).2.mem_nhds (hD p).1))
      exact ⟨r,hr,fun _ => k⟩
    · exact ⟨1,one_pos,fun h => absurd h hp⟩
  choose r hr k using ex
  obtain ⟨m,hm,hle⟩ : ∃ m > 0, ∀ p ∈ S, m ≤ r p := by
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨1,one_pos,by simp⟩
    · obtain ⟨q,_,hq⟩ := exists_min_image S r fin ne
      exact ⟨r q,hr q,hq⟩
  refine ⟨m,hm,fun η h0 h1 => ?_⟩
  have ex (p : P) : ∃ U, p ∈ S → U ⊆ N p ∩ D p ∧ Chart h p η U := by
    by_cases hp : p ∈ S
    · obtain ⟨U,a,b⟩ := k p hp η h0 (h1.trans (hle p hp))
      exact ⟨U,fun _ => ⟨a,b⟩⟩
    · exact ⟨∅,fun h => absurd h hp⟩
  choose U hU using ex
  refine ⟨U,fun p hp q hq ne => (dis hp hq ne).mono (fun x hx => ((hU p hp).1 hx).2)
    fun x hx => ((hU q hq).1 hx).2,fun p hp => ⟨fun x hx => ((hU p hp).1 hx).1,(hU p hp).2⟩⟩

/-- The change of variables on a chart. -/
lemma Chart.integral {h : P → P} {p : P} {η : ℝ} {U : Set P} (c : Chart h p η U) (g : P → ℝ) :
    ∫ q in U, g (h q) * det2 (ds h q) (dt h q) =
      (SignType.sign (det2 (ds h p) (dt h p)) : ℝ) * ∫ x in disc (h p) η, g x := by
  rw [← c.image,integral_image_eq_integral_abs_det_fderiv_smul volume c.isOpen.measurableSet
    (fun q hq => (c.diff q hq).hasFDerivAt.hasFDerivWithinAt) c.inj,← integral_const_mul]
  refine setIntegral_congr_fun c.isOpen.measurableSet fun q hq => ?_
  simp only [det_fderiv,smul_eq_mul]
  rw [← mul_assoc,← c.sign q hq,sign_mul_abs,mul_comm]

/-- The square is divided into the charts and the rest. -/
lemma split {S : Set P} (fin : S.Finite) {U : P → Set P} (dis : S.PairwiseDisjoint U)
    (hm : ∀ p ∈ S, IsOpen (U p) ∧ U p ⊆ Q) {g : P → ℝ} (hg : IntegrableOn g Q) :
    ∫ q in Q, g q = ∑ p ∈ fin.toFinset, (∫ q in U p, g q) + ∫ q in Q \ ⋃ p ∈ S, U p, g q := by
  have sub : (⋃ p ∈ S, U p) ⊆ Q := iUnion₂_subset fun p hp => (hm p hp).2
  have ms : MeasurableSet (⋃ p ∈ S, U p) := (isOpen_biUnion fun p hp => (hm p hp).1).measurableSet
  rw [← integral_inter_add_sdiff ms hg,inter_eq_right.mpr sub]
  congr 1
  have e : (⋃ p ∈ S, U p) = ⋃ p ∈ fin.toFinset, U p := by simp
  rw [e]
  exact integral_biUnion_finset _ (fun p hp => (hm p (by simpa using hp)).1.measurableSet)
    (by rw [fin.coe_toFinset]; exact dis) fun p hp => hg.mono_set (hm p (by simpa using hp)).2

/-- Isolated points of a compact set are finitely many. -/
lemma finite_of_isolated {S : Set P} (hS : IsCompact S)
    (h : ∀ p ∈ S, ∃ N ∈ 𝓝 p, ∀ q ∈ N, q ∈ S → q = p) : S.Finite := by
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff']
    intro p hp
    obtain ⟨N,hN,k⟩ := h p hp
    obtain ⟨O,a,b,c⟩ := mem_nhds_iff.mp hN
    exact ⟨O,b,subset_antisymm (fun q hq => k q (a hq.1) hq.2) (by simpa using ⟨c,hp⟩)⟩
  exact hS.finite ⟨this⟩

/-- One period of the plane. -/
def cell : Set P := Ico 0 1 ×ˢ Ico 0 1

/-- A shift of the parameters does not change the sum of the signs over a period. -/
lemma shift {S : Set P} {w : P → ℝ} (hS : ∀ (m n : ℤ) (p : P), p+((m:ℝ),(n:ℝ)) ∈ S ↔ p ∈ S)
    (hw : ∀ (m n : ℤ) (p : P), w (p+((m:ℝ),(n:ℝ))) = w p) (c : P) :
    count (S ∩ cell) w = count ({p | p+c ∈ S} ∩ cell) fun p => w (p+c) := by
  let e (p : P) : P := (Int.fract (p.1-c.1),Int.fract (p.2-c.2))
  have back (p : P) : e p+c = p+(((-⌊p.1-c.1⌋ : ℤ) : ℝ),((-⌊p.2-c.2⌋ : ℤ) : ℝ)) := by
    refine Prod.ext ?_ ?_
    · change Int.fract (p.1-c.1)+c.1 = p.1+((-⌊p.1-c.1⌋ : ℤ) : ℝ)
      rw [← Int.self_sub_floor]; push_cast; ring
    · change Int.fract (p.2-c.2)+c.2 = p.2+((-⌊p.2-c.2⌋ : ℤ) : ℝ)
      rw [← Int.self_sub_floor]; push_cast; ring
  have same {x y d : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
      (h : Int.fract (x-d) = Int.fract (y-d)) : x = y := by
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp h
    have : Int.fract x = Int.fract y := Int.fract_eq_fract.mpr ⟨z,by linarith⟩
    rwa [Int.fract_eq_self.mpr hx,Int.fract_eq_self.mpr hy] at this
  refine count_bij e ⟨fun p hp => ⟨?_,?_⟩,fun p hp q hq h => ?_,fun q hq => ?_⟩ fun p hp => ?_
  · change e p+c ∈ S
    rw [back,hS]
    exact hp.1
  · exact ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩
  · exact Prod.ext (same hp.2.1 hq.2.1 (congrArg Prod.fst h)) (same hp.2.2 hq.2.2 (congrArg Prod.snd h))
  · have r (x d : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : Int.fract (Int.fract (x+d)-d) = x := by
      rw [← Int.fract_eq_self.mpr hx]
      refine Int.fract_eq_fract.mpr ⟨-⌊x+d⌋,?_⟩
      rw [Int.fract_eq_self.mpr hx,Int.fract]
      push_cast; ring
    refine ⟨(Int.fract (q.1+c.1),Int.fract (q.2+c.2)),⟨?_,?_⟩,Prod.ext (r _ _ hq.2.1) (r _ _ hq.2.2)⟩
    · rw [show (Int.fract (q.1+c.1),Int.fract (q.2+c.2)) =
        (q+c)+(((-⌊q.1+c.1⌋ : ℤ) : ℝ),((-⌊q.2+c.2⌋ : ℤ) : ℝ)) by
          refine Prod.ext ?_ ?_
          · change Int.fract (q.1+c.1) = q.1+c.1+((-⌊q.1+c.1⌋ : ℤ) : ℝ)
            rw [← Int.self_sub_floor]; push_cast; ring
          · change Int.fract (q.2+c.2) = q.2+c.2+((-⌊q.2+c.2⌋ : ℤ) : ℝ)
            rw [← Int.self_sub_floor]; push_cast; ring,hS]
      exact hq.1
    · exact ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩
  · simp only [back,hw]

lemma indep_iff (u v : P) : LinearIndependent ℝ ![u,v] ↔ det2 u v ≠ 0 := by
  rw [LinearIndependent.pair_iff,det2]
  constructor
  · intro h e
    have a := h v.2 (-u.2) (by ext <;> simp <;> linarith)
    have b := h v.1 (-u.1) (by ext <;> simp <;> linarith)
    have : u = 0 := Prod.ext (by simpa using b.2) (by simpa using a.2)
    exact one_ne_zero (h 1 0 (by simp [this])).1
  · intro h s t e
    have e1 : s*u.1+t*v.1 = 0 := congrArg Prod.fst e
    have e2 : s*u.2+t*v.2 = 0 := congrArg Prod.snd e
    exact ⟨(mul_eq_zero.mp (show s*(u.1*v.2-u.2*v.1) = 0 by linear_combination v.2*e1-v.1*e2)).resolve_right h,
      (mul_eq_zero.mp (show t*(u.1*v.2-u.2*v.1) = 0 by linear_combination u.1*e2-u.2*e1)).resolve_right h⟩

/-- A finite set of numbers misses a point of the open unit interval. -/
lemma avoid {S : Set ℝ} (h : S.Finite) : ∃ c ∈ Ioo (0:ℝ) 1, c ∉ S :=
  ((Ioo_infinite one_pos).sdiff h).nonempty

/-- After a shift no point of a periodic set lies on the border of the square. -/
lemma offBorder {S : Set P} (hS : ∀ (m n : ℤ) (p : P), p+((m:ℝ),(n:ℝ)) ∈ S ↔ p ∈ S)
    (fin : (S ∩ Q).Finite) : ∃ c : P, ∀ p, p+c ∈ S → p ∈ Q → p ∈ interior Q := by
  obtain ⟨c,hc,nc⟩ := avoid (fin.image Prod.fst)
  obtain ⟨d,hd,nd⟩ := avoid (fin.image Prod.snd)
  have red (x : ℝ) : x+((-⌊x⌋ : ℤ) : ℝ) = Int.fract x := by
    rw [← Int.self_sub_floor]; push_cast; ring
  have frac (x : ℝ) : Int.fract x ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have no1 (p : P) (hp : p+(c,d) ∈ S) (m : ℤ) : p.1 ≠ m := by
    intro e
    refine nc ⟨(c,Int.fract (p.2+d)),⟨?_,⟨Ioo_subset_Icc_self hc,frac _⟩⟩,rfl⟩
    rw [← hS (-m) (-⌊p.2+d⌋)] at hp
    convert hp using 1
    refine Prod.ext ?_ (red _).symm
    change c = p.1+c+((-m : ℤ) : ℝ)
    rw [e]; push_cast; ring
  have no2 (p : P) (hp : p+(c,d) ∈ S) (m : ℤ) : p.2 ≠ m := by
    intro e
    refine nd ⟨(Int.fract (p.1+c),d),⟨?_,⟨frac _,Ioo_subset_Icc_self hd⟩⟩,rfl⟩
    rw [← hS (-⌊p.1+c⌋) (-m)] at hp
    convert hp using 1
    refine Prod.ext (red _).symm ?_
    change d = p.2+d+((-m : ℤ) : ℝ)
    rw [e]; push_cast; ring
  refine ⟨(c,d),fun p hp hQ => ?_⟩
  obtain ⟨⟨a,b⟩,x,y⟩ := hQ
  rw [Q_interior]
  exact ⟨⟨a.lt_of_ne' (by simpa using no1 p hp 0),b.lt_of_ne (by simpa using no1 p hp 1)⟩,
    x.lt_of_ne' (by simpa using no2 p hp 0),y.lt_of_ne (by simpa using no2 p hp 1)⟩

end Arche.Lessons.VectorFields.Charts
