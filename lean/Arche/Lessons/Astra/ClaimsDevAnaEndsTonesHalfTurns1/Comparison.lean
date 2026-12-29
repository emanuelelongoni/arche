import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Comparison
open Set Real Filter Topology


/-- At a common zero with u' nonzero, factor v²/u into v and a ratio of slopes. -/
theorem tip {a b c U V : ℝ} {u v : ℝ → ℝ} (_ab : a < b) (_hc : c ∈ Icc a b)
    (vz : v c = 0)
    (du : HasDerivWithinAt u U (Icc a b) c) (dv : HasDerivWithinAt v V (Icc a b) c)
    (nz : u c = 0 → U ≠ 0) :
    Tendsto (fun x => (v x)^2 / u x) (𝓝[Ioo a b] c) (𝓝 0) := by
  have tv : Tendsto v (𝓝[Ioo a b] c) (𝓝 0) := by
    rw [← vz]
    exact dv.continuousWithinAt.mono Ioo_subset_Icc_self
  by_cases h : u c = 0
  · have tu := hasDerivWithinAt_iff_tendsto_slope.mp du
    have tw := hasDerivWithinAt_iff_tendsto_slope.mp dv
    have t := tw.div tu (nz h)
    apply Tendsto.mono_left (x := 𝓝[insert c (Icc a b \ {c})] c)
    · rw [nhdsWithin_insert, tendsto_sup]
      constructor
      · rw [← show v c ^ 2 / u c = 0 by rw [vz, sq, mul_zero, zero_div]]
        exact tendsto_pure_nhds _ _
      · have tv' : Tendsto v (𝓝[Icc a b \ {c}] c) (𝓝 0) := by
          rw [← vz]
          exact dv.continuousWithinAt.mono sdiff_subset
        have tt := tv'.mul t
        rw [zero_mul] at tt
        apply tt.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        have dx : x - c ≠ 0 := sub_ne_zero.mpr hx.2
        rw [Pi.div_apply, slope_def_field, slope_def_field, vz, h, sub_zero, sub_zero,
          div_div_div_cancel_right₀ dx, sq, mul_div_assoc]
    · apply nhdsWithin_mono
      intro x hx
      by_cases he : x = c
      · exact Or.inl he
      · exact Or.inr ⟨Ioo_subset_Icc_self hx, he⟩
  · have tu : Tendsto u (𝓝[Ioo a b] c) (𝓝 (u c)) :=
      du.continuousWithinAt.mono Ioo_subset_Icc_self
    simpa using! (tv.pow 2).div tu h

/-- The first order system for the displacement and the flux has a uniform
Lipschitz bound in its state variables on the compact time interval. -/
theorem simple {a b c L : ℝ} {u U p w : ℝ → ℝ} (hc : c ∈ Icc a b)
    (cp : ContinuousOn p (Icc a b)) (cw : ContinuousOn w (Icc a b))
    (pp : ∀ x ∈ Icc a b, 0 < p x)
    (du : ∀ x ∈ Icc a b, HasDerivWithinAt u (U x / p x) (Icc a b) x)
    (dU : ∀ x ∈ Icc a b, HasDerivWithinAt U (-L * w x * u x) (Icc a b) x)
    (nz : ∃ t ∈ Icc a b, u t ≠ 0) (hz : u c = 0) : U c / p c ≠ 0 := by
  intro e
  have z := (div_eq_zero_iff.mp e).resolve_right (pp c hc).ne'
  let f (x : ℝ) := (u x, U x)
  let F (x : ℝ) (y : ℝ × ℝ) := (y.2 / p x, -L * w x * y.1)
  have cf : ContinuousOn f (Icc a b) := fun x hx =>
    ((du x hx).prodMk (dU x hx)).continuousWithinAt
  have df (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt f (F x (f x)) (Icc a b) x :=
    (du x hx).prodMk (dU x hx)
  have initial : f c = (0 : ℝ × ℝ) := Prod.ext hz z
  have cz (x : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun _ => (0 : ℝ × ℝ)) (F x 0) s x := by
    rw [show F x 0 = 0 by simp [F]]
    exact hasDerivWithinAt_const _ _ _
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((cp.inv₀ fun x hx => (pp x hx).ne').prodMk (continuousOn_const.mul cw :
      ContinuousOn (fun x => -L * w x) (Icc a b)))
  have lip (x : ℝ) (hx : x ∈ Icc a b) : LipschitzOnWith B.toNNReal (F x) univ := by
    apply LipschitzWith.lipschitzOnWith
    rw [lipschitzWith_iff_norm_sub_le]
    intro y t
    have hb := (hB x hx).trans (Real.le_coe_toNNReal B)
    rw [Prod.norm_def, max_le_iff] at hb
    simp only [F, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, div_eq_mul_inv,
      ← sub_mul, ← mul_sub]
    apply max_le
    · rw [norm_mul, mul_comm]
      exact mul_le_mul hb.1 (le_max_right _ _) (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul hb.2 (le_max_left _ _) (norm_nonneg _) (by positivity)
  obtain ⟨t,ht,ne⟩ := nz
  apply ne
  suffices f t = 0 by exact congrArg Prod.fst this
  rcases le_total c t with hct | htc
  · have sub : Ico c b ⊆ Ico a b := Ico_subset_Ico_left hc.1
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (v := F)
      (fun x hx => lip x (Ico_subset_Icc_self (sub hx)))
      (cf.mono (Icc_subset_Icc_left hc.1))
      (fun x hx => (df x (Ico_subset_Icc_self (sub hx))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (sub hx))) (fun _ _ => trivial)
      continuousOn_const (fun x _ => cz x _) (fun _ _ => trivial) initial ⟨hct,ht.2⟩
  · have sub : Ioc a c ⊆ Ioc a b := Ioc_subset_Ioc_right hc.2
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (v := F)
      (fun x hx => lip x (Ioc_subset_Icc_self (sub hx)))
      (cf.mono (Icc_subset_Icc_right hc.2))
      (fun x hx => (df x (Ioc_subset_Icc_self (sub hx))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem (sub hx))) (fun _ _ => trivial)
      continuousOn_const (fun x _ => cz x _) (fun _ _ => trivial) initial ⟨ht.1,htc⟩



theorem nodal {a b : ℝ} {n : ℕ} {u v : ℝ → ℝ} (hab : a < b) (_hn : 1 ≤ n)
    (va : v a = 0) (vb : v b = 0)
    (hu : {x ∈ Ioo a b | u x = 0}.Finite) (hv : {x ∈ Ioo a b | v x = 0}.Finite)
    (cu : {x ∈ Ioo a b | u x = 0}.ncard = n - 1)
    (cv : {x ∈ Ioo a b | v x = 0}.ncard = n - 1)
    (between : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → v x = 0 → v y = 0 →
      (∀ z ∈ Ioo x y, v z ≠ 0) → ∃ z ∈ Ioo x y, u z = 0) : False := by
  let Z := {x ∈ Ioo a b | v x = 0}
  let U := {x ∈ Ioo a b | u x = 0}
  let S := insert b Z
  have info (y : ℝ) (hy : y ∈ S) : a < y ∧ y ≤ b ∧ v y = 0 := by
    rcases hy with rfl | h
    · exact ⟨hab,le_rfl,vb⟩
    · exact ⟨h.1.1,h.1.2.le,h.2⟩
  have step (y : ℝ) (hy : y ∈ S) :
      ∃ z ∈ U, z < y ∧ ∀ t ∈ S, t < y → t < z := by
    obtain ⟨ay,yb,vy⟩ := info y hy
    let T := insert a Z ∩ Iio y
    have ft : T.Finite := (hv.insert a).inter_of_left _
    obtain ⟨x,hx,hmax⟩ := ft.exists_maximal (show T.Nonempty from ⟨a,mem_insert _ _,ay⟩)
    have xy : x < y := hx.2
    have hprev : a ≤ x ∧ v x = 0 := by
      rcases hx.1 with rfl | h
      · exact ⟨le_rfl,va⟩
      · exact ⟨h.1.1.le,h.2⟩
    have none : ∀ t ∈ Ioo x y, v t ≠ 0 := by
      intro t ht he
      have hin : t ∈ T := ⟨Or.inr ⟨⟨hprev.1.trans_lt ht.1, ht.2.trans_le yb⟩,he⟩,ht.2⟩
      exact ht.1.not_ge (hmax hin ht.1.le)
    obtain ⟨z,hz,uz⟩ := between x y hprev.1 xy yb hprev.2 vy none
    refine ⟨z,⟨⟨hprev.1.trans_lt hz.1,hz.2.trans_le yb⟩,uz⟩,hz.2,?_⟩
    intro t ht ty
    by_contra! e
    exact none t ⟨hz.1.trans_le e,ty⟩ (info t ht).2.2
  choose! f hmem hlt hprev using step
  have hmono : StrictMonoOn f S := fun _ hx _ hy hxy =>
    (hlt _ hx).trans (hprev _ hy _ hx hxy)
  have hc : S.ncard ≤ U.ncard := ncard_le_ncard_of_injOn f hmem hmono.injOn hu
  rw [show S = insert b Z from rfl,ncard_insert_of_notMem (by simp) hv,cv,cu] at hc
  omega


/-- Number the Dirichlet eigenfunctions by the Sturm zero count in ana.ends.tones (b).
The function U is the flux p u'. -/
def Tone (a b : ℝ) (p w : ℝ → ℝ) (n : ℕ) (L : ℝ) : Prop :=
  ∃ u U : ℝ → ℝ, u a = 0 ∧ u b = 0 ∧ (∃ t ∈ Icc a b, u t ≠ 0) ∧
    (∀ x ∈ Icc a b, HasDerivWithinAt u (U x / p x) (Icc a b) x) ∧
    (∀ x ∈ Icc a b, HasDerivWithinAt U (-L * w x * u x) (Icc a b) x) ∧
    {x ∈ Ioo a b | u x = 0}.Finite ∧ {x ∈ Ioo a b | u x = 0}.ncard = n - 1

theorem comparison {a b L M : ℝ} {p P w : ℝ → ℝ} {n : ℕ} (hab : a < b) (hn : 1 ≤ n)
    (cp : ContinuousOn p (Icc a b)) (cw : ContinuousOn w (Icc a b))
    (pp : ∀ x ∈ Icc a b, 0 < p x) (pw : ∀ x ∈ Icc a b, 0 < w x)
    (ord : ∀ x ∈ Icc a b, p x ≤ P x)
    (lo : Tone a b p w n L) (hi : Tone a b P w n M) : L ≤ M := by
  by_contra! h
  obtain ⟨u,U,_,_,nz,du,dU,fu,cu⟩ := lo
  obtain ⟨v,V,va,vb,_,dv,dV,fv,cv⟩ := hi
  apply nodal hab hn va vb fu fv cu cv
  intro x y ax xy yb vx vy vn
  by_contra! un
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc ax yb
  let F (t : ℝ) := v t * V t - v t ^ 2 / u t * U t
  have ends (t : ℝ) (ht : t ∈ Icc x y) (vz : v t = 0) :
      Tendsto F (𝓝[Ioo x y] t) (𝓝 0) := by
    have H := sub ht
    have e := tip xy ht vz ((du t H).mono sub) ((dv t H).mono sub) (simple H cp cw pp du dU nz)
    have j := Ioo_subset_Icc_self.trans sub
    have lim := (((dv t H).continuousWithinAt.mono j).tendsto.mul
      ((dV t H).continuousWithinAt.mono j).tendsto).sub
      (e.mul ((dU t H).continuousWithinAt.mono j).tendsto)
    simpa only [vz,zero_mul,sub_zero] using lim
  obtain ⟨z,hz,zero⟩ := exists_deriv_eq_zero' xy
    (by rw [← nhdsWithin_Ioo_eq_nhdsGT xy]; exact ends x (left_mem_Icc.mpr xy.le) vx : Tendsto F (𝓝[>] x) (𝓝 0))
    (by rw [← nhdsWithin_Ioo_eq_nhdsLT xy]; exact ends y (right_mem_Icc.mpr xy.le) vy)
  have H := sub (Ioo_subset_Icc_self hz)
  have nb : Icc a b ∈ 𝓝 z := Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2) sub
  have e := (((dv z H).hasDerivAt nb).mul ((dV z H).hasDerivAt nb)).sub
    (((((dv z H).hasDerivAt nb).pow 2).div ((du z H).hasDerivAt nb) (un z hz)).mul
      ((dU z H).hasDerivAt nb))
  have ppz := pp z H
  have pPz := ppz.trans_le (ord z H)
  have nzu := un z hz
  have nzv := vn z hz
  have ident : deriv F z = (L-M) * w z * v z ^ 2 +
      (P z - p z) * (V z / P z) ^ 2 + p z * (V z / P z - (v z / u z) * (U z / p z)) ^ 2 := by
    change deriv (v * V - v ^ 2 / u * U) z = _
    rw [e.deriv]
    simp only [Pi.pow_apply,Pi.div_apply]
    field_simp
    ring
  rw [ident] at zero
  have lt := mul_pos (mul_pos (sub_pos.mpr h) (pw z H)) (sq_pos_of_ne_zero nzv)
  linarith [mul_nonneg (sub_nonneg.mpr (ord z H)) (sq_nonneg (V z / P z)),
    mul_nonneg ppz.le (sq_nonneg (V z / P z - (v z / u z) * (U z / p z)))]

lemma even (c : ℝ) (hc : 0 < c) :
    Tone 0 1 (fun _ => c) (fun _ => 1) 1 (c * π ^ 2) := by
  let u (x : ℝ) := sin (π * x)
  let U (x : ℝ) := c * π * cos (π * x)
  have pos (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < u x :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)
  have empty : {x ∈ Ioo (0:ℝ) 1 | u x = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => (pos x hx.1).ne' hx.2
  refine ⟨u,U,by simp [u],by simp [u],⟨1/2,by norm_num,(pos _ (by norm_num)).ne'⟩,?_,?_,?_,?_⟩
  · intro x _
    convert (((hasDerivAt_id' x).const_mul π).sin.hasDerivWithinAt) using 1
    unfold U
    field_simp
  · intro x _
    convert ((((hasDerivAt_id' x).const_mul π).cos.const_mul (c*π)).hasDerivWithinAt) using 1
    unfold u
    ring
  · rw [empty]; simp
  · rw [empty]; simp

theorem certificate :
    (∀ (a b : ℝ) (p P w : ℝ → ℝ) (n : ℕ) (L M : ℝ), a < b → 1 ≤ n →
      ContinuousOn p (Icc a b) → ContinuousOn w (Icc a b) →
      (∀ x ∈ Icc a b, 0 < p x) → (∀ x ∈ Icc a b, 0 < w x) →
      (∀ x ∈ Icc a b, p x ≤ P x) → Tone a b p w n L → Tone a b P w n M → L ≤ M) ∧
    (∀ L, Tone 0 1 (fun x => 1/7+x) (fun _ => 1) 1 L →
      π^2/7 ≤ L ∧ L ≤ 8 * π^2/7) := by
  refine ⟨fun _ _ _ _ _ _ _ _ => comparison,?_⟩
  intro L h
  have l := comparison zero_lt_one le_rfl continuousOn_const continuousOn_const
    (fun _ _ => by norm_num) (fun _ _ => zero_lt_one)
    (fun x hx => by linarith [hx.1]) (even (1/7) (by norm_num)) h
  have r := comparison zero_lt_one le_rfl (by fun_prop) continuousOn_const
    (fun x hx => by linarith [hx.1]) (fun _ _ => zero_lt_one)
    (fun x hx => by linarith [hx.2]) h (even (8/7) (by norm_num))
  constructor <;> linarith
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Comparison
