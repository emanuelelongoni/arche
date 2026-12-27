import Arche.Lessons.Pde.Wave
open Filter Topology
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Energy
open Set MeasureTheory Arche.Lessons.Pde.Wave
noncomputable section
set_option maxHeartbeats 900000
abbrev Fn := ℝ → ℝ → ℝ
def strip (L : ℝ) := Icc (0:ℝ) L ×ˢ Ici (0:ℝ)
def Reg (L : ℝ) (u : Fn) := ContinuousOn (Function.uncurry u) (strip L)
structure Part (L : ℝ) (u X T : Fn) : Prop where
  cu : Reg L u
  dx : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, HasDerivWithinAt (fun y => u y t) (X x t) (Icc 0 L) x
  dt : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, HasDerivWithinAt (u x) (T x t) (Ici 0) t

structure Motion (L c : ℝ) (f g : ℝ → ℝ) (u X T A B : Fn) : Prop where
  p : Part L u X T
  q : Part L X A B
  r : Part L T B (fun x t => c^2*A x t)
  ca : Reg L A
  cb : Reg L B
  zero : ∀ t ≥ 0, u 0 t = 0
  wall : ∀ t ≥ 0, u L t = 0
  pos : ∀ x ∈ Icc 0 L, u x 0 = f x
  vel : ∀ x ∈ Icc 0 L, T x 0 = g x

def Classical (L c : ℝ) (f g : ℝ → ℝ) (u : Fn) := ∃ X T A B, Motion L c f g u X T A B
variable {L c : ℝ} {f g : ℝ → ℝ} {u X T A B v Y S D E : Fn}

lemma Part.sub (p : Part L u X T) (q : Part L v Y S) : Part L (u-v) (X-Y) (T-S) :=
  ⟨ContinuousOn.sub p.cu q.cu,fun x hx t ht => (p.dx x hx t ht).sub (q.dx x hx t ht),
    fun x hx t ht => (p.dt x hx t ht).sub (q.dt x hx t ht)⟩

lemma Reg.space (p : Reg L u) {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x => u x t) (Icc 0 L) :=
  ContinuousOn.comp p (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,ht⟩)
lemma Reg.time (p : Reg L u) {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    ContinuousOn (u x) (Icc 0 t) :=
  (show ContinuousOn u.uncurry (strip L) from p).comp (f := fun s => (x,s)) (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hx,hs.1⟩)

lemma ftc {a : ℝ} {f d : ℝ → ℝ} (ha : 0 ≤ a) (hf : ContinuousOn f (Icc 0 a))
    (hd : ContinuousOn d (Icc 0 a)) (h : ∀ x ∈ Icc 0 a, HasDerivWithinAt f (d x) (Icc 0 a) x) :
    (∫ x in (0:ℝ)..a, d x) = f a - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hf
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hd.intervalIntegrable_of_Icc ha)

-- Integrate the time derivative of twice the energy over a rectangle.
-- After interchanging integrals the spatial derivative gives only the boundary flux.
lemma rest (hL : 0 < L) (m : Motion L c 0 0 u X T A B) (x : ℝ) (hx : x ∈ Icc 0 L)
    (t : ℝ) (ht : 0 ≤ t) : u x t = 0 := by
  have zX (y) (hy : y ∈ Icc 0 L) : X y 0 = 0 :=
    (uniqueDiffOn_Icc hL y hy).eq_deriv _ ((m.p.dx y hy 0 le_rfl).congr
       (f₁ := fun _ => 0) (fun a ha => (m.pos a ha).symm) (m.pos y hy).symm)
       (hasDerivWithinAt_const _ _ _)
  have zT (y) (hy : y ∈ Icc 0 L) (z : ∀ s ≥ 0, u y s = 0) (s) (hs : 0 ≤ s) : T y s = 0 :=
    (uniqueDiffOn_Ici (0:ℝ) s hs).eq_deriv _ ((m.p.dt y hy s hs).congr
       (f₁ := fun _ => 0) (fun a ha => (z a ha).symm) (z s hs).symm)
       (hasDerivWithinAt_const _ _ _)
  let d : Fn := fun y s => 2*c^2*(T y s*A y s + B y s*X y s)
  have cd : Reg L d := by
    unfold Reg d Function.uncurry
    exact continuousOn_const.mul (((show ContinuousOn (Function.uncurry T) _ from m.r.cu).mul m.ca).add
      (ContinuousOn.mul m.cb m.q.cu))
  have van (b : ℝ) (hb : 0 ≤ b) : T x b = 0 := by
    let e := fun y => T y b ^ 2 + c^2*X y b ^ 2
    have ce : ContinuousOn e (Icc 0 L) :=
      ((m.r.cu.space hb).pow 2).add (continuousOn_const.mul ((m.q.cu.space hb).pow 2))
    have col (y) (hy : y ∈ Icc 0 L) : (∫ s in (0:ℝ)..b, d y s) = e y := by
      have q := ftc (f := fun s => T y s ^ 2 + c^2*X y s ^ 2) hb
        (((m.r.cu.time hy b).pow 2).add (continuousOn_const.mul ((m.q.cu.time hy b).pow 2)))
        (cd.time hy b) (by
          intro s hs
          convert! ((((m.r.dt y hy s hs.1).pow 2).add
            (((m.q.dt y hy s hs.1).pow 2).const_mul (c^2))).mono
             (show Icc 0 b ⊆ Ici (0:ℝ) from Icc_subset_Ici_self)) using 1
          simp [d]; ring)
      simpa [m.vel y hy,zX y hy,e] using q
    have row (s) (hs : 0 ≤ s) : (∫ y in (0:ℝ)..L, d y s) = 0 := by
      have q := ftc (f := fun y => 2*c^2*(T y s*X y s)) hL.le
        (continuousOn_const.mul ((m.r.cu.space hs).mul (m.q.cu.space hs)))
        (cd.space hs) (by
          intro y hy
          convert! (((m.r.dx y hy s hs).mul (m.q.dx y hy s hs)).const_mul (2*c^2)) using 1
          unfold d; ring)
      simpa [zT 0 (left_mem_Icc.mpr hL.le) m.zero s hs,
        zT L (right_mem_Icc.mpr hL.le) m.wall s hs] using q
    have int : IntegrableOn d.uncurry (uIoc 0 L ×ˢ uIoc 0 b) := by
      rw [uIoc_of_le hL.le,uIoc_of_le hb]
      exact ((show ContinuousOn d.uncurry (Icc 0 L ×ˢ Icc 0 b) from
        ContinuousOn.mono cd (fun _ h => ⟨h.1,h.2.1⟩)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have ie : (∫ y in (0:ℝ)..L, e y) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun y => ∫ s in (0:ℝ)..b, d y s)
        (by rw [uIcc_of_le hL.le]; exact fun y hy => (col y hy).symm),
        intervalIntegral_intervalIntegral_swap int]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
        (by rw [uIcc_of_le hb]; exact fun s hs => row s hs.1)]
      simp
    rw [intervalIntegral.integral_of_le hL.le,restrict_Ioc_eq_restrict_Icc] at ie
    have ae := (integral_eq_zero_iff_of_nonneg (f := e)
      (fun y => by unfold e; positivity) ce.integrableOn_Icc).mp ie
    have ex : T x b ^ 2 + c^2*X x b ^ 2 = 0 :=
      Measure.eqOn_Icc_of_ae_eq volume hL.ne ae ce (continuousOn_const (c := (0:ℝ))) hx
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (X x b))]
  have q := ftc ht (m.p.cu.time hx t) (d := fun _ => (0:ℝ)) continuousOn_const (by
    intro s hs
    nth_rw 1 [← van s hs.1]
    exact (m.p.dt x hx s hs.1).mono Icc_subset_Ici_self)
  simpa [m.pos x hx] using q.symm

theorem unique (hL : 0 < L) (hu : Classical L c f g u) (hv : Classical L c f g v)
    (x : ℝ) (hx : x ∈ Icc 0 L) (t : ℝ) (ht : 0 ≤ t) : u x t = v x t := by
  obtain ⟨X,T,A,B,m⟩ := hu
  obtain ⟨Y,S,D,E,n⟩ := hv
  apply sub_eq_zero.mp
  refine rest (u := u-v) hL (c := c) ⟨m.p.sub n.p,m.q.sub n.q,?_,ContinuousOn.sub m.ca n.ca,
    ContinuousOn.sub m.cb n.cb,?_,?_,?_,?_⟩ x hx t ht
  · simpa only [Pi.sub_def,mul_sub] using m.r.sub n.r
  · intro s hs; simp [m.zero s hs,n.zero s hs]
  · intro s hs; simp [m.wall s hs,n.wall s hs]
  · intro y hy; simp [m.pos y hy,n.pos y hy]
  · intro y hy; simp [m.vel y hy,n.vel y hy]
end
end Arche.Lessons.Astra.AnaSpreadHeatWave1.Energy
