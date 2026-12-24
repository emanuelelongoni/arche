import Mathlib

namespace Arche.Lessons.Approximation.Splines

noncomputable section
open Set intervalIntegral
structure Jet where
  f : ℝ → ℝ
  d : ℝ → ℝ
  w : ℝ → ℝ

def Smooth (g : Jet) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, HasDerivWithinAt g.f (g.d t) (Icc a b) t) ∧
  (∀ t ∈ Icc a b, HasDerivWithinAt g.d (g.w t) (Icc a b) t) ∧
  ContinuousOn g.w (Icc a b)

abbrev Cubic := ℝ × ℝ × ℝ × ℝ
def poly (p : Cubic) : Jet :=
  ⟨fun x => p.1 + p.2.1*x + p.2.2.1*x^2/2 + p.2.2.2*x^3/6,
   fun x => p.2.1 + p.2.2.1*x + p.2.2.2*x^2/2,
   fun x => p.2.2.1 + p.2.2.2*x⟩

lemma smoothPoly (p : Cubic) (a b : ℝ) : Smooth (poly p) a b := by
  unfold Smooth poly
  dsimp
  refine ⟨?_,?_,by fun_prop⟩ <;> intro t _ <;> apply HasDerivAt.hasDerivWithinAt
  · convert (((hasDerivAt_const t p.1).add ((hasDerivAt_id' t).const_mul p.2.1)).add
      ((((hasDerivAt_id' t).pow 2).const_mul p.2.2.1).div_const 2)).add
      ((((hasDerivAt_id' t).pow 3).const_mul p.2.2.2).div_const 6) using 1
    ring
  · convert ((hasDerivAt_const t p.2.1).add ((hasDerivAt_id' t).const_mul p.2.2.1)).add
      ((((hasDerivAt_id' t).pow 2).const_mul p.2.2.2).div_const 2) using 1
    ring

private lemma ft {a b : ℝ} (ab : a ≤ b) {f d : ℝ → ℝ}
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (cd : ContinuousOn d (Icc a b)) :
    (∫ t in a..b, d t) = f b - f a := by
  rw [← uIcc_of_le ab] at df cd
  simpa using integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := fun _ => (1:ℝ)) (u' := fun _ => 0)
    (fun t _ => (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt) df
    intervalIntegrable_const cd.intervalIntegrable

def bend (w : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, w t ^ 2

lemma piece {a b : ℝ} (ab : a < b) (p : Cubic) (g : Jet) (hg : Smooth g a b)
    (ha : g.f a = (poly p).f a) (hb : g.f b = (poly p).f b) :
    let s := poly p
    let D := fun t => s.w t * (g.d t - s.d t)
    let w := fun t => g.w t - s.w t
    bend g.w a b = bend s.w a b + bend w a b + 2*(D b - D a) ∧
    0 ≤ bend w a b ∧ (bend w a b = 0 →
      EqOn g.f s.f (Icc a b) ∧ EqOn g.w s.w (Icc a b)) := by
  intro s D w
  let f := fun t => g.f t - s.f t
  let d := fun t => g.d t - s.d t
  have hs : Smooth s a b := smoothPoly _ _ _
  have df : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t :=
    fun t ht => (hg.1 t ht).sub (hs.1 t ht)
  have dd : ∀ t ∈ Icc a b, HasDerivWithinAt d (w t) (Icc a b) t :=
    fun t ht => (hg.2.1 t ht).sub (hs.2.1 t ht)
  have cd : ContinuousOn d (Icc a b) := fun t ht => (dd t ht).continuousWithinAt
  have cw : ContinuousOn w (Icc a b) := hg.2.2.sub hs.2.2
  have fa : f a = 0 := sub_eq_zero.mpr ha
  have fb : f b = 0 := sub_eq_zero.mpr hb
  have idd := ft ab.le df cd
  rw [fa,fb,sub_zero] at idd
  have ui := uIcc_of_le ab.le
  have ci : ContinuousOn w (uIcc a b) := ui.symm ▸ cw
  have cs : ContinuousOn s.w (uIcc a b) := ui.symm ▸ hs.2.2
  have cross : (∫ t in a..b, s.w t * w t) = D b - D a := by
    have ds : ∀ t ∈ uIcc a b, HasDerivWithinAt s.w p.2.2.2 (uIcc a b) t := by
      intro t _
      apply HasDerivAt.hasDerivWithinAt
      simpa [s,poly] using ((hasDerivAt_id' t).const_mul p.2.2.2).const_add p.2.2.1
    rw [← ui] at dd
    rw [integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u' := fun _ => p.2.2.2) ds dd intervalIntegrable_const ci.intervalIntegrable,
      integral_const_mul,idd,mul_zero,sub_zero]
  refine ⟨?_,integral_nonneg ab.le (fun _ _ => sq_nonneg _),?_⟩
  · unfold bend
    rw [← cross,← integral_const_mul,← integral_add (f := fun t => s.w t ^ 2) (g := fun t => w t ^ 2) (cs.pow 2).intervalIntegrable
      (ci.pow 2).intervalIntegrable,← integral_add (f := fun t => s.w t ^ 2 + w t ^ 2) (g := fun t => 2 * (s.w t * w t))
      ((cs.pow 2).add (ci.pow 2)).intervalIntegrable
      (continuousOn_const.mul (cs.mul ci)).intervalIntegrable]
    apply integral_congr
    intro t _
    unfold w
    ring
  · intro z
    have ae := (integral_eq_zero_iff_of_le_of_nonneg_ae ab.le
      (Filter.Eventually.of_forall fun t => sq_nonneg (w t)) (ci.pow 2).intervalIntegrable).mp z
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc] at ae
    have wz : EqOn w 0 (Icc a b) := by
      intro t ht
      exact sq_eq_zero_iff.mp (MeasureTheory.Measure.eqOn_Icc_of_ae_eq
        MeasureTheory.volume ab.ne ae (cw.pow 2) continuousOn_const ht)
    have dc : EqOn d (fun _ => d a) (Icc a b) := by
      intro t ht
      have sub := Icc_subset_Icc (le_refl a) ht.2
      have e := ft ht.1 (fun x hx => (dd x (sub hx)).mono sub) (cw.mono sub)
      rw [integral_congr (g := fun _ => 0) (by rw [uIcc_of_le ht.1]; exact wz.mono sub),
        integral_zero] at e
      exact sub_eq_zero.mp e.symm
    rw [integral_congr (by rw [ui]; exact dc),integral_const,smul_eq_mul] at idd
    have da := (mul_eq_zero.mp idd).resolve_left (sub_ne_zero.mpr ab.ne')
    refine ⟨?_,fun t ht => sub_eq_zero.mp (wz ht)⟩
    intro t ht
    have sub := Icc_subset_Icc (le_refl a) ht.2
    have e := ft ht.1 (fun x hx => (df x (sub hx)).mono sub) (cd.mono sub)
    rw [integral_congr (g := fun _ => d a) (by rw [uIcc_of_le ht.1]; exact dc.mono sub),
      da, integral_zero,fa,sub_zero] at e
    exact sub_eq_zero.mp e.symm
variable {n : ℕ} (a b : Fin (n+1) → ℝ)
abbrev Family (n : ℕ) := Fin (n+1) → Cubic
abbrev Rows (n : ℕ) :=
  (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ

def system : Family n →ₗ[ℝ] Rows n where
  toFun p :=
    (fun i => (poly (p i)).f (a i), fun i => (poly (p i)).f (b i),
     fun i => (poly (p i.castSucc)).d (b i.castSucc) - (poly (p i.succ)).d (a i.succ),
     fun i => (poly (p i.castSucc)).w (b i.castSucc) - (poly (p i.succ)).w (a i.succ),
     (poly (p 0)).w (a 0), (poly (p (Fin.last n))).w (b (Fin.last n)))
  map_add' := by intros; ext <;> simp [poly] <;> ring
  map_smul' := by intros; ext <;> simp [poly] <;> ring

def rhs (y : Fin (n+2) → ℝ) : Rows n :=
  (fun i => y i.castSucc, fun i => y i.succ, 0, 0, 0, 0)

def energy (g : Fin (n+1) → Jet) := ∑ i, bend (g i).w (a i) (b i)

/-- ana.approx.splines.proof (b). Integrals are added over the closed pieces.
The competitor may even be merely piecewise C² with matching first derivatives. -/
theorem minimal (ab : ∀ i, a i < b i) (p : Family n) (y : Fin (n+2) → ℝ)
    (hp : system a b p = rhs y) (g : Fin (n+1) → Jet)
    (hg : ∀ i, Smooth (g i) (a i) (b i))
    (ga : ∀ i, (g i).f (a i) = y i.castSucc)
    (gb : ∀ i, (g i).f (b i) = y i.succ)
    (gd : ∀ i : Fin n, (g i.castSucc).d (b i.castSucc) = (g i.succ).d (a i.succ)) :
    energy a b (poly ∘ p) ≤ energy a b g ∧
    (energy a b (poly ∘ p) = energy a b g → ∀ i,
      EqOn (g i).f (poly (p i)).f (Icc (a i) (b i)) ∧
      EqOn (g i).w (poly (p i)).w (Icc (a i) (b i))) := by
  simp only [system,LinearMap.coe_mk,AddHom.coe_mk,rhs,Prod.mk.injEq,funext_iff,
    Pi.zero_apply,sub_eq_zero] at hp
  obtain ⟨pa,pb,pd,pw,left,right⟩ := hp
  have loc (i) := piece (ab i) (p i) (g i) (hg i)
    ((ga i).trans (pa i).symm) ((gb i).trans (pb i).symm)
  let D i t := (poly (p i)).w t * ((g i).d t - (poly (p i)).d t)
  let H i := bend (fun t => (g i).w t - (poly (p i)).w t) (a i) (b i)
  have cancel : ∑ i, (D i (b i) - D i (a i)) = 0 := by
    rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i => D i (a i))]
    simp only [D,right,left,zero_mul,add_zero,zero_add,sub_eq_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [gd,pd,pw]
  have pyth : energy a b g = energy a b (poly ∘ p) + ∑ i, H i := by
    unfold energy
    calc
      _ = ∑ i, (bend (poly (p i)).w (a i) (b i) + H i + 2*(D i (b i)-D i (a i))) :=
        Finset.sum_congr rfl fun i _ => (loc i).1
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cancel,
        mul_zero,add_zero]; rfl
  have pos : ∀ i ∈ Finset.univ, 0 ≤ H i := fun i _ => (loc i).2.1
  refine ⟨by rw [pyth]; exact le_add_of_nonneg_right (Finset.sum_nonneg pos),?_⟩
  intro eq i
  have zero : ∑ j, H j = 0 := by linarith
  exact (loc i).2.2 ((Finset.sum_eq_zero_iff_of_nonneg pos).mp zero i (Finset.mem_univ _))

private lemma zeroPoly (p : Cubic) {x y : ℝ} (lt : x < y)
    (fx : (poly p).f x = 0) (fy : (poly p).f y = 0)
    (wx : (poly p).w x = 0) (wy : (poly p).w y = 0) : p = 0 := by
  rcases p with ⟨r,s,t,u⟩
  simp only [poly] at *
  have hu : u = 0 := (mul_eq_zero.mp (show u*(y-x) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr lt.ne')
  subst u
  simp at wx
  subst t
  simp at fx fy
  have hs : s = 0 := (mul_eq_zero.mp (show s*(y-x) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr lt.ne')
  subst s
  simp at fx
  subst r
  rfl

/-- ana.approx.splines.proof (a). Unique cubic pieces on successive node intervals,
with their values, two matching derivatives and both natural boundary equations. -/
theorem interpolation (x y : Fin (n+2) → ℝ) (hx : StrictMono x) :
    ∃! p, system (fun i => x i.castSucc) (fun i => x i.succ) p = rhs y := by
  let l := fun i : Fin (n+1) => x i.castSucc
  let r := fun i : Fin (n+1) => x i.succ
  have lt : ∀ i, l i < r i := fun i => hx Fin.castSucc_lt_succ
  have inj : Function.Injective (system l r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have m := minimal l r lt p 0 hp (fun _ => poly 0) (fun _ => smoothPoly _ _ _)
      (by simp [poly]) (by simp [poly]) (by simp [poly])
    have e : energy l r (poly ∘ p) = energy l r (fun _ => poly 0) := by
      apply le_antisymm m.1
      simp only [energy,poly,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero]
      apply Finset.sum_le_sum
      intro i _
      simp only [bend,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
      exact integral_nonneg (lt i).le fun t _ => sq_nonneg _
    funext i
    obtain ⟨ef,ew⟩ := m.2 e i
    have L := left_mem_Icc.mpr (lt i).le
    have R := right_mem_Icc.mpr (lt i).le
    apply zeroPoly _ (lt i)
    · simpa [poly] using (ef L).symm
    · simpa [poly] using (ef R).symm
    · simpa [poly] using (ew L).symm
    · simpa [poly] using (ew R).symm
  have dim : Module.finrank ℝ (Family n) = Module.finrank ℝ (Rows n) := by
    simp [Family,Rows,Cubic,Module.finrank_pi_fintype,Module.finrank_prod]
    ring
  obtain ⟨p,hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj (rhs y)
  exact ⟨p,hp,fun q hq => inj (hq.trans hp.symm)⟩
end

end Arche.Lessons.Approximation.Splines
