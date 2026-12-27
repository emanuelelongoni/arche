import Mathlib

open Filter Set Topology
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Reflect

def OddPer (L : ℝ) (F : ℝ → ℝ) :=
  Function.Periodic F (2*L) ∧ ∀ x, F (-x) = -F x

variable {L : ℝ} {F d d₂ : ℝ → ℝ}

private lemma allPoints (h : 0 < L) (P : ℝ → Prop)
    (base : ∀ x ∈ Icc 0 L, P x) (neg : ∀ x, P (-x) → P x)
    (shift : ∀ z c : ℝ, ∀ n : ℤ, c = n • (2*L) → P (z-c) → P z) :
    ∀ x, P x := by
  intro x
  obtain ⟨n,m,_⟩ := existsUnique_sub_zsmul_mem_Ico (by linarith : 0 < 2*L) x (-L)
  apply shift x _ n rfl
  obtain ⟨l,r⟩ := m
  by_cases e : 0 ≤ x-n • (2*L)
  · exact base _ ⟨e,by linarith⟩
  · exact neg _ (base _ ⟨by linarith,by linarith⟩)

private lemma reflectCont {s : ℝ} (h : 0 < L)
    (per : Function.Periodic F (2*L)) (par : ∀ x, F x = s*F (-x))
    (c : ContinuousOn F (Icc 0 L)) : Continuous F := by
  have comp {x k : ℝ} {S : Set ℝ} (hx : k-x ∈ Icc 0 L)
      (m : MapsTo (fun z => k-z) S (Icc 0 L)) (p : Function.Periodic F k) :
      ContinuousWithinAt F S x := by
    have e : F = fun z => s * F (k-z) := by
      funext z
      rw [show k-z = -z+k by ring,p]
      exact par z
    have u := ((c _ hx).comp (f := fun z => k-z)
      (continuous_const.sub continuous_id).continuousWithinAt m).const_mul s
    nth_rw 1 [e]
    exact u
  rw [continuous_iff_continuousAt]
  apply allPoints h
  · intro x hx
    rcases hx.1.eq_or_lt with e|l
    · subst x
      have t : ContinuousWithinAt F (Icc (-L) 0) 0 :=
        comp (k := 0) (by simpa using h.le) (by rintro y ⟨a,b⟩; exact ⟨by dsimp;linarith,by dsimp;linarith⟩)
          (fun y => by simp)
      apply (t.union (c _ hx)).continuousAt
      exact mem_of_superset (Icc_mem_nhds (neg_lt_zero.mpr h) h)
        (fun y hy => (le_total y 0).imp (fun e => ⟨hy.1,e⟩) (fun e => ⟨e,hy.2⟩))
    rcases hx.2.eq_or_lt with e|r
    · subst x
      have t : ContinuousWithinAt F (Icc L (2*L)) L :=
        comp (k := 2*L) (by constructor <;> linarith)
          (by rintro y ⟨a,b⟩; exact ⟨by dsimp;linarith,by dsimp;linarith⟩) per
      apply ((c _ hx).union t).continuousAt
      exact mem_of_superset (Icc_mem_nhds h (by linarith : L < 2*L))
        (fun y hy => (le_total y L).imp (fun e => ⟨hy.1,e⟩) (fun e => ⟨e,hy.2⟩))
    exact (c _ hx).continuousAt (Icc_mem_nhds l r)
  · intro x u
    rw [show F = fun y => s * F (-y) from funext par]
    exact (u.comp (continuousAt_id.neg)).const_mul _
  · rintro x _ n rfl u
    have eq : (fun y => F (y-n • (2*L))) = F := funext (per.zsmul n).sub_eq
    rw [← eq]
    exact u.comp (f := fun z => z - n • (2*L)) (continuousAt_id.sub continuousAt_const)

private lemma reflectDeriv {s : ℝ} (h : 0 < L)
    (per : Function.Periodic F (2*L)) (par : ∀ x, F x = s*F (-x))
    (a : ∀ x ∈ Icc 0 L, HasDerivWithinAt F (d x) (Icc 0 L) x)
    (l0 : s * (d 0 * -1) = d 0) (lL : s * (d L * -1) = d L) :
    Differentiable ℝ F ∧ EqOn (deriv F) d (Icc 0 L) := by
  have comp {x k : ℝ} {S : Set ℝ} (hx : x ∈ Icc 0 L) (kk : k-x=x)
      (u : s * (d x * -1) = d x)
      (m : MapsTo (fun z => k-z) S (Icc 0 L)) (p : Function.Periodic F k) :
      HasDerivWithinAt F (d x) S x := by
    have e : (fun z => s * F (k-z)) = F := by
      funext z
      rw [show k-z = -z+k by ring,p]
      exact (par z).symm
    have w : HasDerivWithinAt F (d x) (Icc 0 L) (k-x) := by rw [kk]; exact a x hx
    have v := (w.comp x ((hasDerivAt_id' x).const_sub k).hasDerivWithinAt m).const_mul s
    rw [u] at v
    rw [← e]
    exact v
  have base (x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt F (d x) x := by
    rcases hx.1.eq_or_lt with e|l
    · subst x
      have t : HasDerivWithinAt F (d 0) (Icc (-L) 0) 0 :=
        comp hx (k := 0) (by simp) l0
          (by rintro y ⟨a,b⟩; exact ⟨by dsimp;linarith,by dsimp;linarith⟩)
          (fun y => by simp)
      apply (t.union (a _ hx)).hasDerivAt
      exact mem_of_superset (Icc_mem_nhds (neg_lt_zero.mpr h) h)
        (fun y hy => (le_total y 0).imp (fun e => ⟨hy.1,e⟩) (fun e => ⟨e,hy.2⟩))
    rcases hx.2.eq_or_lt with e|r
    · subst x
      have t : HasDerivWithinAt F (d L) (Icc L (2*L)) L :=
        comp hx (k := 2*L) (by ring) lL
          (by rintro y ⟨a,b⟩; exact ⟨by dsimp;linarith,by dsimp;linarith⟩) per
      apply ((a _ hx).union t).hasDerivAt
      exact mem_of_superset (Icc_mem_nhds h (by linarith : L < 2*L))
        (fun y hy => (le_total y L).imp (fun e => ⟨hy.1,e⟩) (fun e => ⟨e,hy.2⟩))
    exact (a _ hx).hasDerivAt (Icc_mem_nhds l r)
  refine ⟨allPoints h (fun x => DifferentiableAt ℝ F x)
    (fun x hx => (base x hx).differentiableAt) ?_ ?_,fun x hx => (base x hx).deriv⟩
  · intro x u
    rw [show F = fun y => s * F (-y) from funext par]
    exact (u.comp x (differentiableAt_id.neg)).const_mul _
  · rintro x _ n rfl u
    have eq : (fun y => F (y-n • (2*L))) = F := funext (per.zsmul n).sub_eq
    rw [← eq]
    exact u.comp x (differentiableAt_id.sub (differentiableAt_const _))

private lemma periodicDeriv (p : Function.Periodic F (2*L)) :
    Function.Periodic (deriv F) (2*L) := by
  intro x
  rw [← deriv_comp_add_const,show (fun y => F (y+2*L)) = F from funext p]

private lemma parityDeriv {s : ℝ} (p : ∀ x, F x = s*F (-x)) :
    ∀ x, deriv F x = -s * deriv F (-x) := by
  intro x
  have e := congrArg (fun f : ℝ → ℝ => deriv f x) (funext p)
  change deriv F x = deriv (fun y => s*F (-y)) x at e
  rw [deriv_const_mul_field,deriv_comp_neg] at e
  rw [e]
  ring

theorem cont (h : 0 < L) (p : OddPer L F) (c : ContinuousOn F (Icc 0 L)) : Continuous F :=
  reflectCont (s := -1) h p.1 (fun x => by simp [p.2]) c

theorem one (h : 0 < L) (p : OddPer L F) (c : ContinuousOn d (Icc 0 L))
    (a : ∀ x ∈ Icc 0 L, HasDerivWithinAt F (d x) (Icc 0 L) x) : ContDiff ℝ 1 F := by
  have e : ∀ x, F x = -1*F (-x) := fun x => by simp [p.2]
  obtain ⟨df,eq⟩ := reflectDeriv h p.1 e a (by ring) (by ring)
  exact contDiff_one_iff_deriv.mpr ⟨df,reflectCont h (periodicDeriv p.1)
    (parityDeriv e) (c.congr eq)⟩

theorem two (h : 0 < L) (p : OddPer L F) (c : ContinuousOn d₂ (Icc 0 L))
    (a : ∀ x ∈ Icc 0 L, HasDerivWithinAt F (d x) (Icc 0 L) x)
    (b : ∀ x ∈ Icc 0 L, HasDerivWithinAt d (d₂ x) (Icc 0 L) x)
    (l : d₂ 0 = 0) (r : d₂ L = 0) : ContDiff ℝ 2 F := by
  have e : ∀ x, F x = -1*F (-x) := fun x => by simp [p.2]
  obtain ⟨df,eq⟩ := reflectDeriv h p.1 e a (by ring) (by ring)
  have a' (x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivWithinAt (deriv F) (d₂ x) (Icc 0 L) x :=
    (b x hx).congr (fun _ hy => eq hy) (eq hx)
  obtain ⟨ddf,eq'⟩ := reflectDeriv h (periodicDeriv p.1) (parityDeriv e) a'
    (by simp [l]) (by simp [r])
  exact (contDiff_succ_iff_deriv (n := 1)).mpr ⟨df,by simp,contDiff_one_iff_deriv.mpr
    ⟨ddf,reflectCont h (periodicDeriv (periodicDeriv p.1)) (parityDeriv (parityDeriv e)) (c.congr eq')⟩⟩

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Reflect
