import Mathlib
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff
namespace Arche.Lessons.Forms.Poincare

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {n : ℕ}

abbrev J := Icc (0:ℝ) 1
abbrev A (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

lemma diffInt (ho : IsOpen U) (g : E → ℝ → F)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (U ×ˢ J)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in J, g y t) (∫ t in J, fderiv ℝ (g · t) x) x :=
  hasFDerivAt_integral_of_contDiffOn (ho.mem_nhds hx) isCompact_Icc
    (by exact measure_Icc_lt_top.ne) Subset.rfl (hg.of_le (by simp))

lemma smoothInt (ho : IsOpen U) (g : E → ℝ → F)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (U ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in J, g y t) U := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (diffInt ho g hg hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (diffInt ho g hg hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have d : ContDiffOn ℝ ∞ (Function.uncurry (fun x t => fderiv ℝ (g · t) x)) (U ×ˢ J) :=
      (hg.of_le (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).fderiv_left ho
    exact (ih _ d).congr fun x hx => (diffInt ho g hg hx).fderiv

def α (W : E → A E (n+1)) (x : E) (t : ℝ) :=
  t^n • (W (t • x)).curryLeft x
def K (W : E → A E (n+1)) (x : E) := ∫ t in J, α W x t

lemma cs {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    ContDiff ℝ ∞ L := L.contDiff

lemma smoothAlpha (_ho : IsOpen U) (star : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U)
    (W : E → A E (n+1)) (hw : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (Function.uncurry (α W)) (U ×ˢ J) := by
  have h : ContDiffOn ℝ ∞ (fun p : E × ℝ => W (p.2 • p.1)) (U ×ˢ J) :=
    hw.comp (by fun_prop) fun p hp => star p.1 hp.1 p.2 hp.2
  let L : A E (n+1) →L[ℝ] E →L[ℝ] A E n := curryLeftLI.toContinuousLinearMap
  have q : ContDiffOn ℝ ∞ (fun p : E × ℝ => L (W (p.2 • p.1))) (U ×ˢ J) :=
    ContDiff.comp_contDiffOn (cs (F := A E (n+1)) (G := E →L[ℝ] A E n) L) h
  exact (contDiffOn_snd.pow n).smul (q.clm_apply contDiffOn_fst)

lemma linearInt {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℝ] G) (f : ℝ → F) (hf : ContinuousOn f J) :
    L (∫ t in J, f t) = ∫ t in J, L (f t) :=
  (L.integral_comp_comm (hf.integrableOn_Icc (μ := volume))).symm

lemma commute (ho : IsOpen U) (g : E → ℝ → A E n)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (U ×ˢ J)) {x : E} (hx : x ∈ U) :
    extDeriv (fun y => ∫ t in J, g y t) x = ∫ t in J, extDeriv (g · t) x := by
  have d : ContDiffOn ℝ 0 (Function.uncurry (fun y t => fderiv ℝ (g · t) y)) (U ×ˢ J) :=
    (hg.of_le (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).fderiv_left ho
  have hi : ContinuousOn (fun t => fderiv ℝ (g · t) x) J :=
    (d.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hx,ht⟩))
  unfold extDeriv
  rw [(diffInt ho g hg hx).fderiv]
  exact linearInt (F := E →L[ℝ] A E n) (G := A E (n+1)) (alternatizeUncurryFinCLM ℝ E ℝ) _ hi

def H (p : ℝ × E) := p.1 • p.2
def pull (W : E → A E n) (p : ℝ × E) :=
  (W (H p)).compContinuousLinearMap (fderiv ℝ H p)
def T : ℝ × E := (1,0)
def V (v : E) : ℝ × E := (0,v)

lemma dH (p v : ℝ × E) : fderiv ℝ H p v = v.1 • p.2 + p.1 • v.2 := by
  change fderiv ℝ ((Prod.fst : ℝ × E → ℝ) • Prod.snd) p v = _
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul hasFDerivAt_snd).fderiv]
  simp [add_comm]

lemma space (W : E → A E n) (x : E) (t : ℝ) (v : Fin n → E) :
    pull W (t,x) (V ∘ v) = (t^n • W (t • x)) v := by
  simp only [pull,compContinuousLinearMap_apply,Function.comp_def,dH,V,zero_smul,zero_add,H]
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

lemma time (W : E → A E (n+1)) (x : E) (t : ℝ) (v : Fin n → E) :
    pull W (t,x) (Fin.cons T (V ∘ v)) = α W x t v := by
  have he : fderiv ℝ H (t,x) ∘ Fin.cons T (V ∘ v) =
      Fin.cons x (fun j => t • v j) := by
    funext j
    cases j using Fin.cases <;> simp [T,V,dH]
  unfold pull
  rw [compContinuousLinearMap_apply,he]
  change (W (H (t,x))).curryLeft x (fun j => t • v j) = _
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp [α,H]


def β (W : E → A E n) (x : E) (t : ℝ) := t^n • W (t • x)

set_option maxHeartbeats 600000 in
lemma contraction (W : E → A E (n+1)) (x : E) (t : ℝ)
    (hw : ContDiffAt ℝ ∞ W (t • x)) :
    extDeriv (α W · t) x + α (extDeriv W) x t = deriv (β W x) t := by
  have hh : ContDiffAt ℝ ∞ H (t,x) := by unfold H; fun_prop
  have hw' : ContDiffAt ℝ ∞ W (H (t,x)) := hw
  have dp : DifferentiableAt ℝ (pull W) (t,x) :=
    ((hw'.comp _ hh).differentiableAt (by simp)).continuousAlternatingMapCompContinuousLinearMap
      ((hh.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  have da : DifferentiableAt ℝ (α W · t) x := by
    let L : A E (n+1) →L[ℝ] E →L[ℝ] A E n := curryLeftLI.toContinuousLinearMap
    have d := (cs (F := A E (n+1)) (G := E →L[ℝ] A E n) L).contDiffAt.comp x
      (hw.comp x (f := fun y => t • y) (by fun_prop))
    exact (d.clm_apply contDiffAt_id).differentiableAt (by simp) |>.const_smul (t^n)
  have db : DifferentiableAt ℝ (β W x) t :=
    ((show ContDiffAt ℝ ∞ (fun u : ℝ => u^(n+1)) t by fun_prop).smul
      (hw.comp t (f := fun u : ℝ => u • x) (by fun_prop))).differentiableAt (by simp)
  ext v
  let z : Fin (n+2) → ℝ × E := Fin.cons T (V ∘ v)
  have ev (w : Fin (n+1) → ℝ × E) : DifferentiableAt ℝ (fun p => pull W p w) (t,x) :=
    dp.continuousAlternatingMap_apply (g := fun j _ => w j) (fun _ => differentiableAt_const _)
  have h0 : fderiv ℝ (fun p => pull W p (V ∘ v)) (t,x) T = deriv (β W x) t v := by
    have d := ev (V ∘ v)
    have h := d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have hg : (fun p => pull W p (V ∘ v)) ∘ (fun u => (u,x)) =
        (ContinuousAlternatingMap.apply ℝ E ℝ v) ∘ β W x := funext fun u => space W x u v
    rw [hg] at h
    exact h.unique ((ContinuousAlternatingMap.apply ℝ E ℝ v).hasFDerivAt.comp_hasDerivAt t db.hasDerivAt)
  have hs (i : Fin (n+1)) :
      fderiv ℝ (fun p => pull W p (i.succ.removeNth z)) (t,x) (z i.succ) =
      fderiv ℝ (fun y => α W y t (i.removeNth v)) x (v i) := by
    have eq : i.succ.removeNth z = Fin.cons T (V ∘ i.removeNth v) := by
      funext j
      cases j using Fin.cases <;> simp [Fin.removeNth,z,Fin.succ_succAbove_succ]
    have d := ev (i.succ.removeNth z)
    have h := d.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    have he : (fun p => pull W p (i.succ.removeNth z)) ∘ Prod.mk t =
        (fun y => α W y t (i.removeNth v)) := by
      rw [eq]
      exact funext fun y => time W y t _
    rw [he] at h
    rw [h.fderiv]
    simp [z,V]
  have h := extDeriv_apply dp z
  rw [show extDeriv (pull W) (t,x) = pull (extDeriv W) (t,x) from
    extDeriv_pullback (hw'.differentiableAt (by simp)) hh (by simp),
    show pull (extDeriv W) (t,x) z = _ from time (extDeriv W) x t v, Fin.sum_univ_succ] at h
  have hz : (0 : Fin (n+2)).removeNth z = V ∘ v := by funext j; simp [Fin.removeNth,z]
  simp only [hz,show z 0 = T from rfl,h0,hs,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,
    pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib] at h
  rw [_root_.add_apply, extDeriv_apply da,h]
  abel


lemma ft (f g h : ℝ → F) [CompleteSpace F] (hf : ContinuousOn f J) (hg : ContinuousOn g J)
    (hd : ∀ t ∈ J, HasDerivAt h (f t + g t) t) :
    (∫ t in J, f t) + (∫ t in J, g t) = h 1 - h 0 := by
  rw [← integral_add hf.integrableOn_Icc hg.integrableOn_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le zero_le_one])
    ((hf.add hg).intervalIntegrable_of_Icc zero_le_one)

lemma compose {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {g : B → F} {s : Set B}
    {k : WithTop ℕ∞} (h : ContDiffOn ℝ k g s) : ContDiffOn ℝ k (fun x => L (g x)) s :=
  L.contDiff.comp_contDiffOn h

lemma continuousSlice {g : E → ℝ → F} {x : E} (hx : x ∈ U) {k : WithTop ℕ∞}
    (h : ContDiffOn ℝ k (Function.uncurry g) (U ×ˢ J)) : ContinuousOn (g x) J :=
  h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)

lemma smoothD (ho : IsOpen U) (W : E → A E n) (hw : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (extDeriv W) U :=
  compose (F := E →L[ℝ] A E n) (G := A E (n+1)) (alternatizeUncurryFinCLM ℝ E ℝ (n := n))
    ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hw).2

set_option maxHeartbeats 650000 in
/-- ana.forms.poincare.proof, positive degrees. The integral of the time coefficient is smooth
and satisfies the homotopy identity, hence supplies the primitive in the closed case. -/
theorem poincare (ho : IsOpen U) (star : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U)
    (W : E → A E (n+1)) (hw : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (K W) U ∧
    (∀ x ∈ U, extDeriv (K W) x + K (extDeriv W) x = W x) ∧
    (EqOn (extDeriv W) 0 U → EqOn (extDeriv (K W)) W U) := by
  have ha := smoothAlpha ho star W hw
  have hd := smoothAlpha ho star _ (smoothD ho W hw)
  have hc (x : E) (hx : x ∈ U) : extDeriv (K W) x + K (extDeriv W) x = W x := by
    have d : ContDiffOn ℝ 0 (Function.uncurry (fun y t => fderiv ℝ (α W · t) y)) (U ×ˢ J) :=
      (ha.of_le (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).fderiv_left ho
    have cont : ContinuousOn (fun t => extDeriv (α W · t) x) J :=
      continuousSlice (g := fun y t => extDeriv (α W · t) y) hx (k := 0)
        (compose (F := E →L[ℝ] A E n) (G := A E (n+1)) (alternatizeUncurryFinCLM ℝ E ℝ (n := n)) d)
    have cont' : ContinuousOn (α (extDeriv W) x) J :=
      continuousSlice hx hd
    unfold K
    rw [commute ho _ ha hx]
    refine (ft _ _ (β W x) cont cont' ?_).trans (by simp [β])
    intro t ht
    have h := hw.contDiffAt (ho.mem_nhds (star x hx t ht))
    rw [contraction W x t h]
    exact (((show ContDiffAt ℝ ∞ (fun u : ℝ => u^(n+1)) t by fun_prop).smul
      (h.comp t (f := fun u : ℝ => u • x) (by fun_prop))).differentiableAt (by simp)).hasDerivAt
  refine ⟨smoothInt ho _ ha,hc,?_⟩
  intro closed x hx
  have zero : K (extDeriv W) x = 0 := by
    unfold K
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [α,closed (star x hx t ht)]
  simpa only [zero,add_zero] using hc x hx

/-- ana.forms.poincare.proof, degree zero. Integrate along the radial segment. -/
theorem constant (ho : IsOpen U) (star : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (hz : EqOn (fderiv ℝ f) 0 U) :
    ∀ x ∈ U, f x = f 0 := by
  intro x hx
  have d (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun s : ℝ => f (s • x)) 0 t := by
    have h := star x hx t ht
    have q := ((hf.contDiffAt (ho.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
    rw [hz h] at q
    exact q.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s : ℝ => f (s • x)) (f' := fun _ => 0) (by rw [uIcc_of_le zero_le_one]; exact d)
    (by simp)
  simpa [eq_comm,sub_eq_zero] using h

/-- ana.forms.poincare.proof. Evaluation of the integrated alternating map. -/
theorem formula (ho : IsOpen U) (star : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U)
    (W : E → A E (n+1)) (hw : ContDiffOn ℝ ∞ W U) (x : E) (hx : x ∈ U) (v : Fin n → E) :
    K W x v = ∫ t in J, t^n * W (t • x) (Fin.cons x v) := by
  have hc := continuousSlice hx (smoothAlpha ho star W hw)
  exact linearInt (F := A E n) (G := ℝ) (ContinuousAlternatingMap.apply ℝ E ℝ v) _ hc

/-- ana.forms.poincare.proof. Combined conclusions. -/
theorem certificate :
    (∀ (_ : IsOpen U) (_ : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U)
    (W : E → A E (n+1)) (_ : ContDiffOn ℝ ∞ W U) (x : E) (_ : x ∈ U) (v : Fin n → E),
      K W x v = ∫ t in J, t^n * W (t • x) (Fin.cons x v)) ∧
    (∀ (_ : IsOpen U) (_ : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U)
    (W : E → A E (n+1)) (_ : ContDiffOn ℝ ∞ W U),
      ContDiffOn ℝ ∞ (K W) U ∧
    (∀ x ∈ U, extDeriv (K W) x + K (extDeriv W) x = W x) ∧
    (EqOn (extDeriv W) 0 U → EqOn (extDeriv (K W)) W U)) ∧
    (∀ (_ : IsOpen U) (_ : ∀ x ∈ U, ∀ t ∈ J, t • x ∈ U)
    (f : E → ℝ) (_ : ContDiffOn ℝ ∞ f U) (_ : EqOn (fderiv ℝ f) 0 U),
      ∀ x ∈ U, f x = f 0) :=
  ⟨formula, poincare, constant⟩

end Arche.Lessons.Forms.Poincare
