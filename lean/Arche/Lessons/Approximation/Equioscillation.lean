import Mathlib

open Polynomial Set
namespace Arche.Lessons.Approximation.Equioscillation

open scoped Polynomial
noncomputable section

/-- Starting at the first extremum, either find enough groups or construct
a signed product separating the groups, with no zeros left of the first. -/
lemma groups (e : ℝ → ℝ) (he : Continuous e) (E : ℝ) (pos : 0 < E)
    (n : ℕ) (S : Set ℝ) (hs : IsCompact S) (m : ℝ) (hm : IsLeast S m)
    (val : ∀ t ∈ S, |e t| = E) :
    (∃ z : Fin (n+2) → ℝ, StrictMono z ∧ ∀ i, z i ∈ S ∧ e (z i) = (-1)^i.val * e m) ∨
    (∃ q : ℝ[X], q.natDegree ≤ n ∧ (∀ t ∈ S, 0 < e t * q.eval t) ∧
      ∀ t ≤ m, 0 < e m * q.eval t) := by
  induction n generalizing S m
  case zero =>
    have nz : e m ≠ 0 := abs_pos.mp ((val m hm.1).symm ▸ pos : 0 < |e m|)
    have cases (t) (ht : t ∈ S) : e t = e m ∨ e t = -e m :=
      abs_eq_abs.mp ((val t ht).trans (val m hm.1).symm)
    by_cases ex : (S ∩ {t | e t = -e m}).Nonempty
    case neg =>
      right
      refine ⟨C (e m), by simp, ?_, ?_⟩
      · intro t ht
        have h := (cases t ht).resolve_right (fun h => ex ⟨t, ht, h⟩)
        rw [eval_C, h]; exact mul_self_pos.mpr nz
      · intro t _
        rw [eval_C]; exact mul_self_pos.mpr nz
    obtain ⟨y, ⟨hy, ey⟩, miny⟩ := (hs.inter_right (isClosed_eq he continuous_const)).exists_isMinOn
      ex continuous_id.continuousOn
    change e y = -e m at ey
    have my : m < y := lt_of_le_of_ne (hm.2 hy) (by intro h; rw [← h] at ey; exact nz (by linarith))
    left
    refine ⟨![m,y], ?_, ?_⟩
    · exact Fin.strictMono_cons.mpr ⟨by intro i; fin_cases i; exact my, by intro i j h; omega⟩
    · intro i
      fin_cases i <;> simp [hm.1, hy, ey]
  case succ n ih =>
    have nz : e m ≠ 0 := abs_pos.mp ((val m hm.1).symm ▸ pos : 0 < |e m|)
    have cases (t) (ht : t ∈ S) : e t = e m ∨ e t = -e m :=
      abs_eq_abs.mp ((val t ht).trans (val m hm.1).symm)
    by_cases ex : (S ∩ {t | e t = -e m}).Nonempty
    case neg =>
      right
      refine ⟨C (e m), by simp, ?_, ?_⟩
      · intro t ht
        have h := (cases t ht).resolve_right (fun h => ex ⟨t, ht, h⟩)
        rw [eval_C, h]; exact mul_self_pos.mpr nz
      · intro t _
        rw [eval_C]; exact mul_self_pos.mpr nz
    obtain ⟨y, ⟨hy, ey⟩, miny⟩ := (hs.inter_right (isClosed_eq he continuous_const)).exists_isMinOn
      ex continuous_id.continuousOn
    change e y = -e m at ey
    have my : m < y := lt_of_le_of_ne (hm.2 hy) (by intro h; rw [← h] at ey; exact nz (by linarith))
    let R := S ∩ Ici y
    have first : IsLeast R y := ⟨⟨hy, self_mem_Ici⟩, fun _ h => h.2⟩
    rcases ih R (hs.inter_right isClosed_Ici) y first (fun t ht => val t ht.1) with
      ⟨z,hz,vz⟩ | ⟨q,dq,pq,lq⟩
    · left
      refine ⟨Fin.cons m z, Fin.strictMono_cons.mpr ⟨fun i => my.trans_le (vz i).1.2, hz⟩, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => simp [hm.1]
      | succ i =>
        rw [Fin.cons_succ]
        refine ⟨(vz i).1.1, ?_⟩
        rw [(vz i).2, ey, Fin.val_succ, pow_succ]; ring
    right
    obtain ⟨u, ⟨⟨hu, uy⟩, eu⟩, maxu⟩ :=
      ((hs.inter_right (isClosed_Iic (a := y))).inter_right (isClosed_eq he (continuous_const (y := e m)))).exists_isMaxOn
        (by exact ⟨m, ⟨hm.1, my.le⟩, rfl⟩) continuous_id.continuousOn
    have lt : u < y := lt_of_le_of_ne uy (by
      intro h; change e u = e m at eu; rw [h, ey] at eu; exact nz (by linarith))
    obtain ⟨c, uc, cy⟩ := exists_between lt
    have leftq (t) (ht : t ≤ u) : 0 < e m * ((t-c)*q.eval t) := by
      have h := lq t (ht.trans lt.le)
      rw [ey] at h
      nlinarith [mul_pos (sub_pos.mpr (ht.trans_lt uc)) h]
    refine ⟨(X-C c)*q, ?_, ?_, ?_⟩
    · apply natDegree_mul_le.trans
      rw [natDegree_X_sub_C]; omega
    · intro t ht
      rw [eval_mul, eval_sub, eval_X, eval_C]
      rcases lt_or_ge t y with ty | ty
      · have et := (cases t ht).resolve_right (fun h => ty.not_ge (miny ⟨ht,h⟩))
        rw [et]
        exact leftq t (maxu ⟨⟨ht, ty.le⟩, et⟩)
      · rw [mul_left_comm]
        exact mul_pos (sub_pos.mpr (cy.trans_le ty)) (pq t ⟨ht,ty⟩)
    · intro t ht
      rw [eval_mul, eval_sub, eval_X, eval_C]
      exact leftq t (ht.trans (hm.2 hu))

lemma improve {a b E : ℝ} (pos : 0 < E) (e : ℝ → ℝ) (he : Continuous e)
    (bound : ∀ t ∈ Icc a b, |e t| ≤ E) (hit : ∃ t ∈ Icc a b, |e t| = E)
    (q : ℝ[X]) (good : ∀ t ∈ Icc a b, |e t| = E → 0 < e t * q.eval t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, |e t - δ*q.eval t| < E := by
  let S := Icc a b ∩ {t | |e t| = E}
  obtain ⟨x,hx,mn⟩ := (isCompact_Icc.inter_right (isClosed_eq he.abs continuous_const) :
    IsCompact S).exists_isMinOn (by obtain ⟨t,ht,v⟩ := hit; exact ⟨t,ht,v⟩)
    (he.mul q.continuous).continuousOn
  let η := e x * q.eval x / 2
  have hp := good x hx.1 hx.2
  have ep : 0 < η := half_pos hp
  obtain ⟨y,_,mx⟩ := isCompact_Icc.exists_isMaxOn (show (Icc a b).Nonempty from ⟨x,hx.1⟩)
    q.continuous.abs.continuousOn
  let Q := |q.eval y|
  have qp : 0 ≤ Q := abs_nonneg _
  let B := Icc a b ∩ {t | e t * q.eval t ≤ η}
  have gap : ∃ M < E, ∀ t ∈ B, |e t| ≤ M := by
    by_cases h : B.Nonempty
    · obtain ⟨z,hz,mz⟩ := (isCompact_Icc.inter_right
        (isClosed_le (he.mul q.continuous) continuous_const) : IsCompact B).exists_isMaxOn h
        he.abs.continuousOn
      refine ⟨_, lt_of_le_of_ne (bound z hz.1) ?_, mz⟩
      intro eq
      have l : e x*q.eval x ≤ e z*q.eval z := mn (show z ∈ S from ⟨hz.1,eq⟩)
      have r : e z*q.eval z ≤ η := hz.2
      unfold η at r; linarith
    · exact ⟨0, pos, fun t ht => (h ⟨t,ht⟩).elim⟩
  obtain ⟨M,lt,hM⟩ := gap
  obtain ⟨δ,dp,dl⟩ := exists_between (lt_min (div_pos ep (show 0 < Q^2+1 by positivity))
    (div_pos (sub_pos.mpr lt) (show 0 < Q+1 by positivity)))
  have d1 := (lt_div_iff₀ (show 0 < Q^2+1 by positivity)).mp (lt_min_iff.mp dl).1
  have d2 := (lt_div_iff₀ (show 0 < Q+1 by positivity)).mp (lt_min_iff.mp dl).2
  refine ⟨δ,dp,?_⟩
  intro t ht
  have qt : |q.eval t| ≤ Q := mx ht
  rcases le_or_gt (e t * q.eval t) η with h | h
  · have l := abs_sub (e t) (δ*q.eval t)
    rw [abs_mul, abs_of_pos dp] at l
    linarith [hM t ⟨ht,h⟩, mul_le_mul_of_nonneg_left qt dp.le]
  · have r := pow_le_pow_left₀ (abs_nonneg _) qt 2
    have u := pow_le_pow_left₀ (abs_nonneg _) (bound t ht) 2
    rw [sq_abs] at r u
    apply lt_of_pow_lt_pow_left₀ 2 pos.le
    rw [sq_abs]
    have v : δ * (q.eval t)^2 < e t * q.eval t := by
      linarith [mul_le_mul_of_nonneg_left r dp.le]
    nlinarith [mul_lt_mul_of_pos_left v dp, mul_pos dp (ep.trans h)]

variable {a b : ℝ}

def restrictPoly (a b : ℝ) : ℝ[X] →ₗ[ℝ] C(Icc a b, ℝ) where
  toFun p := ⟨fun x => p.eval x.val, p.continuous.comp continuous_subtypeVal⟩
  map_add' p q := by ext x; exact eval_add
  map_smul' c p := by ext x; exact eval_smul _ _ _

def Best (n : ℕ) (f : C(Icc a b, ℝ)) (p : ℝ[X]) :=
  ∀ q ∈ degreeLT ℝ (n+1), ‖f - restrictPoly a b p‖ ≤ ‖f - restrictPoly a b q‖

lemma existsBest (n : ℕ) (f : C(Icc a b, ℝ)) :
    ∃ p ∈ degreeLT ℝ (n+1), Best n f p := by
  let L := (restrictPoly a b).comp (degreeLT ℝ (n+1)).subtype
  let V := LinearMap.range L
  let : FiniteDimensional ℝ (degreeLT ℝ (n+1)) :=
    FiniteDimensional.of_injective _ (degreeLTEquiv ℝ (n+1)).injective
  let : FiniteDimensional ℝ V := by unfold V; infer_instance
  let B := Metric.closedBall (0 : V) (2*‖f‖)
  have z : (0 : V) ∈ B := Metric.mem_closedBall_self (by positivity)
  obtain ⟨v, _, mn⟩ := (isCompact_closedBall _ _).exists_isMinOn
    (show B.Nonempty from ⟨0,z⟩) (f := fun u : V => ‖f-u.val‖)
    (by fun_prop)
  obtain ⟨p,hp⟩ := v.property
  refine ⟨p.val,p.property,?_⟩
  intro q hq
  let u := L.rangeRestrict ⟨q,hq⟩
  change ‖f-L p‖ ≤ ‖f-u.val‖
  rw [hp]
  by_cases hu : u ∈ B
  · exact mn hu
  · have h : 2*‖f‖ < ‖u.val‖ := by
      change 2*‖f‖ < ‖u‖
      simpa [B, Metric.mem_closedBall] using hu
    have l : ‖f-v.val‖ ≤ ‖f-(0:V).val‖ := mn z
    simp at l
    linarith [norm_sub_norm_le u.val f, norm_sub_rev u.val f]

def Alternates (n : ℕ) (e : C(Icc a b, ℝ)) :=
  ∃ z : Fin (n+2) → Icc a b, StrictMono z ∧ ∀ i,
    |e (z i)| = ‖e‖ ∧ e (z i) = (-1)^i.val * e (z 0)

lemma crossing (d : ℝ[X]) {x y : ℝ} (lt : x < y)
    (h : d.eval x < 0 ∧ 0 < d.eval y ∨ d.eval y < 0 ∧ 0 < d.eval x) :
    ∃ t ∈ Ioo x y, d.eval t = 0 := by
  have v : ∃ t ∈ Icc x y, d.eval t = 0 := by
    rcases h with l | l
    · exact intermediate_value_Icc lt.le d.continuous.continuousOn ⟨l.1.le,l.2.le⟩
    · exact intermediate_value_Icc' lt.le d.continuous.continuousOn ⟨l.1.le,l.2.le⟩
  obtain ⟨t,ht,eq⟩ := v
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,eq⟩ <;>
    rintro rfl <;> rcases h with l | l <;> linarith

lemma sufficient (n : ℕ) (f : C(Icc a b, ℝ)) (p : ℝ[X])
    (hp : p ∈ degreeLT ℝ (n+1)) (alt : Alternates n (f-restrictPoly a b p)) :
    Best n f p := by
  intro q hq
  by_contra! better
  let g := f-restrictPoly a b p
  let d := q-p
  obtain ⟨z,hz,h⟩ := alt
  have small (i) : |g (z i) - d.eval (z i).val| < ‖g‖ := by
    have l := ((f-restrictPoly a b q).norm_coe_le_norm (z i)).trans_lt better
    change |f (z i) - q.eval (z i).val| < ‖g‖ at l
    change |f (z i) - p.eval (z i).val - (q-p).eval (z i).val| < ‖g‖
    rw [eval_sub, show ∀ a b c : ℝ, a-b-(c-b) = a-c by intros; ring]
    exact l
  have roots (i : Fin (n+1)) :
      ∃ t ∈ Ioo (z i.castSucc).val (z i.succ).val, d.eval t = 0 := by
    apply crossing d (hz Fin.castSucc_lt_succ)
    have neg : g (z i.succ) = -g (z i.castSucc) := by
      unfold g
      rw [(h _).2, (h i.castSucc).2, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
    have x := abs_lt.mp (small i.castSucc)
    have y := abs_lt.mp (small i.succ)
    have eq : |g (z i.castSucc)| = ‖g‖ := (h _).1
    rcases le_total 0 (g (z i.castSucc)) with l | l
    · rw [abs_of_nonneg l] at eq
      right; constructor <;> linarith
    · rw [abs_of_nonpos l] at eq
      left; constructor <;> linarith
  choose t ht et using roots
  have mono : StrictMono t := by
    intro i j hij
    exact (ht i).2.trans_le (le_trans (show (z i.succ).val ≤ (z j.castSucc).val from
      hz.monotone (show i.succ ≤ j.castSucc from hij)) (ht j).1.le)
  have eq : q = p := by
    apply eq_of_degree_sub_lt_of_eval_index_eq Finset.univ mono.injective.injOn
    · simpa only [Finset.card_univ, Fintype.card_fin] using
        (mem_degreeLT.mp (Submodule.sub_mem _ hq hp))
    · intro i _
      exact sub_eq_zero.mp (by rw [← eval_sub]; exact et i)
  subst q; exact lt_irrefl _ better

lemma necessary (ab : a < b) (n : ℕ) (f : C(Icc a b, ℝ)) (p : ℝ[X])
    (hp : p ∈ degreeLT ℝ (n+1)) (pos : 0 < ‖f-restrictPoly a b p‖)
    (best : Best n f p) : Alternates n (f-restrictPoly a b p) := by
  let g := f-restrictPoly a b p
  let e : ℝ → ℝ := g ∘ projIcc a b ab.le
  have he : Continuous e := g.continuous.comp continuous_projIcc
  have ev (t : ℝ) (ht : t ∈ Icc a b) : e t = g ⟨t,ht⟩ := by
    simp only [e, Function.comp_apply, projIcc_of_mem _ ht]
  have bound (t) (ht : t ∈ Icc a b) : |e t| ≤ ‖g‖ := by
    rw [ev t ht]; exact g.norm_coe_le_norm _
  have hit : ∃ t ∈ Icc a b, |e t| = ‖g‖ := by
    by_contra! h
    exact (lt_irrefl ‖g‖) ((ContinuousMap.norm_lt_iff _ pos).mpr fun t => by
      have l := lt_of_le_of_ne (bound t t.property) (h t t.property)
      rw [ev _ t.property] at l; exact l)
  let S := Icc a b ∩ {t | |e t| = ‖g‖}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_eq he.abs continuous_const)
  obtain ⟨m,hm,least⟩ := compact.exists_isMinOn
    (by obtain ⟨t,ht,v⟩ := hit; exact ⟨t,ht,v⟩) continuous_id.continuousOn
  rcases groups e he ‖g‖ pos n S compact m ⟨hm, fun _ h => least h⟩ (fun _ h => h.2) with
    ⟨z,hz,h⟩ | ⟨q,dq,pq,_⟩
  · refine ⟨fun i => ⟨z i,(h i).1.1⟩, fun _ _ l => hz l, ?_⟩
    intro i
    change |g ⟨z i,_⟩| = ‖g‖ ∧ g ⟨z i,_⟩ = _ * g ⟨z 0,_⟩
    rw [← ev, ← ev]
    exact ⟨(h i).1.2, by rw [(h i).2, (h 0).2]; simp⟩
  · obtain ⟨δ,_,better⟩ := improve pos e he bound hit q (fun t ht eq => pq t ⟨ht,eq⟩)
    have hq : q ∈ degreeLT ℝ (n+1) := mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le dq))
    refine ((best (p + δ • q) (Submodule.add_mem _ hp (Submodule.smul_mem _ δ hq))).not_gt ?_).elim
    apply (ContinuousMap.norm_lt_iff _ pos).mpr
    intro t
    have l := better t t.property
    rw [ev _ t.property] at l
    rw [map_add, map_smul, ← sub_sub]
    exact l

lemma unique (ab : a < b) (n : ℕ) (f : C(Icc a b, ℝ)) (p q : ℝ[X])
    (hp : p ∈ degreeLT ℝ (n+1)) (hq : q ∈ degreeLT ℝ (n+1))
    (bp : Best n f p) (bq : Best n f q) : p = q := by
  let L := restrictPoly a b
  let E := ‖f-L p‖
  have eq : ‖f-L q‖ = E := le_antisymm (bq p hp) (bp q hq)
  rcases (norm_nonneg (f-L p)).eq_or_lt with z | pos
  · have u := sub_eq_zero.mp (norm_eq_zero.mp z.symm)
    have v := sub_eq_zero.mp (norm_eq_zero.mp (eq.trans z.symm))
    apply eq_of_infinite_eval_eq
    apply (Icc_infinite ab).mono
    intro x hx
    exact DFunLike.congr_fun (u.symm.trans v) ⟨x,hx⟩
  let r := (1/2:ℝ) • (p+q)
  have hr : r ∈ degreeLT ℝ (n+1) := Submodule.smul_mem _ _ (Submodule.add_mem _ hp hq)
  have avg (t : Icc a b) : (f-L r) t = ((f-L p) t + (f-L q) t)/2 := by
    simp [r, map_smul]; ring
  have bounds (t : Icc a b) : |(f-L p) t| ≤ E ∧ |(f-L q) t| ≤ E :=
    ⟨(f-L p).norm_coe_le_norm _, ((f-L q).norm_coe_le_norm _).trans_eq eq⟩
  have er : ‖f-L r‖ = E := by
    apply le_antisymm _ (bp r hr)
    apply (ContinuousMap.norm_le _ pos.le).mpr
    intro t
    rw [Real.norm_eq_abs, avg]
    obtain ⟨l,u⟩ := abs_le.mp (bounds t).1
    obtain ⟨l',u'⟩ := abs_le.mp (bounds t).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have br : Best n f r := fun s hs => er.le.trans (bp s hs)
  obtain ⟨t,mt,vt⟩ := necessary ab n f r hr (er.symm ▸ pos : 0 < ‖f-L r‖) br
  have inj : Function.Injective (fun i => (t i).val) :=
    fun _ _ h => mt.injective (Subtype.ext h)
  apply eq_of_degree_sub_lt_of_eval_index_eq Finset.univ inj.injOn
  · rw [Finset.card_univ, Fintype.card_fin]
    exact (mem_degreeLT.mp (Submodule.sub_mem _ hp hq)).trans
      (by exact_mod_cast (show n+1 < n+2 by omega))
  intro i _
  have ext : |(f-L r) (t i)| = E := (vt i).1.trans er
  rw [avg] at ext
  obtain ⟨l,u⟩ := abs_le.mp (bounds (t i)).1
  obtain ⟨l',u'⟩ := abs_le.mp (bounds (t i)).2
  have same : (f-L p) (t i) = (f-L q) (t i) := by
    rw [abs_eq pos.le] at ext
    rcases ext with h | h <;> linarith
  change f (t i) - p.eval (t i).val = f (t i) - q.eval (t i).val at same
  linarith

/-- ana.approx.equioscillation.proof. Existence, uniqueness and the positive-error criterion. -/
theorem certificate (ab : a < b) (n : ℕ) (f : C(Icc a b, ℝ)) :
    (∃! p, p ∈ degreeLT ℝ (n+1) ∧ Best n f p) ∧
    ∀ p ∈ degreeLT ℝ (n+1), 0 < ‖f-restrictPoly a b p‖ →
      (Best n f p ↔ Alternates n (f-restrictPoly a b p)) := by
  obtain ⟨p,hp,bp⟩ := existsBest n f
  exact ⟨⟨p,⟨hp,bp⟩,fun q h => unique ab n f q p h.1 hp h.2 bp⟩,
    fun q h pos => ⟨necessary ab n f q h pos, sufficient n f q h⟩⟩

end
end Arche.Lessons.Approximation.Equioscillation
