import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.FiniteOrbit

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame
open Atlas Topology Set Filter FiniteOrbit
open Arche.Lessons.RiemannSurfaces.Shared
noncomputable section

abbrev V := Fin 2 → ℂ

/-- Both charts use the order (squared coordinate, slope). -/
def x (p : P) : L := ⟨patch 1 p,1,by decide,p,rfl⟩
def y (p : P) : L := ⟨patch 0 p.swap,0,by decide,p.swap,rfl⟩

def plane (i : Fin 2) : P ≃ₜ {z : L // z.val ∈ domain i.val} where
  toFun p := ⟨⟨patch i p,i,i.isLt,p,rfl⟩,inside _ _⟩
  invFun z := coords i z.val.val
  left_inv p := recover _ _
  right_inv z := Subtype.ext (Subtype.ext (inverse _ z.val.property z.property))
  continuous_toFun := ((continuous_patch i).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hf : Continuous (fun z : {z : L // z.val ∈ domain i.val} =>
        (⟨z.val.val,z.property⟩ : domain i.val)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact (continuous_coords i).domRestrict.comp hf

lemma plane_open (i : Fin 2) :
    IsOpenEmbedding (fun p => (plane i p).val) :=
  (((open_domain i).preimage (continuous_subtypeVal (p := fun z => z ∈ Y 2))).isOpenEmbedding_subtypeVal).comp
    (plane i).isOpenEmbedding

lemma x_open : IsOpenEmbedding x := plane_open 1
lemma y_open : IsOpenEmbedding y := (plane_open 0).comp (Homeomorph.prodComm ℂ ℂ).isOpenEmbedding

lemma cover (z : L) : (∃ p, x p = z) ∨ ∃ p, y p = z := by
  obtain ⟨k,hk,p,he⟩ := z.property
  interval_cases k
  · exact Or.inr ⟨p.swap,Subtype.ext he⟩
  · exact Or.inl ⟨p,Subtype.ext he⟩

lemma y_x (w t : ℂ) (h : t ≠ 0) : y (w,t) = x (w*t^2,t⁻¹) := by
  apply Subtype.ext
  rw [mul_comm w]
  exact Atlas.step 0 t w h

lemma x_ne_y_zero (p : P) (w : ℂ) : x p ≠ y (w,0) := by
  intro h
  have he := congrArg (fun z : L => z.val.2 1) h
  change (patch 1 p).2 1 = (patch 0 (0,w)).2 (0+1) at he
  rw [leftcoord,rightcoord] at he
  exact (inside 1 p).2 ((leftcoord _ _).trans he)

/-- A point represented by the vector √w · u and the line through u. -/
def make (w : ℂ) (u : V) : L :=
  if u 0 ≠ 0 then x (w * (u 0)^2, u 1 / u 0)
  else y (w * (u 1)^2, u 0 / u 1)

lemma make_x (w : ℂ) (u : V) (hu : u 0 ≠ 0) :
    make w u = x (w * (u 0)^2, u 1 / u 0) := ite_eq_left hu

lemma make_y (w : ℂ) (u : V) (hu : u 1 ≠ 0) :
    make w u = y (w * (u 1)^2, u 0 / u 1) := by
  by_cases h : u 0 ≠ 0
  · rw [make_x _ _ h, y_x _ _ (div_ne_zero h hu), inv_div]
    congr 2
    field_simp
  exact ite_eq_right h

lemma nonzero {u : V} (hu : u ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra! h
  exact hu (by funext i; fin_cases i <;> [exact h.1; exact h.2])

lemma make_scale (w : ℂ) (u : V) (a : ℂ) (ha : a ≠ 0) :
    make w (a • u) = make (w*a^2) u := by
  simp only [make, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right ha,
    mul_pow, mul_div_mul_left _ _ ha, mul_assoc]

@[simp] lemma make_one_x (w t : ℂ) : make w ![1,t] = x (w,t) := by simp [make]
@[simp] lemma make_one_y (w t : ℂ) : make w ![t,1] = y (w,t) := by
  rw [make_y _ _ (by simp)]
  simp

lemma all_make (z : L) : ∃ w u, u ≠ 0 ∧ make w u = z := by
  rcases cover z with ⟨⟨w,t⟩,rfl⟩|⟨⟨w,t⟩,rfl⟩
  · exact ⟨w, ![1,t],fun h => one_ne_zero (congrFun h 0), make_one_x _ _⟩
  · exact ⟨w, ![t,1],fun h => one_ne_zero (congrFun h 1), make_one_y _ _⟩

lemma proj_make (w : ℂ) (u : V) (hu : u ≠ 0) :
    proj 2 (make w u).val = (w * u 0 ^ 2,w * u 1 ^ 2,w * u 0 * u 1) := by
  rcases nonzero hu with h|h
  · rw [make_x _ _ h]
    simp only [x,formula (by decide : 1 < 2),Nat.reduceSub,pow_zero,pow_one,mul_one,Prod.mk.injEq]
    constructor
    · trivial
    constructor <;> field_simp
  · rw [make_y _ _ h]
    simp only [y,Prod.swap_prod_mk,formula (by decide : 0 < 2),Nat.reduceSub,pow_zero,pow_one,
      mul_one,Prod.mk.injEq]
    constructor
    · field_simp
    exact ⟨trivial,by field_simp⟩

def act (e : V ≃ₗ[ℂ] V) (z : L) : L := by
  classical
  exact if z.val ∈ domain 1 then
    make (coords 1 z.val).1 (e ![1,(coords 1 z.val).2])
  else make (coords 0 z.val).2 (e ![(coords 0 z.val).1,1])

lemma act_x (e : V ≃ₗ[ℂ] V) (p : P) :
    act e (x p) = make p.1 (e ![1,p.2]) := by simp [act,x,inside]

lemma act_y (e : V ≃ₗ[ℂ] V) (p : P) :
    act e (y p) = make p.1 (e ![p.2,1]) := by
  obtain ⟨w,t⟩ := p
  by_cases ht : t = 0
  · subst t
    have h : (y (w,0)).val ∉ domain 1 :=
      fun h => x_ne_y_zero _ _ (Subtype.ext (inverse _ (y (w,0)).property h))
    rw [act,ite_eq_right h]
    simp [y]
  rw [y_x w t ht,act_x]
  have hv : (![t,1] : V) = t • (![1,t⁻¹] : V) := by
    funext j
    fin_cases j <;> simp [ht]
  simp only [hv,map_smul,make_scale _ _ _ ht]

lemma act_make (e : V ≃ₗ[ℂ] V) (w : ℂ) (u : V) (hu : u ≠ 0) :
    act e (make w u) = make w (e u) := by
  rcases nonzero hu with h|h
  · rw [make_x _ _ h,act_x]
    have hv : u = u 0 • (![1,u 1/u 0] : V) := by
      funext j
      fin_cases j <;> simp [mul_div_cancel₀ _ h]
    conv_rhs => rw [hv,map_smul,make_scale _ _ _ h]
  · rw [make_y _ _ h,act_y]
    have hv : u = u 1 • (![u 0/u 1,1] : V) := by
      funext j
      fin_cases j <;> simp [mul_div_cancel₀ _ h]
    conv_rhs => rw [hv,map_smul,make_scale _ _ _ h]

lemma y_ne_x_zero (p : P) (w : ℂ) : y p ≠ x (w,0) := by
  obtain ⟨v,t⟩ := p
  by_cases h : t = 0
  · subst t
    exact (x_ne_y_zero _ _).symm
  rw [y_x _ _ h]
  exact fun he => inv_ne_zero h (congrArg Prod.snd (x_open.injective he))

def Chart (u : P → L) := u = x ∨ u = y

lemma Chart.openEmbedding {u : P → L} (h : Chart u) : IsOpenEmbedding u := by
  rcases h with rfl|rfl
  · exact x_open
  · exact y_open

/-- In each source and target chart the map locally has a complex derivative. -/
def Holo (f : L → L) : Prop :=
  ∀ u v, Chart u → Chart v → ∀ p q, f (u p) = v q →
    ∃ g : P → P, DifferentiableAt ℂ g p ∧ ∀ᶠ r in 𝓝 p, f (u r) = v (g r)

lemma Holo.cont {f : L → L} (h : Holo f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨u,hu,p,rfl⟩ : ∃ u, Chart u ∧ ∃ p, u p = z := by
    rcases cover z with hx|hy
    · exact ⟨x,Or.inl rfl,hx⟩
    · exact ⟨y,Or.inr rfl,hy⟩
  obtain ⟨v,hv,q,eq⟩ : ∃ v, Chart v ∧ ∃ q, v q = f (u p) := by
    rcases cover (f (u p)) with hx|hy
    · exact ⟨x,Or.inl rfl,hx⟩
    · exact ⟨y,Or.inr rfl,hy⟩
  obtain ⟨g,d,he⟩ := h u v hu hv p q eq.symm
  exact hu.openEmbedding.continuousAt_iff.mp
    ((hv.openEmbedding.continuous.continuousAt.comp d.continuousAt).congr_of_eventuallyEq he)

lemma make_chart (a : P → V) (da : Differentiable ℂ a)
    (v : P → L) (hv : Chart v) (p q : P) (nz : a p ≠ 0)
    (h : make p.1 (a p) = v q) :
    ∃ g : P → P, DifferentiableAt ℂ g p ∧ ∀ᶠ r in 𝓝 p, make r.1 (a r) = v (g r) := by
  have d : ∀ i, DifferentiableAt ℂ (fun r => a r i) p :=
    fun i => (differentiableAt_pi.mp (da p)) i
  rcases hv with rfl|rfl
  · have ne : a p 0 ≠ 0 := by
      intro e
      rw [make_y _ _ ((nonzero nz).resolve_left (not_not.mpr e)),e,zero_div] at h
      exact x_ne_y_zero _ _ h.symm
    refine ⟨fun r => (r.1 * (a r 0)^2, a r 1 / a r 0),
      (differentiableAt_fst.mul ((d 0).pow 2)).prodMk (by simp only [div_eq_mul_inv]; exact (d 1).mul ((d 0).inv ne)),?_⟩
    filter_upwards [(d 0).continuousAt.eventually_ne ne] with r hr
    exact make_x _ _ hr
  · have ne : a p 1 ≠ 0 := by
      intro e
      rw [make_x _ _ ((nonzero nz).resolve_right (not_not.mpr e)),e,zero_div] at h
      exact y_ne_x_zero _ _ h.symm
    refine ⟨fun r => (r.1 * (a r 1)^2, a r 0 / a r 1),
      (differentiableAt_fst.mul ((d 1).pow 2)).prodMk (by simp only [div_eq_mul_inv]; exact (d 0).mul ((d 1).inv ne)),?_⟩
    filter_upwards [(d 1).continuousAt.eventually_ne ne] with r hr
    exact make_y _ _ hr

lemma holo_act (e : V ≃ₗ[ℂ] V) : Holo (act e) := by
  intro u v hu hv p q h
  have de : Differentiable ℂ e := e.toContinuousLinearEquiv.differentiable
  rcases hu with rfl|rfl
  · simp only [act_x] at h ⊢
    apply make_chart (fun r => e ![1,r.2]) _ v hv p q _ h
    · apply de.comp (f := fun r : P => (![1,r.2] : V))
      apply differentiable_pi.mpr
      intro i
      fin_cases i <;> simp
    · exact (map_ne_zero_iff e e.injective).mpr fun he => one_ne_zero (congrFun he 0)
  · simp only [act_y] at h ⊢
    apply make_chart (fun r => e ![r.2,1]) _ v hv p q _ h
    · apply de.comp (f := fun r : P => (![r.2,1] : V))
      apply differentiable_pi.mpr
      intro i
      fin_cases i <;> simp
    · exact (map_ne_zero_iff e e.injective).mpr fun he => one_ne_zero (congrFun he 1)

lemma act_inv (e : V ≃ₗ[ℂ] V) (z : L) : act e.symm (act e z) = z := by
  obtain ⟨w,u,hu,rfl⟩ := all_make z
  rw [act_make _ _ _ hu,act_make _ _ _ ((map_ne_zero_iff e e.injective).mpr hu),
    LinearEquiv.symm_apply_apply]

def changeBasis (e : V ≃ₗ[ℂ] V) : L ≃ₜ L where
  toFun := act e
  invFun := act e.symm
  left_inv := act_inv e
  right_inv := act_inv e.symm
  continuous_toFun := (holo_act e).cont
  continuous_invFun := (holo_act e.symm).cont

lemma changeBasis_make (e : V ≃ₗ[ℂ] V) (w : ℂ) (u : V) (hu : u ≠ 0) :
    changeBasis e (make w u) = make w (e u) := act_make e w u hu

lemma changeBasis_comp (e f : V ≃ₗ[ℂ] V) (z : L) :
    changeBasis e (changeBasis f z) = changeBasis (f.trans e) z := by
  obtain ⟨w,u,hu,rfl⟩ := all_make z
  rw [changeBasis_make _ _ _ hu,changeBasis_make _ _ _ ((map_ne_zero_iff f f.injective).mpr hu),
    changeBasis_make _ _ _ hu,LinearEquiv.trans_apply]

lemma changeBasis_symm (e : V ≃ₗ[ℂ] V) :
    (changeBasis e).symm = changeBasis e.symm := rfl

lemma changeBasis_x (e : V ≃ₗ[ℂ] V) (p : P) (h : e ![1,p.2] 0 ≠ 0) :
    changeBasis e (x p) = x (p.1 * (e ![1,p.2] 0)^2, e ![1,p.2] 1 / e ![1,p.2] 0) :=
  (act_x e p).trans (make_x _ _ h)

lemma changeBasis_xy (e : V ≃ₗ[ℂ] V) (p : P) (h : e ![1,p.2] 1 ≠ 0) :
    changeBasis e (x p) = y (p.1 * (e ![1,p.2] 1)^2, e ![1,p.2] 0 / e ![1,p.2] 1) :=
  (act_x e p).trans (make_y _ _ h)

lemma changeBasis_y (e : V ≃ₗ[ℂ] V) (p : P) (h : e ![p.2,1] 1 ≠ 0) :
    changeBasis e (y p) = y (p.1 * (e ![p.2,1] 1)^2, e ![p.2,1] 0 / e ![p.2,1] 1) :=
  (act_y e p).trans (make_y _ _ h)

lemma changeBasis_yx (e : V ≃ₗ[ℂ] V) (p : P) (h : e ![p.2,1] 0 ≠ 0) :
    changeBasis e (y p) = x (p.1 * (e ![p.2,1] 0)^2, e ![p.2,1] 1 / e ![p.2,1] 0) :=
  (act_y e p).trans (make_x _ _ h)

lemma blow_make_zero (w : ℂ) (u : V) (hu : u ≠ 0) :
    (blow (make w u)).val = 0 ↔ w = 0 := by
  change proj 2 _ = 0 ↔ _
  rw [proj_make w u hu]
  rcases nonzero hu with h|h <;> simp [Prod.ext_iff,h] <;> tauto

lemma blow_changeBasis_x (e : V ≃ₗ[ℂ] V) (p : P) :
    (blow (changeBasis e (x p))).val = 0 ↔ p.1 = 0 := by
  change (blow (act e (x p))).val = 0 ↔ _
  rw [act_x,blow_make_zero _ _ ((map_ne_zero_iff e e.injective).mpr
    (fun h => one_ne_zero (congrFun h 0)))]

theorem certificate (e : V ≃ₗ[ℂ] V) :
    IsOpenEmbedding x ∧ IsOpenEmbedding y ∧
    (∀ z, (∃ p, x p = z) ∨ ∃ p, y p = z) ∧
    (∀ w t : ℂ, t ≠ 0 → y (w,t) = x (w*t^2,t⁻¹)) ∧
    Holo (changeBasis e) ∧ Holo (changeBasis e).symm ∧
    (∀ w u, u ≠ 0 → changeBasis e (make w u) = make w (e u)) ∧
    (∀ p, (blow (changeBasis e (x p))).val = 0 ↔ p.1 = 0) :=
  ⟨x_open,y_open,cover,y_x,holo_act e,holo_act e.symm,changeBasis_make e,blow_changeBasis_x e⟩

lemma make_eq_iff (w z : ℂ) (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    make w u = make z v ↔ ∃ a : ℂ, a ≠ 0 ∧ u = a • v ∧ w * a^2 = z := by
  constructor
  · intro eq
    by_cases h : u 0 ≠ 0
    · have h' : v 0 ≠ 0 := by
        intro e
        rw [make_x _ _ h,make_y _ _ ((nonzero hv).resolve_left (not_not.mpr e)),e,zero_div] at eq
        exact x_ne_y_zero _ _ eq
      rw [make_x _ _ h,make_x _ _ h'] at eq
      obtain ⟨eqw,eqt⟩ := Prod.mk.inj (x_open.injective eq)
      refine ⟨u 0 / v 0,div_ne_zero h h',?_,?_⟩
      · funext i
        fin_cases i
        · exact (div_mul_cancel₀ _ h').symm
        change u 1 = u 0 / v 0 * v 1
        rw [div_mul_eq_mul_div,eq_div_iff h',mul_comm (u 0)]
        exact (div_eq_div_iff h h').mp eqt
      rw [div_pow, ← mul_div_assoc, eqw, mul_div_cancel_right₀ _ (pow_ne_zero _ h')]
    have h₁ := (nonzero hu).resolve_left h
    have h' : v 1 ≠ 0 := by
      intro e
      rw [make_y _ _ h₁,make_x _ _ ((nonzero hv).resolve_right (not_not.mpr e)),e,zero_div] at eq
      exact y_ne_x_zero _ _ eq
    rw [make_y _ _ h₁, make_y _ _ h'] at eq
    obtain ⟨eqw,eqt⟩ := Prod.mk.inj (y_open.injective eq)
    refine ⟨u 1 / v 1,div_ne_zero h₁ h',?_,?_⟩
    · funext i
      fin_cases i
      · change u 0 = u 1 / v 1 * v 0
        rw [div_mul_eq_mul_div,eq_div_iff h',mul_comm (u 1)]
        exact (div_eq_div_iff h₁ h').mp eqt
      exact (div_mul_cancel₀ _ h').symm
    rw [div_pow, ← mul_div_assoc, eqw, mul_div_cancel_right₀ _ (pow_ne_zero _ h')]
  · rintro ⟨a,ha,rfl,rfl⟩
    exact make_scale _ _ _ ha

/-- Equality on the signed blow-up includes the line condition even for the zero vector. -/
theorem signed (s t : ℂ) (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    make (s^2) u = make (t^2) v ↔
      (∃ a : ℂ, a ≠ 0 ∧ u = a • v) ∧ (s • u = t • v ∨ s • u = -(t • v)) := by
  rw [make_eq_iff _ _ _ _ hu hv]
  constructor
  · rintro ⟨a,ha,rfl,e⟩
    rw [← mul_pow,sq_eq_sq_iff_eq_or_eq_neg] at e
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rw [smul_smul, ← neg_smul]
    exact e.imp (fun h => by rw [h]) (fun h => by rw [h])
  · rintro ⟨⟨a,ha,rfl⟩,e⟩
    refine ⟨a,ha,rfl,?_⟩
    rw [← mul_pow,sq_eq_sq_iff_eq_or_eq_neg]
    rw [smul_smul, ← neg_smul] at e
    exact e.imp (fun h => smul_left_injective ℂ hv h) (fun h => smul_left_injective ℂ hv h)

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame
