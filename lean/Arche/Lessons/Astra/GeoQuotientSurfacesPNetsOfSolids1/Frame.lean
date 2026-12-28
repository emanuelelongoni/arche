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
    make w u = x (w * (u 0)^2, u 1 / u 0) := if_pos hu

lemma make_y (w : ℂ) (u : V) (hu : u 1 ≠ 0) :
    make w u = y (w * (u 1)^2, u 0 / u 1) := by
  by_cases h : u 0 ≠ 0
  · rw [make_x _ _ h, y_x _ _ (div_ne_zero h hu), inv_div]
    congr 2
    field_simp
  exact if_neg h

lemma nonzero {u : V} (hu : u ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra! h
  exact hu (by funext i; fin_cases i <;> [exact h.1; exact h.2])

lemma make_scale (w : ℂ) (u : V) (a : ℂ) (ha : a ≠ 0) :
    make w (a • u) = make (w*a^2) u := by
  simp only [make, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, ha, true_and,
    mul_pow, mul_div_mul_left _ _ ha, mul_assoc]

@[simp] lemma make_one_x (w t : ℂ) : make w ![1,t] = x (w,t) := by simp [make]
@[simp] lemma make_one_y (w t : ℂ) : make w ![t,1] = y (w,t) := by
  rw [make_y _ _ (by simp)]
  simp

lemma all_make (z : L) : ∃ w u, u ≠ 0 ∧ make w u = z := by
  rcases cover z with ⟨⟨w,t⟩,rfl⟩|⟨⟨w,t⟩,rfl⟩
  · exact ⟨w, ![1,t],fun h => one_ne_zero (congrFun h 0), make_one_x _ _⟩
  · exact ⟨w, ![t,1],fun h => one_ne_zero (congrFun h 1), make_one_y _ _⟩
