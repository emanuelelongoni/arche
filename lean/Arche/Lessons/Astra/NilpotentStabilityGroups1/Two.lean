import Mathlib

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Two

open Subgroup

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- The centre of N as a subgroup of G. -/
def Z := N ⊓ centralizer (N : Set G)

instance normalZ : (Z N).Normal := by unfold Z; infer_instance

instance commZ : CommGroup (Z N) where
  mul_comm x y := Subtype.ext (y.property.2 x.val x.property.1)

omit [N.Normal] in
theorem centre_eq : Z N = (center N).map N.subtype := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨x,hx.1⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    exact fun y => Subtype.ext (hx.2 y.val y.property)
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,fun y hy => congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨y,hy⟩)⟩

abbrev π := QuotientGroup.mk' N

def action : (G ⧸ N) →* MulAut (Z N) :=
  QuotientGroup.lift N (MulAut.conjNormal (H := Z N)) (by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro z
    apply Subtype.ext
    change x*z.val*x⁻¹ = z.val
    rw [z.property.2 x hx, mul_inv_cancel_right])

theorem action_apply (g : G) (z : Z N) :
    (action N (π N g) z).val = g*z.val*g⁻¹ := rfl

/-- The two steps require the automorphism to be the identity on N and on G/N. -/
def A : Subgroup (MulAut G) where
  carrier := {a | (∀ m ∈ N, a m = m) ∧ ∀ g, π N (a g) = π N g}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,h'⟩
    exact ⟨fun m hm => (congrArg a (hb m hm)).trans (ha m hm),
      fun g => (h (b g)).trans (h' g)⟩
  inv_mem' := by
    rintro a ⟨ha,h⟩
    refine ⟨fun m hm => a.symm_apply_eq.mpr (ha m hm).symm,fun g => ?_⟩
    exact (h (a.symm g)).symm.trans (congrArg (π N) (a.apply_symm_apply g))

def Crossed (d : G ⧸ N → Z N) : Prop :=
  ∀ x y, d (x*y) = d x * action N x (d y)

def Cr : Subgroup (G ⧸ N → Z N) where
  carrier := {d | Crossed N d}
  one_mem' := by intro x y; simp
  mul_mem' := by
    intro f g hf hg x y
    simp only [Pi.mul_apply, hf x y, hg x y, map_mul]
    ac_rfl
  inv_mem' := by
    intro f hf x y
    simp only [Pi.inv_apply, hf x y, map_inv, mul_inv_rev, mul_comm]

private theorem central (a : A N) (g : G) : a.val g * g⁻¹ ∈ Z N := by
  refine ⟨by rw [← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem.mp (a.property.2 g), ?_⟩
  intro m hm
  have h := a.property.1 (g⁻¹*m*g) (Subgroup.Normal.conj_mem' inferInstance m hm g)
  rw [map_mul, map_mul, map_inv, a.property.1 m hm] at h
  calc
    m * (a.val g * g⁻¹) = a.val g * ((a.val g)⁻¹*m*a.val g) * g⁻¹ := by group
    _ = a.val g * (g⁻¹*m*g) * g⁻¹ := by rw [h]
    _ = a.val g * g⁻¹ * m := by group

def displacement (a : A N) : G ⧸ N → Z N :=
  Quotient.lift (fun g : G => ⟨a.val g * g⁻¹, central N a g⟩) (by
    intro g h e
    have he : g⁻¹*h ∈ N := QuotientGroup.eq.mp (Quotient.sound e)
    have fix := a.property.1 _ he
    rw [map_mul,map_inv] at fix
    apply Subtype.ext
    change a.val g*g⁻¹ = a.val h*h⁻¹
    calc
      _ = a.val g*(g⁻¹*h)*h⁻¹ := by group
      _ = a.val g*((a.val g)⁻¹*a.val h)*h⁻¹ := by rw [fix]
      _ = _ := by group)

theorem disp (a : A N) (g : G) :
    (displacement N a (π N g)).val = a.val g*g⁻¹ := rfl

def record : A N →* Cr N where
  toFun a := ⟨displacement N a, by
    intro x y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N y
    apply Subtype.ext
    rw [← map_mul, disp, Subgroup.coe_mul, action_apply, disp, disp, map_mul]
    group⟩
  map_one' := by
    apply Subtype.ext
    funext x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    apply Subtype.ext
    change g*g⁻¹ = 1
    exact mul_inv_cancel _
  map_mul' a b := by
    apply Subtype.ext
    funext x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    apply Subtype.ext
    change a.val (b.val g) * g⁻¹ =
      (displacement N a (π N g)).val * (displacement N b (π N g)).val
    rw [disp N b, ← b.property.2 g, disp]
    group

theorem at_one (d : Cr N) : d.val 1 = 1 := by
  have h := d.property 1 1
  rw [one_mul, map_one] at h
  exact mul_left_cancel (show d.val 1 * d.val 1 = d.val 1 * 1 by rw [mul_one]; exact h.symm)

private theorem proj (z : Z N) : π N z.val = 1 :=
  (QuotientGroup.eq_one_iff _).mpr z.property.1

def restore (d : Cr N) : A N :=
  ⟨{ toFun := fun g => (d.val (π N g)).val * g
     invFun := fun g => (d.val (π N g)).val⁻¹ * g
     left_inv := by
       intro g
       dsimp only
       rw [map_mul, proj, one_mul, inv_mul_cancel_left]
     right_inv := by
       intro g
       dsimp only
       rw [map_mul, map_inv, proj, inv_one, one_mul, mul_inv_cancel_left]
     map_mul' := by
       intro g h
       rw [map_mul, d.property, Subgroup.coe_mul, action_apply]
       group },
    fun m hm => by
      change (d.val (π N m)).val * m = m
      rw [show π N m = 1 from (QuotientGroup.eq_one_iff m).mpr hm, at_one]
      exact one_mul m,
    fun g => by
      change π N ((d.val (π N g)).val * g) = π N g
      rw [map_mul, proj, one_mul]⟩

def iso : A N ≃* Cr N where
  toFun := record N
  invFun := restore N
  left_inv a := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro g
    change a.val g*g⁻¹*g = a.val g
    exact inv_mul_cancel_right _ _
  right_inv d := by
    apply Subtype.ext
    funext x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    apply Subtype.ext
    change (d.val (π N g)).val*g*g⁻¹ = (d.val (π N g)).val
    exact mul_inv_cancel_right _ _
  map_mul' := map_mul (record N)

omit [N.Normal] in
theorem eqN (h : N ≤ center G) : Z N = N := by
  refine inf_eq_left.mpr ?_
  exact fun x hx y _ => Subgroup.mem_center_iff.mp (h hx) y

@[instance_reducible] def commN (h : N ≤ center G) : CommGroup N where
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp (h y.property) x)

theorem trivial_action (h : N ≤ center G) (x : G ⧸ N) (z : Z N) :
    action N x z = z := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
  apply Subtype.ext
  rw [action_apply,Subgroup.mem_center_iff.mp (h z.property.1) g,mul_inv_cancel_right]

theorem ordinary (h : N ≤ center G) (d : G ⧸ N → Z N) :
    Crossed N d ↔ ∀ x y, d (x*y) = d x*d y := by
  simp only [Crossed, trivial_action N h]

def homIso (h : N ≤ center G) :
    letI : CommGroup N := commN N h
    Cr N ≃* (G ⧸ N →* N) := by
  letI : CommGroup N := commN N h
  let e : Z N ≃* N := MulEquiv.subgroupCongr (eqN N h)
  exact {
    toFun := fun d => e.toMonoidHom.comp
      { toFun := d.val
        map_one' := at_one N d
        map_mul' := (ordinary N h d.val).mp d.property }
    invFun := fun f => ⟨fun x => e.symm (f x),
      (ordinary N h (fun x => e.symm (f x))).mpr (fun x y => by simp)⟩
    left_inv := fun d => Subtype.ext (funext fun x => e.symm_apply_apply (d.val x))
    right_inv := fun f => MonoidHom.ext (fun x => e.apply_symm_apply (f x))
    map_mul' := fun d d' => MonoidHom.ext (fun x => e.map_mul (d.val x) (d'.val x)) }
/-- Stability over the two successive factors, identified with crossed
homomorphisms by displacement. In the central case the action disappears. -/
theorem certificate :
    Z N = (center N).map N.subtype ∧ (Z N).Normal ∧
    (∀ m ∈ N, ∀ z : Z N, m * z.val = z.val * m) ∧
    (∀ g : G, ∀ z : Z N, (action N (π N g) z).val = g*z.val*g⁻¹) ∧
    (∀ a : MulAut G, a ∈ A N ↔ (∀ m ∈ N, a m = m) ∧ ∀ g, g⁻¹ * a g ∈ N) ∧
    (∀ d : G ⧸ N → Z N, d ∈ Cr N ↔ ∀ x y, d (x*y) = d x * action N x (d y)) ∧
    IsMulCommutative (Cr N) ∧
    (∃ e : A N ≃* Cr N, (∀ a g, ((e a).val (π N g)).val = a.val g*g⁻¹) ∧
      ∀ d g, (e.symm d).val g = (d.val (π N g)).val * g) ∧
    IsMulCommutative (A N) ∧
    ∀ h : N ≤ center G,
      Z N = N ∧ (∀ x z, action N x z = z) ∧
      (∀ d, Crossed N d ↔ ∀ x y, d (x*y) = d x*d y) ∧
      (letI : CommGroup N := commN N h
       Nonempty (A N ≃* (G ⧸ N →* N))) := by
  refine ⟨centre_eq N, inferInstance, fun m hm z => z.property.2 m hm,
    action_apply N, ?_, fun _ => Iff.rfl, inferInstance, ⟨iso N, fun _ _ => rfl,
      fun _ _ => rfl⟩, (iso N).isMulCommutative.mpr inferInstance, ?_⟩
  · intro a
    exact and_congr_right fun _ => forall_congr' fun g => eq_comm.trans QuotientGroup.eq
  · intro h
    let : CommGroup N := commN N h
    exact ⟨eqN N h, trivial_action N h, ordinary N h, ⟨(iso N).trans (homIso N h)⟩⟩

end Arche.Lessons.Astra.NilpotentStabilityGroups1.Two
