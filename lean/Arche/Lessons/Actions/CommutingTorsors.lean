import Arche.Lessons.Actions.Torsors

namespace Arche.Lessons.Actions.CommutingTorsors
open Torsors
variable {G X : Type*} [Group G] [MulAction G X]

noncomputable def delta (hf : Free G X) [MulAction.IsPretransitive G X] (y x : X) :=
  (difference hf x y).choose

theorem laws (hf : Free G X) [MulAction.IsPretransitive G X] (x y z : X) (a b : G) :
    delta hf z y * delta hf y x = delta hf z x ∧
    delta hf x y = (delta hf y x)⁻¹ ∧
    delta hf (a • y) (b • x) = a * delta hf y x * b⁻¹ ∧
    delta hf (a • y) (a • x) = a * delta hf y x * a⁻¹ := by
  have move (u v : X) : delta hf u v • v = u := (difference hf v u).choose_spec.1
  refine ⟨cancel_at hf (x := x) ?_, cancel_at hf (x := y) ?_,
    cancel_at hf (x := b • x) ?_, cancel_at hf (x := a • x) ?_⟩
  · rw [mul_smul, move, move, move]
  · rw [move, eq_inv_smul_iff, move]
  · rw [move, mul_smul, inv_smul_smul, mul_smul, move]
  · rw [move, mul_smul, inv_smul_smul, mul_smul, move]

theorem evaluate (hf : Free G X) [MulAction.IsPretransitive G X] (x y : X) :
    ∃! f : equivariantPerms (G := G) (X := X), f.val x = y := by
  let a := delta hf y x
  have ha : a • x = y := (difference hf x y).choose_spec.1
  let f := theta hf x a⁻¹
  have he : f.val x = y := by
    simpa [f, ha] using theta_iso_apply hf x a⁻¹ 1
  refine ⟨f, he, fun u hu => Subtype.ext (Equiv.ext ?_)⟩
  exact congrFun (equivariant_ext x (f := u.val) (h := f.val) u.property f.property (hu.trans he.symm))

theorem commutes (f : equivariantPerms (G := G) (X := X)) (a : G) (x : X) :
    f.val (a • x) = a • f.val x := f.property a x

section Fibre
variable (H K : Subgroup G) (g : G)

def J : Subgroup G := H ⊓ K.comap (MulAut.conj g).symm.toMonoidHom
local notation "F" => Expressions H K g
local notation "I" => (H ⊓ K : Subgroup G)
local instance : MulAction I F := expressionAction H K g

def move (a : J H K g) (p : F) : F :=
  ⟨(⟨a.val * p.val.1.val, H.mul_mem a.property.1 p.val.1.property⟩,
    ⟨p.val.2.val * (g⁻¹ * a.val⁻¹ * g), K.mul_mem p.val.2.property (a⁻¹).property.2⟩), by
    change a.val * p.val.1.val * (p.val.2.val * (g⁻¹ * a.val⁻¹ * g)) = g
    rw [mul_assoc, ← mul_assoc p.val.1.val, p.property]
    group⟩

theorem compose (a b : J H K g) (p : F) :
    move H K g (a*b) p = move H K g a (move H K g b p) := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (mul_assoc _ _ _)) (Subtype.ext ?_)
  change p.val.2.val * (g⁻¹ * (a.val * b.val)⁻¹ * g) =
    p.val.2.val * (g⁻¹ * b.val⁻¹ * g) * (g⁻¹ * a.val⁻¹ * g)
  group

@[instance_reducible] def second : MulAction (J H K g) F where
  smul := move H K g
  one_smul p := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (one_mul _)) (Subtype.ext ?_)
    change p.val.2.val * (g⁻¹ * (1 : G)⁻¹ * g) = p.val.2.val
    simp
  mul_smul := compose H K g

theorem interchange (a : J H K g) (x : I) (p : F) :
    move H K g a (x • p) = x • move H K g a p :=
  Subtype.ext (Prod.ext (Subtype.ext (mul_assoc _ _ _).symm) (Subtype.ext (mul_assoc _ _ _)))

theorem regular (p q : F) : ∃! a : J H K g, move H K g a p = q := by
  let t := q.val.1.val * p.val.1.val⁻¹
  have conjugate : g⁻¹ * t * g = q.val.2.val⁻¹ * p.val.2.val := by
    calc
      _ = (q.val.1.val * q.val.2.val)⁻¹ * t * (p.val.1.val * p.val.2.val) := by
        rw [q.property, p.property]
      _ = _ := by unfold t; group
  have mem : g⁻¹ * t * g ∈ K := conjugate.symm ▸ K.mul_mem (K.inv_mem q.val.2.property) p.val.2.property
  let a : J H K g := ⟨t, H.mul_mem q.val.1.property (H.inv_mem p.val.1.property), mem⟩
  refine ⟨a, Subtype.ext (Prod.ext (Subtype.ext (inv_mul_cancel_right _ _)) (Subtype.ext ?_)), ?_⟩
  · change p.val.2.val * (g⁻¹ * t⁻¹ * g) = q.val.2.val
    rw [show g⁻¹ * t⁻¹ * g = (g⁻¹ * t * g)⁻¹ by group, conjugate]
    group
  · intro b hb
    have e : b.val * p.val.1.val = q.val.1.val := congrArg (fun r : F => r.val.1.val) hb
    exact Subtype.ext (eq_mul_inv_of_mul_eq e)

theorem sameOverlap (p : F) :
    J H K g = (I).map (MulAut.conj p.val.1.val).toMonoidHom := by
  obtain ⟨⟨h,k⟩, rfl⟩ := p
  ext x
  rw [Subgroup.mem_map_equiv]
  change (x ∈ H ∧ (h.val * k.val)⁻¹ * x * (h.val * k.val) ∈ K) ↔
    h.val⁻¹ * x * h.val ∈ H ∧ h.val⁻¹ * x * h.val ∈ K
  rw [show (h.val * k.val)⁻¹ * x * (h.val * k.val) =
    k.val⁻¹ * (h.val⁻¹ * x * h.val) * k.val by group]
  rw [K.mul_mem_cancel_right k.property, K.mul_mem_cancel_left (K.inv_mem k.property),
    H.mul_mem_cancel_right h.property, H.mul_mem_cancel_left (H.inv_mem h.property)]

local instance : MulAction (J H K g) F := second H K g

def actionHom : J H K g →* equivariantPerms (G := I) (X := F) where
  toFun a := ⟨MulAction.toPerm a, interchange H K g a⟩
  map_one' := Subtype.ext (Equiv.ext fun p => one_smul (J H K g) p)
  map_mul' a b := Subtype.ext (Equiv.ext fun p => compose H K g a b p)

noncomputable def identifies (p : F) : J H K g ≃* equivariantPerms (G := I) (X := F) := by
  let tr := (expression_torsor H K g).2
  apply MulEquiv.ofBijective (actionHom H K g)
  constructor
  · intro a b eq
    have h : move H K g a p = move H K g b p := congrArg (fun f => f.val p) eq
    exact (regular H K g p _).unique h rfl
  · intro f
    obtain ⟨a,ha,_⟩ := regular H K g p (f.val p)
    exact ⟨a, (evaluate (expression_torsor H K g).1 p (f.val p)).unique ha rfl⟩

end Fibre
end Arche.Lessons.Actions.CommutingTorsors

namespace Arche.Lessons.Actions.CommutingTorsors
section Linear
variable {k V W : Type*} [Field k] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W] (T : V →ₗ[k] W) (b : W)

@[instance_reducible] def translations :
    AddAction (LinearMap.ker T) {x // T x = b} where
  vadd u v := ⟨u.val + v.val, by rw [map_add, LinearMap.mem_ker.mp u.property, v.property, zero_add]⟩
  zero_vadd v := Subtype.ext (zero_add _)
  add_vadd a c v := Subtype.ext (add_assoc _ _ _)

theorem solution (x y : {x // T x = b}) :
    ∃! u : LinearMap.ker T, u.val + x.val = y.val := by
  refine ⟨⟨y.val - x.val, LinearMap.mem_ker.mpr ?_⟩, sub_add_cancel _ _, ?_⟩
  · rw [map_sub, x.property, y.property, sub_self]
  · intro u hu
    exact Subtype.ext (eq_sub_of_add_eq hu)

def atSolution (x : {x // T x = b}) : LinearMap.ker T ≃ {x // T x = b} where
  toFun u := @VAdd.vadd _ _ (translations T b).toVAdd u x
  invFun y := ⟨y.val - x.val, LinearMap.mem_ker.mpr (by rw [map_sub, x.property, y.property, sub_self])⟩
  left_inv u := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

theorem inhabitedIff : Nonempty {x // T x = b} ↔ b ∈ Set.range T :=
  ⟨fun ⟨x⟩ => ⟨x.val,x.property⟩, fun ⟨x,h⟩ => ⟨⟨x,h⟩⟩⟩
end Linear
end Arche.Lessons.Actions.CommutingTorsors
