import Mathlib

namespace Arche.Lessons.Actions.OrbitCoordinates
open MulAction
variable {G H X : Type*} [Group G] [Group H] [MulAction G X]

@[instance_reducible] def translate (f : G →* H) : MulAction G H where
  smul g y := f g * y
  one_smul y := by change f 1 * y = y; rw [map_one, one_mul]
  mul_smul a b y := by change f (a*b) * y = f a * (f b * y); rw [map_mul, mul_assoc]

theorem atIdentity (f : G →* H) :
    letI := translate f
    (fun g : G => g • (1 : H)) = f ∧ stabilizer G (1 : H) = f.ker := by
  let := translate f
  refine ⟨funext (fun g => mul_one (f g)), ?_⟩
  ext g
  change f g * 1 = 1 ↔ f g = 1
  rw [mul_one]

theorem obstruction [Group X] (x : X) (f : G →* X) (he : ∀ g, g • x = f g) :
    (stabilizer G x).Normal := by
  have hx : x = 1 := (one_smul G x).symm.trans ((he 1).trans f.map_one)
  have hk : stabilizer G x = f.ker := by
    ext g
    rw [mem_stabilizer_iff, he, MonoidHom.mem_ker, hx]
  rw [hk]
  infer_instance

theorem tests (x : X) (f : G →* H) (a b : G) :
    (f a = f b ↔ a⁻¹ * b ∈ f.ker) ∧
    (a • x = b • x ↔ a⁻¹ * b ∈ stabilizer G x) ∧
    f (a*b) = f a * f b ∧ (a*b) • x = a • (b • x) := by
  refine ⟨?_, ?_, f.map_mul a b, mul_smul a b x⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]
  · rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

section Three
abbrev S := Equiv.Perm (Fin 3)
def t : S := Equiv.swap 0 1
def u : S := Equiv.swap 0 2
def v : S := Equiv.swap 1 2
def omega (g : S) := g*t*g⁻¹
def block (g : S) : Finset S := Finset.univ.filter fun a => omega a = omega g

theorem transposition :
    omega 1 = t ∧ t ≠ 1 ∧ omega u = v ∧ omega v = u ∧
    Finset.univ.image omega = {t,u,v} ∧
    (∀ g : S, block g = {g,g*t}) ∧ ¬ ∃ f : S →* S, ⇑f = omega := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, he⟩
  have h := f.map_one
  change (⇑f) 1 = 1 at h
  rw [he] at h
  exact (by decide : omega 1 ≠ 1) h
end Three

variable (x : X) (h : orbit G x → G) (hh : ∀ y, h y • x = y.val)
def destination (g : G) : orbit G x := ⟨g • x, mem_orbit x g⟩
include hh in
theorem correction (g : G) : (h (destination x g))⁻¹ * g ∈ stabilizer G x := by
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hh]
  rfl

def coordinates (hh : ∀ y, h y • x = y.val) : G ≃ orbit G x × stabilizer G x where
  toFun g := (destination x g, ⟨_, correction x h hh g⟩)
  invFun p := h p.1 * p.2.val
  left_inv g := mul_inv_cancel_left _ _
  right_inv := by
    rintro ⟨y,k⟩
    have e : destination x (h y * k.val) = y :=
      Subtype.ext (by change (h y * k.val) • x = y.val
                      rw [mul_smul, mem_stabilizer_iff.mp k.property, hh])
    refine Prod.ext e (Subtype.ext ?_)
    change (h (destination x (h y * k.val)))⁻¹ * (h y * k.val) = k.val
    rw [e, inv_mul_cancel_left]

include hh in
theorem transversal (g : G) : ∃! a ∈ Set.range h, a⁻¹ * g ∈ stabilizer G x := by
  refine ⟨_, ⟨⟨_,rfl⟩, correction x h hh g⟩, ?_⟩
  rintro _ ⟨⟨y,rfl⟩, hm⟩
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hh] at hm
  exact congrArg h (Subtype.ext hm.symm)

theorem recover (hh : ∀ y, h y • x = y.val) (y : orbit G x) :
    (coordinates x h hh).symm (y,1) = h y := mul_one _

def fixedMonoid {M Y : Type*} [Monoid M] [MulAction M Y] (y : Y) : Submonoid M where
  carrier := {m | m • y = y}
  one_mem' := one_smul M y
  mul_mem' {a b} ha hb := by
    change (a*b) • y = y
    rw [mul_smul, show b • y = y from hb, show a • y = y from ha]

end Arche.Lessons.Actions.OrbitCoordinates
