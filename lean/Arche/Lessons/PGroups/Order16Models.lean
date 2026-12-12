import Mathlib

namespace Arche.Lessons.PGroups.Order16Models

set_option maxHeartbeats 2000000

/-- grp.pgroups.order-16-invariants. Assemble a group from its normal form operations. -/
@[instance_reducible] def ofRule {G : Type} (e : G) (m : G → G → G) (v : G → G)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (left : ∀ x, m e x = x) (right : ∀ x, m x e = x)
    (cancel : ∀ x, m (v x) x = e) : Group G where
  one := e
  mul := m
  inv := v
  mul_assoc := assoc
  one_mul := left
  mul_one := right
  inv_mul_cancel := cancel

/-- grp.pgroups.order-16-invariants. Coordinates in letter order a, b with ρ = 7, σ = 0 modulo 8. -/
structure D8 where
  i : Fin 8
  j : Fin 2
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Normal form product. -/
def D8.product (x y : D8) : D8 :=
  ⟨x.i + (if x.j = 0 then y.i else 7 * y.i), x.j + y.j⟩

/-- grp.pgroups.order-16-invariants. Group laws on the exponent coordinates. -/
instance : Group D8 :=
  ofRule ⟨0, 0⟩ D8.product
    (fun x => ⟨if x.j = 0 then -x.i else -(7 * x.i + 0), x.j⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- grp.pgroups.order-16-invariants. Letter a. -/
def D8.a : D8 := ⟨1, 0⟩

/-- grp.pgroups.order-16-invariants. Letter b. -/
def D8.b : D8 := ⟨0, 1⟩

/-- grp.pgroups.order-16-invariants. Coordinates in letter order a, b with ρ = 7, σ = 4 modulo 8. -/
structure Q16 where
  i : Fin 8
  j : Fin 2
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Normal form product. -/
def Q16.product (x y : Q16) : Q16 :=
  ⟨x.i + (if x.j = 0 then y.i else 7 * y.i + (if y.j = 0 then 0 else 4)), x.j + y.j⟩

/-- grp.pgroups.order-16-invariants. Group laws on the exponent coordinates. -/
instance : Group Q16 :=
  ofRule ⟨0, 0⟩ Q16.product
    (fun x => ⟨if x.j = 0 then -x.i else -(7 * x.i + 4), x.j⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- grp.pgroups.order-16-invariants. Letter a. -/
def Q16.a : Q16 := ⟨1, 0⟩

/-- grp.pgroups.order-16-invariants. Letter b. -/
def Q16.b : Q16 := ⟨0, 1⟩

/-- grp.pgroups.order-16-invariants. Coordinates in letter order a, b with ρ = 3, σ = 0 modulo 8. -/
structure SD16 where
  i : Fin 8
  j : Fin 2
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Normal form product. -/
def SD16.product (x y : SD16) : SD16 :=
  ⟨x.i + (if x.j = 0 then y.i else 3 * y.i), x.j + y.j⟩

/-- grp.pgroups.order-16-invariants. Group laws on the exponent coordinates. -/
instance : Group SD16 :=
  ofRule ⟨0, 0⟩ SD16.product
    (fun x => ⟨if x.j = 0 then -x.i else -(3 * x.i + 0), x.j⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- grp.pgroups.order-16-invariants. Letter a. -/
def SD16.a : SD16 := ⟨1, 0⟩

/-- grp.pgroups.order-16-invariants. Letter b. -/
def SD16.b : SD16 := ⟨0, 1⟩

/-- grp.pgroups.order-16-invariants. Coordinates in letter order a, b with ρ = 5, σ = 0 modulo 8. -/
structure M16 where
  i : Fin 8
  j : Fin 2
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Normal form product. -/
def M16.product (x y : M16) : M16 :=
  ⟨x.i + (if x.j = 0 then y.i else 5 * y.i), x.j + y.j⟩

/-- grp.pgroups.order-16-invariants. Group laws on the exponent coordinates. -/
instance : Group M16 :=
  ofRule ⟨0, 0⟩ M16.product
    (fun x => ⟨if x.j = 0 then -x.i else -(5 * x.i + 0), x.j⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- grp.pgroups.order-16-invariants. Letter a. -/
def M16.a : M16 := ⟨1, 0⟩

/-- grp.pgroups.order-16-invariants. Letter b. -/
def M16.b : M16 := ⟨0, 1⟩

/-- grp.pgroups.order-16-invariants. Coordinates in letter order a, b. -/
structure By4 where
  i : Fin 4
  j : Fin 4
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Normal form product. -/
def By4.product (x y : By4) : By4 :=
  ⟨x.i + (if x.j.val % 2 = 0 then y.i else -y.i), x.j + y.j⟩

/-- grp.pgroups.order-16-invariants. Group laws on the exponent coordinates. -/
instance : Group By4 :=
  ofRule ⟨0, 0⟩ By4.product
    (fun x => ⟨if x.j.val % 2 = 0 then -x.i else x.i, -x.j⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- grp.pgroups.order-16-invariants. Letter a. -/
def By4.a : By4 := ⟨1, 0⟩

/-- grp.pgroups.order-16-invariants. Letter b. -/
def By4.b : By4 := ⟨0, 1⟩

/-- grp.pgroups.order-16-invariants. Coordinates in letter order a, c, d. -/
structure Shear where
  i : Fin 4
  j : Fin 2
  k : Fin 2
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Normal form product. -/
def Shear.product (x y : Shear) : Shear :=
  ⟨x.i + y.i, x.j + y.j + x.k * Fin.ofNat 2 y.i.val, x.k + y.k⟩

/-- grp.pgroups.order-16-invariants. Group laws on the exponent coordinates. -/
instance : Group Shear :=
  ofRule ⟨0, 0, 0⟩ Shear.product
    (fun x => ⟨-x.i, x.j + x.k * Fin.ofNat 2 x.i.val, x.k⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- grp.pgroups.order-16-invariants. Letter a. -/
def Shear.a : Shear := ⟨1, 0, 0⟩

/-- grp.pgroups.order-16-invariants. Letter c. -/
def Shear.c : Shear := ⟨0, 1, 0⟩

/-- grp.pgroups.order-16-invariants. Letter d. -/
def Shear.d : Shear := ⟨0, 0, 1⟩

/-- grp.pgroups.order-16-invariants. Coordinates in letter order w, x, y. -/
structure Central where
  i : Fin 4
  j : Fin 2
  k : Fin 2
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Normal form product. -/
def Central.product (x y : Central) : Central :=
  ⟨x.i + y.i + Fin.ofNat 4 (2 * x.k.val * y.j.val), x.j + y.j, x.k + y.k⟩

/-- grp.pgroups.order-16-invariants. Group laws on the exponent coordinates. -/
instance : Group Central :=
  ofRule ⟨0, 0, 0⟩ Central.product
    (fun x => ⟨-x.i + Fin.ofNat 4 (2 * x.k.val * x.j.val), x.j, x.k⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- grp.pgroups.order-16-invariants. Letter w. -/
def Central.w : Central := ⟨1, 0, 0⟩

/-- grp.pgroups.order-16-invariants. Letter x. -/
def Central.x : Central := ⟨0, 1, 0⟩

/-- grp.pgroups.order-16-invariants. Letter y. -/
def Central.y : Central := ⟨0, 0, 1⟩

/-- grp.pgroups.order-16-invariants. Direct product in (d). -/
abbrev TimesD := Multiplicative (ZMod 2) × DihedralGroup 4

/-- grp.pgroups.order-16-invariants. Letter u in the direct product. -/
def TimesD.u : TimesD := (Multiplicative.ofAdd 1, 1)

/-- grp.pgroups.order-16-invariants. Letter r in the direct product. -/
def TimesD.r : TimesD := (1, .r 1)

/-- grp.pgroups.order-16-invariants. Letter s in the direct product. -/
def TimesD.s : TimesD := (1, .sr 0)

/-- grp.pgroups.order-16-invariants. Direct product in (d). -/
abbrev TimesQ := Multiplicative (ZMod 2) × QuaternionGroup 2

/-- grp.pgroups.order-16-invariants. Letter u in the direct product. -/
def TimesQ.u : TimesQ := (Multiplicative.ofAdd 1, 1)

/-- grp.pgroups.order-16-invariants. Letter A in the direct product. -/
def TimesQ.A : TimesQ := (1, .a 1)

/-- grp.pgroups.order-16-invariants. Letter B in the direct product. -/
def TimesQ.B : TimesQ := (1, .xa 0)

end Arche.Lessons.PGroups.Order16Models
