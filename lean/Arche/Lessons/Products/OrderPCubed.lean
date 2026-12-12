import Mathlib
import Arche.Lessons.Cosets.Lagrange

namespace Arche.Lessons.Products.OrderPCubed

variable {p : ℕ} [Fact p.Prime]

/-- grp.products.order-p-cubed-as-semidirect. The residue p has square zero. -/
private theorem square_zero (p : ℕ) : (p : ZMod (p^2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- grp.products.order-p-cubed-as-semidirect. The residue p is nonzero modulo p². -/
private theorem p_ne (p : ℕ) [Fact p.Prime] : (p : ZMod (p^2)) ≠ 0 := by
  have hp := Fact.out (p := p.Prime)
  rw [Ne, ZMod.natCast_eq_zero_iff, sq]
  exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le])

/-- grp.products.order-p-cubed-as-semidirect. The multiplier congruence for all natural powers. -/
theorem multiplier_pow (p n : ℕ) :
    (1 + p : ZMod (p^2)) ^ n = 1 + n * (p : ZMod (p^2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n, ih, Nat.cast_succ]
    linear_combination (n : ZMod (p^2)) * square_zero p

/-- grp.products.order-p-cubed-as-semidirect. Multiplication by 1+p as an additive automorphism. -/
def scale (p : ℕ) : AddAut (ZMod (p^2)) where
  toFun x := (1 + p) * x
  invFun x := (1 - p) * x
  left_inv x := by dsimp; linear_combination -x * square_zero p
  right_inv x := by dsimp; linear_combination -x * square_zero p
  map_add' _ _ := mul_add ..

/-- grp.products.order-p-cubed-as-semidirect. The shear as an additive automorphism. -/
def shear (p : ℕ) : AddAut (ZMod p × ZMod p) where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp; abel

/-- grp.products.order-p-cubed-as-semidirect. The iterated shear. -/
theorem shear_pow (p n : ℕ) (x y : ZMod p) :
    (n • shear p) (x,y) = (x + n * y, y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul', AddAut.add_apply, ih]
    change (x + n*y + y, y) = _
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- grp.products.order-p-cubed-as-semidirect. Iterated scaling. -/
theorem scale_pow (p n : ℕ) (x : ZMod (p^2)) :
    (n • scale p) x = (1 + (n : ZMod (p^2)) * (p : ZMod (p^2))) * x := by
  rw [← multiplier_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul', AddAut.add_apply, ih, pow_succ' _ n, mul_assoc]
    rfl

/-- grp.products.order-p-cubed-as-semidirect. Exact order of scaling. -/
theorem scale_order (p : ℕ) [Fact p.Prime] : addOrderOf (scale p) = p := by
  apply addOrderOf_eq_prime
  · ext x
    simp [scale_pow, ← sq, square_zero]
  · intro h
    have e := DFunLike.congr_fun h 1
    change (1 + (p : ZMod (p^2))) * 1 = 1 at e
    simp [p_ne p] at e

/-- grp.products.order-p-cubed-as-semidirect. Exact order of the shear. -/
theorem shear_order (p : ℕ) [Fact p.Prime] : addOrderOf (shear p) = p := by
  apply addOrderOf_eq_prime
  · apply DFunLike.ext
    rintro ⟨x,y⟩
    simp [shear_pow]
  · intro h
    have e := congrArg Prod.fst (DFunLike.congr_fun h (0,1))
    change (0 : ZMod p) + 1 = 0 at e
    simp at e

/-- grp.products.order-p-cubed-as-semidirect. The well-defined coefficient kp modulo p². -/
def coeff (k : ZMod p) : ZMod (p^2) := k.val * (p : ZMod (p^2))

/-- grp.products.order-p-cubed-as-semidirect. Reducing the acting coordinate does not affect the coefficient. -/
theorem coeff_nat (n : ℕ) : coeff (n : ZMod p) = n * (p : ZMod (p^2)) := by
  unfold coeff
  rw [ZMod.val_natCast, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, sq]
  exact (Nat.mod_modEq n p).mul_right' p

/-- grp.products.order-p-cubed-as-semidirect. Additivity of the coefficient. -/
theorem coeff_add (k l : ZMod p) : coeff (k+l) = coeff k + coeff l := by
  unfold coeff
  rw [ZMod.val_add, ← add_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff, sq]
  exact (Nat.mod_modEq _ p).mul_right' p

omit [Fact p.Prime] in
/-- grp.products.order-p-cubed-as-semidirect. Products of coefficients vanish. -/
theorem coeff_mul (k l : ZMod p) : coeff k * coeff l = 0 := by
  unfold coeff
  linear_combination (k.val : ZMod (p^2)) * l.val * square_zero p

/-- grp.products.order-p-cubed-as-semidirect. The cyclic-factor coordinates. -/
@[ext] structure A (p : ℕ) where
  a : ZMod (p^2)
  k : ZMod p
  deriving DecidableEq

/-- grp.products.order-p-cubed-as-semidirect. The elementary-abelian-factor coordinates. -/
@[ext] structure B (p : ℕ) where
  x : ZMod p
  y : ZMod p
  k : ZMod p
  deriving DecidableEq

/-- grp.products.order-p-cubed-as-semidirect. Cyclic-factor multiplication. -/
def prodA (g h : A p) : A p := ⟨g.a + (1 + coeff g.k)*h.a, g.k + h.k⟩

/-- grp.products.order-p-cubed-as-semidirect. The cyclic-factor group. -/
instance : Group (A p) where
  one := ⟨0,0⟩
  mul := prodA
  inv g := ⟨-((1 + coeff (-g.k))*g.a), -g.k⟩
  one_mul g := by
    change prodA ⟨0,0⟩ g = g
    simp [prodA, coeff]
  mul_one g := by
    change prodA g ⟨0,0⟩ = g
    simp [prodA]
  inv_mul_cancel g := by
    change prodA ⟨-((1 + coeff (-g.k))*g.a), -g.k⟩ g = ⟨0,0⟩
    simp [prodA]
  mul_assoc g h i := by
    change prodA (prodA g h) i = prodA g (prodA h i)
    ext <;> simp only [prodA, coeff_add, add_assoc]
    linear_combination -i.a * coeff_mul g.k h.k

/-- grp.products.order-p-cubed-as-semidirect. Shear multiplication. -/
def prodB (g h : B p) : B p := ⟨g.x + h.x + g.k*h.y, g.y + h.y, g.k + h.k⟩

/-- grp.products.order-p-cubed-as-semidirect. The shear group. -/
instance : Group (B p) where
  one := ⟨0,0,0⟩
  mul := prodB
  inv g := ⟨-g.x + g.k*g.y, -g.y, -g.k⟩
  one_mul g := by
    change prodB ⟨0,0,0⟩ g = g
    simp [prodB]
  mul_one g := by
    change prodB g ⟨0,0,0⟩ = g
    simp [prodB]
  inv_mul_cancel g := by
    change prodB ⟨-g.x + g.k*g.y, -g.y, -g.k⟩ g = ⟨0,0,0⟩
    ext <;> simp only [prodB] <;> ring
  mul_assoc g h i := by
    change prodB (prodB g h) i = prodB g (prodB h i)
    ext <;> simp only [prodB] <;> ring

/-- grp.products.order-p-cubed-as-semidirect. The H1 coordinates (k,y,x). -/
def theta (p : ℕ) : B p ≃ ZMod p × ZMod p × ZMod p where
  toFun g := (g.k,g.y,g.x)
  invFun t := ⟨t.2.2,t.2.1,t.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- grp.products.order-p-cubed-as-semidirect. The bijection carries multiplication to H1. -/
theorem theta_mul (g h : B p) :
    theta p (g*h) = ((theta p g).1 + (theta p h).1,
      (theta p g).2.1 + (theta p h).2.1,
      (theta p g).2.2 + (theta p h).2.2 + (theta p g).1 * (theta p h).2.1) := rfl

/-- grp.products.order-p-cubed-as-semidirect. Cyclic-factor coordinates as a pair. -/
def pair (p : ℕ) : A p ≃ ZMod (p^2) × ZMod p where
  toFun g := (g.a,g.k)
  invFun t := ⟨t.1,t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- grp.products.order-p-cubed-as-semidirect. Finiteness of A. -/
instance : Fintype (A p) := Fintype.ofEquiv _ (pair p).symm

/-- grp.products.order-p-cubed-as-semidirect. Finiteness of B. -/
instance : Fintype (B p) := Fintype.ofEquiv _ (theta p).symm

/-- grp.products.order-p-cubed-as-semidirect. Cardinality of A. -/
theorem cardA (p : ℕ) [Fact p.Prime] : Fintype.card (A p) = p^3 := by
  rw [Fintype.card_congr (pair p), Fintype.card_prod, ZMod.card, ZMod.card]
  ring

/-- grp.products.order-p-cubed-as-semidirect. Cardinality of B. -/
theorem cardB (p : ℕ) [Fact p.Prime] : Fintype.card (B p) = p^3 := by
  simp [Fintype.card_congr (theta p), Fintype.card_prod, ZMod.card]
  ring

/-- grp.products.order-p-cubed-as-semidirect. Noncommuting elements of A. -/
theorem noncommA (p : ℕ) [Fact p.Prime] :
    (⟨0,1⟩ : A p) * ⟨1,0⟩ ≠ ⟨1,0⟩ * (⟨0,1⟩ : A p) := by
  intro h
  have e := congrArg A.a h
  change 0 + (1 + coeff (1 : ZMod p))*1 = 1 + (1 + coeff (0 : ZMod p))*0 at e
  unfold coeff at e
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Fact.out (p := p.Prime)).one_lt] at e
  simp [p_ne p] at e

/-- grp.products.order-p-cubed-as-semidirect. Noncommuting elements of B. -/
theorem noncommB (p : ℕ) [Fact p.Prime] :
    (⟨0,0,1⟩ : B p) * ⟨0,1,0⟩ ≠ ⟨0,1,0⟩ * (⟨0,0,1⟩ : B p) := by
  intro h
  have e := congrArg B.x h
  change (0 : ZMod p) + 0 + 1*1 = 0 + 0 + 0*0 at e
  simp at e

/-- grp.products.order-p-cubed-as-semidirect. Powers in A. -/
theorem powA (g : A p) (n : ℕ) :
    g^n = ⟨n*g.a + n.choose 2 * coeff g.k * g.a, n*g.k⟩ := by
  induction n with
  | zero => change (A.mk 0 0 : A p) = _; simp
  | succ n ih =>
    rw [pow_succ' _ n, ih]
    change prodA g _ = _
    ext <;> simp only [prodA, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_one]
    · linear_combination (n.choose 2 : ZMod (p^2)) * g.a * coeff_mul g.k g.k
    · ring

/-- grp.products.order-p-cubed-as-semidirect. Powers in B. -/
theorem powB (g : B p) (n : ℕ) :
    g^n = ⟨n*g.x + n.choose 2 * g.k * g.y, n*g.y, n*g.k⟩ := by
  induction n with
  | zero => change (B.mk 0 0 0 : B p) = _; simp
  | succ n ih =>
    rw [pow_succ' _ n, ih]
    change prodB g _ = _
    ext <;> simp only [prodB, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_one] <;> ring

/-- grp.products.order-p-cubed-as-semidirect. A second p-th power kills the remaining first coordinate even at p = 2. -/
theorem powA_square (g : A p) : g^(p^2) = 1 := by
  rw [sq, pow_mul, powA, powA]
  change _ = A.mk 0 0
  simp only [ZMod.natCast_self, zero_mul, coeff, ZMod.val_zero, Nat.cast_zero,
    mul_zero, add_zero]
  congr 1
  linear_combination (g.a + (p.choose 2 : ZMod (p^2)) * g.k.val * g.a) * square_zero p

/-- grp.products.order-p-cubed-as-semidirect. Order of the generator of the normal factor. -/
theorem generator_order (p : ℕ) [Fact p.Prime] : orderOf (A.mk 1 0 : A p) = p^2 := by
  apply orderOf_eq_prime_pow (n := 1)
  · rw [pow_one, powA]
    intro h
    have e := congrArg A.a h
    change (p : ZMod (p^2))*1 + p.choose 2 * coeff (0 : ZMod p)*1 = 0 at e
    simp [coeff, p_ne p] at e
  · exact powA_square _

/-- grp.products.order-p-cubed-as-semidirect. Exponent of A for every prime. -/
theorem exponentA (p : ℕ) [Fact p.Prime] : Monoid.exponent (A p) = p^2 := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr powA_square)
  rw [← generator_order p]
  exact Monoid.order_dvd_exponent _

/-- grp.products.order-p-cubed-as-semidirect. The p-th power in A for odd primes. -/
theorem oddA (hp : 2 < p) (g : A p) : g^p = ⟨p*g.a,0⟩ := by
  obtain ⟨m, hm⟩ := (Fact.out (p := p.Prime)).dvd_choose_self (by decide : 2 ≠ 0) hp
  rw [powA, hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  congr 1
  unfold coeff
  linear_combination (m : ZMod (p^2)) * g.k.val * g.a * square_zero p

/-- grp.products.order-p-cubed-as-semidirect. The p-th power in B for odd primes. -/
theorem oddB (hp : 2 < p) (g : B p) : g^p = 1 := by
  have h := (Fact.out (p := p.Prime)).dvd_choose_self (by decide : 2 ≠ 0) hp
  rw [powB, (ZMod.natCast_eq_zero_iff _ _).mpr h]
  change _ = B.mk 0 0 0
  simp

/-- grp.products.order-p-cubed-as-semidirect. Exponent of B for odd primes. -/
theorem exponentB (hp : 2 < p) : Monoid.exponent (B p) = p := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (oddB hp))
  have h : orderOf (B.mk 1 0 0 : B p) = p := by
    apply orderOf_eq_prime (oddB hp _)
    exact fun e => one_ne_zero (α := ZMod p) (congrArg B.x e)
  have hd := Monoid.order_dvd_exponent (B.mk 1 0 0 : B p)
  rwa [h] at hd

/-- grp.products.order-p-cubed-as-semidirect. Separation by exponent. -/
theorem no_iso (hp : 2 < p) : IsEmpty (A p ≃* B p) := by
  constructor
  intro e
  have h := Monoid.exponent_eq_of_mulEquiv e
  rw [exponentA, exponentB hp] at h
  nlinarith

/-- grp.products.order-p-cubed-as-semidirect. The exceptional square at two. -/
theorem exceptional_square : (B.mk 0 1 1 : B 2)^2 = B.mk 1 0 0 := by
  rw [sq]
  decide

open DihedralGroup

/-- grp.products.order-p-cubed-as-semidirect. The map from A₂ to rotations and reflections. -/
def toD (g : A 2) : DihedralGroup 4 := if g.k = 0 then r g.a else sr (-g.a)

/-- grp.products.order-p-cubed-as-semidirect. The inverse on rotations and reflections. -/
def fromD : DihedralGroup 4 → A 2
  | r i => ⟨i,0⟩
  | sr i => ⟨-i,1⟩

/-- quoted result: grp.products.dihedral-as-semidirect, part 3 at n = 4. The first dihedral identification. -/
def isoA : A 2 ≃* DihedralGroup 4 where
  toFun := toD
  invFun := fromD
  left_inv := by
    rintro ⟨a,k⟩
    exact (by decide : ∀ a k, fromD (toD ⟨a,k⟩) = ⟨a,k⟩) a k
  right_inv := by
    rintro (i|i) <;> simp [fromD, toD]
  map_mul' := by
    rintro ⟨a,k⟩ ⟨b,l⟩
    exact (by decide : ∀ a k b l, toD (A.mk a k * A.mk b l) =
      toD ⟨a,k⟩ * toD ⟨b,l⟩) a k b l

/-- grp.products.order-p-cubed-as-semidirect. Read u^(2x+y) v^(k-y) as rotation and reflection coordinates in A₂. -/
def toA (g : B 2) : A 2 := ⟨2*g.x.val + g.y.val, g.k - g.y⟩

/-- grp.products.order-p-cubed-as-semidirect. Recover the two bits of the rotation. -/
def fromA (g : A 2) : B 2 := ⟨↑(g.a.val / 2), ↑g.a.val, g.k + ↑g.a.val⟩

/-- grp.products.order-p-cubed-as-semidirect. The two constructions coincide at two. -/
def isoBA : B 2 ≃* A 2 where
  toFun := toA
  invFun := fromA
  left_inv := by
    rintro ⟨x,y,k⟩
    exact (by decide : ∀ x y k, fromA (toA ⟨x,y,k⟩) = ⟨x,y,k⟩) x y k
  right_inv := by
    rintro ⟨a,k⟩
    exact (by decide : ∀ a k, toA (fromA ⟨a,k⟩) = ⟨a,k⟩) a k
  map_mul' := by
    rintro ⟨x,y,k⟩ ⟨u,v,l⟩
    exact (by decide : ∀ x y k u v l, toA (B.mk x y k * B.mk u v l) =
      toA ⟨x,y,k⟩ * toA ⟨u,v,l⟩) x y k u v l

/-- grp.products.order-p-cubed-as-semidirect. The second dihedral identification. -/
def isoB : B 2 ≃* DihedralGroup 4 := isoBA.trans isoA

/-- grp.products.order-p-cubed-as-semidirect. The exceptional exponent. -/
theorem exponentB_two : Monoid.exponent (B 2) = 4 :=
  (Monoid.exponent_eq_of_mulEquiv isoBA).trans (exponentA 2)

/-- grp.products.order-p-cubed-as-semidirect. Divisibility criterion on the first coordinate. -/
private theorem root_iffFrom (power : ∀ g : A p, g^p = ⟨p*g.a,0⟩) (g : A p) : g^p = 1 ↔ p ∣ g.a.val := by
  rw [power]
  change A.mk _ _ = A.mk 0 0 ↔ _
  simp only [A.mk.injEq, and_true]
  have h : (p : ZMod (p^2)) * g.a = ↑(p * g.a.val) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_zero_iff]
  generalize g.a.val = n
  rw [sq, Nat.mul_dvd_mul_iff_left (Fact.out (p := p.Prime)).pos]

/-- grp.products.order-p-cubed-as-semidirect. Divisibility criterion on the first coordinate. -/
theorem root_iff (hp : 2 < p) (g : A p) : g^p = 1 ↔ p ∣ g.a.val :=
  root_iffFrom (oddA hp) g

/-- grp.products.order-p-cubed-as-semidirect. Multiplying a residue by p embeds it in the multiples of p modulo p². -/
theorem coeff_injective : Function.Injective (coeff (p := p)) := by
  intro k l e
  unfold coeff at e
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, sq] at e
  have h := Nat.ModEq.mul_right_cancel' (Fact.out (p := p.Prime)).ne_zero e
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- grp.products.order-p-cubed-as-semidirect. The p-th roots of unity are parametrised by two residues. -/
private theorem root_countFrom (power : ∀ g : A p, g^p = ⟨p*g.a,0⟩) :
    Fintype.card {g : A p // g^p = 1} = p^2 := by
  let f : ZMod p × ZMod p → {g : A p // g^p = 1} := fun t =>
    ⟨⟨coeff t.1,t.2⟩, by
      rw [power]
      change A.mk ((p : ZMod (p^2)) * coeff t.1) 0 = A.mk 0 0
      congr 1
      unfold coeff
      linear_combination (t.1.val : ZMod (p^2)) * square_zero p⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t u e
      exact Prod.ext (coeff_injective (congrArg (fun z => z.val.a) e))
        (congrArg (fun z => z.val.k) e)
    · rintro ⟨g,hg⟩
      obtain ⟨m, hm⟩ := (root_iffFrom power g).mp hg
      refine ⟨(m,g.k), Subtype.ext (A.ext ?_ rfl)⟩
      change coeff (m : ZMod p) = g.a
      rw [coeff_nat, mul_comm, ← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]
  rw [← Fintype.card_of_bijective hf, Fintype.card_prod, ZMod.card, sq]

/-- grp.products.order-p-cubed-as-semidirect. The p-th roots of unity are parametrised by two residues. -/
theorem root_count (hp : 2 < p) :
    Fintype.card {g : A p // g^p = 1} = p^2 :=
  root_countFrom (oddA hp)

open scoped Classical

/-- grp.products.order-p-cubed-as-semidirect. The order-p elements are precisely the nonidentity roots. -/
private theorem count_pFrom (roots : Fintype.card {g : A p // g^p = 1} = p^2) :
    Fintype.card {g : A p // orderOf g = p} = p^2 - 1 := by
  let e : {g : A p // g^p = 1} := ⟨1, one_pow _⟩
  let f : {g : A p // orderOf g = p} ≃ {g : {g : A p // g^p = 1} // ¬g = e} :=
    { toFun := fun g => ⟨⟨g.val, (orderOf_eq_prime_iff.mp g.property).1⟩,
        fun h => (orderOf_eq_prime_iff.mp g.property).2 (congrArg Subtype.val h)⟩
      invFun := fun g => ⟨g.val.val, orderOf_eq_prime_iff.mpr
        ⟨g.val.property, fun h => g.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f, Fintype.card_subtype_compl, Fintype.card_subtype_eq, roots]

/-- grp.products.order-p-cubed-as-semidirect. The order-p elements are precisely the nonidentity roots. -/
theorem count_p (hp : 2 < p) :
    Fintype.card {g : A p // orderOf g = p} = p^2 - 1 :=
  count_pFrom (root_count hp)

/-- grp.products.order-p-cubed-as-semidirect. The complement consists of elements of order p². -/
private theorem count_squareFrom (hp : 2 < p) (roots : Fintype.card {g : A p // g^p = 1} = p^2)
    (bound : ∀ g : A p, orderOf g ∣ p^2) :
    Fintype.card {g : A p // orderOf g = p^2} = p^3 - p^2 := by
  have h (g : A p) : orderOf g = p^2 ↔ ¬g^p = 1 := by
    constructor
    · intro he hr
      have hd := orderOf_dvd_of_pow_eq_one hr
      rw [he] at hd
      have := Nat.le_of_dvd (by omega : 0 < p) hd
      nlinarith
    · intro hn
      exact orderOf_eq_prime_pow (n := 1) (by rwa [pow_one]) (orderOf_dvd_iff_pow_eq_one.mp (bound g))
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_compl,
    cardA, roots]

/-- grp.products.order-p-cubed-as-semidirect. The complement consists of elements of order p². -/
theorem count_square (hp : 2 < p) :
    Fintype.card {g : A p // orderOf g = p^2} = p^3 - p^2 :=
  count_squareFrom hp (root_count hp) (fun g => orderOf_dvd_of_pow_eq_one (powA_square g))

/-- grp.products.order-p-cubed-as-semidirect. A cyclic action by iterates, with composition written additively in AddAut. -/
def action {M : Type} [AddCommGroup M] (f : AddAut M) (h : addOrderOf f = p) :
    ZMod p →+ AddAut M where
  toFun k := k.val • f
  map_zero' := by simp
  map_add' k l := by
    rw [ZMod.val_add, ← add_nsmul]
    simpa only [h] using mod_addOrderOf_nsmul f (k.val + l.val)

/-- grp.products.order-p-cubed-as-semidirect. The law of A is the external semidirect law for scaling. -/
theorem lawA (g h : A p) :
    g*h = ⟨g.a + action (scale p) (scale_order p) g.k h.a, g.k + h.k⟩ := by
  change prodA g h = A.mk (g.a + (g.k.val • scale p) h.a) _
  rw [scale_pow]
  rfl

/-- grp.products.order-p-cubed-as-semidirect. The law of B is the external semidirect law for the shear. -/
theorem lawB (g h : B p) :
    let t := action (shear p) (shear_order p) g.k (h.x,h.y)
    g*h = ⟨g.x + t.1,g.y + t.2,g.k + h.k⟩ := by
  change prodB g h = B.mk (g.x + ((g.k.val • shear p) (h.x,h.y)).1)
    (g.y + ((g.k.val • shear p) (h.x,h.y)).2) _
  rw [shear_pow, ZMod.natCast_zmod_val]
  simp [prodB, add_assoc]

/-- grp.products.order-p-cubed-as-semidirect. Cardinalities, exponents, odd-prime powers and counts, and the dihedral exception. -/
theorem orderPCubed (p : ℕ) [Fact p.Prime] :
    Fintype.card (A p) = p^3 ∧ Fintype.card (B p) = p^3 ∧
    orderOf (A.mk 1 0 : A p) = p^2 ∧ Monoid.exponent (A p) = p^2 ∧
    (2 < p → (∀ g : B p, g^p = 1) ∧ Monoid.exponent (B p) = p ∧
      (∀ g : A p, g^p = ⟨p*g.a,0⟩) ∧
      Fintype.card {g : A p // orderOf g = p} = p^2 - 1 ∧
      Fintype.card {g : A p // orderOf g = p^2} = p^3 - p^2 ∧ IsEmpty (A p ≃* B p)) ∧
    Nonempty (A 2 ≃* DihedralGroup 4) ∧ Nonempty (B 2 ≃* DihedralGroup 4) ∧
    Monoid.exponent (B 2) = 4 :=
  ⟨cardA p, cardB p, generator_order p, exponentA p,
    fun hp => ⟨oddB hp, exponentB hp, oddA hp, count_p hp, count_square hp, no_iso hp⟩,
    ⟨isoA⟩, ⟨isoB⟩, exponentB_two⟩

/-- grp.products.order-p-cubed-as-semidirect. Coordinate test for exact order p. -/
theorem order_p_iff (hp : 2 < p) (g : A p) :
    orderOf g = p ↔ p ∣ g.a.val ∧ g ≠ 1 := by
  rw [orderOf_eq_prime_iff, root_iff hp]

/-- grp.products.order-p-cubed-as-semidirect. The binomial divisibility boundary. -/
theorem choose_iff (p : ℕ) [Fact p.Prime] : p ∣ p.choose 2 ↔ Odd p := by
  have hp := Fact.out (p := p.Prime)
  rcases hp.eq_two_or_odd with rfl | ho
  · decide
  · exact iff_of_true (hp.dvd_choose_self (by decide : 2 ≠ 0)
      (by have := hp.two_le; omega)) (Nat.odd_iff.mpr ho)

-- heisenberg
/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. The matrices of grp.zoo.heisenberg-p. -/
def U (a b c : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

/-- quoted result: grp.zoo.heisenberg-p, rule H1. -/
theorem U_mul (a b c d e f : ZMod p) :
    U a b c * U d e f = U (a+d) (b+e) (c+f+a*e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, U] <;> ring

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. The three upper entries recover the triple. -/
theorem U_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun t : ZMod p × ZMod p × ZMod p => U t.1 t.2.1 t.2.2) := by
  intro x y h
  exact Prod.ext (congrArg (fun M => M 0 1) h)
    (Prod.ext (congrArg (fun M => M 1 2) h) (congrArg (fun M => M 0 2) h))

-- exponent-of-a
/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. Lagrange and noncyclicity rule out the largest order.
Mathlib: isCyclic_iff_exists_orderOf_eq_natCard and the exponent divisibility lemmas. -/
private theorem cubeBound {G : Type*} [Group G] [Finite G]
    (card : Nat.card G = p^3) (nc : ¬ IsCyclic G) (x : G) (hx : orderOf x = p^2) :
    (∀ g : G, orderOf g ∣ p^2) ∧ Monoid.exponent G = p^2 := by
  have bound (g : G) : orderOf g ∣ p^2 := by
    have d := (Cosets.Lagrange.orderDividesByCyclicSubgroup g).1
    rw [card] at d
    have ne : orderOf g ≠ p^3 := fun e => nc
      (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g, e.trans card.symm⟩)
    obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow (Fact.out (p := p.Prime))).mp d
    have : k ≠ 3 := fun e => ne (by rwa [e] at eq)
    rw [eq]
    exact pow_dvd_pow _ (by omega)
  refine ⟨bound, Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
    fun g => orderOf_dvd_iff_pow_eq_one.mp (bound g)) ?_⟩
  rw [← hx]
  exact Monoid.order_dvd_exponent _

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. Compute powers inside the cyclic factor. -/
private theorem normalGenerator (p : ℕ) [Fact p.Prime] :
    orderOf (A.mk 1 0 : A p) = p^2 := by
  have powers (m : ℕ) : (A.mk 1 0 : A p)^m = A.mk m 0 := by
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero]; rfl
    | succ m ih => rw [pow_succ, ih, lawA]; simp
  apply orderOf_eq_prime_pow (n := 1)
  · rw [pow_one, powers]
    exact fun h => p_ne p (congrArg A.a h)
  · rw [powers, ZMod.natCast_self]; rfl

-- power-sum
/-- quoted result: grp.products.semidirect-inverse-and-powers.
The left multiplication recurrence for an additive action. -/
private theorem orbitSucc {M : Type} [AddCommGroup M] (f : AddAut M) (x : M) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (i • f) x) =
      x + f (∑ i ∈ Finset.range m, (i • f) x) := by
  rw [Finset.sum_range_succ', add_comm, map_sum]
  simp only [zero_smul, AddAut.zero_apply, succ_nsmul', AddAut.add_apply]

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. Sum of iterates in B. -/
theorem sumPowerB (g : B p) (m : ℕ) :
    let S := ∑ i ∈ Finset.range m, (i • action (shear p) (shear_order p) g.k) (g.x,g.y)
    g^m = ⟨S.1, S.2, m • g.k⟩ := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    dsimp only at ih ⊢
    rw [pow_succ', ih, lawB, orbitSucc, succ_nsmul']
    rfl

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. Sum of iterates in A. -/
theorem sumPowerA (g : A p) (m : ℕ) :
    g^m = ⟨∑ i ∈ Finset.range m, (i • action (scale p) (scale_order p) g.k) g.a,
      m • g.k⟩ := by
  induction m with
  | zero => simp; rfl
  | succ m ih => rw [pow_succ', ih, lawA, orbitSucc, succ_nsmul']

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. Gauss's formula and the odd-prime factor. -/
private theorem gaussOdd (hp : 2 < p) : p ∣ ∑ i ∈ Finset.range p, i := by
  obtain ⟨k, hk⟩ := (Fact.out (p := p.Prime)).odd_of_ne_two hp.ne'
  have e : p - 1 = k * 2 := by omega
  rw [Finset.sum_range_id, e, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact dvd_mul_right _ _

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. Evaluate the shear orbit one coordinate at a time. -/
private theorem sumEvalB (g : B p) :
    g^p = ⟨p*g.x + (∑ i ∈ Finset.range p, i : ℕ)*g.k*g.y, p*g.y, 0⟩ := by
  have term (i : ℕ) :
      (i • action (shear p) (shear_order p) g.k) (g.x,g.y) =
        (g.x + i*g.k*g.y, g.y) := by
    change (i • g.k.val • shear p) _ = _
    rw [smul_smul, shear_pow, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [sumPowerB]
  simp only [term, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum, ZMod.natCast_self, zero_mul]

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. Evaluate the multiplier orbit. -/
private theorem sumEvalA (g : A p) :
    g^p = ⟨p*g.a + (∑ i ∈ Finset.range p, i : ℕ)*g.k.val*(p : ZMod (p^2))*g.a, 0⟩ := by
  have term (i : ℕ) :
      (i • action (scale p) (scale_order p) g.k) g.a =
        g.a + i*g.k.val*(p : ZMod (p^2))*g.a := by
    change (i • g.k.val • scale p) _ = _
    rw [smul_smul, scale_pow, Nat.cast_mul, add_mul, one_mul]
  rw [sumPowerA]
  simp only [term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum, ZMod.natCast_self, zero_mul]

-- p-two: supply the recognition result independently of either coordinate model.
/-- quoted result: grp.zoo.d4-recognition. The normal forms are u^i and v*u^i.
Conjugation by v acts by inversion, since the identity action would make G abelian. -/
theorem d4Recognition {G : Type*} [Group G] [Finite G] (card : Nat.card G = 8)
    (nc : ¬ IsMulCommutative G) (u v : G) (hu : orderOf u = 4) (hv : orderOf v = 2)
    (out : v ∉ Subgroup.zpowers u) : Nonempty (G ≃* DihedralGroup 4) := by
  classical
  let H := Subgroup.zpowers u
  have idx : H.index = 2 := by rw [Subgroup.index_eq_card_div, card, Nat.card_zpowers, hu]
  have vv : v * v = 1 := by rw [← sq, ← hv, pow_orderOf_eq_one]
  let R (i : ZMod 4) := u ^ i.val
  have cover (x : G) (hx : x ∈ H) : ∃ i, R i = x := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hx)
    rw [Finset.mem_range, hu] at hn
    exact ⟨n, by unfold R; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hn]⟩
  have forms (x : G) : ∃ i, R i = x ∨ v * R i = x := by
    by_cases h : x ∈ H
    · obtain ⟨i, hi⟩ := cover x h
      exact ⟨i, .inl hi⟩
    have hx : v*x ∈ H := (Subgroup.mul_mem_iff_of_index_two idx).mpr (iff_of_false out h)
    obtain ⟨i, hi⟩ := cover _ hx
    exact ⟨i, .inr (by rw [hi, ← mul_assoc, vv, one_mul])⟩
  have notComm : ¬ Commute u v := by
    intro h
    apply nc
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨i, hi⟩ := forms x
    obtain ⟨j, hj⟩ := forms y
    have ij : Commute (R i) (R j) := ((Commute.refl u).pow_left _).pow_right _
    have iv : Commute (R i) v := h.pow_left _
    have vj : Commute v (R j) := h.symm.pow_right _
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ij.eq
    · exact (iv.mul_right ij).eq
    · exact (vj.mul_left ij).eq
    · exact (((Commute.refl v).mul_right vj).mul_left (iv.mul_right ij)).eq
  have rel : u * v = v * u⁻¹ := by
    have hm := (Subgroup.normal_of_index_eq_two idx).conj_mem u (Subgroup.mem_zpowers u) v
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
    rw [Finset.mem_range, hu] at hn
    have sc : SemiconjBy v u (u^n) := by rw [he]; unfold SemiconjBy; group
    have ord := SemiconjBy.orderOf_eq v sc
    rw [hu] at ord
    have fourth : u^4 = 1 := by rw [← hu, pow_orderOf_eq_one]
    interval_cases n
    · simp at ord
    · rw [pow_one] at sc
      exact (notComm (Commute.symm sc)).elim
    · have d := orderOf_dvd_of_pow_eq_one (show (u^2)^2 = 1 by rw [← pow_mul]; exact fourth)
      rw [← ord] at d
      exact absurd d (by decide)
    · have inv : u^3 = u⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact fourth
      rw [inv] at sc
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, sc.eq, mul_inv_cancel_left]
  have plus (i j : ZMod 4) : R (i+j) = R i * R j := by
    unfold R
    rw [ZMod.val_add, ← pow_add]
    simpa only [hu] using pow_mod_orderOf u (i.val+j.val)
  have slide (i j : ZMod 4) : R i * (v * R j) = v * R (j-i) := by
    have sc : SemiconjBy v u⁻¹ u := rel.symm
    have move : R i * v = v * (R i)⁻¹ := by
      simpa only [R, inv_pow] using (sc.pow_right i.val).eq.symm
    have diff : R (j-i) = (R i)⁻¹ * R j := by
      rw [eq_inv_mul_iff_mul_eq, ← plus, add_comm, sub_add_cancel]
    rw [← mul_assoc, move, mul_assoc, diff]
  let f : DihedralGroup 4 →* G :=
    { toFun := fun x => match x with
        | r i => R i
        | sr i => v * R i
      map_one' := by change R 0 = 1; simp [R]
      map_mul' := by
        rintro (i|i) (j|j) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
        · exact plus i j
        · exact (slide i j).symm
        · rw [plus, mul_assoc]
        · rw [mul_assoc, slide, ← mul_assoc, vv, one_mul] }
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨i, h|h⟩ := forms x
    · exact ⟨r i, h⟩
    · exact ⟨sr i, h⟩
  exact ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨surj, by rw [DihedralGroup.nat_card, card]⟩)).symm⟩

/-- grp.products.order-p-cubed-as-semidirect.proof-power-formula-and-binomials. The seven steps, including H1 on the actual matrices. -/
theorem powerFormulaAndBinomials (p : ℕ) [Fact p.Prime] :
    addOrderOf (shear p) = p ∧ Fintype.card (B p) = p^3 ∧ ¬ IsMulCommutative (B p) ∧
    Function.Injective (fun g : B p => U g.k g.y g.x) ∧
    (∀ a b c : ZMod p, ∃ g : B p, U g.k g.y g.x = U a b c) ∧
    (∀ g h : B p, U g.k g.y g.x * U h.k h.y h.x =
      U (g*h).k (g*h).y (g*h).x) ∧
    (∀ n : ℕ, (1 + p : ZMod (p^2)) ^ n = 1 + n * (p : ZMod (p^2))) ∧
    addOrderOf (scale p) = p ∧ Fintype.card (A p) = p^3 ∧ ¬ IsMulCommutative (A p) ∧
    orderOf (A.mk 1 0 : A p) = p^2 ∧ Monoid.exponent (A p) = p^2 ∧
    (2 < p → (∀ g : B p, g^p = 1) ∧ Monoid.exponent (B p) = p ∧
      (∀ g : A p, g^p = ⟨p*g.a,0⟩) ∧
      (∀ g : A p, orderOf g = p ↔ p ∣ g.a.val ∧ g ≠ 1) ∧
      Fintype.card {g : A p // orderOf g = p} = p^2 - 1 ∧
      Fintype.card {g : A p // orderOf g = p^2} = p^3 - p^2 ∧ IsEmpty (A p ≃* B p)) ∧
    Nonempty (A 2 ≃* DihedralGroup 4) ∧ Nonempty (B 2 ≃* DihedralGroup 4) ∧
    (1 + 2 : ZMod 4) = -1 ∧ Nonempty (A 2 ≃* B 2) ∧
    Monoid.exponent (A 2) = 4 ∧ Monoid.exponent (B 2) = 4 := by
  -- shear: action and lawB realise the cyclic action, noncommB tests the generator.
  have shearStep (q : ℕ) [Fact q.Prime] :
      addOrderOf (shear q) = q ∧ Fintype.card (B q) = q^3 ∧ ¬ IsMulCommutative (B q) :=
    ⟨shear_order q, cardB q, fun h => noncommB q (isMulCommutative_iff.mp h _ _)⟩
  -- heisenberg: theta is bijective and U_injective recovers its three entries.
  have heisenberg (g h : B p) : U g.k g.y g.x * U h.k h.y h.x =
      U (g*h).k (g*h).y (g*h).x := U_mul _ _ _ _ _ _
  -- multiplier: action and lawA realise scaling, noncommA tests the generator.
  have multiplier : ¬ IsMulCommutative (A p) :=
    fun h => noncommA p (isMulCommutative_iff.mp h _ _)
  -- exponent-of-a: Mathlib IsCyclic.commGroup supplies cyclic commutativity.
  have nc : ¬ IsCyclic (A p) := by
    intro cyclic
    exact multiplier (isMulCommutative_iff.mpr fun x y =>
      (IsCyclic.commGroup (α := A p)).mul_comm x y)
  have gen := normalGenerator p
  obtain ⟨bound, expA⟩ := cubeBound (by rw [Nat.card_eq_fintype_card, cardA]) nc _ gen
  obtain ⟨sh, cb, nb⟩ := shearStep p
  refine ⟨sh, cb, nb, (U_injective p).comp (theta p).injective,
    fun a b c => ⟨(theta p).symm (a,b,c), rfl⟩, heisenberg,
    multiplier_pow p, scale_order p, cardA p, multiplier,
    gen, expA, ?_, ?_⟩
  · -- power-sum: Mathlib orderOf_eq_prime and Monoid.order_dvd_exponent.
    intro hp
    have div := gaussOdd hp
    have pb (g : B p) : g^p = 1 := by
      rw [sumEvalB, (ZMod.natCast_eq_zero_iff _ _).mpr div]
      change _ = B.mk 0 0 0
      simp
    have expB : Monoid.exponent (B p) = p := by
      apply Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr pb)
      have ord := orderOf_eq_prime (pb (B.mk 1 0 0))
        (fun h => one_ne_zero (α := ZMod p) (congrArg B.x h))
      have d := Monoid.order_dvd_exponent (B.mk 1 0 0 : B p)
      rwa [ord] at d
    have pa (g : A p) : g^p = ⟨p*g.a,0⟩ := by
      obtain ⟨t, ht⟩ := div
      rw [sumEvalA, ht, Nat.cast_mul]
      congr 1
      linear_combination (t : ZMod (p^2)) * g.k.val * g.a * square_zero p
    -- orders-in-a: remove 1 from the roots, then take the complement.
    -- Mathlib: orderOf_eq_prime_iff, orderOf_dvd_iff_pow_eq_one, MulEquiv.orderOf_eq.
    have roots := root_countFrom pa
    have test (g : A p) : orderOf g = p ↔ p ∣ g.a.val ∧ g ≠ 1 := by
      rw [orderOf_eq_prime_iff, root_iffFrom pa]
    have separate : IsEmpty (A p ≃* B p) := by
      constructor
      intro e
      have d := orderOf_dvd_of_pow_eq_one (pb (e (A.mk 1 0)))
      rw [MulEquiv.orderOf_eq, gen] at d
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by nlinarith) d
    exact ⟨pb, expB, pa, test, count_pFrom roots, count_squareFrom hp roots bound, separate⟩
  · -- p-two: isoA is the quoted inverting semidirect product at n = 4.
    have inversion : (1 + 2 : ZMod 4) = -1 := by decide
    have aIso : Nonempty (A 2 ≃* DihedralGroup 4) := ⟨isoA⟩
    let u : B 2 := ⟨0,1,1⟩
    let v : B 2 := ⟨0,0,1⟩
    have u2 : u^2 = B.mk 1 0 0 := exceptional_square
    have ne : u^2 ≠ 1 := by rw [u2]; decide
    have u4 : u^4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul, u2, sq]; decide
    have hu : orderOf u = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using ne) u4
    have u3 : u^3 = B.mk 1 1 1 := by rw [pow_succ, u2]; unfold u; decide
    have out : v ∉ Subgroup.zpowers u := by
      rw [mem_zpowers_iff_mem_range_orderOf, hu]
      intro h
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      rw [Finset.mem_range] at hi
      interval_cases i <;> simp only [pow_zero, pow_one, u2, u3] at he <;>
        exact absurd he (by simp only [v, u]; decide)
    have hv : orderOf v = 2 := orderOf_eq_prime (by unfold v; rw [sq]; decide)
      (by unfold v; decide)
    obtain ⟨_, size, nonab⟩ := shearStep 2
    obtain ⟨e⟩ := d4Recognition (by rw [Nat.card_eq_fintype_card, size]; rfl) nonab u v hu hv out
    -- Mathlib: DihedralGroup.nat_card, not_isCyclic, orderOf_r_one,
    -- Monoid.exponent_eq_of_mulEquiv.
    have expD : Monoid.exponent (DihedralGroup 4) = 4 :=
      (cubeBound (p := 2) DihedralGroup.nat_card (DihedralGroup.not_isCyclic (by decide))
        (r 1) DihedralGroup.orderOf_r_one).2
    exact ⟨aIso, ⟨e⟩, inversion, ⟨isoA.trans e.symm⟩,
      (Monoid.exponent_eq_of_mulEquiv isoA).trans expD,
      (Monoid.exponent_eq_of_mulEquiv e).trans expD⟩

-- #print axioms choose_iff
-- #print axioms order_p_iff
-- #print axioms orderPCubed
-- #print axioms lawA
-- #print axioms lawB
-- #print axioms noncommA
-- #print axioms noncommB
-- #print axioms theta_mul
-- #print axioms exceptional_square

end Arche.Lessons.Products.OrderPCubed
