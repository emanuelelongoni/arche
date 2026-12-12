import Mathlib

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

/-- grp.products.order-p-cubed-as-semidirect. The first dihedral identification. -/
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
theorem root_iff (hp : 2 < p) (g : A p) : g^p = 1 ↔ p ∣ g.a.val := by
  rw [oddA hp]
  change A.mk _ _ = A.mk 0 0 ↔ _
  simp only [A.mk.injEq, and_true]
  have h : (p : ZMod (p^2)) * g.a = ↑(p * g.a.val) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_zero_iff]
  generalize g.a.val = n
  rw [sq, Nat.mul_dvd_mul_iff_left (Fact.out (p := p.Prime)).pos]

/-- grp.products.order-p-cubed-as-semidirect. Multiplying a residue by p embeds it in the multiples of p modulo p². -/
theorem coeff_injective : Function.Injective (coeff (p := p)) := by
  intro k l e
  unfold coeff at e
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, sq] at e
  have h := Nat.ModEq.mul_right_cancel' (Fact.out (p := p.Prime)).ne_zero e
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- grp.products.order-p-cubed-as-semidirect. The p-th roots of unity are parametrised by two residues. -/
theorem root_count (hp : 2 < p) :
    Fintype.card {g : A p // g^p = 1} = p^2 := by
  let f : ZMod p × ZMod p → {g : A p // g^p = 1} := fun t =>
    ⟨⟨coeff t.1,t.2⟩, by
      rw [oddA hp]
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
      obtain ⟨m, hm⟩ := (root_iff hp g).mp hg
      refine ⟨(m,g.k), Subtype.ext (A.ext ?_ rfl)⟩
      change coeff (m : ZMod p) = g.a
      rw [coeff_nat, mul_comm, ← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]
  rw [← Fintype.card_of_bijective hf, Fintype.card_prod, ZMod.card, sq]

open scoped Classical

/-- grp.products.order-p-cubed-as-semidirect. The order-p elements are precisely the nonidentity roots. -/
theorem count_p (hp : 2 < p) :
    Fintype.card {g : A p // orderOf g = p} = p^2 - 1 := by
  let e : {g : A p // g^p = 1} := ⟨1, one_pow _⟩
  let f : {g : A p // orderOf g = p} ≃ {g : {g : A p // g^p = 1} // ¬g = e} :=
    { toFun := fun g => ⟨⟨g.val, (orderOf_eq_prime_iff.mp g.property).1⟩,
        fun h => (orderOf_eq_prime_iff.mp g.property).2 (congrArg Subtype.val h)⟩
      invFun := fun g => ⟨g.val.val, orderOf_eq_prime_iff.mpr
        ⟨g.val.property, fun h => g.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f, Fintype.card_subtype_compl, Fintype.card_subtype_eq, root_count hp]

/-- grp.products.order-p-cubed-as-semidirect. The complement consists of elements of order p². -/
theorem count_square (hp : 2 < p) :
    Fintype.card {g : A p // orderOf g = p^2} = p^3 - p^2 := by
  have h (g : A p) : orderOf g = p^2 ↔ ¬g^p = 1 := by
    constructor
    · intro he hr
      have hd := orderOf_dvd_of_pow_eq_one hr
      rw [he] at hd
      have := Nat.le_of_dvd (by omega : 0 < p) hd
      nlinarith
    · intro hn
      exact orderOf_eq_prime_pow (n := 1) (by rwa [pow_one]) (powA_square g)
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_compl,
    cardA, root_count hp]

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
