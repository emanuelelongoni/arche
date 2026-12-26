import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.End
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SquareRoots.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.sections.cocycle.square-roots`, stated in the section
"A table that has to fit".

The product `g * h` in `Equiv.Perm (ZMod 7)` is the composition: first `h`, then `g`.
-/

/-- The three factors 1, 2 and 4 among the remainders modulo 7. -/
def Factor (a : ZMod 7) : Prop := a = 1 ∨ a = 2 ∨ a = 4

instance : DecidablePred Factor := fun a => inferInstanceAs (Decidable (a = 1 ∨ a = 2 ∨ a = 4))

/-- The factors are closed under products. -/
theorem Factor.mul : ∀ {a b : ZMod 7}, Factor a → Factor b → Factor (a * b) := by decide

/-- Each factor has an inverse among the factors. -/
theorem Factor.inv : ∀ {a : ZMod 7}, Factor a → ∃ c, Factor c ∧ c * a = 1 := by decide

/-- The maps `z ↦ a z + b` of the remainders modulo 7 with `a` one of 1, 2, 4: a group under
composition. -/
def G : Subgroup (Equiv.Perm (ZMod 7)) where
  carrier := {g | ∃ a b : ZMod 7, Factor a ∧ ∀ z, g z = a * z + b}
  one_mem' := ⟨1, 0, .inl rfl, fun z => by simp⟩
  mul_mem' := by
    rintro g h ⟨a, b, ha, hg⟩ ⟨c, d, hc, hh⟩
    exact ⟨a * c, a * d + b, ha.mul hc, fun z => by rw [Equiv.Perm.mul_apply, hh, hg]; ring⟩
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    obtain ⟨c, hc, hca⟩ := ha.inv
    refine ⟨c, -(c * b), hc, fun z => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hg]
    linear_combination (b - z) * hca

/-- The shift `z ↦ z + b`. -/
def shift (b : ZMod 7) : Equiv.Perm (ZMod 7) := Equiv.addRight b

@[simp] theorem shift_apply (b z : ZMod 7) : shift b z = z + b := rfl

/-- The shift as an element of `G`. -/
def shiftG (b : ZMod 7) : G := ⟨shift b, 1, b, .inl rfl, fun z => by simp⟩

/-- The shifts, as a subgroup of `G`. -/
def A : Subgroup G where
  carrier := Set.range shiftG
  one_mem' := ⟨0, Subtype.ext (Equiv.ext fun z => by simp [shiftG])⟩
  mul_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨c + b, Subtype.ext (Equiv.ext fun z => by simp [shiftG, add_assoc])⟩
  inv_mem' := by
    rintro _ ⟨b, rfl⟩
    refine ⟨-b, eq_inv_of_mul_eq_one_left (Subtype.ext (Equiv.ext fun z => by simp [shiftG]))⟩

/-- Every factor with every shift gives an element of `G`. -/
theorem exists_mem {a : ZMod 7} (ha : Factor a) (b : ZMod 7) :
    ∃ g ∈ G, ∀ z, g z = a * z + b := by
  obtain ⟨c, -, hca⟩ := ha.inv
  refine ⟨⟨fun z => a * z + b, fun z => c * (z - b), fun z => ?_, fun z => ?_⟩, ⟨a, b, ha, ?_⟩, ?_⟩
  · linear_combination z * hca
  · linear_combination (z - b) * hca
  · exact fun _ => rfl
  · exact fun _ => rfl

/-- Conjugation by `z ↦ a z + d` turns the shift by `b` into the shift by `a b`. -/
theorem conj_shift (g : G) (a d : ZMod 7) (hg : ∀ z, g.1 z = a * z + d) (b : ZMod 7) :
    g * shiftG b * g⁻¹ = shiftG (a * b) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Equiv.ext fun z => ?_)
  change g.1 (z + b) = g.1 z + a * b
  rw [hg, hg]; ring

/-- The factor of a map, read off from the values at 1 and 0. -/
theorem factor_eq (g : G) (a d : ZMod 7) (hg : ∀ z, g.1 z = a * z + d) : g.1 1 - g.1 0 = a := by
  rw [hg, hg]; ring

/-- The map that only looks at the factor `a`. -/
def factor : G →* ZMod 7 where
  toFun g := g.1 1 - g.1 0
  map_one' := by simp
  map_mul' := by
    rintro ⟨g, a, b, ha, hg⟩ ⟨h, c, d, hc, hh⟩
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg, hh]
    ring

/-- The table `f` with the value at `(2, 2)` replaced by `k`. -/
def replaced (f : ZMod 7 → ZMod 7 → ZMod 7) (k : ZMod 7) (x y : ZMod 7) : ZMod 7 :=
  if x = 2 ∧ y = 2 then k else f x y

/-- The equation of the errors for a table `t` at `(x, y, z)`, where `x` acts as multiplication. -/
def Equation (t : ZMod 7 → ZMod 7 → ZMod 7) (x y z : ZMod 7) : Prop :=
  x * t y z + t x (y * z) = t x y + t (x * y) z

/-- The claim `m4`. That the maps form a group is contained in the definition of `G`. -/
theorem certificate :
    -- the elements of `G` are exactly the maps `z ↦ a z + b` with `a` one of 1, 2, 4
    (∀ g, g ∈ G ↔ ∃ a b, (a = 1 ∨ a = 2 ∨ a = 4) ∧ ∀ z, g z = a * z + b) ∧
    (∀ a b, (a = 1 ∨ a = 2 ∨ a = 4) → ∃ g ∈ G, ∀ z, g z = a * z + b) ∧
    -- `A` consists of the shifts, is normal, and is a copy of the remainders modulo 7
    ((∀ g : G, g ∈ A ↔ ∃ b, ∀ z, g.1 z = z + b) ∧ A.Normal ∧
      ∃ e : Multiplicative (ZMod 7) ≃* A, ∀ b z, (e (.ofAdd b)).1.1 z = z + b) ∧
    -- the quotient is `{1, 2, 4}` with multiplication: `A` is the kernel of `g ↦ a`
    (∃ q : G →* ZMod 7, (∀ g z, g.1 z = q g * z + g.1 0) ∧ q.ker = A ∧
      Set.range q = {1, 2, 4}) ∧
    -- conjugation by a map with the factor `a` turns the shift by `b` into the shift by `a b`
    (∀ (g : G) (a d), (∀ z, g.1 z = a * z + d) → ∀ b, g * shiftG b * g⁻¹ = shiftG (a * b)) ∧
    -- the section of the page exists
    (∃ s : ZMod 7 → Equiv.Perm (ZMod 7), (∀ x, s x ∈ G) ∧
      (∀ z, s 1 z = z) ∧ (∀ z, s 2 z = 2 * z + 1) ∧ ∀ z, s 4 z = 4 * z) ∧
    ∀ s : ZMod 7 → Equiv.Perm (ZMod 7),
      (∀ z, s 1 z = z) → (∀ z, s 2 z = 2 * z + 1) → (∀ z, s 4 z = 4 * z) →
      -- it has a table of errors
      (∃ f : ZMod 7 → ZMod 7 → ZMod 7,
        ∀ x y, Factor x → Factor y → s x * s y = shift (f x y) * s (x * y)) ∧
      ∀ f : ZMod 7 → ZMod 7 → ZMod 7,
        (∀ x y, Factor x → Factor y → s x * s y = shift (f x y) * s (x * y)) →
        -- the values of the table
        ((∀ x, Factor x → f 1 x = 0 ∧ f x 1 = 0) ∧
          f 2 2 = 3 ∧ f 2 4 = 1 ∧ f 4 2 = 4 ∧ f 4 4 = 6) ∧
        -- the table satisfies the equation everywhere
        (∀ x y z, Factor x → Factor y → Factor z → Equation f x y z) ∧
        -- with `k` in place of `f 2 2`, the equation at `(2, 2, 2)` holds only for `k = 3`
        ∀ k, Equation (replaced f k) 2 2 2 ↔ k = 3 := by
  refine ⟨fun g => Iff.rfl, fun a b ha => exists_mem ha b, ⟨fun g => ⟨?_, ?_⟩, ⟨?_⟩, ?_⟩,
    ⟨factor, ?_, ?_, ?_⟩, conj_shift, ?_, ?_⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, fun z => rfl⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext (Equiv.ext fun z => (hb z).symm)⟩
  · rintro _ ⟨b, rfl⟩ g
    obtain ⟨a, d, -, hg⟩ := g.2
    exact ⟨a * b, (conj_shift g a d hg b).symm⟩
  · let e : Multiplicative (ZMod 7) →* A :=
      { toFun := fun b => ⟨shiftG b.toAdd, b.toAdd, rfl⟩
        map_one' := Subtype.ext (Subtype.ext (Equiv.ext fun z => by simp [shiftG]))
        map_mul' := fun b c => Subtype.ext (Subtype.ext (Equiv.ext fun z => by
          change z + (b.toAdd + c.toAdd) = z + c.toAdd + b.toAdd
          ring)) }
    refine ⟨MulEquiv.ofBijective e ⟨fun b c h => ?_, ?_⟩, fun b z => rfl⟩
    · have h0 : (0 : ZMod 7) + b.toAdd = 0 + c.toAdd :=
        congrArg (fun u : A => u.1.1 0) h
      rw [zero_add, zero_add] at h0
      exact h0
    · rintro ⟨_, b, rfl⟩
      exact ⟨.ofAdd b, rfl⟩
  · intro g z
    obtain ⟨a, d, -, hg⟩ := g.2
    change g.1 z = (g.1 1 - g.1 0) * z + g.1 0
    rw [factor_eq g a d hg, hg, hg]; ring
  · ext g
    obtain ⟨a, d, -, hg⟩ := g.2
    rw [MonoidHom.mem_ker]
    change g.1 1 - g.1 0 = 1 ↔ _
    rw [factor_eq g a d hg]
    constructor
    · rintro rfl
      exact ⟨d, Subtype.ext (Equiv.ext fun z => by rw [hg, one_mul]; rfl)⟩
    · rintro ⟨b, rfl⟩
      rw [← factor_eq _ a d hg]
      change (1 + b) - (0 + b) = 1
      ring
  · ext a
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, d, ha, hg⟩ := g.2
      change g.1 1 - g.1 0 = 1 ∨ g.1 1 - g.1 0 = 2 ∨ g.1 1 - g.1 0 = 4
      rwa [factor_eq g a d hg]
    · intro ha
      obtain ⟨g, hG, hg⟩ := exists_mem (a := a) ha 0
      exact ⟨⟨g, hG⟩, factor_eq ⟨g, hG⟩ a 0 hg⟩
  · obtain ⟨g, hG, hg⟩ := exists_mem (a := 2) (by decide) 1
    obtain ⟨h, hH, hh⟩ := exists_mem (a := 4) (by decide) 0
    refine ⟨fun x => if x = 2 then g else if x = 4 then h else 1, fun x => ?_, fun z => ?_,
      fun z => ?_, fun z => ?_⟩
    · dsimp only
      split_ifs
      exacts [hG, hH, G.one_mem]
    · rfl
    · exact hg z
    · exact (hh z).trans (add_zero _)
  · intro s h1 h2 h4
    have m1 : (2 : ZMod 7) * 2 = 4 := by decide
    have m2 : (2 : ZMod 7) * 4 = 1 := by decide
    have m3 : (4 : ZMod 7) * 2 = 1 := by decide
    have m4 : (4 : ZMod 7) * 4 = 2 := by decide
    refine ⟨⟨fun x y => s x (s y 0) - s (x * y) 0, ?_⟩, fun f hf => ?_⟩
    · rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) <;> refine Equiv.ext fun z => ?_ <;>
        simp only [Equiv.Perm.mul_apply, shift_apply, one_mul, mul_one, m1, m2, m3, m4, h1, h2,
          h4] <;> revert z <;> decide
    · have val : ∀ x y, Factor x → Factor y → s x (s y 0) = s (x * y) 0 + f x y :=
        fun x y hx hy => congrArg (fun g : Equiv.Perm (ZMod 7) => g 0) (hf x y hx hy)
      have a11 := val 1 1 (by decide) (by decide)
      have a12 := val 1 2 (by decide) (by decide)
      have a14 := val 1 4 (by decide) (by decide)
      have a21 := val 2 1 (by decide) (by decide)
      have a41 := val 4 1 (by decide) (by decide)
      have a22 := val 2 2 (by decide) (by decide)
      have a24 := val 2 4 (by decide) (by decide)
      have a42 := val 4 2 (by decide) (by decide)
      have a44 := val 4 4 (by decide) (by decide)
      simp only [one_mul, mul_one, m1, m2, m3, m4, h1, h2, h4, mul_zero, zero_add]
        at a11 a12 a14 a21 a41 a22 a24 a42 a44
      have b11 : f 1 1 = 0 := a11.symm
      have b12 : f 1 2 = 0 := by linear_combination -a12
      have b14 : f 1 4 = 0 := a14.symm
      have b21 : f 2 1 = 0 := by linear_combination -a21
      have b41 : f 4 1 = 0 := a41.symm
      have b22 : f 2 2 = 3 := by rw [← a22]; decide
      have b24 : f 2 4 = 1 := a24.symm
      have b42 : f 4 2 = 4 := a42.symm
      have b44 : f 4 4 = 6 := by
        have h7 : (7 : ZMod 7) = 0 := rfl
        linear_combination -a44 - h7
      refine ⟨⟨?_, b22, b24, b42, b44⟩, ?_, fun k => ?_⟩
      · rintro x (rfl | rfl | rfl)
        exacts [⟨b11, b11⟩, ⟨b12, b21⟩, ⟨b14, b41⟩]
      · rintro x y z (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
          simp only [Equation, one_mul, mul_one, m1, m2, m3, m4, b11, b12, b14, b21, b41, b22, b24,
            b42, b44] <;> decide
      · have e1 : replaced f k 2 2 = k := ite_eq_left ⟨rfl, rfl⟩
        have e2 : replaced f k 2 4 = 1 := (ite_eq_right (by decide)).trans b24
        have e3 : replaced f k 4 2 = 4 := (ite_eq_right (by decide)).trans b42
        rw [Equation, m1, e1, e2, e3]
        clear e1 e2 e3
        revert k
        decide

end Arche.Developments.SquareRoots.Claim4
