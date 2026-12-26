import Arche.Lessons.Next.N9Extensions.AmongGroups
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! `mod.glue.eg-eight`: the eight central extensions of the four-group by a group of two elements. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.EgEight

open Function Multiplicative Arche.Sections Arche.Lessons.LowDegree.BaerSum SharedGroups AmongGroups

/-- `Q = ℤ/2 ⊕ ℤ/2`. -/
abbrev V := ZMod 2 × ZMod 2

instance : DecidableEq (Up V) := inferInstanceAs (DecidableEq V)
instance : Fintype (Up V) := inferInstanceAs (Fintype V)

/-! ### Classes and quadratic forms -/

/-- The quadratic form `α x₁ + β x₂ + γ x₁ x₂`. -/
def quad (α β γ : ZMod 2) (x : V) : ZMod 2 := α * x.1 + β * x.2 + γ * (x.1 * x.2)

/-- The class of a cocycle `b` goes to `x ↦ b(x, x)`. -/
def form : H V (ZMod 2) →+ (V → ZMod 2) :=
  QuotientAddGroup.lift _
    { toFun := fun f x => f.1 (up x) (up x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl } (by
    rintro f ⟨c, c1, hc⟩
    funext x
    change f.1 (up x) (up x) = 0
    have : up x * up x = 1 := (by decide : ∀ x : V, up x * up x = 1) x
    rw [hc, triv, this, c1, sub_zero]
    exact CharTwo.add_self_eq_zero _)

theorem form_mk (f : Z2 (Up V) (ZMod 2)) (x : V) :
    form (QuotientAddGroup.mk f) x = f.1 (up x) (up x) := rfl

/-- The table of a cocycle with `f(x, x) = 0`: the six values at two different elements that are not
`0` are `v`. -/
def table (v : ZMod 2) (x y : V) : ZMod 2 := if x = 0 ∨ y = 0 ∨ x = y then 0 else v

/-- The function that is `v` at `(1, 1)` and `0` elsewhere. -/
def corner (v : ZMod 2) (x : V) : ZMod 2 := if x = (1, 1) then v else 0

/-- The table is a coboundary. -/
theorem table_eq : ∀ (v : ZMod 2) (x y : V),
    table v x y = corner v x + corner v y - corner v (x + y) := by decide

/-- The six values of a cocycle with `f(x, x) = 0` at two different elements that are not `0` agree,
and then the cocycle is a coboundary. -/
theorem form_injective : Injective form := by
  refine (injective_iff_map_eq_zero _).mpr fun c h => ?_
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
  have diag (x : V) : f.1 (up x) (up x) = 0 := congrFun h x
  have one (x : V) : f.1 (up 0) (up x) = 0 ∧ f.1 (up x) (up 0) = 0 := f.2.1 (up x)
  have two (x : V) : x + x = 0 := (by decide : ∀ x : V, x + x = 0) x
  have right (x y : V) : f.1 (up x) (up (x + y)) = f.1 (up x) (up y) := by
    have := cocycle_eq f (up x) (up x) (up y)
    rw [← up_add, ← up_add, two, diag, (one y).1, zero_add] at this
    exact (CharTwo.add_eq_zero.mp this).symm
  have left (x y : V) : f.1 (up (x + y)) (up y) = f.1 (up x) (up y) := by
    have := cocycle_eq f (up x) (up y) (up y)
    rw [← up_add, ← up_add, two, diag, (one x).2, zero_add] at this
    exact (CharTwo.add_eq_zero.mp this.symm).symm
  have ac : f.1 (up (1, 0)) (up (1, 1)) = f.1 (up (1, 0)) (up (0, 1)) := right (1, 0) (0, 1)
  have cb : f.1 (up (1, 1)) (up (0, 1)) = f.1 (up (1, 0)) (up (0, 1)) := left (1, 0) (0, 1)
  have ca : f.1 (up (1, 1)) (up (1, 0)) = f.1 (up (1, 0)) (up (0, 1)) :=
    (right (1, 1) (0, 1)).trans cb
  have ba : f.1 (up (0, 1)) (up (1, 0)) = f.1 (up (1, 0)) (up (0, 1)) :=
    (left (0, 1) (1, 0)).symm.trans ca
  have bc : f.1 (up (0, 1)) (up (1, 1)) = f.1 (up (1, 0)) (up (0, 1)) :=
    (right (0, 1) (1, 0)).trans ba
  have all (x y : V) : f.1 (up x) (up y) = table (f.1 (up (1, 0)) (up (0, 1))) x y := by
    have cases : ∀ x : V, x = 0 ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by decide
    obtain rfl | rfl | rfl | rfl := cases x
    · rw [(one y).1, table, ite_eq_left (Or.inl rfl)]
    all_goals obtain rfl | rfl | rfl | rfl := cases y
    all_goals first
      | exact (one _).2.trans (ite_eq_left (by decide)).symm
      | exact (diag _).trans (ite_eq_left (by decide)).symm
      | exact (‹_ = f.1 (up (1, 0)) (up (0, 1))›).trans (ite_eq_right (by decide)).symm
      | exact (ite_eq_right (by decide)).symm
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨corner (f.1 (up (1, 0)) (up (0, 1))), rfl, fun x y => (all x y).trans (table_eq _ x y)⟩

/-- The bilinear cocycle `α x₁ y₁ + β x₂ y₂ + γ x₁ y₂`. -/
def bil (α β γ : ZMod 2) : V →+ V →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => α * (x.1 * y.1) + β * (x.2 * y.2) + γ * (x.1 * y.2))
      fun y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    fun x y => AddMonoidHom.ext fun z => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]
      ring

/-- The class with the form `α x₁ + β x₂ + γ x₁ x₂`. -/
def cl (α β γ : ZMod 2) : H V (ZMod 2) := QuotientAddGroup.mk (bilinear (bil α β γ))

theorem sq : ∀ a : ZMod 2, a * a = a := by decide

theorem form_cl (α β γ : ZMod 2) : form (cl α β γ) = quad α β γ := by
  funext x
  change α * (x.1 * x.1) + β * (x.2 * x.2) + γ * (x.1 * x.2) = _
  rw [sq, sq, quad]

/-- Every class has such a form, because a function on `V` with the value `0` at `0` has one. -/
theorem exists_form (c : H V (ZMod 2)) : ∃ α β γ, c = cl α β γ := by
  have zero : form c 0 = 0 := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (f.2.1 (up 0)).1
  have all : ∀ q : V → ZMod 2, q 0 = 0 → ∃ α β γ, ∀ x, q x = quad α β γ x := by
    intro q h0
    refine ⟨q (1, 0), q (0, 1), q (1, 1) - q (1, 0) - q (0, 1), fun x => ?_⟩
    have cases : ∀ x : V, x = 0 ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by decide
    obtain rfl | rfl | rfl | rfl := cases x <;> simp [quad, h0]
  obtain ⟨α, β, γ, h⟩ := all _ zero
  exact ⟨α, β, γ, form_injective ((funext h).trans (form_cl α β γ).symm)⟩

theorem cl_injective {α β γ α' β' γ' : ZMod 2} (h : cl α β γ = cl α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  have h : quad α β γ = quad α' β' γ' := by rw [← form_cl, h, form_cl]
  have h₁ := congrFun h (1, 0)
  have h₂ := congrFun h (0, 1)
  have h₃ := congrFun h (1, 1)
  simp only [quad, mul_one, mul_zero, add_zero, zero_add] at h₁ h₂ h₃
  refine ⟨h₁, h₂, ?_⟩
  rw [h₁, h₂] at h₃
  exact add_left_cancel h₃

/-- Sums of classes go to sums of forms. -/
theorem cl_add (α β γ α' β' γ' : ZMod 2) :
    cl α β γ + cl α' β' γ' = cl (α + α') (β + β') (γ + γ') := by
  refine form_injective (funext fun x => ?_)
  rw [map_add, form_cl, form_cl, form_cl]
  simp only [Pi.add_apply, quad]
  ring

/-- The alternating map of a class is `γ (x₁ y₂ + x₂ y₁)`. -/
theorem skew_cl (α β γ : ZMod 2) (x y : V) :
    (skew (cl α β γ)).1 x y = γ * (x.1 * y.2 + x.2 * y.1) := by
  change α * (x.1 * y.1) + β * (x.2 * y.2) + γ * (x.1 * y.2) -
    (α * (y.1 * x.1) + β * (y.2 * x.2) + γ * (y.1 * x.2)) = _
  rw [CharTwo.sub_eq_add]
  have := CharTwo.add_self_eq_zero (α * (x.1 * y.1) + β * (x.2 * y.2))
  linear_combination this

/-! ### Groups with eight elements -/

section Middle

variable {G : Type*} [Group G]

/-- The form of an extension: `g² = z^{q(x)}` for every lift `g` of `x`. -/
theorem square (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) [Acts T] (g : G) (x : V)
    (hg : T.rightHom g = up x) : g * g = inc T (form (cls T) x) := by
  obtain ⟨s, s1⟩ := normalised T
  obtain ⟨a, ha⟩ := decompose s g
  rw [hg] at ha
  have xx : up x * up x = 1 := (by decide : ∀ x : V, up x * up x = 1) x
  rw [anySection s s1, form_mk, ha, Arche.Lessons.LowDegree.BaerSum.prod, triv, xx, s1, mul_one,
    CharTwo.add_self_eq_zero, zero_add]
  rfl

/-- The extension for a surjective map `r : G → V` with the kernel `{1, z}`. -/
def ofKernel (r : G →* Up V) (z : G) (zz : z * z = 1) (z1 : z ≠ 1)
    (ker : ∀ g, r g = 1 ↔ g = 1 ∨ g = z) (sur : Surjective r) :
    GroupExtension (Multiplicative (ZMod 2)) G (Up V) where
  inl := MonoidHom.mk' (fun m => if toAdd m = 0 then 1 else z) fun a b => by
    have : ∀ a b : ZMod 2, (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
      decide
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ := this (toAdd a) (toAdd b) <;>
      simp [toAdd_mul, h, h', zz, h2]
  rightHom := r
  inl_injective := by
    have : ∀ a b : ZMod 2, ((if a = 0 then (1 : G) else z) = if b = 0 then 1 else z) → a = b := by
      intro a b h
      have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      obtain rfl | rfl := two a <;> obtain rfl | rfl := two b <;> simp_all
    exact this
  range_inl_eq_ker_rightHom := by
    ext g
    rw [MonoidHom.mem_ker, ker]
    constructor
    · rintro ⟨m, rfl⟩
      change (if toAdd m = 0 then 1 else z) = 1 ∨ (if toAdd m = 0 then 1 else z) = z
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨ofAdd 1, rfl⟩
  rightHom_surjective := sur

/-- If `z` commutes with all elements and `g² = z^{q(r g)}` for the form `q` of `cl α β γ`, the class
of this extension is `cl α β γ`. -/
theorem exists_extension (r : G →* Up V) (z : G) (zz : z * z = 1) (z1 : z ≠ 1)
    (ker : ∀ g, r g = 1 ↔ g = 1 ∨ g = z) (sur : Surjective r) (com : ∀ g, g * z = z * g)
    {α β γ : ZMod 2}
    (h : ∀ g, g * g = if quad α β γ (toAdd (r g)) = 0 then 1 else z) :
    ∃ (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) (_ : Acts T), cls T = cl α β γ := by
  let T := ofKernel r z zz z1 ker sur
  have act : Acts T := ⟨fun e a => by
    change e * (if a = 0 then 1 else z) * e⁻¹ = if a = 0 then 1 else z
    split_ifs
    · simp
    · rw [com, mul_inv_cancel_right]⟩
  refine ⟨T, act, form_injective (funext fun x => ?_)⟩
  obtain ⟨g, hg⟩ := sur (up x)
  have h₁ := square T g x hg
  rw [h g, hg] at h₁
  exact (inj (S := T) h₁.symm).trans (congrFun (form_cl α β γ) x).symm

/-- An extension with the same class has an isomorphic middle group. -/
theorem middle_unique {G' : Type*} [Group G'] {T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)}
    [Acts T] {T' : GroupExtension (Multiplicative (ZMod 2)) G' (Up V)} [Acts T']
    (h : cls T = cls T') : Nonempty (G ≃* G') :=
  (equivalent h).map fun e => e.toMulEquiv

end Middle

/-- The number `i` of `ℤ/4` times an element of `V`. -/
def times (i : ZMod 4) (u : V) : V := i.val • u

/-- `(ℤ/2)³` has the form `0`. -/
theorem elementary : ∃ (T : GroupExtension (Multiplicative (ZMod 2))
    (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) (Up V)) (_ : Acts T), cls T = cl 0 0 0 :=
  exists_extension (AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2)))
    (ofAdd (1, 0, 0)) (by decide) (by decide) (by decide)
    (fun x => ⟨ofAdd (0, toAdd x), rfl⟩) (fun _ => mul_comm _ _) (by decide)

/-- `ℤ/4 ⊕ ℤ/2` with `(i, j) ↦ i u + j w`. -/
def mixed (u w : V) : Multiplicative (ZMod 4 × ZMod 2) →* Up V :=
  MonoidHom.mk' (fun g => up (times (toAdd g).1 u + (toAdd g).2.val • w)) (by revert u w; decide)

/-- `D₄` with `r^i ↦ i u` and `s r^i ↦ w + i u`. -/
def dihedral (u w : V) : DihedralGroup 4 →* Up V :=
  MonoidHom.mk' (fun | .r i => up (times i u) | .sr i => up (w + times i u)) (by
    revert u w; decide)

/-- `Q₈` with `a^i ↦ (i, 0)` and `x a^i ↦ (i, 1)`. -/
def quaternion : QuaternionGroup 2 →* Up V :=
  MonoidHom.mk' (fun | .a i => up (times i (1, 0)) | .xa i => up ((0, 1) + times i (1, 0))) (by
    decide)

theorem mixed_forms (α β : ZMod 2) (h : ¬ (α = 0 ∧ β = 0)) :
    ∃ (T : GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4 × ZMod 2)) (Up V))
      (_ : Acts T), cls T = cl α β 0 := by
  have : ∀ α β : ZMod 2, ¬ (α = 0 ∧ β = 0) →
      (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 1) := by decide
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := this α β h
  · exact exists_extension (mixed (1, 0) (0, 1)) (ofAdd (2, 0)) (by decide) (by decide) (by decide)
      (by unfold Surjective; decide) (by decide) (by decide)
  · exact exists_extension (mixed (0, 1) (1, 0)) (ofAdd (2, 0)) (by decide) (by decide) (by decide)
      (by unfold Surjective; decide) (by decide) (by decide)
  · exact exists_extension (mixed (1, 0) (1, 1)) (ofAdd (2, 0)) (by decide) (by decide) (by decide)
      (by unfold Surjective; decide) (by decide) (by decide)

theorem dihedral_forms (α β : ZMod 2) (h : ¬ (α = 1 ∧ β = 1)) :
    ∃ (T : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V))
      (_ : Acts T), cls T = cl α β 1 := by
  have : ∀ α β : ZMod 2, ¬ (α = 1 ∧ β = 1) →
      (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) ∨ (α = 0 ∧ β = 0) := by decide
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := this α β h
  · exact exists_extension (dihedral (1, 0) (0, 1)) (.r 2) (by decide) (by decide) (by decide)
      (by unfold Surjective; decide) (by decide) (by decide)
  · exact exists_extension (dihedral (0, 1) (1, 0)) (.r 2) (by decide) (by decide) (by decide)
      (by unfold Surjective; decide) (by decide) (by decide)
  · exact exists_extension (dihedral (1, 1) (1, 0)) (.r 2) (by decide) (by decide) (by decide)
      (by unfold Surjective; decide) (by decide) (by decide)

theorem quaternion_form :
    ∃ (T : GroupExtension (Multiplicative (ZMod 2)) (QuaternionGroup 2) (Up V))
      (_ : Acts T), cls T = cl 1 1 1 :=
  exists_extension quaternion (.a 2) (by decide) (by decide) (by decide)
    (by unfold Surjective; decide) (by decide) (by decide)

/-! ### The count -/

/-- The triples `(α, β, γ)` are the classes. -/
def triples : (ZMod 2 × ZMod 2 × ZMod 2) ≃ H V (ZMod 2) :=
  Equiv.ofBijective (fun t => cl t.1 t.2.1 t.2.2) ⟨fun s t h => by
    obtain ⟨h₁, h₂, h₃⟩ := cl_injective h
    exact Prod.ext h₁ (Prod.ext h₂ h₃), fun c => by
    obtain ⟨α, β, γ, rfl⟩ := exists_form c
    exact ⟨(α, β, γ), rfl⟩⟩

theorem skew_zero (α β γ : ZMod 2) : skew (cl α β γ) = 0 ↔ γ = 0 := by
  constructor
  · intro h
    have := skew_cl α β γ (1, 0) (0, 1)
    rw [h] at this
    simpa using this.symm
  · rintro rfl
    ext x y
    exact (skew_cl α β 0 x y).trans (zero_mul _)

/-- The classes with `γ = 0` form `Ext(V, ℤ/2)`. -/
theorem range_ext (α β γ : ZMod 2) : cl α β γ ∈ (toH V (ZMod 2)).range ↔ γ = 0 := by
  rw [range_toH, AddMonoidHom.mem_ker, skew_zero]

theorem card_ext : Nat.card (Ext V (ZMod 2)) = 4 := by
  let e : (ZMod 2 × ZMod 2) ≃ (toH V (ZMod 2)).range :=
    Equiv.ofBijective (fun t => ⟨cl t.1 t.2 0, (range_ext _ _ _).mpr rfl⟩) ⟨fun s t h => by
      obtain ⟨h₁, h₂, -⟩ := cl_injective (congrArg Subtype.val h)
      exact Prod.ext h₁ h₂, fun ⟨c, hc⟩ => by
      obtain ⟨α, β, γ, rfl⟩ := exists_form c
      obtain rfl := (range_ext _ _ _).mp hc
      exact ⟨(α, β), rfl⟩⟩
  rw [Nat.card_congr (AddMonoidHom.ofInjective (toH_injective (Q := V) (A := ZMod 2))).toEquiv,
    ← Nat.card_congr e]
  simp

/-- The alternating map `(x, y) ↦ x₁ y₂ + x₂ y₁`. -/
def det : Alt V (ZMod 2) := skew (cl 0 0 1)

theorem det_apply (x y : V) : det.1 x y = x.1 * y.2 + x.2 * y.1 := by
  rw [det, skew_cl, one_mul]

/-- An alternating map is determined by its value at the two generators. -/
theorem alt_eq (β : Alt V (ZMod 2)) (x y : V) :
    β.1 x y = (x.1 * y.2 + x.2 * y.1) * β.1 (1, 0) (0, 1) := by
  have split : ∀ x : V, x = x.1.val • (1, 0) + x.2.val • (0, 1) := by decide
  have h : β.1 (0, 1) (1, 0) = β.1 (1, 0) (0, 1) :=
    (Alt.swap β _ _).trans (ZMod.neg_eq_self_mod_two _)
  have d (a : V) : β.1 a a = 0 := β.2 a
  conv_lhs => rw [split x, split y]
  simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, d, h]
  simp only [nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id_eq]
  ring

/-- There are two alternating maps. -/
theorem two_alt (β : Alt V (ZMod 2)) : β = 0 ∨ β = det := by
  refine ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (β.1 (1, 0) (0, 1))).imp (fun h => ?_) fun h => ?_
  · ext x y
    exact (alt_eq β x y).trans (by rw [h, mul_zero]; rfl)
  · refine Subtype.ext (AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_)
    rw [alt_eq, h, mul_one, det_apply]

theorem det_ne : det ≠ 0 := fun h => by
  have := det_apply (1, 0) (0, 1)
  rw [h] at this
  exact absurd this (by decide)

theorem card_alt : Nat.card (Alt V (ZMod 2)) = 2 := by
  have : (Set.univ : Set (Alt V (ZMod 2))) = {0, det} :=
    (Set.eq_univ_of_forall two_alt).symm
  rw [← Nat.card_univ, this, Nat.card_coe_set_eq, Set.ncard_pair det_ne.symm]

/-! ### The forms of the two groups that are not commutative -/

section Forms

variable {G : Type*} [Group G]

/-- The two elements of the kernel. -/
theorem kernel_two (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) {g : G}
    (h : T.rightHom g = 1) : g = 1 ∨ g = inc T 1 := by
  obtain ⟨a, rfl⟩ := kernel T h
  obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  · exact Or.inl inc_zero
  · exact Or.inr rfl

/-- The middle group is commutative exactly if `γ = 0`. -/
theorem commutative_iff (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) [Acts T]
    {α β γ : ZMod 2} (h : cls T = cl α β γ) : (∀ g h : G, g * h = h * g) ↔ γ = 0 := by
  rw [← skew_eq_zero_iff T, h, skew_zero]

theorem cl_of_form {c : H V (ZMod 2)} {α β γ : ZMod 2} (h : form c = quad α β γ) : c = cl α β γ :=
  form_injective (h.trans (form_cl α β γ).symm)

end Forms

/-- In `Q₈` the element `a²` is the square of `a`, so it lies in the kernel, and every other element
than `1` and `a²` has the square `a²`. So the form is `1` at all `x ≠ 0`. -/
theorem quaternion_any (T : GroupExtension (Multiplicative (ZMod 2)) (QuaternionGroup 2) (Up V))
    [Acts T] : cls T = cl 1 1 1 := by
  have in_ker : T.rightHom (.a 2) = 1 := by
    have : (QuaternionGroup.a 2 : QuaternionGroup 2) = .a 1 * .a 1 := by decide
    rw [this, map_mul]
    exact (by decide : ∀ x : Up V, x * x = 1) _
  have squares : ∀ g : QuaternionGroup 2, g * g = 1 → g = 1 ∨ g = .a 2 := by decide
  have ne (x : V) (hx : x ≠ 0) : form (cls T) x = 1 := by
    obtain ⟨g, hg⟩ := T.rightHom_surjective (up x)
    refine ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_left fun h => ?_
    have := square T g x hg
    rw [h, inc_zero] at this
    obtain rfl | rfl := squares g this
    · exact hx (hg.symm.trans (map_one _))
    · exact hx (hg.symm.trans in_ker)
  obtain ⟨α, β, γ, h⟩ := exists_form (cls T)
  rw [h] at ne ⊢
  simp only [form_cl] at ne
  have : ∀ α β γ : ZMod 2, (∀ x : V, x ≠ 0 → quad α β γ x = 1) → α = 1 ∧ β = 1 ∧ γ = 1 := by
    decide
  obtain ⟨rfl, rfl, rfl⟩ := this α β γ ne
  rfl

/-- `D₄` is not commutative, so `γ = 1`; and the reflection `s` has the square `1` and is not
central, so the form is `0` at some `x ≠ 0`. -/
theorem dihedral_any (T : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V))
    [Acts T] : cls T = cl 0 0 1 ∨ cls T = cl 1 0 1 ∨ cls T = cl 0 1 1 := by
  obtain ⟨α, β, γ, h⟩ := exists_form (cls T)
  have g1 : γ ≠ 0 := fun h0 => absurd ((commutative_iff T h).mpr h0) (by decide)
  have ne : T.rightHom (.sr 0) ≠ 1 := fun h1 => by
    obtain ⟨a, ha⟩ := kernel T h1
    have := central T a (.r 1)
    rw [ha] at this
    exact absurd this (by decide)
  have zero : quad α β γ (toAdd (T.rightHom (.sr 0))) = 0 := by
    have := square T (.sr 0) (toAdd (T.rightHom (.sr 0))) rfl
    rw [h, form_cl, show (DihedralGroup.sr 0 * .sr 0 : DihedralGroup 4) = 1 by decide] at this
    exact (inj (S := T) (inc_zero.trans this)).symm
  obtain rfl : γ = 1 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) γ).resolve_left g1
  have not_both : ∀ (α β : ZMod 2) (x : V), x ≠ 0 → quad α β 1 x = 0 → ¬ (α = 1 ∧ β = 1) := by
    decide
  have : ∀ α β : ZMod 2, ¬ (α = 1 ∧ β = 1) →
      (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) := by decide
  rw [h]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := this α β (not_both α β _ ne zero)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- `mod.glue.eg-eight`. `V = ℤ/2 ⊕ ℤ/2` acts trivially on `ℤ/2`.
(1) The class of a cocycle `b` goes to `x ↦ b(x, x)`. This is additive, and gives a bijection between
`H²(V, ℤ/2)` and the forms `α x₁ + β x₂ + γ x₁ x₂`, which are different for different `(α, β, γ)`.
(2) There are eight classes. The middle group is commutative exactly for `γ = 0`; these classes form
the image of `Ext(V, ℤ/2)`, and there are four of them. There are two alternating maps, `0` and
`x₁ y₂ + x₂ y₁`.
(3) The middle group is `(ℤ/2)³` for the form `0`, and `ℤ/4 ⊕ ℤ/2` for the three others with `γ = 0`.
(4) An extension with the middle group `Q₈` exists and has the form `x₁ + x₂ + x₁ x₂`; the forms of
the extensions with the middle group `D₄` are the three others with `γ = 1`, and all three occur.
(5) The sum of an extension of the first kind and one of the second has one of the forms `x₁ + x₂`,
`x₂`, `x₁`, and its middle group is `ℤ/4 ⊕ ℤ/2`. The sum of two of the first kind is `0`, with the
middle group `(ℤ/2)³`.
(6) In every extension the commutator of two lifts of `x` and `y` is the value of the alternating map
of the class, which is additive in the class. It is `1` for the two generators in `Q₈` and in `D₄`,
and `0` in the sum. -/
theorem eg_eight :
    -- (1)
    ((∀ (b : Z2 (Up V) (ZMod 2)) (x : V),
        form (QuotientAddGroup.mk b) x = b.1 (up x) (up x)) ∧
      (∀ c c' : H V (ZMod 2), form (c + c') = form c + form c') ∧
      (∀ c : H V (ZMod 2), ∃! t : ZMod 2 × ZMod 2 × ZMod 2, form c = quad t.1 t.2.1 t.2.2) ∧
      ∀ α β γ : ZMod 2, ∃! c : H V (ZMod 2), form c = quad α β γ) ∧
    -- (2)
    (Nat.card (H V (ZMod 2)) = 8 ∧ Nat.card (Ext V (ZMod 2)) = 4 ∧
      Nat.card (Alt V (ZMod 2)) = 2 ∧
      (∀ (c : H V (ZMod 2)) (α β γ : ZMod 2), form c = quad α β γ →
        (c ∈ (toH V (ZMod 2)).range ↔ γ = 0)) ∧
      (∀ (G : Type) [Group G] (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) [Acts T]
        (α β γ : ZMod 2), form (cls T) = quad α β γ → ((∀ g h : G, g * h = h * g) ↔ γ = 0)) ∧
      ∃ d : Alt V (ZMod 2), d ≠ 0 ∧ (∀ x y, d.1 x y = x.1 * y.2 + x.2 * y.1) ∧
        ∀ β : Alt V (ZMod 2), β = 0 ∨ β = d) ∧
    -- (3)
    (∀ (G : Type) [Group G] (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) [Acts T],
      (form (cls T) = 0 → Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))) ∧
      ∀ α β : ZMod 2, ¬ (α = 0 ∧ β = 0) → form (cls T) = quad α β 0 →
        Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 2))) ∧
    -- (4)
    ((∃ (T : GroupExtension (Multiplicative (ZMod 2)) (QuaternionGroup 2) (Up V)), Acts T) ∧
      (∀ (T : GroupExtension (Multiplicative (ZMod 2)) (QuaternionGroup 2) (Up V)) [Acts T],
        form (cls T) = quad 1 1 1) ∧
      (∀ α β : ZMod 2, (∃ (T : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V))
        (_ : Acts T), form (cls T) = quad α β 1) ↔ ¬ (α = 1 ∧ β = 1)) ∧
      ∀ (T : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V)) [Acts T],
        form (cls T) = quad 0 0 1 ∨ form (cls T) = quad 1 0 1 ∨ form (cls T) = quad 0 1 1) ∧
    -- (5)
    (∀ (T T₁ : GroupExtension (Multiplicative (ZMod 2)) (QuaternionGroup 2) (Up V)) [Acts T]
        [Acts T₁] (T' : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V)) [Acts T'],
      ((form (cls T') = quad 0 0 1 → form (cls (sum T T')) = quad 1 1 0) ∧
        (form (cls T') = quad 1 0 1 → form (cls (sum T T')) = quad 0 1 0) ∧
        (form (cls T') = quad 0 1 1 → form (cls (sum T T')) = quad 1 0 0) ∧
        Nonempty (Mid T T' ≃* Multiplicative (ZMod 4 × ZMod 2))) ∧
      cls (sum T T₁) = 0 ∧
        Nonempty (Mid T T₁ ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))) ∧
    -- (6)
    ((∀ (G : Type) [Group G] (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) [Acts T]
        (g h : G) (x y : V), T.rightHom g = up x → T.rightHom h = up y →
          g * h = inc T ((skew (cls T)).1 x y) * (h * g)) ∧
      (∀ (G G' : Type) [Group G] [Group G']
        (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) [Acts T]
        (T' : GroupExtension (Multiplicative (ZMod 2)) G' (Up V)) [Acts T'] (x y : V),
          (skew (cls (sum T T'))).1 x y = (skew (cls T)).1 x y + (skew (cls T')).1 x y) ∧
      (∀ (T : GroupExtension (Multiplicative (ZMod 2)) (QuaternionGroup 2) (Up V)) [Acts T],
        (skew (cls T)).1 (1, 0) (0, 1) = 1) ∧
      ∀ (T : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V)) [Acts T],
        (skew (cls T)).1 (1, 0) (0, 1) = 1) := by
  have three (G : Type) [Group G] (T : GroupExtension (Multiplicative (ZMod 2)) G (Up V)) [Acts T] :
      (form (cls T) = 0 → Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))) ∧
      ∀ α β : ZMod 2, ¬ (α = 0 ∧ β = 0) → form (cls T) = quad α β 0 →
        Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
    constructor
    · intro h
      obtain ⟨T', _, h'⟩ := elementary
      refine middle_unique ((form_injective ?_ : cls T = cls T'))
      rw [h, h', form_cl]
      funext x
      simp [quad]
    · intro α β ne h
      obtain ⟨T', _, h'⟩ := mixed_forms α β ne
      exact middle_unique ((cl_of_form h).trans h'.symm)
  have dih (T : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V)) [Acts T] :
      form (cls T) = quad 0 0 1 ∨ form (cls T) = quad 1 0 1 ∨ form (cls T) = quad 0 1 1 := by
    simp_rw [← form_cl]
    exact (dihedral_any T).imp (congrArg _) (Or.imp (congrArg _) (congrArg _))
  have add (α β : ZMod 2) (T : GroupExtension (Multiplicative (ZMod 2)) (QuaternionGroup 2) (Up V))
      [Acts T] (T' : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 4) (Up V)) [Acts T']
      (h : form (cls T') = quad α β 1) : form (cls (sum T T')) = quad (1 + α) (1 + β) 0 := by
    rw [(classes T T').1, quaternion_any T, cl_of_form h, cl_add, form_cl]
    rfl
  refine ⟨⟨form_mk, map_add form, fun c => ?_, fun α β γ => ⟨cl α β γ, form_cl α β γ,
      fun c hc => cl_of_form hc⟩⟩,
    ⟨?_, card_ext, card_alt, fun c α β γ h => ?_, fun G _ T _ α β γ h =>
      commutative_iff T (cl_of_form h), det, det_ne, det_apply, two_alt⟩, three, ⟨?_, ?_, ?_, dih⟩,
    ?_, fun G _ T _ => commutator T, ?_, ?_, ?_⟩
  · obtain ⟨α, β, γ, rfl⟩ := exists_form c
    refine ⟨(α, β, γ), form_cl α β γ, fun t ht => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := cl_injective (cl_of_form ht)
    exact Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm)
  · rw [← Nat.card_congr triples]
    simp
  · rw [cl_of_form h, range_ext]
  · obtain ⟨T, h, -⟩ := quaternion_form
    exact ⟨T, h⟩
  · intro T _
    rw [quaternion_any T, form_cl]
  · intro α β
    constructor
    · rintro ⟨T, _, h⟩ ⟨rfl, rfl⟩
      rw [← form_cl] at h
      obtain h' | h' | h' := dihedral_any T <;>
        exact absurd (cl_injective (h'.symm.trans (form_injective h))) (by decide)
    · intro ne
      obtain ⟨T, act, h⟩ := dihedral_forms α β ne
      exact ⟨T, act, by rw [h, form_cl]⟩
  · intro T T₁ _ _ T' _
    refine ⟨⟨add 0 0 T T', add 1 0 T T', add 0 1 T T', ?_⟩, ?_⟩
    · obtain h | h | h := dih T'
      · exact (three _ (sum T T')).2 1 1 (by decide) (add 0 0 T T' h)
      · exact (three _ (sum T T')).2 0 1 (by decide) (add 1 0 T T' h)
      · exact (three _ (sum T T')).2 1 0 (by decide) (add 0 1 T T' h)
    · have h : cls (sum T T₁) = 0 := by
        rw [(classes T T₁).1, quaternion_any T, quaternion_any T₁, cl_add]
        refine form_injective ?_
        rw [form_cl, map_zero]
        funext x
        change (1 + 1 : ZMod 2) * _ + (1 + 1 : ZMod 2) * _ + (1 + 1 : ZMod 2) * _ = 0
        rw [show (1 + 1 : ZMod 2) = 0 by decide]
        ring
      exact ⟨h, (three _ (sum T T₁)).1 (by rw [h, map_zero])⟩
  · intro G G' _ _ T _ T' _ x y
    rw [(classes T T').1, map_add]
    rfl
  · intro T _
    rw [quaternion_any T, skew_cl]
    decide
  · intro T _
    obtain h | h | h := dihedral_any T <;> rw [h, skew_cl] <;> decide

end Arche.Lessons.Next.N9Extensions.EgEight
