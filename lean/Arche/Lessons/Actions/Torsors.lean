import Mathlib

namespace Arche.Lessons.Actions.Torsors

variable {G X : Type*} [Group G] [MulAction G X]

/-- grp.actions.orbit-map: the image is the orbit, the fibre at the base is the
stabiliser, and the map intertwines left multiplication with the action. -/
theorem orbit_map (x : X) :
    Set.range (fun g : G => g • x) = MulAction.orbit G x ∧
    {g : G | g • x = x} = (MulAction.stabilizer G x : Set G) ∧
    ∀ h g : G, (h * g) • x = h • (g • x) :=
  ⟨rfl, rfl, fun h g => mul_smul h g x⟩

/-- grp.actions.torsor: freeness of a left action. -/
def Free (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ (g : G) (x : X), g • x = x → g = 1

/-- grp.actions.torsor: cancellation at a point of a free action. -/
theorem cancel_at (hf : Free G X) {g h : G} {x : X}
    (e : g • x = h • x) : g = h := by
  have he : (g⁻¹ * h) • x = x := by rw [mul_smul, ← e, ← mul_smul, inv_mul_cancel, one_smul]
  have := hf _ _ he
  calc
    g = g * (g⁻¹ * h) := by rw [this, mul_one]
    _ = h := by simp

/-- grp.actions.torsor: the difference of two points exists and is unique. -/
theorem difference (hf : Free G X) [MulAction.IsPretransitive G X] (x y : X) :
    ∃! g : G, g • x = y := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
  exact ⟨g, hg, fun _ hh => cancel_at hf (hh.trans hg.symm)⟩

/-- grp.actions.torsor: the difference at a repeated point is the identity. -/
theorem difference_self (hf : Free G X) (x : X) :
    ∃! g : G, g • x = x :=
  ⟨1, one_smul G x, fun g hg => hf g x hg⟩

/-- grp.actions.torsor: equivalent form via the bijection on pairs. -/
theorem torsor_iff_pair_bijective :
    (Nonempty X ∧ Function.Bijective (fun p : G × X => (p.1 • p.2, p.2))) ↔
      Free G X ∧ MulAction.IsPretransitive G X ∧ Nonempty X := by
  constructor
  · rintro ⟨hne, hi, hs⟩
    refine ⟨fun g x hx => congrArg Prod.fst (hi (a₁ := (g, x)) (a₂ := (1, x)) ?_),
      ⟨fun x y => ?_⟩, hne⟩
    · simp [hx]
    · obtain ⟨⟨g, z⟩, hz⟩ := hs (y, x)
      simp only [Prod.mk.injEq] at hz
      exact ⟨g, hz.2 ▸ hz.1⟩
  · rintro ⟨hf, hp, hne⟩
    let := hp
    refine ⟨hne, ?_, ?_⟩
    · rintro ⟨g, x⟩ ⟨h, y⟩ he
      simp only [Prod.mk.injEq] at he ⊢
      obtain ⟨he, rfl⟩ := he
      exact ⟨cancel_at hf he, rfl⟩
    · rintro ⟨y, x⟩
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨(g, x), Prod.ext hg rfl⟩

/-- grp.actions.torsor-choice-of-origin, part 1: the equivariant orbit bijection. -/
theorem origin (hf : Free G X) [MulAction.IsPretransitive G X] (x : X) :
    Function.Bijective (fun g : G => g • x) ∧
      (∀ h g : G, (h * g) • x = h • (g • x)) ∧ (1 : G) • x = x :=
  ⟨⟨fun _ _ => cancel_at hf, MulAction.exists_smul_eq G x⟩, fun h g => mul_smul h g x,
    one_smul G x⟩

/-- grp.actions.torsor-choice-of-origin, part 2: changing the origin composes with right translation. -/
theorem origin_translate (x : X) (a : G) :
    (fun g : G => g • (a • x)) = (fun g : G => g • x) ∘ (· * a) :=
  funext fun g => (mul_smul g a x).symm

/-- grp.actions.torsor-choice-of-origin, part 2: evaluating at one detects the base point. -/
theorem origin_eq_iff (x y : X) :
    (fun g : G => g • x) = (fun g : G => g • y) ↔ x = y := by
  constructor
  · intro h
    simpa using congrFun h (1 : G)
  · rintro rfl
    rfl

/-- grp.actions.torsor-choice-of-origin: equivariant permutations under composition. -/
def equivariantPerms : Subgroup (Equiv.Perm X) where
  carrier := {f | ∀ (g : G) x, f (g • x) = g • f x}
  one_mem' := fun _ _ => rfl
  mul_mem' {f h} hf hh := by
    intro g x
    change f (h (g • x)) = g • f (h x)
    rw [hh, hf]
  inv_mem' {f} hf := by
    intro g x
    change f.symm (g • x) = g • f.symm x
    apply f.injective
    rw [f.apply_symm_apply, hf, f.apply_symm_apply]

/-- grp.actions.torsor-choice-of-origin: equivariant self-maps agree if they agree at the origin. -/
theorem equivariant_ext [MulAction.IsPretransitive G X] (x : X) {f h : X → X}
    (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (hh : ∀ (g : G) y, h (g • y) = g • h y)
    (he : f x = h x) : f = h := by
  funext y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  rw [hf, hh, he]

section Origin
variable (hf : Free G X) [MulAction.IsPretransitive G X]

/-- grp.actions.torsor-choice-of-origin: transport right translation by the inverse along the orbit map.
The prose computes the composition law first and obtains the inverse of Θ(b) from it; here
transport along the orbit bijection makes Θ(b) a permutation first, and the composition law is
proved afterwards. -/
noncomputable def thetaPerm (x : X) (b : G) : Equiv.Perm X :=
  let w := Equiv.ofBijective _ (origin hf x).1
  (w.symm.trans (Equiv.mulRight b⁻¹)).trans w

/-- grp.actions.torsor-choice-of-origin: the defining formula for Θ. -/
theorem theta_apply (x : X) (b g : G) :
    thetaPerm hf x b (g • x) = (g * b⁻¹) • x := by
  let w := Equiv.ofBijective _ (origin hf x).1
  change w (w.symm (w g) * b⁻¹) = _
  rw [w.symm_apply_apply]
  rfl

/-- grp.actions.torsor-choice-of-origin: Θ commutes with the action. -/
theorem theta_equivariant (x : X) (b g : G) (y : X) :
    thetaPerm hf x b (g • y) = g • thetaPerm hf x b y := by
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x y
  rw [← mul_smul, theta_apply, theta_apply, ← mul_smul, mul_assoc]

/-- grp.actions.torsor-choice-of-origin: every equivariant map is Θ of the displayed form. -/
theorem classify (x : X) (f : X → X)
    (he : ∀ (g : G) y, f (g • y) = g • f y) :
    ∃ b : G, f = ⇑(thetaPerm hf x b) := by
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G x (f x)
  refine ⟨c⁻¹, equivariant_ext x he (theta_equivariant hf x _) ?_⟩
  have h := theta_apply hf x c⁻¹ (1 : G)
  simp only [one_smul, one_mul, inv_inv] at h
  exact hc.symm.trans h.symm

include hf in
/-- grp.actions.torsor-choice-of-origin: equivariant self-maps are bijective. -/
theorem equivariant_bijective (x : X) (f : X → X)
    (he : ∀ (g : G) y, f (g • y) = g • f y) : Function.Bijective f := by
  obtain ⟨b, rfl⟩ := classify hf x f he
  exact (thetaPerm hf x b).bijective

/-- grp.actions.torsor-choice-of-origin: Θ is a group isomorphism onto the equivariant permutations. -/
noncomputable def theta (x : X) : G ≃* (equivariantPerms (G := G) (X := X)) :=
  MulEquiv.ofBijective
    ({
      toFun := fun b => ⟨thetaPerm hf x b, theta_equivariant hf x b⟩
      map_one' := by
        apply Subtype.ext
        ext y
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
        change thetaPerm hf x 1 (g • x) = g • x
        simp [theta_apply]
      map_mul' := by
        intro b c
        apply Subtype.ext
        ext y
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
        change thetaPerm hf x (b * c) (g • x) =
          thetaPerm hf x b (thetaPerm hf x c (g • x))
        simp [theta_apply, mul_assoc] } : G →* equivariantPerms (G := G) (X := X))
    ⟨by
      intro b c he
      have hh := congrArg (fun p : equivariantPerms (G := G) (X := X) => p.val ((1 : G) • x)) he
      change thetaPerm hf x b ((1 : G) • x) = thetaPerm hf x c ((1 : G) • x) at hh
      simp only [theta_apply, one_mul] at hh
      exact inv_injective (cancel_at hf hh),
     by
      intro f
      obtain ⟨b, hb⟩ := classify hf x f.val f.property
      exact ⟨b, Subtype.ext (Equiv.ext (congrFun hb.symm))⟩⟩

/-- grp.actions.torsor-choice-of-origin: the isomorphism acts by the stated formula. -/
theorem theta_iso_apply (x : X) (b g : G) :
    (theta hf x b).val (g • x) = (g * b⁻¹) • x :=
  theta_apply hf x b g

/-- grp.actions.torsor-choice-of-origin: computing at the new origin gives conjugation. -/
theorem theta_change (x : X) (a b : G) :
    theta hf (a • x) b = theta hf x (a⁻¹ * b * a) := by
  apply Subtype.ext
  apply Equiv.ext
  apply congrFun
  change ⇑(thetaPerm hf (a • x) b) = ⇑(thetaPerm hf x (a⁻¹ * b * a))
  apply equivariant_ext (a • x) (theta_equivariant hf _ _) (theta_equivariant hf _ _)
  have he := theta_apply hf (a • x) b (1 : G)
  simp only [one_smul, one_mul] at he
  rw [he, theta_apply, ← mul_smul]
  congr 1
  group

/-- grp.actions.torsor-choice-of-origin: a change is detected precisely by noncommutation. -/
theorem theta_change_eq_iff (x : X) (a b : G) :
    theta hf (a • x) b = theta hf x b ↔ a * b = b * a := by
  rw [theta_change, (theta hf x).injective.eq_iff]
  constructor
  · intro h
    calc
      a * b = a * (a⁻¹ * b * a) := by rw [h]
      _ = b * a := by group
  · intro h
    calc
      a⁻¹ * b * a = a⁻¹ * (b * a) := by rw [mul_assoc]
      _ = b := by rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]

/-- grp.actions.torsor-choice-of-origin: independence of the origin is equivalent to commutativity. -/
theorem theta_independent_iff (x : X) :
    (∀ y : X, theta hf y = theta hf x) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    exact (theta_change_eq_iff hf x a b).mp
      (DFunLike.congr_fun (h (a • x)) b)
  · intro h y
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
    apply DFunLike.ext
    intro b
    exact (theta_change_eq_iff hf x a b).mpr (h a b)

end Origin

section Transporter
open MulAction

/-- grp.actions.eg-cosets-and-transporters-are-torsors: multiplication by the target stabiliser. -/
@[instance_reducible]
def transporterLeft (x y : X) : MulAction (stabilizer G y) {g : G // g • x = y} where
  smul k g := ⟨k.val * g.val, by rw [mul_smul, g.property, k.property]⟩
  one_smul g := Subtype.ext (one_mul g.val)
  mul_smul k l g := Subtype.ext (mul_assoc k.val l.val g.val)

/-- grp.actions.eg-cosets-and-transporters-are-torsors: right multiplication by the source
stabiliser, written as a left action of its opposite group. -/
@[instance_reducible]
def transporterRight (x y : X) : MulAction (stabilizer G x)ᵐᵒᵖ {g : G // g • x = y} where
  smul k g := ⟨g.val * k.unop.val, by rw [mul_smul, k.unop.property, g.property]⟩
  one_smul g := Subtype.ext (mul_one g.val)
  mul_smul k l g := Subtype.ext (mul_assoc g.val l.unop.val k.unop.val).symm

/-- grp.actions.eg-cosets-and-transporters-are-torsors: inverse translation back to the source. -/
theorem transporter_inverse {x y : X} (g : {g : G // g • x = y}) : g.val⁻¹ • y = x := by
  calc
    g.val⁻¹ • y = g.val⁻¹ • (g.val • x) := congrArg (fun z => g.val⁻¹ • z) g.property.symm
    _ = x := by rw [← mul_smul, inv_mul_cancel, one_smul]

/-- grp.actions.eg-cosets-and-transporters-are-torsors: both actions are free and pretransitive,
and the transporter is nonempty for points in the same orbit. -/
theorem transporter_torsors (x y : X) (hy : ∃ g : G, g • x = y) :
    Nonempty {g : G // g • x = y} ∧
    (@Free (stabilizer G y) _ _ (transporterLeft x y) ∧
      @IsPretransitive (stabilizer G y) _ (transporterLeft x y).toSMul) ∧
    (@Free (stabilizer G x)ᵐᵒᵖ _ _ (transporterRight x y) ∧
      @IsPretransitive (stabilizer G x)ᵐᵒᵖ _ (transporterRight x y).toSMul) := by
  let := transporterLeft (G := G) x y
  let := transporterRight (G := G) x y
  obtain ⟨g, hg⟩ := hy
  refine ⟨⟨⟨g, hg⟩⟩, ⟨?_, ⟨?_⟩⟩, ⟨?_, ⟨?_⟩⟩⟩
  · intro k a e
    apply Subtype.ext
    exact mul_right_cancel ((congrArg Subtype.val e).trans (one_mul a.val).symm)
  · intro a b
    refine ⟨⟨b.val * a.val⁻¹, ?_⟩, Subtype.ext (inv_mul_cancel_right b.val a.val)⟩
    change (b.val * a.val⁻¹) • y = y
    rw [mul_smul, transporter_inverse a, b.property]
  · intro k a e
    apply MulOpposite.unop_injective
    apply Subtype.ext
    exact mul_left_cancel ((congrArg Subtype.val e).trans (mul_one a.val).symm)
  · intro a b
    refine ⟨MulOpposite.op ⟨a.val⁻¹ * b.val, ?_⟩,
      Subtype.ext (mul_inv_cancel_left a.val b.val)⟩
    change (a.val⁻¹ * b.val) • x = x
    rw [mul_smul, b.property, transporter_inverse a]

end Transporter

section Product
variable (H K : Subgroup G) (g : G)

/-- grp.actions.eg-expressions-of-a-product-form-a-torsor: the fibre of multiplication. -/
abbrev Expressions := {p : H × K // p.1.val * p.2.val = g}

/-- grp.actions.eg-expressions-of-a-product-form-a-torsor: the left action on expressions. -/
@[instance_reducible]
def expressionAction : MulAction (H ⊓ K : Subgroup G) (Expressions H K g) where
  smul x p := ⟨(⟨p.val.1.val * x.val⁻¹, H.mul_mem p.val.1.property (H.inv_mem x.property.1)⟩,
    ⟨x.val * p.val.2.val, K.mul_mem x.property.2 p.val.2.property⟩), by
    change (p.val.1.val * x.val⁻¹) * (x.val * p.val.2.val) = g
    rw [mul_assoc, inv_mul_cancel_left, p.property]⟩
  one_smul p := Subtype.ext (Prod.ext (Subtype.ext (by
    change p.val.1.val * (1 : G)⁻¹ = p.val.1.val
    simp)) (Subtype.ext (one_mul _)))
  mul_smul x y p := Subtype.ext (Prod.ext (Subtype.ext (by
    change p.val.1.val * (x.val * y.val)⁻¹ = (p.val.1.val * y.val⁻¹) * x.val⁻¹
    rw [mul_inv_rev, mul_assoc])) (Subtype.ext (mul_assoc _ _ _)))

/-- grp.actions.eg-expressions-of-a-product-form-a-torsor: freeness and pretransitivity,
so every nonempty expression fibre is a torsor. -/
theorem expression_torsor :
    @Free (H ⊓ K : Subgroup G) _ _ (expressionAction H K g) ∧
    @MulAction.IsPretransitive (H ⊓ K : Subgroup G) _ (expressionAction H K g).toSMul := by
  let := expressionAction H K g
  refine ⟨?_, ⟨?_⟩⟩
  · intro x p he
    have e := congrArg (fun q : Expressions H K g => q.val.2.val) he
    change x.val * p.val.2.val = p.val.2.val at e
    exact Subtype.ext (mul_right_cancel (e.trans (one_mul _).symm))
  · intro p q
    have e := p.property.trans q.property.symm
    have diff : q.val.1.val⁻¹ * p.val.1.val = q.val.2.val * p.val.2.val⁻¹ := by
      calc
        _ = q.val.1.val⁻¹ * (p.val.1.val * p.val.2.val) * p.val.2.val⁻¹ := by group
        _ = _ := by rw [e, inv_mul_cancel_left]
    refine ⟨⟨_, H.mul_mem (H.inv_mem q.val.1.property) p.val.1.property,
      diff.symm ▸ K.mul_mem q.val.2.property (K.inv_mem p.val.2.property)⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change p.val.1.val * (q.val.1.val⁻¹ * p.val.1.val)⁻¹ = q.val.1.val
      group
    · apply Subtype.ext
      change (q.val.1.val⁻¹ * p.val.1.val) * p.val.2.val = q.val.2.val
      rw [diff, inv_mul_cancel_right]

end Product

section Sections
variable {B Y : Type*} (p : X → B)

/-- grp.actions.sections-of-a-family-of-torsors: lifts of an arbitrary map. -/
abbrev Lifts (u : Y → B) := {s : Y → X // ∀ y, p (s y) = u y}

variable (orbits : ∀ z z', p z = p z' ↔ ∃ d : G, d • z = z')

/-- grp.actions.sections-of-a-family-of-torsors: the restricted action on a fibre. -/
@[instance_reducible]
def fibreAction (b : B) : MulAction G {z : X // p z = b} where
  smul g z := ⟨g • z.val, ((orbits _ _).mpr ⟨g, rfl⟩).symm.trans z.property⟩
  one_smul z := Subtype.ext (one_smul G z.val)
  mul_smul g h z := Subtype.ext (mul_smul g h z.val)

/-- grp.actions.sections-of-a-family-of-torsors: every fibre is a torsor. -/
theorem fibre_torsor (hf : Free G X) (hp : Function.Surjective p) (b : B) :
    Nonempty {z : X // p z = b} ∧ @Free G _ _ (fibreAction p orbits b) ∧
      @MulAction.IsPretransitive G _ (fibreAction p orbits b).toSMul := by
  let := fibreAction p orbits b
  obtain ⟨z, hz⟩ := hp b
  refine ⟨⟨⟨z, hz⟩⟩, fun g a h => hf g a.val (congrArg Subtype.val h), ⟨?_⟩⟩
  intro a c
  obtain ⟨g, hg⟩ := (orbits _ _).mp (a.property.trans c.property.symm)
  exact ⟨g, Subtype.ext hg⟩

/-- grp.actions.sections-of-a-family-of-torsors: the pointwise left action on lifts. -/
@[instance_reducible]
def liftAction (u : Y → B) : MulAction (Y → G) (Lifts p u) where
  smul c s := ⟨fun y => c y • s.val y, fun y =>
    ((orbits _ _).mpr ⟨c y, rfl⟩).symm.trans (s.property y)⟩
  one_smul s := Subtype.ext (funext fun y => one_smul G (s.val y))
  mul_smul c d s := Subtype.ext (funext fun y => mul_smul (c y) (d y) (s.val y))

/-- grp.actions.sections-of-a-family-of-torsors: surjectivity gives a lift by choice. -/
theorem lift_exists (hp : Function.Surjective p) (u : Y → B) : Nonempty (Lifts p u) :=
  ⟨⟨fun y => Classical.choose (hp (u y)), fun y => Classical.choose_spec (hp (u y))⟩⟩

include orbits in
/-- grp.actions.sections-of-a-family-of-torsors, part 3: lifts differ by a unique function. -/
theorem lift_unique_move (hf : Free G X) (u : Y → B) (s t : Lifts p u) :
    ∃! c : Y → G, ∀ y, c y • s.val y = t.val y := by
  have move (y : Y) := (orbits (s.val y) (t.val y)).mp ((s.property y).trans (t.property y).symm)
  exact ⟨fun y => Classical.choose (move y), fun y => Classical.choose_spec (move y),
    fun c hc => funext fun y => cancel_at hf ((hc y).trans (Classical.choose_spec (move y)).symm)⟩

/-- grp.actions.sections-of-a-family-of-torsors, part 3: the pointwise action is a torsor,
including the case of sections when u is the identity. -/
theorem lifts_torsor (hf : Free G X) (hp : Function.Surjective p) (u : Y → B) :
    Nonempty (Lifts p u) ∧ @Free (Y → G) _ _ (liftAction p orbits u) ∧
      @MulAction.IsPretransitive (Y → G) _ (liftAction p orbits u).toSMul := by
  let := liftAction p orbits u
  refine ⟨lift_exists p hp u, ?_, ⟨?_⟩⟩
  · intro c s h
    exact funext fun y => hf (c y) (s.val y) (congrArg (fun t : Lifts p u => t.val y) h)
  · intro s t
    obtain ⟨c, hc, _⟩ := lift_unique_move p orbits hf u s t
    exact ⟨c, Subtype.ext (funext hc)⟩

/-- grp.actions.sections-of-a-family-of-torsors: the map associated to a section. -/
def trivialise (s : Lifts p (id : B → B)) (z : B × G) : X := z.2 • s.val z.1

include orbits in
/-- grp.actions.sections-of-a-family-of-torsors, part 1: the section map is a bijection,
is equivariant for left multiplication on the second coordinate, and lies over the base. -/
theorem trivialise_properties (hf : Free G X) (s : Lifts p (id : B → B)) :
    Function.Bijective (trivialise (G := G) p s) ∧
    (∀ (d : G) (b : B) (g : G), trivialise p s (b, d * g) = d • trivialise p s (b, g)) ∧
    (∀ z : B × G, p (trivialise p s z) = z.1) := by
  have overBase (z : B × G) : p (trivialise p s z) = z.1 :=
    ((orbits _ _).mpr ⟨z.2, rfl⟩).symm.trans (s.property z.1)
  refine ⟨⟨?_, ?_⟩, fun d b g => mul_smul d g (s.val b), overBase⟩
  · rintro ⟨b, g⟩ ⟨b', g'⟩ h
    have e : b = b' := (overBase (b, g)).symm.trans ((congrArg p h).trans (overBase (b', g')))
    subst b'
    exact Prod.ext rfl (cancel_at hf h)
  · intro z
    obtain ⟨g, hg⟩ := (orbits (s.val (p z)) z).mp (s.property (p z))
    exact ⟨(p z, g), hg⟩

include orbits in
/-- grp.actions.sections-of-a-family-of-torsors, part 2: recover the unique section at the
identity, and deduce bijectivity. -/
theorem recover_section (hf : Free G X) (f : B × G → X)
    (he : ∀ (d : G) (b : B) (g : G), f (b, d * g) = d • f (b, g))
    (overBase : ∀ z, p (f z) = z.1) :
    (∃! s : Lifts p (id : B → B), f = trivialise p s) ∧
    (∀ s : Lifts p (id : B → B), f = trivialise p s → ∀ b, s.val b = f (b, 1)) ∧
    Function.Bijective f := by
  let s : Lifts p (id : B → B) := ⟨fun b => f (b, 1), fun b => overBase (b, 1)⟩
  have hs : f = trivialise p s := by
    funext z
    rcases z with ⟨b, g⟩
    simpa [trivialise, s] using he g b 1
  have recover (t : Lifts p (id : B → B)) (ht : f = trivialise p t) (b : B) :
      t.val b = f (b, 1) := by
    simpa [trivialise] using (congrFun ht (b, 1)).symm
  exact ⟨⟨s, hs, fun t ht => Subtype.ext (funext (recover t ht))⟩, recover,
    hs.symm ▸ (trivialise_properties p orbits hf s).1⟩

end Sections
end Arche.Lessons.Actions.Torsors
