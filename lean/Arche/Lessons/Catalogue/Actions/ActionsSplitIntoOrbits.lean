import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! Every action is a disjoint union of transitive actions, each of them is a coset space, and the
types of the orbits determine the action. -/

namespace Arche.Lessons.Catalogue.Actions.ActionsSplitIntoOrbits

open MulAction Function

section Transitive

/-- Statement 1: an orbit is carried onto itself. -/
theorem orbit_carried {G X : Type*} [Group G] [MulAction G X] (x : X) (g : G) :
    (fun y => g • y) '' orbit G x = orbit G x := by
  have into (k : G) : ∀ y ∈ orbit G x, k • y ∈ orbit G x := by
    rintro _ ⟨h, rfl⟩
    exact ⟨k * h, mul_smul k h x⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact into g y hy
  · intro y hy
    exact ⟨g⁻¹ • y, into g⁻¹ y hy, smul_inv_smul g y⟩

/-- Statement 2: the restricted rule is a transitive action on a non-empty set. -/
theorem orbit_action {G X : Type*} [Group G] [MulAction G X] (x : X) :
    ∃ A : MulAction G (orbit G x),
      (∀ (g : G) (y : orbit G x), ((A.toSMul.smul g y : orbit G x) : X) = g • (y : X)) ∧
      Nonempty (orbit G x) ∧
      ∀ y z : orbit G x, ∃ g : G, A.toSMul.smul g y = z := by
  have into (g : G) (y : orbit G x) : g • (y : X) ∈ orbit G x :=
    (orbit_carried x g).le ⟨y, y.2, rfl⟩
  refine ⟨{ smul := fun g y => ⟨g • (y : X), into g y⟩
            one_smul := fun y => Subtype.ext (one_smul G (y : X))
            mul_smul := fun g h y => Subtype.ext (mul_smul g h (y : X)) },
    fun _ _ => rfl, ⟨⟨x, 1, one_smul G x⟩⟩, ?_⟩
  rintro ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
  refine ⟨k * h⁻¹, Subtype.ext ?_⟩
  change (k * h⁻¹) • h • x = k • x
  rw [smul_smul, inv_mul_cancel_right]

/-- Atom: `grp.actions.decomposition-into-transitive-actions.proof-restrict-to-an-orbit`.
The four parts: orbits are carried to themselves, the restricted action is transitive, the space is
the disjoint union of its orbits with these actions side by side, and conversely transitive actions
on disjoint sets give an action on the union with these sets as orbits. -/
theorem disjoint_union_of_transitive {G X : Type*} [Group G] [MulAction G X] :
    (∀ (x : X) (g : G), (fun y => g • y) '' orbit G x = orbit G x) ∧
    (∀ x : X, ∃ A : MulAction G (orbit G x),
      (∀ (g : G) (y : orbit G x), ((A.toSMul.smul g y : orbit G x) : X) = g • (y : X)) ∧
      Nonempty (orbit G x) ∧ ∀ y z : orbit G x, ∃ g : G, A.toSMul.smul g y = z) ∧
    ((∀ y : X, ∃! O : Set X, O ∈ Set.range (fun x : X => orbit G x) ∧ y ∈ O) ∧
      ∀ O ∈ Set.range (fun x : X => orbit G x), ∀ y ∈ O, ∀ g : G, g • y ∈ O) ∧
    (∀ {Z ι : Type*} (P : ι → Set Z) [∀ i, MulAction G (P i)],
      Pairwise (Disjoint on P) → (∀ i, Nonempty (P i)) → (∀ i, IsPretransitive G (P i)) →
      ∃ B : MulAction G (⋃ i, P i),
        (∀ (i : ι) (y : P i) (g : G),
          B.toSMul.smul g ⟨y, Set.mem_iUnion.mpr ⟨i, y.2⟩⟩ =
            ⟨(g • y : P i), Set.mem_iUnion.mpr ⟨i, (g • y : P i).2⟩⟩) ∧
        ∀ S : Set (⋃ i, P i),
          (∃ y, S = Set.range (fun g : G => B.toSMul.smul g y)) ↔ ∃ i, S = {y : ↥(⋃ i, P i) | (y : Z) ∈ P i}) := by
  refine ⟨orbit_carried, orbit_action, ⟨?_, ?_⟩, ?_⟩
  · intro y
    refine ⟨orbit G y, ⟨⟨y, rfl⟩, mem_orbit_self y⟩, ?_⟩
    rintro _ ⟨⟨x, rfl⟩, hy⟩
    exact (orbit_eq_iff.mpr hy).symm
  · rintro _ ⟨x, rfl⟩ y hy g
    exact (orbit_carried x g).le ⟨y, hy, rfl⟩
  · intro Z ι P _ dis ne tr
    -- each point of the union lies in exactly one of the sets
    have one {i j : ι} {z : Z} (hi : z ∈ P i) (hj : z ∈ P j) : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (dis h) hi hj
    choose c hc using fun y : ⋃ i, P i => Set.mem_iUnion.mp y.2
    let move (g : G) (y : ⋃ i, P i) : ⋃ i, P i :=
      ⟨(g • (⟨y, hc y⟩ : P (c y)) : P (c y)), Set.mem_iUnion.mpr ⟨c y, Subtype.property _⟩⟩
    have key (i : ι) (y : P i) (g : G) : move g ⟨y, Set.mem_iUnion.mpr ⟨i, y.2⟩⟩ =
        ⟨(g • y : P i), Set.mem_iUnion.mpr ⟨i, (g • y : P i).2⟩⟩ := by
      have aux : ∀ (j : ι) (h : (y : Z) ∈ P j), j = i →
          ((g • (⟨y, h⟩ : P j) : P j) : Z) = (g • y : P i) := by
        rintro j h rfl
        rfl
      exact Subtype.ext (aux _ (hc _) (one (hc _) y.2))
    have form (y : ⋃ i, P i) : ∃ i, ∃ z : P i, y = ⟨z, Set.mem_iUnion.mpr ⟨i, z.2⟩⟩ :=
      ⟨c y, ⟨y, hc y⟩, rfl⟩
    refine ⟨{ smul := move
              one_smul := ?_
              mul_smul := ?_ }, key, ?_⟩
    · intro g h y
      obtain ⟨i, z, rfl⟩ := form y
      change move (g * h) _ = move g (move h _)
      rw [show move h _ = _ from key i z h]
      refine (key i z (g * h)).trans (Eq.trans (Subtype.ext ?_) (key i (h • z) g).symm)
      exact congrArg (fun p : P i => (p : Z)) (mul_smul g h z)
    · intro y
      obtain ⟨i, z, rfl⟩ := form y
      refine (key i z 1).trans (Subtype.ext ?_)
      exact congrArg (fun p : P i => (p : Z)) (one_smul G z)
    · have orb (i : ι) (z : P i) :
          Set.range (fun g : G => move g ⟨z, Set.mem_iUnion.mpr ⟨i, z.2⟩⟩) =
            {y : ↥(⋃ i, P i) | (y : Z) ∈ P i} := by
        ext y
        constructor
        · rintro ⟨g, rfl⟩
          change ((move g _ : ⋃ i, P i) : Z) ∈ P i
          rw [key]
          exact (g • z : P i).2
        · intro hy
          obtain ⟨g, hg⟩ := (tr i).exists_smul_eq z ⟨y, hy⟩
          refine ⟨g, (key i z g).trans (Subtype.ext ?_)⟩
          exact congrArg (fun p : P i => (p : Z)) hg
      intro S
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨i, z, rfl⟩ := form y
        exact ⟨i, orb i z⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨z⟩ := ne i
        exact ⟨_, (orb i z).symm⟩

end Transitive

section Types

variable {G : Type*} [Group G]

/-- Two actions of `G` are isomorphic: there is an equivariant bijection. -/
def Iso (G : Type*) [Group G] (X Y : Type*) [MulAction G X] [MulAction G Y] : Prop :=
  ∃ f : X ≃ Y, ∀ (g : G) (x : X), f (g • x) = g • f x

theorem Iso.symm {X Y : Type*} [MulAction G X] [MulAction G Y] (h : Iso G X Y) : Iso G Y X := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, fun g y => f.injective (by rw [hf, f.apply_symm_apply, f.apply_symm_apply])⟩

theorem Iso.trans {X Y Z : Type*} [MulAction G X] [MulAction G Y] [MulAction G Z]
    (h : Iso G X Y) (k : Iso G Y Z) : Iso G X Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨e, he⟩ := k
  exact ⟨f.trans e, fun g x => by simp [hf, he]⟩

/-- Conjugacy of subgroups: `K = a H a⁻¹` for some `a`. -/
def conj (G : Type*) [Group G] : Setoid (Subgroup G) where
  r H K := ∃ a : G, K = H.map (MulAut.conj a).toMonoidHom
  iseqv :=
    { refl := fun H => ⟨1, by ext; simp [Subgroup.mem_map]⟩
      symm := by
        rintro H _ ⟨a, rfl⟩
        refine ⟨a⁻¹, ?_⟩
        rw [Subgroup.map_map]
        ext x
        simp [Subgroup.mem_map, mul_assoc]
      trans := by
        rintro H _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨b * a, ?_⟩
        rw [Subgroup.map_map]
        ext x
        simp [Subgroup.mem_map, mul_assoc] }

/-- The type of an orbit: the conjugacy class of its point stabilisers. -/
def type (G : Type*) [Group G] {X : Type*} [MulAction G X] (ω : orbitRel.Quotient G X) :
    Quotient (conj G) :=
  Quotient.liftOn' ω (fun x => (Quotient.mk (conj G) (stabilizer G x))) (by
    rintro _ y ⟨g, rfl⟩
    exact Quotient.sound ((conj G).symm ⟨g, stabilizer_smul_eq_stabilizer_map_conj g y⟩))

/-- An orbit is the coset space of a point stabiliser. -/
theorem coset_iso {X : Type*} [MulAction G X] (x : X) : Iso G (G ⧸ stabilizer G x) (orbit G x) := by
  refine ⟨(orbitEquivQuotientStabilizer G x).symm, fun g q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H k =>
    apply Subtype.ext
    change ((orbitEquivQuotientStabilizer G x).symm ((g * k : G) : G ⧸ stabilizer G x) : X) = _
    rw [orbitEquivQuotientStabilizer_symm_apply, mul_smul]
    exact congrArg (g • ·) (orbitEquivQuotientStabilizer_symm_apply (G := G) x k).symm

/-- Coset spaces of conjugate subgroups are isomorphic, by `gH ↦ g a⁻¹ K` for `K = a H a⁻¹`. -/
theorem coset_conj {H K : Subgroup G} (a : G) (h : K = H.map (MulAut.conj a).toMonoidHom) :
    Iso G (G ⧸ H) (G ⧸ K) := by
  subst h
  refine ⟨Quotient.congr (Equiv.mulRight a⁻¹) ?_, ?_⟩
  · intro x y
    change (QuotientGroup.leftRel _) x y ↔ (QuotientGroup.leftRel _) (x * a⁻¹) (y * a⁻¹)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_map]
    constructor
    · intro hh
      exact ⟨_, hh, by simp [mul_assoc]⟩
    · rintro ⟨k, hk, e⟩
      have : k = x⁻¹ * y := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, inv_inv] at e
        have e' : a * k * a⁻¹ = a * (x⁻¹ * y) * a⁻¹ := by rw [e]; group
        exact mul_left_cancel (mul_right_cancel e')
      rwa [← this]
  · intro g q
    induction q using QuotientGroup.induction_on with
    | H k => exact congrArg (QuotientGroup.mk (s := _)) (mul_assoc g k a⁻¹)

/-- Isomorphic transitive pieces have equal stabilisers at corresponding points. -/
theorem stabilizer_iso {X Y : Type*} [MulAction G X] [MulAction G Y] (f : X ≃ Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) : stabilizer G (f x) = stabilizer G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hf, f.injective.eq_iff]

/-- Two orbits have the same type exactly when they are isomorphic actions. -/
theorem type_eq_iff {X Y : Type*} [MulAction G X] [MulAction G Y] (ω : orbitRel.Quotient G X)
    (ν : orbitRel.Quotient G Y) : type G ω = type G ν ↔ Iso G ω.orbit ν.orbit := by
  induction ω using Quotient.inductionOn with | _ x => ?_
  induction ν using Quotient.inductionOn with | _ y => ?_
  change _ ↔ Iso G (orbit G x) (orbit G y)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Quotient.exact h
    exact ((coset_iso x).symm.trans (coset_conj a ha)).trans (coset_iso y)
  · rintro ⟨f, hf⟩
    have inX (p : orbit G x) : stabilizer G p = stabilizer G (p : X) := by
      ext g; rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]; rfl
    have inY (p : orbit G y) : stabilizer G p = stabilizer G (p : Y) := by
      ext g; rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]; rfl
    obtain ⟨k, hk⟩ := (f ⟨x, mem_orbit_self x⟩).2
    have e := stabilizer_iso f hf ⟨x, mem_orbit_self x⟩
    rw [inX, inY, ← hk] at e
    refine Quotient.sound ((conj G).symm ⟨k, ?_⟩)
    rw [← stabilizer_smul_eq_stabilizer_map_conj]
    exact e.symm

/-- Part 2, only if: an isomorphism matches the orbits and keeps their types. -/
theorem match_orbits {X Y : Type*} [MulAction G X] [MulAction G Y] (h : Iso G X Y) :
    ∃ σ : orbitRel.Quotient G X ≃ orbitRel.Quotient G Y, ∀ ω, type G (σ ω) = type G ω := by
  obtain ⟨f, hf⟩ := h
  refine ⟨Quotient.congr f ?_, ?_⟩
  · intro x y
    change x ∈ orbit G y ↔ f x ∈ orbit G (f y)
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (hf g y).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, f.injective ((hf g y).trans hg)⟩
  · intro ω
    induction ω using Quotient.inductionOn with | _ x => ?_
    exact congrArg (Quotient.mk (conj G)) (stabilizer_iso f hf x)

/-- Part 2, if: isomorphisms of matched orbits are put together. -/
theorem glue {X Y : Type*} [MulAction G X] [MulAction G Y]
    (σ : orbitRel.Quotient G X ≃ orbitRel.Quotient G Y) (h : ∀ ω, type G (σ ω) = type G ω) :
    Iso G X Y := by
  choose f hf using fun ω => (type_eq_iff ω (σ ω)).mp (h ω).symm
  let a := (selfEquivSigmaOrbits' G X).symm
  let b := (selfEquivSigmaOrbits' G Y).symm
  have ha (g : G) (ω : orbitRel.Quotient G X) (p : ω.orbit) : a ⟨ω, g • p⟩ = g • a ⟨ω, p⟩ := rfl
  have hb (g : G) (ω : orbitRel.Quotient G Y) (p : ω.orbit) : b ⟨ω, g • p⟩ = g • b ⟨ω, p⟩ := rfl
  let F := (a.symm.trans (Equiv.sigmaCongr σ f)).trans b
  have hF (ω : orbitRel.Quotient G X) (p : ω.orbit) : F (a ⟨ω, p⟩) = b ⟨σ ω, f ω p⟩ := by
    change b (Equiv.sigmaCongr σ f (a.symm (a ⟨ω, p⟩))) = _
    rw [a.symm_apply_apply]
    rfl
  refine ⟨F, fun g x => ?_⟩
  obtain ⟨⟨ω, p⟩, rfl⟩ := a.surjective x
  rw [← ha, hF, hF, hf, hb]

/-- Atom: `grp.actions.decomposition-into-orbits.proof-orbit-by-orbit`.
Part 1: for a set `R` of orbit representatives, `(x, g G_x) ↦ g x` is an isomorphism from the
disjoint union of the coset spaces onto `X`. Part 2: orbits have the same type exactly when they are
isomorphic, and two actions are isomorphic exactly when some bijection of the orbits keeps types.
Part 3: with finitely many orbits, this is equality of the number of orbits of each type. -/
theorem disjoint_union_of_coset_spaces {X Y : Type*} [MulAction G X] [MulAction G Y] :
    (∀ R : Set X, (∀ x : X, ∃! r, r ∈ R ∧ r ∈ orbit G x) →
      ∃ Φ : (Σ x : R, G ⧸ stabilizer G (x : X)) ≃ X,
        (∀ (x : R) (g : G), Φ ⟨x, (g : G ⧸ stabilizer G (x : X))⟩ = g • (x : X)) ∧
        ∀ (k : G) (x : R) (q : G ⧸ stabilizer G (x : X)), Φ ⟨x, k • q⟩ = k • Φ ⟨x, q⟩) ∧
    ((∀ x : X, ∀ y : Y, type G (Quotient.mk'' x : orbitRel.Quotient G X) =
        type G (Quotient.mk'' y : orbitRel.Quotient G Y) ↔
        ∃ a : G, stabilizer G y = (stabilizer G x).map (MulAut.conj a).toMonoidHom) ∧
      (∀ (ω : orbitRel.Quotient G X) (ν : orbitRel.Quotient G Y),
        type G ω = type G ν ↔ Iso G ω.orbit ν.orbit) ∧
      (Iso G X Y ↔
        ∃ σ : orbitRel.Quotient G X ≃ orbitRel.Quotient G Y, ∀ ω, type G (σ ω) = type G ω)) ∧
    (Finite (orbitRel.Quotient G X) → Finite (orbitRel.Quotient G Y) →
      (Iso G X Y ↔ ∀ L : Subgroup G,
        Nat.card {ω : orbitRel.Quotient G X // type G ω = Quotient.mk (conj G) L} =
        Nat.card {ω : orbitRel.Quotient G Y // type G ω = Quotient.mk (conj G) L})) := by
  have two : Iso G X Y ↔
      ∃ σ : orbitRel.Quotient G X ≃ orbitRel.Quotient G Y, ∀ ω, type G (σ ω) = type G ω :=
    ⟨match_orbits, fun ⟨σ, h⟩ => glue σ h⟩
  refine ⟨?_, ⟨fun x y => Quotient.eq (r := conj G), type_eq_iff, two⟩, ?_⟩
  · intro R hR
    let Φ : (Σ x : R, G ⧸ stabilizer G (x : X)) → X := fun p => ofQuotientStabilizer G (p.1 : X) p.2
    have bij : Bijective Φ := by
      constructor
      · rintro ⟨x, p⟩ ⟨y, q⟩ e
        change ofQuotientStabilizer G (x : X) p = ofQuotientStabilizer G (y : X) q at e
        have hx : (x : X) ∈ orbit G (ofQuotientStabilizer G (x : X) p) :=
          mem_orbit_symm.mp (ofQuotientStabilizer_mem_orbit G (x : X) p)
        have hy : (y : X) ∈ orbit G (ofQuotientStabilizer G (x : X) p) := by
          rw [e]
          exact mem_orbit_symm.mp (ofQuotientStabilizer_mem_orbit G (y : X) q)
        obtain rfl : x = y := Subtype.ext ((hR _).unique ⟨x.2, hx⟩ ⟨y.2, hy⟩)
        rw [injective_ofQuotientStabilizer G (x : X) e]
      · intro z
        obtain ⟨r, ⟨hr, ho⟩, _⟩ := hR z
        obtain ⟨g, hg⟩ := mem_orbit_symm.mp ho
        exact ⟨⟨⟨r, hr⟩, (g : G ⧸ stabilizer G r)⟩, hg⟩
    exact ⟨Equiv.ofBijective Φ bij, fun _ _ => rfl,
      fun k x q => ofQuotientStabilizer_smul G (x : X) k q⟩
  · intro _ _
    rw [two]
    constructor
    · rintro ⟨σ, h⟩ L
      exact Nat.card_congr (σ.subtypeEquiv fun ω => by rw [h])
    · intro h
      have e (c : Quotient (conj G)) : Nonempty ({ω : orbitRel.Quotient G X // type G ω = c} ≃
          {ω : orbitRel.Quotient G Y // type G ω = c}) := by
        induction c using Quotient.inductionOn with
        | _ L => exact Finite.card_eq.mp (h L)
      refine ⟨((Equiv.sigmaFiberEquiv (type G)).symm.trans (Equiv.sigmaCongrRight fun c => (e c).some)).trans
        (Equiv.sigmaFiberEquiv (type G)), fun ω => ?_⟩
      exact ((e (type G ω)).some ⟨ω, rfl⟩).2

end Types

end Arche.Lessons.Catalogue.Actions.ActionsSplitIntoOrbits
