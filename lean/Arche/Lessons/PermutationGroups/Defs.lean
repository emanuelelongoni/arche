import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Tactic

/-! Definitions of grp.permutation-groups.orbitals and grp.permutation-groups.base,
with the elementary facts that these atoms state. -/

namespace Arche.Lessons.PermutationGroups.Defs

open MulAction Pointwise

section Orbitals
variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- An orbital: an orbit of `G` on ordered pairs, for `g (x, y) = (g x, g y)`. -/
def IsOrbital (O : Set (X × X)) : Prop := ∃ p : X × X, O = orbit G p

/-- The trivial orbital: the set of all pairs `(x, x)`. -/
def trivialOrbital (X : Type*) : Set (X × X) := {p | p.1 = p.2}

variable (X) in
/-- The rank: the number of orbits of `G` on `X × X`. It is `0` if this number is infinite. -/
noncomputable def rank : ℕ := Nat.card (orbitRel.Quotient G (X × X))

/-- In the graph of `O` there is an arrow from `x` to `y` for each `(x, y) ∈ O`. -/
def Arrow (O : Set (X × X)) (x y : X) : Prop := (x, y) ∈ O

/-- Any two points are joined by a path that may use arrows in both directions. -/
def Connected (O : Set (X × X)) : Prop := ∀ x y, Relation.EqvGen (Arrow O) x y

/-- Any two points are joined by a path that follows the arrows. -/
def StronglyConnected (O : Set (X × X)) : Prop := ∀ x y, Relation.ReflTransGen (Arrow O) x y

/-- The paired orbital `O*`. -/
def paired (O : Set (X × X)) : Set (X × X) := {p | (p.2, p.1) ∈ O}

def SelfPaired (O : Set (X × X)) : Prop := paired O = O

lemma SelfPaired.symm {O : Set (X × X)} (h : SelfPaired O) {x y : X} (hxy : (x, y) ∈ O) :
    (y, x) ∈ O := by
  rw [← h]; exact hxy

variable {G}

lemma isOrbital_orbit (p : X × X) : IsOrbital G (orbit G p) := ⟨p, rfl⟩

lemma IsOrbital.nonempty {O : Set (X × X)} (h : IsOrbital G O) : O.Nonempty := by
  obtain ⟨p, rfl⟩ := h; exact ⟨p, mem_orbit_self p⟩

lemma IsOrbital.smul_mem {O : Set (X × X)} (h : IsOrbital G O) (g : G) {x y : X}
    (hxy : (x, y) ∈ O) : (g • x, g • y) ∈ O := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨k, hk⟩ := hxy
  exact ⟨g * k, by simp only [mul_smul]; simp only at hk; rw [hk]; rfl⟩

lemma IsOrbital.smul_mem_iff {O : Set (X × X)} (h : IsOrbital G O) (g : G) {x y : X} :
    (g • x, g • y) ∈ O ↔ (x, y) ∈ O :=
  ⟨fun k => by simpa using h.smul_mem g⁻¹ k, h.smul_mem g⟩

/-- Two pairs of one orbital are carried to each other. -/
lemma IsOrbital.exists_smul {O : Set (X × X)} (h : IsOrbital G O) {x y x' y' : X}
    (h1 : (x, y) ∈ O) (h2 : (x', y') ∈ O) : ∃ g : G, g • x = x' ∧ g • y = y' := by
  obtain ⟨p, rfl⟩ := h
  rw [← orbit_eq_iff.2 h1] at h2
  obtain ⟨g, hg⟩ := h2
  exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩

/-- An orbital is the orbit of each of its pairs. -/
lemma IsOrbital.eq_orbit {O : Set (X × X)} (h : IsOrbital G O) {p : X × X} (hp : p ∈ O) :
    O = orbit G p := by
  obtain ⟨q, rfl⟩ := h; exact (orbit_eq_iff.2 hp).symm

lemma IsOrbital.eq_of_mem {O O' : Set (X × X)} (h : IsOrbital G O) (h' : IsOrbital G O')
    {p : X × X} (hp : p ∈ O) (hp' : p ∈ O') : O = O' := by
  rw [h.eq_orbit hp, h'.eq_orbit hp']

lemma IsOrbital.paired {O : Set (X × X)} (h : IsOrbital G O) : IsOrbital G (paired O) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := h
  refine ⟨(y, x), ?_⟩
  ext ⟨a, b⟩
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩

/-- For a transitive action the diagonal is an orbital. -/
lemma isOrbital_trivial [IsPretransitive G X] [Nonempty X] :
    IsOrbital G (trivialOrbital X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨(x, x), ?_⟩
  ext ⟨a, b⟩
  constructor
  · rintro (h : a = b)
    subst h
    obtain ⟨g, rfl⟩ := exists_smul_eq G x a
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact (congrArg Prod.fst hg).symm.trans (congrArg Prod.snd hg)

/-- The points of a pair in a nontrivial orbital are different. -/
lemma IsOrbital.ne [IsPretransitive G X] {O : Set (X × X)} (h : IsOrbital G O)
    (hO : O ≠ trivialOrbital X) {x y : X} (hxy : (x, y) ∈ O) : x ≠ y := by
  rintro rfl
  have : Nonempty X := ⟨x⟩
  exact hO (h.eq_of_mem isOrbital_trivial hxy rfl)

variable (G X) in
/-- The rank is the number of orbitals. -/
lemma rank_eq_ncard : rank G X = Set.ncard {O : Set (X × X) | IsOrbital G O} := by
  rw [rank, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun q => ⟨orbitRel.Quotient.orbit q, by
      induction q using Quotient.inductionOn
      exact ⟨_, rfl⟩⟩) ⟨?_, ?_⟩)
  · intro a b h
    exact orbitRel.Quotient.orbit_injective (congrArg Subtype.val h)
  · rintro ⟨_, p, rfl⟩
    exact ⟨Quotient.mk'' p, rfl⟩

/-- For a nontrivial orbital, being self-paired means that two of its points are exchanged. -/
lemma selfPaired_iff {O : Set (X × X)} (h : IsOrbital G O) :
    SelfPaired O ↔ ∃ x y : X, (x, y) ∈ O ∧ ∃ g : G, g • x = y ∧ g • y = x := by
  constructor
  · intro hs
    obtain ⟨⟨x, y⟩, hp⟩ := h.nonempty
    exact ⟨x, y, hp, h.exists_smul hp (SelfPaired.symm hs hp)⟩
  · rintro ⟨x, y, hp, g, h1, h2⟩
    refine h.paired.eq_of_mem h (p := (x, y)) ?_ hp
    have := h.smul_mem g hp
    rwa [h1, h2] at this

/-- A class of an invariant equivalence relation is a block. -/
lemma isBlock_class (r : Setoid X) (hr : ∀ (g : G) x y, r x y → r (g • x) (g • y)) (x : X) :
    IsBlock G {y | r x y} := by
  have key : ∀ (g : G) a, a ∈ g • {y | r x y} ↔ r (g • x) a := fun g a => by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro h; simpa using hr g _ _ h
    · intro h; simpa using hr g⁻¹ _ _ h
  rw [isBlock_iff_smul_eq_of_nonempty]
  rintro g ⟨a, ha, hb⟩
  rw [key] at ha
  have hx : r x (g • x) := r.trans hb (r.symm ha)
  ext b
  rw [key]
  exact ⟨fun h => r.trans hx h, fun h => r.trans (r.symm hx) h⟩

/-- An invariant equivalence relation of a primitive action that relates two different points
relates all points. -/
lemma rel_all [IsPreprimitive G X] (r : Setoid X)
    (hr : ∀ (g : G) x y, r x y → r (g • x) (g • y)) {x y : X} (hne : x ≠ y) (hxy : r x y) :
    ∀ a b, r a b := by
  rcases IsPreprimitive.isTrivialBlock_of_isBlock (isBlock_class r hr x) with h | h
  · exact absurd (h (r.refl x) hxy) hne
  · intro a b
    have ha : a ∈ {y | r x y} := h ▸ Set.mem_univ a
    have hb : b ∈ {y | r x y} := h ▸ Set.mem_univ b
    exact r.trans (r.symm ha) hb

/-- A transitive action that is not primitive has a block with two different points that is
not the whole set. -/
lemma exists_block [IsPretransitive G X] (h : ¬ IsPreprimitive G X) :
    ∃ (B : Set X) (x y z : X), IsBlock G B ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ z ∉ B := by
  by_contra hc
  push Not at hc
  refine h ⟨fun {B} hB => ?_⟩
  by_cases hs : B.Subsingleton
  · exact Or.inl hs
  · rw [Set.not_subsingleton_iff] at hs
    obtain ⟨x, hx, y, hy, hxy⟩ := hs
    exact Or.inr (Set.eq_univ_of_forall fun z => hc B x y z hB hx hy hxy)

end Orbitals

section Base
variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- A base: only `1` fixes every point of `B`. -/
def IsBase (B : Set X) : Prop := ∀ g : G, (∀ x ∈ B, g • x = x) → g = 1

variable (X) in
/-- The base size: the least number of elements of a base. -/
noncomputable def baseSize : ℕ := sInf {k | ∃ B : Finset X, B.card = k ∧ IsBase G (B : Set X)}

variable {G}

/-- A translate of a base is a base. -/
lemma IsBase.smul {B : Set X} (hB : IsBase G B) (h : G) : IsBase G (h • B) := by
  intro g hg
  have : h⁻¹ * g * h = 1 := hB _ fun x hx => by
    rw [mul_smul, mul_smul, hg _ (Set.smul_mem_smul_set hx), inv_smul_smul]
  have h2 := congrArg (fun k => h * k * h⁻¹) this
  simpa [mul_assoc] using h2

/-- Elements that agree on a base are equal. -/
lemma IsBase.eq {B : Set X} (hB : IsBase G B) {g h : G} (hgh : ∀ x ∈ B, g • x = h • x) :
    g = h := by
  have : g⁻¹ * h = 1 := hB _ fun x hx => by rw [mul_smul, ← hgh x hx, inv_smul_smul]
  exact inv_mul_eq_one.1 this

lemma isBase_univ [FaithfulSMul G X] : IsBase G (Set.univ : Set X) := fun g hg =>
  FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => by simpa using hg x (Set.mem_univ x)

variable (G X) in
/-- For a finite set some base has `baseSize G X` elements. -/
lemma exists_base [Finite X] [FaithfulSMul G X] :
    ∃ B : Finset X, B.card = baseSize G X ∧ IsBase G (B : Set X) := by
  have := Fintype.ofFinite X
  exact Nat.sInf_mem (s := {k | ∃ B : Finset X, B.card = k ∧ IsBase G (B : Set X)})
    ⟨_, Finset.univ, rfl, by simpa using isBase_univ⟩

lemma baseSize_le {B : Finset X} (hB : IsBase G (B : Set X)) : baseSize G X ≤ B.card :=
  Nat.sInf_le ⟨B, rfl, hB⟩

end Base
end Arche.Lessons.PermutationGroups.Defs
