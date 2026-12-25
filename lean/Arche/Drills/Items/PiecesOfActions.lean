import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.actions.decomposition-into-orbits.pieces`.
The points `1, 2, 3` are `0, 1, 2` here, permutations are composed from right to left, and the residues
modulo `n` under addition, written as a multiplicative group, are `Multiplicative (ZMod n)`. -/

set_option autoImplicit false

open MulAction

namespace Arche.Drills.Items.PiecesOfActions

/-- The permutations of three points. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-! ### Orbits, their sizes and their types -/

/-- The set of orbits. -/
abbrev Orbits (G X : Type*) [Group G] [MulAction G X] := orbitRel.Quotient G X

/-- Two actions are the same up to the names of the points: a bijection respects the action. -/
def Iso (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y] : Prop :=
  ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x

/-- The subgroups `H` and `K` are conjugate: `K = gHg⁻¹` for some `g`. -/
def Conj {G : Type*} [Group G] (H K : Subgroup G) : Prop := ∃ g : G, ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ H

/-- The number of orbits with exactly `m` points. -/
noncomputable def orbitsOfSize (G X : Type*) [Group G] [MulAction G X] (m : ℕ) : ℕ :=
  Nat.card {ω : Orbits G X // Nat.card ω.orbit = m}

/-- The number of orbits of type `H`: those in which some point has a stabiliser conjugate to `H`. -/
noncomputable def orbitsOfType (G X : Type*) [Group G] [MulAction G X] (H : Subgroup G) : ℕ :=
  Nat.card {ω : Orbits G X // ∃ x ∈ ω.orbit, Conj H (stabilizer G x)}

/-- The number of points that `g` leaves in their places. -/
noncomputable def fixed {G : Type*} (X : Type*) [Group G] [MulAction G X] (g : G) : ℕ :=
  Nat.card {x : X // g • x = x}

section General

variable {G : Type*} [Group G]

theorem Conj.refl (H : Subgroup G) : Conj H H := ⟨1, by simp⟩

theorem Conj.symm {H K : Subgroup G} : Conj H K → Conj K H := by
  rintro ⟨g, h⟩
  exact ⟨g⁻¹, fun x => by rw [h]; simp [mul_assoc]⟩

theorem Conj.trans {H K L : Subgroup G} : Conj H K → Conj K L → Conj H L := by
  rintro ⟨g, h⟩ ⟨k, h'⟩
  exact ⟨k * g, fun x => by rw [h', h]; simp [mul_assoc]⟩

theorem conj_smul {X : Type*} [MulAction G X] (g : G) (x : X) :
    Conj (stabilizer G x) (stabilizer G (g • x)) :=
  ⟨g, fun k => by simp only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]⟩

theorem Conj.index {H K : Subgroup G} (h : Conj H K) : H.index = K.index := by
  obtain ⟨g, h⟩ := h
  have : K = H.map (MulAut.conj g).toMonoidHom := by
    ext x
    rw [h, Subgroup.mem_map]
    exact ⟨fun hx => ⟨_, hx, by simp [mul_assoc]⟩, by rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy⟩
  rw [this]
  exact (Subgroup.index_map_equiv H (MulAut.conj g)).symm

/-- In a commutative group conjugate subgroups are equal. -/
theorem conj_iff_eq (hG : ∀ a b : G, a * b = b * a) (H K : Subgroup G) : Conj H K ↔ H = K := by
  refine ⟨fun ⟨g, h⟩ => ?_, fun h => h ▸ Conj.refl H⟩
  ext x
  rw [h, hG, mul_inv_cancel_left]

variable {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- The orbit of a point. -/
abbrev orb (G : Type*) [Group G] {X : Type*} [MulAction G X] (x : X) : Orbits G X := Quotient.mk'' x

theorem mem_orb {x : X} {ω : Orbits G X} : x ∈ ω.orbit ↔ orb G x = ω :=
  orbitRel.Quotient.mem_orbit

theorem orb_smul (g : G) (x : X) : orb G (g • x) = orb G x := Quotient.sound' ⟨g, rfl⟩

theorem orb_eq {x y : X} : orb G x = orb G y ↔ ∃ g : G, g • y = x := by
  rw [Quotient.eq'']; exact Iff.rfl

theorem conj_of_orb {x y : X} (h : orb G x = orb G y) : Conj (stabilizer G y) (stabilizer G x) := by
  obtain ⟨g, rfl⟩ := orb_eq.1 h
  exact conj_smul g y

theorem card_orb (x : X) : Nat.card (orb G x).orbit = (stabilizer G x).index := by
  rw [index_stabilizer]; rfl

/-- Matched orbits with conjugate stabilisers make the two actions isomorphic. -/
theorem iso_of_match (e : Orbits G X ≃ Orbits G Y)
    (h : ∀ (x : X) (y : Y), e (orb G x) = orb G y → Conj (stabilizer G x) (stabilizer G y)) :
    Iso G X Y := by
  have h1 : ∀ ω : Orbits G X, ∃ (x : X) (y : Y), orb G x = ω ∧ orb G y = e ω ∧
      stabilizer G x = stabilizer G y := by
    intro ω
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    obtain ⟨y, hy⟩ := Quotient.exists_rep (e (orb G x))
    obtain ⟨g, hg⟩ := h x y hy.symm
    refine ⟨x, g⁻¹ • y, rfl, (orb_smul _ _).trans hy, ?_⟩
    ext k
    have := hg (g * k * g⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
    rw [← this, mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, eq_inv_smul_iff]
  choose p q hp hq hs using h1
  have h2 : ∀ x : X, ∃ g : G, g • p (orb G x) = x := fun x => orb_eq.1 (hp _).symm
  choose c hc using h2
  have key : ∀ (ω) (g g' : G), g • p ω = g' • p ω ↔ g • q ω = g' • q ω := by
    intro ω g g'
    rw [← inv_smul_eq_iff, ← inv_smul_eq_iff, smul_smul, smul_smul, ← mem_stabilizer_iff,
      ← mem_stabilizer_iff, hs]
  let f : X → Y := fun x => c x • q (orb G x)
  have fo : ∀ x, orb G (f x) = e (orb G x) := fun x => (orb_smul _ _).trans (hq _)
  have fs : ∀ (g : G) (ω), f (g • p ω) = g • q ω := by
    intro g ω
    have o : orb G (g • p ω) = ω := (orb_smul _ _).trans (hp ω)
    have := hc (g • p ω)
    simp only [f]
    rw [o] at this ⊢
    exact (key _ _ _).1 this
  refine ⟨Equiv.ofBijective f ⟨fun x y hxy => ?_, fun y => ?_⟩, fun g x => ?_⟩
  · have o : orb G x = orb G y := e.injective (by rw [← fo, ← fo, hxy])
    have : c x • q (orb G x) = c y • q (orb G y) := hxy
    rw [← o, ← key] at this
    rw [← hc x, this, o, hc]
  · obtain ⟨g, hg⟩ : ∃ g : G, g • q (e.symm (orb G y)) = y := orb_eq.1 (by rw [hq]; simp)
    exact ⟨g • p (e.symm (orb G y)), by rw [fs, hg]⟩
  · change f (g • x) = g • f x
    conv_lhs => rw [← hc x, smul_smul, fs, mul_smul]

/-- If the orbits carry labels, every label occurs equally often on both sides, and orbits with equal
labels have conjugate stabilisers, then the actions are isomorphic. -/
theorem iso_of_labels [Finite X] [Finite Y] {β : Type*} (a : Orbits G X → β) (b : Orbits G Y → β)
    (hc : ∀ l, Nat.card {ω // a ω = l} = Nat.card {ω // b ω = l})
    (h : ∀ (x : X) (y : Y), a (orb G x) = b (orb G y) → Conj (stabilizer G x) (stabilizer G y)) :
    Iso G X Y := by
  have hx : Finite (Orbits G X) := Quotient.finite _
  have hy : Finite (Orbits G Y) := Quotient.finite _
  let E : ∀ l, {ω // a ω = l} ≃ {ω // b ω = l} := fun l => Classical.choice (Finite.card_eq.1 (hc l))
  refine iso_of_match (Equiv.ofFiberEquiv E) fun x y hxy => h x y ?_
  rw [← hxy]
  exact (Equiv.ofFiberEquiv_map E _).symm

/-- An isomorphism matches the orbits, with the same stabilisers. -/
theorem match_of_iso (h : Iso G X Y) : ∃ (e : X ≃ Y) (E : Orbits G X ≃ Orbits G Y),
    (∀ x, E (orb G x) = orb G (e x)) ∧ ∀ x, stabilizer G (e x) = stabilizer G x := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, Quotient.congr e fun x y => ?_, fun x => rfl, fun x => ?_⟩
  · change (∃ g : G, g • y = x) ↔ ∃ g : G, g • e y = e x
    simp only [← he, e.injective.eq_iff]
  · ext g; rw [mem_stabilizer_iff, mem_stabilizer_iff, ← he, e.injective.eq_iff]

theorem orbitsOfType_congr (h : Iso G X Y) (H : Subgroup G) :
    orbitsOfType G X H = orbitsOfType G Y H := by
  obtain ⟨e, E, hE, hs⟩ := match_of_iso h
  refine Nat.card_congr (E.subtypeEquiv fun ω => ?_)
  constructor
  · rintro ⟨x, hx, hH⟩
    exact ⟨e x, mem_orb.2 (by rw [← hE, mem_orb.1 hx]), by rwa [hs]⟩
  · rintro ⟨y, hy, hH⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, mem_orb.2 (E.injective (by rw [hE, mem_orb.1 hy])), by rwa [← hs]⟩

/-- The points in orbits of a certain kind, counted orbit by orbit. -/
theorem card_points [Finite X] [Fintype (Orbits G X)] (P : Orbits G X → Prop) [DecidablePred P] :
    Nat.card {x : X // P (orb G x)} = ∑ ω with P ω, Nat.card ω.orbit := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun x => orb G x) (t := Finset.univ.filter P)
      (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [Nat.card_eq_card_toFinset]
  congr 1
  ext x
  have hω' : P ω := by simpa using hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, mem_orb]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hω', h⟩⟩

/-- The points in orbits of size `m` are `m` times as many as these orbits. -/
theorem card_points_of_size [Finite X] (m : ℕ) :
    Nat.card {x : X // Nat.card (orb G x).orbit = m} = m * orbitsOfSize G X m := by
  classical
  have : Finite (Orbits G X) := Quotient.finite _
  have := Fintype.ofFinite (Orbits G X)
  rw [card_points (fun ω : Orbits G X => Nat.card ω.orbit = m), Finset.sum_congr rfl
    (fun ω hω => (Finset.mem_filter.1 hω).2), Finset.sum_const, smul_eq_mul, mul_comm, orbitsOfSize,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- If `g` generates `G`, then `g ^ k` leaves a point of a finite orbit in its place exactly when the size
of the orbit divides `k`. -/
theorem pow_fixes_iff (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) [Finite X] (x : X) (k : ℤ) :
    g ^ k • x = x ↔ (Nat.card (orb G x).orbit : ℤ) ∣ k := by
  have h : orbit (Subgroup.zpowers g) x = (orb G x).orbit := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a.1, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨a, hg a⟩, rfl⟩
  have := Fintype.ofFinite (orbit (Subgroup.zpowers g) x)
  rw [← h, Nat.card_eq_fintype_card, ← minimalPeriod_eq_card, zpow_smul_eq_iff_minimalPeriod_dvd]

/-- If `g` generates `G`, then `g ^ k` leaves in their places the points of the orbits whose size
divides `k`. -/
theorem fixed_pow (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) [Finite X] (k : ℕ) (hk : k ≠ 0) :
    fixed X (g ^ k) = ∑ m ∈ k.divisors, m * orbitsOfSize G X m := by
  classical
  have := Fintype.ofFinite X
  have h : ∀ x : X, g ^ k • x = x ↔ Nat.card (orb G x).orbit ∣ k := fun x => by
    rw [← Int.natCast_dvd_natCast, ← pow_fixes_iff g hg x k, zpow_natCast]
  simp only [fixed, h, ← card_points_of_size]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise
    (f := fun x : X => Nat.card (orb G x).orbit) (t := k.divisors) (fun x hx => by simpa [hk] using hx)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.dvd_of_mem_divisors hm, h⟩⟩

/-! ### Building an action from pieces -/

/-- The action made of `m i` copies of `G/H i` for each `i`. -/
abbrev Built {ι : Type*} (H : ι → Subgroup G) (m : ι → ℕ) :=
  Σ j : (Σ i, Fin (m i)), G ⧸ H j.1

theorem built_card {ι : Type*} [Fintype ι] [Finite G] (H : ι → Subgroup G) (m : ι → ℕ) :
    Nat.card (Built H m) = ∑ i, m i * (H i).index := by
  rw [Nat.card_sigma, Fintype.sum_sigma]
  simp [Subgroup.index]

theorem built_smul {ι : Type*} (H : ι → Subgroup G) (m : ι → ℕ) (g : G) (j) (q : G ⧸ H j.1) :
    g • (⟨j, q⟩ : Built H m) = ⟨j, g • q⟩ := rfl

/-- The orbits of the built action are the pieces. -/
theorem built_orb {ι : Type*} (H : ι → Subgroup G) (m : ι → ℕ) (a b : Built H m) :
    orb G a = orb G b ↔ a.1 = b.1 := by
  rw [orb_eq]
  constructor
  · rintro ⟨g, rfl⟩; rfl
  · obtain ⟨j, q⟩ := a
    obtain ⟨k, r⟩ := b
    rintro (rfl : j = k)
    obtain ⟨g, hg⟩ := exists_smul_eq G r q
    exact ⟨g, by rw [built_smul, hg]⟩

/-- In a piece `G/H` every stabiliser is conjugate to `H`. -/
theorem built_stab {ι : Type*} (H : ι → Subgroup G) (m : ι → ℕ) (a : Built H m) :
    Conj (H a.1.1) (stabilizer G a) := by
  obtain ⟨j, q⟩ := a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, fun x => ?_⟩
  rw [mem_stabilizer_iff, built_smul]
  have : ((⟨j, x • (g : G ⧸ H j.1)⟩ : Built H m) = ⟨j, (g : G ⧸ H j.1)⟩) ↔
      x • (g : G ⧸ H j.1) = g := ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => by rw [h]⟩
  rw [this, eq_comm]
  change ((g : G ⧸ H j.1) = ((x * g : G) : G ⧸ H j.1)) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

end General

/-! ### Build from pieces: how many actions? -/

section Classes

variable {G : Type*} [Group G]

/-- Two actions of `G` on `n` named points count as one if a renaming of the points turns the one into
the other. -/
def sameUpToNames (G : Type*) [Group G] (n : ℕ) : Setoid (MulAction G (Fin n)) where
  r A B := @Iso G (Fin n) (Fin n) _ A B
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩
      symm := by
        rintro A B ⟨e, h⟩
        exact ⟨e.symm, fun g x => by rw [Equiv.symm_apply_eq, h, e.apply_symm_apply]⟩
      trans := by
        rintro A B C ⟨e, h⟩ ⟨f, h'⟩
        exact ⟨e.trans f, fun g x => by simp only [Equiv.trans_apply, h, h']⟩ }

/-- The actions of `G` on `n` points, up to the names of the points. -/
abbrev ActionClass (G : Type*) [Group G] (n : ℕ) := Quotient (sameUpToNames G n)

/-- The family `H` contains exactly one subgroup from each class of conjugate subgroups. -/
def IsSystem {ι : Type*} (H : ι → Subgroup G) : Prop := ∀ K : Subgroup G, ∃! i, Conj (H i) K

/-- Each orbit has exactly one type. -/
theorem exists_type {ι : Type*} {H : ι → Subgroup G} (hH : IsSystem H) (X : Type*) [MulAction G X] :
    ∃ τ : Orbits G X → ι, (∀ x, Conj (H (τ (orb G x))) (stabilizer G x)) ∧
      ∀ i, orbitsOfType G X (H i) = Nat.card {ω // τ ω = i} := by
  have h : ∀ ω : Orbits G X, ∃ i, ∀ x, orb G x = ω → Conj (H i) (stabilizer G x) := by
    intro ω
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    obtain ⟨i, hi, -⟩ := hH (stabilizer G x)
    exact ⟨i, fun y hy => hi.trans (conj_of_orb hy)⟩
  choose τ hτ using h
  refine ⟨τ, fun x => hτ _ x rfl, fun i => Nat.card_congr (Equiv.subtypeEquivRight fun ω => ?_)⟩
  constructor
  · rintro ⟨x, hx, hc⟩
    exact (hH _).unique (hτ ω x (mem_orb.1 hx)) hc
  · rintro rfl
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    exact ⟨x, mem_orb.2 rfl, hτ _ x rfl⟩

/-- The points, counted by the types of their orbits. -/
theorem sum_types {ι : Type*} [Fintype ι] {H : ι → Subgroup G} (hH : IsSystem H) (X : Type*)
    [MulAction G X] [Finite X] : ∑ i, orbitsOfType G X (H i) * (H i).index = Nat.card X := by
  classical
  obtain ⟨τ, h1, h2⟩ := exists_type hH X
  have : Finite (Orbits G X) := Quotient.finite _
  have := Fintype.ofFinite (Orbits G X)
  have h := card_points (fun _ : Orbits G X => True)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Finset.filter_true] at h
  rw [h, ← Finset.sum_fiberwise Finset.univ τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, Nat.card_eq_fintype_card, Fintype.card_subtype, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  have e : τ (orb G x) = i := (Finset.mem_filter.1 hω).2
  rw [← e, (h1 x).index]
  exact (card_orb x).symm

/-- An action on a finite set is determined by the number of orbits of each type. -/
theorem iso_of_types {ι : Type*} {H : ι → Subgroup G} (hH : IsSystem H) {X Y : Type*}
    [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (h : ∀ i, orbitsOfType G X (H i) = orbitsOfType G Y (H i)) : Iso G X Y := by
  obtain ⟨a, a1, a2⟩ := exists_type hH X
  obtain ⟨b, b1, b2⟩ := exists_type hH Y
  exact iso_of_labels a b (fun i => by rw [← a2, ← b2, h]) fun x y e =>
    (a1 x).symm.trans (e ▸ b1 y)

theorem built_types {ι : Type*} {H : ι → Subgroup G} (hH : IsSystem H) (m : ι → ℕ) (i : ι) :
    orbitsOfType G (Built H m) (H i) = m i := by
  obtain ⟨τ, h1, h2⟩ := exists_type hH (Built H m)
  let F : Orbits G (Built H m) → Σ i, Fin (m i) :=
    Quotient.lift (fun a => a.1) fun a b hab => (built_orb H m a b).1 (Quotient.sound' hab)
  have F1 : ∀ a, F (orb G a) = a.1 := fun _ => rfl
  have bij : Function.Bijective F := by
    constructor
    · intro a b
      obtain ⟨a, rfl⟩ := Quotient.exists_rep a
      obtain ⟨b, rfl⟩ := Quotient.exists_rep b
      exact fun h => (built_orb H m a b).2 h
    · exact fun j => ⟨orb G ⟨j, ((1 : G) : G ⧸ H j.1)⟩, rfl⟩
  have hF : ∀ ω, τ ω = (F ω).1 := by
    intro ω
    obtain ⟨a, rfl⟩ := Quotient.exists_rep ω
    exact (hH _).unique (h1 a) (built_stab H m a)
  rw [h2, Nat.card_congr ((Equiv.ofBijective F bij).subtypeEquiv (q := fun j => j.1 = i)
    fun ω => by rw [hF]; rfl), Nat.card_congr (Equiv.sigmaSubtype i)]
  simp

/-- Every action is a list that says how often each type occurs: if `H` contains one subgroup from each
class of conjugate subgroups of a finite group, then the actions on `n` points, up to renaming,
correspond to the numbers `m i` with `∑ m i · |G : H i| = n`, and `m i` is the number of orbits of
type `H i`. -/
theorem classes_equiv {ι : Type*} [Fintype ι] [Finite G] {H : ι → Subgroup G} (hH : IsSystem H)
    (n : ℕ) : ∃ Φ : ActionClass G n ≃ {m : ι → ℕ // ∑ i, m i * (H i).index = n},
      ∀ (A : MulAction G (Fin n)) (i : ι),
        (Φ (Quotient.mk _ A)).1 i = @orbitsOfType G (Fin n) _ A (H i) := by
  let F : ActionClass G n → {m : ι → ℕ // ∑ i, m i * (H i).index = n} :=
    Quotient.lift (fun A => ⟨fun i => @orbitsOfType G (Fin n) _ A (H i), by
      let _ := A
      simpa using sum_types hH (Fin n)⟩) fun A B hAB => Subtype.ext (funext fun i =>
        @orbitsOfType_congr G _ (Fin n) (Fin n) A B hAB (H i))
  refine ⟨Equiv.ofBijective F ⟨fun A B => ?_, fun ⟨m, hm⟩ => ?_⟩, fun A i => rfl⟩
  · obtain ⟨A, rfl⟩ := Quotient.exists_rep A
    obtain ⟨B, rfl⟩ := Quotient.exists_rep B
    intro h
    exact Quotient.sound (@iso_of_types G _ ι H hH (Fin n) (Fin n) A B _ _ fun i =>
      congrFun (congrArg Subtype.val h) i)
  · have hc : Nat.card (Built H m) = n := by rw [built_card, hm]
    have : Finite (Built H m) := inferInstance
    let e : Fin n ≃ Built H m := (Finite.equivFinOfCardEq hc).symm
    let A : MulAction G (Fin n) := e.mulAction G
    refine ⟨Quotient.mk _ A, Subtype.ext (funext fun i => ?_)⟩
    have : @Iso G (Fin n) (Built H m) _ A _ :=
      ⟨e, fun g x => e.apply_symm_apply _⟩
    exact (@orbitsOfType_congr G _ (Fin n) (Built H m) A _ this (H i)).trans (built_types hH m i)

/-- The number of actions up to renaming, from the sizes `d i` of the types. -/
theorem card_classes {ι : Type*} [Fintype ι] [Finite G] {H : ι → Subgroup G} (hH : IsSystem H)
    (d : ι → ℕ) (hd : ∀ i, (H i).index = d i) (n : ℕ) :
    Nat.card (ActionClass G n) = {m : ι → ℕ | ∑ i, m i * d i = n}.ncard := by
  obtain ⟨Φ, -⟩ := classes_equiv hH n
  rw [Nat.card_congr Φ, ← Nat.card_coe_set_eq]
  simp only [hd]
  rfl

/-- If subgroups of the same index are conjugate, one subgroup of each index is enough. -/
theorem system_of_index {ι : Type*} (h : ∀ K L : Subgroup G, K.index = L.index → Conj K L)
    (H : ι → Subgroup G) (d : ι → ℕ) (hd : ∀ i, (H i).index = d i) (inj : Function.Injective d)
    (all : ∀ K : Subgroup G, ∃ i, d i = K.index) : IsSystem H := by
  intro K
  obtain ⟨i, hi⟩ := all K
  exact ⟨i, h _ _ ((hd i).trans hi), fun j hj => inj ((hd j).symm.trans (hj.index.trans hi.symm))⟩

/-- The ways to put five points together from pieces with `6`, `3`, `2` and `1` points: `3 + 2`,
`3 + 1 + 1`, `2 + 2 + 1`, `2 + 1 + 1 + 1` and `1 + 1 + 1 + 1 + 1`. -/
theorem sums_five : {m : Fin 4 → ℕ | ∑ i, m i * ![6, 3, 2, 1] i = 5} =
    {![0, 1, 1, 0], ![0, 1, 0, 2], ![0, 0, 2, 1], ![0, 0, 1, 3], ![0, 0, 0, 5]} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    Fin.sum_univ_succ, Fin.forall_fin_succ]
  simp
  omega

/-- The ways to put four points together from one type with four points, three types with two points
and one type with one point. -/
theorem sums_four : {m : Fin 5 → ℕ | ∑ i, m i * ![4, 2, 2, 2, 1] i = 4} =
    {![1, 0, 0, 0, 0], ![0, 0, 0, 0, 4],
      ![0, 1, 0, 0, 2], ![0, 0, 1, 0, 2], ![0, 0, 0, 1, 2],
      ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0],
      ![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 0]} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · obtain ⟨p, q, r, s, t, rfl⟩ : ∃ p q r s t, m = ![p, q, r, s, t] :=
      ⟨m 0, m 1, m 2, m 3, m 4, by ext i; fin_cases i <;> rfl⟩
    intro h
    replace h : p * 4 + q * 2 + r * 2 + s * 2 + t * 1 = 4 := by
      rw [Fin.sum_univ_five] at h; exact h
    have hp : p ≤ 1 := by omega
    have hq : q ≤ 2 := by omega
    have hr : r ≤ 2 := by omega
    have hs : s ≤ 2 := by omega
    have ht : t = 4 - p * 4 - q * 2 - r * 2 - s * 2 := by omega
    subst ht
    interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;>
      first
        | (exfalso; omega)
        | simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem index_mem {n : ℕ} (hG : Nat.card G = n) (K : Subgroup G) : K.index ∣ n :=
  hG ▸ K.index_dvd_card

theorem index_four {G : Type*} [Group G] (hG : Nat.card G = 6) (K : Subgroup G) :
    ∃ i, ![6, 3, 2, 1] i = K.index := by
  have h := index_mem hG K
  have : K.index ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨h, by norm_num⟩
  rw [show Nat.divisors 6 = {6, 3, 2, 1} by decide] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h <;> rw [h]
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem card_s3 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide

/-- Two elements of order `2` in `S₃` are conjugate. -/
theorem s3_involutions : ∀ s t : S3, s ≠ 1 → s ^ 2 = 1 → t ≠ 1 → t ^ 2 = 1 →
    ∃ g : S3, g * s * g⁻¹ = t := by decide

/-- In `S₃` two subgroups of the same index are conjugate. -/
theorem s3_conj (K L : Subgroup S3) (h : K.index = L.index) : Conj K L := by
  have hK := K.index_mul_card
  have hL := L.index_mul_card
  rw [card_s3] at hK hL
  have hc : Nat.card K = Nat.card L := by
    rw [h] at hK
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hL)
      (hK.trans hL.symm)
  have hd : Nat.card K ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨⟨_, by rw [mul_comm]; exact hK.symm⟩,
    by norm_num⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have two : ∀ M : Subgroup S3, Nat.card M = 2 →
      ∃ s : S3, s ≠ 1 ∧ s ^ 2 = 1 ∧ ∀ x, x ∈ M ↔ x = 1 ∨ x = s := by
    intro M hM
    have : Nontrivial M := (Nat.card_eq_two_iff' (1 : M)).1 hM |>.exists.elim fun a ha => ⟨a, 1, ha⟩
    obtain ⟨s, hs, uniq⟩ := (Nat.card_eq_two_iff' (1 : M)).1 hM
    refine ⟨s, by simpa using hs, ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · have := pow_card_eq_one' (x := s)
      rw [hM] at this
      exact congrArg Subtype.val this
    · by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr (congrArg Subtype.val (uniq ⟨x, hx⟩ (by simpa using h1)))
    · rintro (rfl | rfl)
      exacts [M.one_mem, s.2]
  have three : ∀ M : Subgroup S3, Nat.card M = 3 → ∀ x, x ∈ M ↔ x ^ 3 = 1 := by
    intro M hM
    have sub : (M : Set S3) ⊆ {x | x ^ 3 = 1} := by
      intro x hx
      have := pow_card_eq_one' (x := (⟨x, hx⟩ : M))
      rw [hM] at this
      exact congrArg Subtype.val this
    have hs : ({x : S3 | x ^ 3 = 1}).ncard = 3 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide
    have := Set.eq_of_subset_of_ncard_le sub (by
      rw [hs, ← Nat.card_coe_set_eq]; exact hM.ge) (Set.toFinite _)
    exact fun x => Set.ext_iff.1 this x
  rcases hd with h1 | h1 | h1 | h1
  · have e1 : K = ⊥ := Subgroup.card_eq_one.1 h1
    have e2 : L = ⊥ := Subgroup.card_eq_one.1 (hc ▸ h1)
    rw [e1, e2]; exact Conj.refl _
  · obtain ⟨s, s1, s2, hs⟩ := two K h1
    obtain ⟨t, t1, t2, ht⟩ := two L (hc ▸ h1)
    obtain ⟨g, hg⟩ : ∃ g : S3, g * s * g⁻¹ = t := s3_involutions s t s1 s2 t1 t2
    refine ⟨g, fun x => ?_⟩
    rw [hs, ht, ← hg]
    refine or_congr ⟨fun h => by simp [h], fun h => ?_⟩ ⟨fun h => by simp [h, mul_assoc], fun h => ?_⟩
    · have := congrArg (fun y => g * y * g⁻¹) h
      simpa [mul_assoc] using this
    · simp [← h, mul_assoc]
  · have : K = L := by ext x; rw [three K h1, three L (hc ▸ h1)]
    rw [this]; exact Conj.refl _
  · rw [Subgroup.eq_top_of_card_eq K (h1.trans card_s3.symm),
      Subgroup.eq_top_of_card_eq L ((hc ▸ h1).trans card_s3.symm)]
    exact Conj.refl _

/-- In a cyclic group, finite or not, a subgroup of finite index consists of the powers of a generator
whose exponent is a multiple of the index. -/
theorem mem_iff_index_dvd (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (H : Subgroup G)
    (h0 : H.index ≠ 0) (k : ℤ) : g ^ k ∈ H ↔ (H.index : ℤ) ∣ k := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h0
  have h := pow_fixes_iff g hg ((1 : G) : G ⧸ H) k
  rw [card_orb, stabilizer_quotient] at h
  rw [← h, ← mem_stabilizer_iff, stabilizer_quotient]

/-- In a cyclic group two subgroups of the same finite index are equal. -/
theorem cyclic_eq [IsCyclic G] (H K : Subgroup G) (h0 : H.index ≠ 0) (h : H.index = K.index) :
    H = K := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  ext x
  obtain ⟨k, rfl⟩ := hg x
  change g ^ k ∈ H ↔ g ^ k ∈ K
  rw [mem_iff_index_dvd g hg H h0, mem_iff_index_dvd g hg K (h ▸ h0), h]

theorem index_of_card {n : ℕ} (hG : Nat.card G = n) (K : Subgroup G) {c d : ℕ} (hc : Nat.card K = c)
    (h : d * c = n) (h0 : n ≠ 0) : K.index = d := by
  have := K.index_mul_card
  rw [hc, hG, ← h] at this
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun e => h0 (by rw [← h, e, mul_zero])) this

/-- `S₃` has one type of orbit with each of the sizes `6`, `3`, `2` and `1`, and no other type. -/
theorem s3_system : ∃ H : Fin 4 → Subgroup S3, IsSystem H ∧ ∀ i, (H i).index = ![6, 3, 2, 1] i := by
  have hd : ∀ i, ((![⊥, Subgroup.zpowers (Equiv.swap 0 1), Subgroup.zpowers c[0, 1, 2], ⊤] :
      Fin 4 → Subgroup S3) i).index = ![6, 3, 2, 1] i := by
    have h2 : orderOf (Equiv.swap 0 1 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have h3 : orderOf (c[0, 1, 2] : S3) = 3 := by
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by decide) (by decide)
    simp only [Fin.forall_fin_succ]
    refine ⟨index_of_card card_s3 _ (c := 1) (by simp) rfl (by norm_num),
      index_of_card card_s3 _ (c := 2) ((Nat.card_zpowers _).trans h2) rfl (by norm_num),
      index_of_card card_s3 _ (c := 3) ((Nat.card_zpowers _).trans h3) rfl (by norm_num),
      Subgroup.index_top, fun i => i.elim0⟩
  exact ⟨_, system_of_index s3_conj _ _ hd (by decide) (index_four card_s3), hd⟩

/-- A cyclic group with six elements has one type of orbit with each of the sizes `6`, `3`, `2` and
`1`, and no other type. -/
theorem c6_system [IsCyclic G] (hG : Nat.card G = 6) :
    ∃ H : Fin 4 → Subgroup G, IsSystem H ∧ ∀ i, (H i).index = ![6, 3, 2, 1] i := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have og : orderOf g = 6 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hG
  have hd : ∀ i, ((![⊥, Subgroup.zpowers (g ^ 3), Subgroup.zpowers (g ^ 2), ⊤] :
      Fin 4 → Subgroup G) i).index = ![6, 3, 2, 1] i := by
    simp only [Fin.forall_fin_succ]
    refine ⟨index_of_card hG _ (c := 1) (by simp) rfl (by norm_num),
      index_of_card hG _ (c := 2) ((Nat.card_zpowers _).trans ?_) rfl (by norm_num),
      index_of_card hG _ (c := 3) ((Nat.card_zpowers _).trans ?_) rfl (by norm_num),
      Subgroup.index_top, fun i => i.elim0⟩ <;>
    (rw [orderOf_pow, og]; rfl)
  refine ⟨_, system_of_index (fun K L h => ?_) _ _ hd (by decide) (index_four hG), hd⟩
  exact cyclic_eq K L Subgroup.index_ne_zero_of_finite h ▸ Conj.refl _

/-- The group `{e, a, b, c}` with four different elements, `a² = b² = c² = e` and `ab = c`. -/
structure IsFour (a b c : G) : Prop where
  ha : a ≠ 1
  hb : b ≠ 1
  hc : c ≠ 1
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  all : ∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c
  a2 : a ^ 2 = 1
  b2 : b ^ 2 = 1
  c2 : c ^ 2 = 1
  ab : a * b = c

theorem IsFour.comm {a b c : G} (h : IsFour a b c) (x y : G) : x * y = y * x := by
  have sq : ∀ z : G, z * z = 1 := by
    intro z
    rw [← sq]
    rcases h.all z with rfl | rfl | rfl | rfl
    exacts [one_pow 2, h.a2, h.b2, h.c2]
  have i : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_left (sq z)
  rw [← i (x * y), mul_inv_rev, i, i]

theorem IsFour.card {a b c : G} (h : IsFour a b c) : Nat.card G = 4 := by
  classical
  have e : (Set.univ : Set G) = (({1, a, b, c} : Finset G) : Set G) := by
    ext x; simpa using h.all x
  rw [← Set.ncard_univ, e, Set.ncard_coe_finset]
  simp [h.ha.symm, h.hb.symm, h.hc.symm, h.hab, h.hac, h.hbc]

/-- The types of the group `{e, a, b, c}`: one with four points, three with two, one with one. -/
theorem four_system {a b c : G} (h : IsFour a b c) :
    IsSystem ![⊥, Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers c, ⊤] ∧
    ∀ i, ((![⊥, Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers c, ⊤] :
      Fin 5 → Subgroup G) i).index = ![4, 2, 2, 2, 1] i := by
  have oa : ∀ x : G, x ≠ 1 → x ^ 2 = 1 → ∀ y, y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
    intro x _ h2 y
    constructor
    · rintro ⟨k, rfl⟩
      change x ^ k = 1 ∨ x ^ k = x
      have h2' : x ^ (2 : ℤ) = 1 := by exact_mod_cast h2
      rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
      · left; rw [zpow_mul, h2', one_zpow]
      · right; rw [zpow_add, zpow_mul, h2', one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _]
  have ma := oa a h.ha h.a2
  have mb := oa b h.hb h.b2
  have mc := oa c h.hc h.c2
  have ba : b * a = c := (h.comm b a).trans h.ab
  have ac : a * c = b := by rw [← h.ab, ← mul_assoc, ← sq, h.a2, one_mul]
  have bc : b * c = a := by rw [← ba, ← mul_assoc, ← sq, h.b2, one_mul]
  constructor
  · intro K
    simp only [conj_iff_eq h.comm]
    have k1 : a ∈ K → b ∈ K → c ∈ K := fun x y => h.ab ▸ K.mul_mem x y
    have k2 : a ∈ K → c ∈ K → b ∈ K := fun x y => ac ▸ K.mul_mem x y
    have k3 : b ∈ K → c ∈ K → a ∈ K := fun x y => bc ▸ K.mul_mem x y
    have ext' : ∀ L : Subgroup G, (a ∈ L ↔ a ∈ K) → (b ∈ L ↔ b ∈ K) → (c ∈ L ↔ c ∈ K) → L = K := by
      intro L la lb lc
      ext x
      rcases h.all x with rfl | rfl | rfl | rfl
      exacts [by simp, la, lb, lc]
    have n1 := h.ha; have n2 := h.hb; have n3 := h.hc
    have n4 := h.hab; have n5 := h.hac; have n6 := h.hbc
    have ex : ∃ i, (![⊥, Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers c, ⊤] :
        Fin 5 → Subgroup G) i = K := by
      by_cases ka : a ∈ K <;> by_cases kb : b ∈ K <;> by_cases kc : c ∈ K
      · exact ⟨4, ext' _ (by simp [ka]) (by simp [kb]) (by simp [kc])⟩
      · exact absurd (k1 ka kb) kc
      · exact absurd (k2 ka kc) kb
      · exact ⟨1, ext' _ (by simp [ka]) (by simp [ma, kb, n2, n4.symm]) (by simp [ma, kc, n3, n5.symm])⟩
      · exact absurd (k3 kb kc) ka
      · exact ⟨2, ext' _ (by simp [mb, ka, n1, n4]) (by simp [kb]) (by simp [mb, kc, n3, n6.symm])⟩
      · exact ⟨3, ext' _ (by simp [mc, ka, n1, n5]) (by simp [mc, kb, n2, n6]) (by simp [kc])⟩
      · exact ⟨0, ext' _ (by simp [ka, n1]) (by simp [kb, n2]) (by simp [kc, n3])⟩
    obtain ⟨i, rfl⟩ := ex
    refine ⟨i, rfl, fun j hj => ?_⟩
    have ea := SetLike.ext_iff.1 hj a
    have eb := SetLike.ext_iff.1 hj b
    have ec := SetLike.ext_iff.1 hj c
    fin_cases i <;> fin_cases j <;>
      simp [ma, mb, mc, n1, n2, n3, n4, n5, n6, n4.symm, n5.symm, n6.symm] at ea eb ec ⊢
  · have o : ∀ x : G, x ≠ 1 → x ^ 2 = 1 → (Subgroup.zpowers x).index = 2 := fun x h1 h2 =>
      index_of_card h.card _ (c := 2) ((Nat.card_zpowers _).trans (orderOf_eq_prime h2 h1)) rfl
        (by norm_num)
    simp only [Fin.forall_fin_succ]
    exact ⟨index_of_card h.card _ (c := 1) (by simp) rfl (by norm_num), o a h.ha h.a2, o b h.hb h.b2,
      o c h.hc h.c2, Subgroup.index_top, fun i => i.elim0⟩

/-- The residues modulo `2` in pairs are an example of the group `{e, a, b, c}`. -/
theorem four_exists : IsFour (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
    (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 1)) := by
  constructor <;> decide

end Classes

/-- Drill `dev.grp.actions.decomposition-into-orbits.pieces/count-the-actions`. Up to the names of the
points there are `5` actions of `S₃` on `5` points, `5` actions of every cyclic group with `6` elements
on `5` points, and `11` actions of every group `{e, a, b, c}` with `a² = b² = c² = e` and `ab = c` on `4`
points. For the first two groups the orbits have `6`, `3`, `2` or `1` points, with one type for each; for
the third there are one type with four points, three with two points and one with one point. The two lists
of sums are the lists in the explanation. In general an action of a finite group corresponds to the
numbers that say how often each type occurs. -/
theorem count_the_actions :
    Nat.card (ActionClass S3 5) = 5 ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 6 → Nat.card (ActionClass G 5) = 5) ∧
    (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c → Nat.card (ActionClass G 4) = 11) ∧
    (∃ H : Fin 4 → Subgroup S3, IsSystem H ∧ ∀ i, (H i).index = ![6, 3, 2, 1] i) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 6 →
      ∃ H : Fin 4 → Subgroup G, IsSystem H ∧ ∀ i, (H i).index = ![6, 3, 2, 1] i) ∧
    (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c →
      ∃ H : Fin 5 → Subgroup G, IsSystem H ∧ ∀ i, (H i).index = ![4, 2, 2, 2, 1] i) ∧
    ({m : Fin 4 → ℕ | ∑ i, m i * ![6, 3, 2, 1] i = 5} =
      {![0, 1, 1, 0], ![0, 1, 0, 2], ![0, 0, 2, 1], ![0, 0, 1, 3], ![0, 0, 0, 5]}) ∧
    ({m : Fin 5 → ℕ | ∑ i, m i * ![4, 2, 2, 2, 1] i = 4} =
      {![1, 0, 0, 0, 0], ![0, 0, 0, 0, 4],
        ![0, 1, 0, 0, 2], ![0, 0, 1, 0, 2], ![0, 0, 0, 1, 2],
        ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0],
        ![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 0]}) ∧
    (∀ (G ι : Type*) [Group G] [Finite G] [Fintype ι] (H : ι → Subgroup G), IsSystem H → ∀ n : ℕ,
      ∃ Φ : ActionClass G n ≃ {m : ι → ℕ // ∑ i, m i * (H i).index = n},
        ∀ (A : MulAction G (Fin n)) (i : ι),
          (Φ (Quotient.mk _ A)).1 i = @orbitsOfType G (Fin n) _ A (H i)) := by
  have five : ({![0, 1, 1, 0], ![0, 1, 0, 2], ![0, 0, 2, 1], ![0, 0, 1, 3], ![0, 0, 0, 5]} :
      Set (Fin 4 → ℕ)).ncard = 5 := by
    rw [show ({![0, 1, 1, 0], ![0, 1, 0, 2], ![0, 0, 2, 1], ![0, 0, 1, 3], ![0, 0, 0, 5]} :
      Set (Fin 4 → ℕ)) = (({![0, 1, 1, 0], ![0, 1, 0, 2], ![0, 0, 2, 1], ![0, 0, 1, 3],
        ![0, 0, 0, 5]} : Finset (Fin 4 → ℕ)) : Set (Fin 4 → ℕ)) by simp, Set.ncard_coe_finset]
    decide
  refine ⟨?_, fun G _ _ hG => ?_, fun G _ a b c h => ?_, s3_system, fun G _ _ hG => c6_system hG,
    fun G _ a b c h => ⟨_, four_system h⟩, sums_five, sums_four,
    fun G ι _ _ _ H hH n => classes_equiv hH n⟩
  · obtain ⟨H, hH, hd⟩ := s3_system
    rw [card_classes hH _ hd, sums_five, five]
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨H, hH, hd⟩ := c6_system hG
    rw [card_classes hH _ hd, sums_five, five]
  · have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card]; decide)
    obtain ⟨hH, hd⟩ := four_system h
    rw [card_classes hH _ hd, sums_four]
    rw [show ({![1, 0, 0, 0, 0], ![0, 0, 0, 0, 4],
        ![0, 1, 0, 0, 2], ![0, 0, 1, 0, 2], ![0, 0, 0, 1, 2],
        ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0],
        ![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 0]} : Set (Fin 5 → ℕ)) =
      (({![1, 0, 0, 0, 0], ![0, 0, 0, 0, 4],
        ![0, 1, 0, 0, 2], ![0, 0, 1, 0, 2], ![0, 0, 0, 1, 2],
        ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0],
        ![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 0]} : Finset (Fin 5 → ℕ)) :
          Set (Fin 5 → ℕ)) by simp, Set.ncard_coe_finset]
    decide

/-- In a group with `15` elements the size of every orbit is `1`, `3`, `5` or `15`. -/
theorem orbit_fifteen {G : Type*} [Group G] (hG : Nat.card G = 15) {X : Type*} [MulAction G X]
    (x : X) : Nat.card (orbit G x) ∈ ({1, 3, 5, 15} : Finset ℕ) := by
  have h : Nat.card (orbit G x) ∣ 15 := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
    exact index_mem hG _
  rw [show ({1, 3, 5, 15} : Finset ℕ) = Nat.divisors 15 by decide]
  exact Nat.mem_divisors.2 ⟨h, by norm_num⟩

/-- A group with `15` elements has a subgroup of index `3` and one of index `5`. -/
theorem index_fifteen {G : Type*} [Group G] (hG : Nat.card G = 15) :
    (∃ H : Subgroup G, H.index = 3) ∧ ∃ H : Subgroup G, H.index = 5 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; norm_num)
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; norm_num)
  exact ⟨⟨_, index_of_card hG _ ((Nat.card_zpowers g).trans hg) rfl (by norm_num)⟩,
    ⟨_, index_of_card hG _ ((Nat.card_zpowers k).trans hk) rfl (by norm_num)⟩⟩

/-- If a group with `15` elements leaves no point of a finite set in its place, then the number of
points is a sum of numbers `3` and `5`. -/
theorem sum_of_free {G : Type*} [Group G] (hG : Nat.card G = 15) (X : Type*) [MulAction G X]
    [Finite X] (h : ¬ ∃ x : X, ∀ g : G, g • x = x) : ∃ a b, Nat.card X = 3 * a + 5 * b := by
  classical
  have : Finite (Orbits G X) := Quotient.finite _
  have := Fintype.ofFinite (Orbits G X)
  have hs := card_points (fun _ : Orbits G X => True)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Finset.filter_true] at hs
  rw [hs]
  refine Finset.sum_induction _ (fun n => ∃ a b, n = 3 * a + 5 * b) ?_ ⟨0, 0, rfl⟩ fun ω _ => ?_
  · rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by ring⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    have hx : Nat.card (orbit G x) ∈ _ := orbit_fifteen hG x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    change ∃ a b, Nat.card (orbit G x) = _
    rcases hx with e | e | e | e
    · refine absurd ⟨x, fun g => ?_⟩ h
      have : Subsingleton (orbit G x) := (Nat.card_eq_one_iff_unique.1 e).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨g • x, g, rfl⟩ : orbit G x) ⟨x, mem_orbit_self x⟩)
    · exact ⟨1, 0, e⟩
    · exact ⟨0, 1, e⟩
    · exact ⟨0, 3, e⟩

/-- For all `a` and `b` a group with `15` elements acts on `3a + 5b` points without leaving a point in
its place. -/
theorem free_of_sum.{u} {G : Type u} [Group G] (hG : Nat.card G = 15) (a b : ℕ) :
    ∃ (X : Type u) (_ : MulAction G X), Finite X ∧ Nat.card X = 3 * a + 5 * b ∧
      ¬ ∃ x : X, ∀ g : G, g • x = x := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨⟨H, hH⟩, K, hK⟩ := index_fifteen hG
  refine ⟨Built ![H, K] ![a, b], inferInstance, inferInstance, ?_, ?_⟩
  · rw [built_card, Fin.sum_univ_two]
    simp [hH, hK, mul_comm]
  · rintro ⟨x, hx⟩
    have h1 : stabilizer G x = ⊤ := (Subgroup.eq_top_iff' _).2 hx
    have h2 := (built_stab ![H, K] ![a, b] x).index
    rw [h1, Subgroup.index_top] at h2
    revert h2
    generalize x.1.1 = i
    fin_cases i <;> simp [hH, hK]

/-- Drill `dev.grp.actions.decomposition-into-orbits.pieces/someone-must-stay`. When a group with `15`
elements acts on `4` or on `7` points, some point is left in its place by the whole group (options 1 and
2). Every group with `15` elements acts on `6`, on `8` and on `11` points without such a point (options
0, 3 and 4). In general there is such an action on `n` points exactly when `n` is a sum of numbers `3`
and `5`. The size of an orbit is `1`, `3`, `5` or `15`, and there are subgroups of index `3` and `5`. A
group with `15` elements exists. -/
theorem someone_must_stay.{u, v} :
    (∀ (G : Type u) [Group G], Nat.card G = 15 → ∀ (X : Type v) [MulAction G X],
      Nat.card X = 4 ∨ Nat.card X = 7 → ∃ x : X, ∀ g : G, g • x = x) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 15 → ∀ n ∈ ({6, 8, 11} : Finset ℕ),
      ∃ (X : Type u) (_ : MulAction G X), Nat.card X = n ∧ ¬ ∃ x : X, ∀ g : G, g • x = x) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 15 → ∀ n : ℕ,
      (∃ (X : Type u) (_ : MulAction G X), Finite X ∧ Nat.card X = n ∧
        ¬ ∃ x : X, ∀ g : G, g • x = x) ↔ ∃ a b, n = 3 * a + 5 * b) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 15 → ∀ (X : Type v) [MulAction G X] (x : X),
      Nat.card (orbit G x) ∈ ({1, 3, 5, 15} : Finset ℕ)) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 15 →
      (∃ H : Subgroup G, H.index = 3) ∧ ∃ H : Subgroup G, H.index = 5) ∧
    Nat.card (Multiplicative (ZMod 15)) = 15 := by
  refine ⟨fun G _ hG X _ hX => ?_, fun G _ hG n hn => ?_, fun G _ hG n => ⟨?_, ?_⟩,
    fun G _ hG X _ x => orbit_fifteen hG x, fun G _ hG => index_fifteen hG, by simp⟩
  · by_contra h
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨a, b, e⟩ := sum_of_free hG X h
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have key : ∀ a b, ∃ (X : Type u) (_ : MulAction G X), Nat.card X = 3 * a + 5 * b ∧
        ¬ ∃ x : X, ∀ g : G, g • x = x := fun a b =>
      let ⟨X, A, _, h⟩ := free_of_sum hG a b
      ⟨X, A, h⟩
    rcases hn with rfl | rfl | rfl
    exacts [key 2 0, key 1 1, key 2 1]
  · rintro ⟨X, _, _, rfl, h⟩
    exact sum_of_free hG X h
  · rintro ⟨a, b, rfl⟩
    exact free_of_sum hG a b

/-! ### Read a permutation -/

section Cycles

variable {X : Type*}

/-- The number of cycles of length `m` of the permutation `σ`: its orbits with `m` points. A point that
stays is a cycle of length `1`. -/
noncomputable def cycles (σ : Equiv.Perm X) (m : ℕ) : ℕ := orbitsOfSize (Subgroup.zpowers σ) X m

/-- The length of the cycle of `σ` in which `x` lies. -/
noncomputable def cycleLength (σ : Equiv.Perm X) (x : X) : ℕ :=
  Nat.card {y : X // ∃ k : ℤ, (σ ^ k) x = y}

/-- The number of points that `σ` leaves in their places. -/
noncomputable def stays (σ : Equiv.Perm X) : ℕ := Nat.card {x : X // σ x = x}

theorem gen (σ : Equiv.Perm X) : ∀ x : Subgroup.zpowers σ,
    x ∈ Subgroup.zpowers (⟨σ, Subgroup.mem_zpowers σ⟩ : Subgroup.zpowers σ) := by
  rintro ⟨_, k, rfl⟩
  exact ⟨k, Subtype.ext (by simp)⟩

theorem cycleLength_eq (σ : Equiv.Perm X) (x : X) :
    Nat.card (orb (Subgroup.zpowers σ) x).orbit = cycleLength σ x := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  constructor
  · rintro ⟨⟨_, k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨⟨_, k, rfl⟩, rfl⟩

/-- A power leaves a point in its place exactly when the length of its cycle divides the exponent. -/
theorem pow_stays_iff [Finite X] (σ : Equiv.Perm X) (x : X) (k : ℕ) :
    (σ ^ k) x = x ↔ cycleLength σ x ∣ k := by
  have h := pow_fixes_iff _ (gen σ) x (k : ℤ)
  rw [Int.natCast_dvd_natCast, cycleLength_eq, zpow_natCast] at h
  exact h

theorem stays_pow [Finite X] (σ : Equiv.Perm X) (k : ℕ) (hk : k ≠ 0) :
    stays (σ ^ k) = ∑ m ∈ k.divisors, m * cycles σ m :=
  fixed_pow _ (gen σ) k hk

theorem stays_le [Finite X] (σ : Equiv.Perm X) : stays σ ≤ Nat.card X := Finite.card_subtype_le _

theorem divisors_values : Nat.divisors 1 = {1} ∧ Nat.divisors 2 = {1, 2} ∧ Nat.divisors 3 = {1, 3} ∧
    Nat.divisors 4 = {1, 2, 4} ∧ Nat.divisors 6 = {1, 2, 3, 6} ∧
    Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide

/-- The points left by the first powers, from the numbers of cycles. -/
theorem stays_values [Finite X] (σ : Equiv.Perm X) :
    stays σ = cycles σ 1 ∧ stays (σ ^ 2) = cycles σ 1 + 2 * cycles σ 2 ∧
    stays (σ ^ 3) = cycles σ 1 + 3 * cycles σ 3 ∧
    stays (σ ^ 4) = cycles σ 1 + 2 * cycles σ 2 + 4 * cycles σ 4 ∧
    stays (σ ^ 6) = cycles σ 1 + 2 * cycles σ 2 + 3 * cycles σ 3 + 6 * cycles σ 6 ∧
    stays (σ ^ 12) = cycles σ 1 + 2 * cycles σ 2 + 3 * cycles σ 3 + 4 * cycles σ 4 + 6 * cycles σ 6 +
      12 * cycles σ 12 := by
  obtain ⟨d1, d2, d3, d4, d6, d12⟩ := divisors_values
  have h1 := stays_pow σ 1 one_ne_zero
  rw [pow_one, d1] at h1
  rw [h1, stays_pow σ 2 (by decide), stays_pow σ 3 (by decide), stays_pow σ 4 (by decide),
    stays_pow σ 6 (by decide), stays_pow σ 12 (by decide), d2, d3, d4, d6, d12]
  simp [add_assoc]

/-- Drill `dev.grp.actions.decomposition-into-orbits.pieces/points-left-by-powers`. If a permutation `σ`
of nine points has one cycle of length `4`, two of length `2` and one of length `1`, then `σ`, `σ²`, `σ³`
and `σ⁴` leave `1`, `5`, `1` and `9` points in their places. For every permutation of a finite set, `σᵏ`
leaves a point in its place exactly when the length of its cycle divides `k`. Such a permutation of nine
points exists. -/
theorem points_left_by_powers :
    (∀ (X : Type*) (σ : Equiv.Perm X), Nat.card X = 9 →
      cycles σ 4 = 1 → cycles σ 2 = 2 → cycles σ 1 = 1 →
      stays σ = 1 ∧ stays (σ ^ 2) = 5 ∧ stays (σ ^ 3) = 1 ∧ stays (σ ^ 4) = 9) ∧
    (∀ (X : Type*) [Finite X] (σ : Equiv.Perm X) (x : X) (k : ℕ),
      (σ ^ k) x = x ↔ cycleLength σ x ∣ k) ∧
    ∃ σ : Equiv.Perm (Fin 9), cycles σ 4 = 1 ∧ cycles σ 2 = 2 ∧ cycles σ 1 = 1 := by
  refine ⟨fun X σ hX h4 h2 h1 => ?_, fun X _ σ x k => pow_stays_iff σ x k,
    c[0, 1, 2, 3] * c[4, 5] * c[6, 7], ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨e1, e2, e3, e4, -, e12⟩ := stays_values σ
    have := stays_le (σ ^ 12)
    omega
  · obtain ⟨e1, e2, -, e4, -⟩ := stays_values (c[0, 1, 2, 3] * c[4, 5] * c[6, 7] : Equiv.Perm (Fin 9))
    rw [stays, Nat.card_eq_fintype_card] at e1 e2 e4
    rw [show Fintype.card _ = 1 by decide] at e1
    rw [show Fintype.card _ = 5 by decide] at e2
    rw [show Fintype.card _ = 9 by decide] at e4
    omega

/-- In a cyclic group two actions on finite sets with equally many orbits of each size are isomorphic. -/
theorem cyclic_iso_of_sizes {G X Y : Type*} [Group G] [IsCyclic G] [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] (h : ∀ m, orbitsOfSize G X m = orbitsOfSize G Y m) : Iso G X Y := by
  refine iso_of_labels (fun ω => Nat.card ω.orbit) (fun ω => Nat.card ω.orbit) h fun x y e => ?_
  replace e : Nat.card (orb G x).orbit = Nat.card (orb G y).orbit := e
  have h0 : (stabilizer G x).index ≠ 0 := by
    rw [index_stabilizer]
    exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨x, mem_orbit_self x⟩).ne'
  rw [card_orb, card_orb] at e
  exact cyclic_eq _ _ h0 e ▸ Conj.refl _

theorem no_empty_orbit (G X : Type*) [Group G] [MulAction G X] [Finite X] : orbitsOfSize G X 0 = 0 := by
  have : IsEmpty {ω : Orbits G X // Nat.card ω.orbit = 0} := by
    refine ⟨fun ⟨ω, h⟩ => ?_⟩
    obtain ⟨x, hx⟩ := ω.nonempty_orbit
    have : Nonempty ω.orbit := ⟨⟨x, hx⟩⟩
    exact Nat.card_pos.ne' h
  exact Nat.card_of_isEmpty

/-- For a cyclic group the numbers of points left in place by the single elements determine an action on
a finite set. -/
theorem cyclic_iso_of_fixed {G X Y : Type*} [Group G] [IsCyclic G] [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] (h : ∀ g : G, fixed X g = fixed Y g) : Iso G X Y := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine cyclic_iso_of_sizes fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [no_empty_orbit, no_empty_orbit]
    · have := h (g ^ m)
      rw [fixed_pow g hg m hm.ne', fixed_pow g hg m hm.ne',
        ← Nat.cons_self_properDivisors hm.ne', Finset.sum_cons, Finset.sum_cons,
        Finset.sum_congr rfl fun d hd => by rw [ih d (Nat.mem_properDivisors.1 hd).2]] at this
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel this)

/-- Drill `dev.grp.actions.decomposition-into-orbits.pieces/cycles-from-counts`. If `σ` is a permutation
of `12` points with `σ⁶ = e`, and `σ`, `σ²` and `σ³` leave `1`, `3` and `4` points in their places, then
`σ` has one cycle of each of the lengths `1`, `2`, `3` and `6`, and the length of every cycle divides
`6`. Such a permutation exists. For every cyclic group, finite or not, two actions on finite sets in
which each element leaves equally many points in their places are isomorphic. -/
theorem cycles_from_counts :
    (∀ (X : Type*) (σ : Equiv.Perm X), Nat.card X = 12 → σ ^ 6 = 1 →
      stays σ = 1 → stays (σ ^ 2) = 3 → stays (σ ^ 3) = 4 →
      cycles σ 1 = 1 ∧ cycles σ 2 = 1 ∧ cycles σ 3 = 1 ∧ cycles σ 6 = 1 ∧
      ∀ x, cycleLength σ x ∣ 6) ∧
    (∃ σ : Equiv.Perm (Fin 12), σ ^ 6 = 1 ∧ stays σ = 1 ∧ stays (σ ^ 2) = 3 ∧ stays (σ ^ 3) = 4) ∧
    (∀ (G X Y : Type*) [Group G] [IsCyclic G] [MulAction G X] [MulAction G Y] [Finite X] [Finite Y],
      (∀ g : G, fixed X g = fixed Y g) → Iso G X Y) := by
  refine ⟨fun X σ hX h6 s1 s2 s3 => ?_, ⟨c[1, 2] * c[3, 4, 5] * c[6, 7, 8, 9, 10, 11], ?_, ?_, ?_, ?_⟩,
    fun G X Y _ _ _ _ _ _ h => cyclic_iso_of_fixed h⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨e1, e2, e3, -, e6, -⟩ := stays_values σ
    have s6 : stays (σ ^ 6) = 12 := by
      rw [h6, ← hX]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)
    refine ⟨by omega, by omega, by omega, by omega, fun x => (pow_stays_iff σ x 6).1 (by rw [h6]; rfl)⟩
  · refine Equiv.ext ?_
    set_option maxRecDepth 4000 in decide
  all_goals
    rw [stays, Nat.card_eq_fintype_card]
    decide

end Cycles

/-! ### Are the sizes enough? -/

/-- Two actions of `G` on finite sets are the same, up to the names of the points, as soon as they have
equally many orbits of each size. -/
def SizesDecide.{u, v} (G : Type u) [Group G] : Prop :=
  ∀ (X Y : Type v) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y],
    (∀ m, orbitsOfSize G X m = orbitsOfSize G Y m) → Iso G X Y

theorem sizesDecide_of.{u, v} {G : Type u} [Group G]
    (h : ∀ H K : Subgroup G, H.index ≠ 0 → H.index = K.index → Conj H K) : SizesDecide.{u, v} G := by
  intro X Y _ _ _ _ hm
  refine iso_of_labels (fun ω => Nat.card ω.orbit) (fun ω => Nat.card ω.orbit) hm fun x y e => ?_
  replace e : Nat.card (orb G x).orbit = Nat.card (orb G y).orbit := e
  rw [card_orb, card_orb] at e
  refine h _ _ ?_ e
  rw [index_stabilizer]
  exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨x, mem_orbit_self x⟩).ne'

/-- The sizes decide exactly when any two subgroups of the same finite index are conjugate. -/
theorem sizesDecide_iff.{u} (G : Type u) [Group G] : SizesDecide.{u, u} G ↔
    ∀ H K : Subgroup G, H.index ≠ 0 → H.index = K.index → Conj H K := by
  refine ⟨fun h H K h0 e => ?_, sizesDecide_of⟩
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h0
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero fun h => h0 (e.trans h)
  have one : ∀ (L : Subgroup G) (ω : Orbits G (G ⧸ L)), ω = orb G ((1 : G) : G ⧸ L) := by
    intro L ω
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    exact orb_eq.2 (exists_smul_eq G _ _)
  have sz : ∀ (L : Subgroup G) (ω : Orbits G (G ⧸ L)), Nat.card ω.orbit = L.index := by
    intro L ω
    rw [one L ω, card_orb, stabilizer_quotient]
  let E : Orbits G (G ⧸ H) ≃ Orbits G (G ⧸ K) :=
    ⟨fun _ => orb G ((1 : G) : G ⧸ K), fun _ => orb G ((1 : G) : G ⧸ H), fun _ => (one H _).symm,
      fun _ => (one K _).symm⟩
  have iso := h (G ⧸ H) (G ⧸ K) fun m =>
    Nat.card_congr (E.subtypeEquiv fun ω => by rw [sz, sz, e])
  obtain ⟨f, -, -, hs⟩ := match_of_iso iso
  have h1 := hs ((1 : G) : G ⧸ H)
  rw [stabilizer_quotient] at h1
  have h2 : Conj K (stabilizer G (f ((1 : G) : G ⧸ H))) := by
    have := conj_of_orb (G := G) (x := f ((1 : G) : G ⧸ H)) (y := ((1 : G) : G ⧸ K)) (one K _)
    rwa [stabilizer_quotient] at this
  rw [h1] at h2
  exact h2.symm

/-- The pairs of residues modulo `3`. -/
abbrev Pairs3 := Multiplicative (ZMod 3 × ZMod 3)

/-- The pair `(x, y)`, as an element of the group. -/
abbrev pair (x y : ZMod 3) : Pairs3 := Multiplicative.ofAdd (x, y)

theorem pairs_card : Nat.card Pairs3 = 9 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem pairs_cube : ∀ p : Pairs3, p ^ 3 = 1 := by decide

theorem pairs_mem (p : Pairs3) (x : Pairs3) :
    x ∈ Subgroup.zpowers p ↔ x = 1 ∨ x = p ∨ x = p ^ 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    have h3 : p ^ (3 : ℤ) = 1 := by exact_mod_cast pairs_cube p
    have e : p ^ k = p ^ (k % 3) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 3, zpow_add, zpow_mul, h3, one_zpow, one_mul]
    change p ^ k = 1 ∨ p ^ k = p ∨ p ^ k = p ^ 2
    rw [e]
    have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h with h | h | h <;> rw [h]
    exacts [Or.inl (zpow_zero p), Or.inr (Or.inl (zpow_one p)), Or.inr (Or.inr (by norm_cast))]
  · rintro (rfl | rfl | rfl)
    exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2]

theorem pairs_order (p : Pairs3) (hp : p ≠ 1) : Nat.card (Subgroup.zpowers p) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact (Nat.card_zpowers p).trans (orderOf_eq_prime (pairs_cube p) hp)

/-- The pairs of residues modulo `3` have exactly four subgroups of order `3`, those generated by
`(1, 0)`, `(0, 1)`, `(1, 1)` and `(1, 2)`. -/
theorem pairs_subgroups : {H : Subgroup Pairs3 | Nat.card H = 3} =
      {Subgroup.zpowers (pair 1 0), Subgroup.zpowers (pair 0 1), Subgroup.zpowers (pair 1 1),
        Subgroup.zpowers (pair 1 2)} ∧
    {H : Subgroup Pairs3 | Nat.card H = 3}.ncard = 4 := by
  have eq : {H : Subgroup Pairs3 | Nat.card H = 3} =
      {Subgroup.zpowers (pair 1 0), Subgroup.zpowers (pair 0 1), Subgroup.zpowers (pair 1 1),
        Subgroup.zpowers (pair 1 2)} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hH
      have hb : H ≠ ⊥ := by rintro rfl; simp at hH
      obtain ⟨p, h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hb
      have h1' : (p : Pairs3) ≠ 1 := by simpa using h1
      have e : Subgroup.zpowers (p : Pairs3) = H :=
        Subgroup.eq_of_le_of_card_ge (by simp) (by rw [hH, pairs_order _ h1'])
      have key : ∀ p : Pairs3, p ≠ 1 → ∃ q ∈ ({pair 1 0, pair 0 1, pair 1 1, pair 1 2} :
          Finset Pairs3), p = q ∨ p = q ^ 2 := by decide
      obtain ⟨q, hq, hpq⟩ := key p h1'
      have hq1 : q ≠ 1 := (by decide : ∀ q ∈ ({pair 1 0, pair 0 1, pair 1 1, pair 1 2} :
          Finset Pairs3), q ≠ 1) q hq
      have e' : H = Subgroup.zpowers q := by
        rw [← e]
        refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [pairs_order _ h1', pairs_order _ hq1])
        rw [Subgroup.zpowers_le, pairs_mem]
        exact Or.inr hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [e']
    · rintro (rfl | rfl | rfl | rfl) <;> exact pairs_order _ (by decide)
  refine ⟨eq, ?_⟩
  have ne : ∀ p q : Pairs3, ¬ (p = 1 ∨ p = q ∨ p = q ^ 2) →
      Subgroup.zpowers p ≠ Subgroup.zpowers q := fun p q h e =>
    h ((pairs_mem q p).1 (e ▸ Subgroup.mem_zpowers p))
  classical
  rw [eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · exact ne _ _ (by decide)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne _ _ (by decide), ne _ _ (by decide)⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide)⟩

/-- Drill `dev.grp.actions.decomposition-into-orbits.pieces/when-sizes-are-enough`. The sizes of the
orbits decide an action on a finite set for the residues modulo `12`, for `S₃` and for the residues modulo
`7` (options 0, 2 and 3). They do not for `{e, a, b, c}` (option 1), as `{e, a}` and `{e, b}` show, nor
for the pairs of residues modulo `3` (option 4), as the subgroups generated by `(1, 0)` and by `(0, 1)`
show. In general they decide exactly when any two subgroups of the same finite index are conjugate; this
holds in every cyclic group, where such subgroups are equal, and in `S₃`. In a commutative group conjugate
subgroups are equal. The pairs have four subgroups of order `3`. -/
theorem when_sizes_are_enough.{u, v} :
    SizesDecide.{0, v} (Multiplicative (ZMod 12)) ∧
    (∀ (G : Type u) [Group G] (a b c : G), IsFour a b c → ¬ SizesDecide.{u, u} G) ∧
    SizesDecide.{0, v} S3 ∧
    SizesDecide.{0, v} (Multiplicative (ZMod 7)) ∧
    ¬ SizesDecide.{0, 0} Pairs3 ∧
    (∀ (G : Type u) [Group G], SizesDecide.{u, u} G ↔
      ∀ H K : Subgroup G, H.index ≠ 0 → H.index = K.index → Conj H K) ∧
    (∀ (G : Type u) [Group G] [IsCyclic G] (H K : Subgroup G),
      H.index ≠ 0 → H.index = K.index → H = K) ∧
    (∀ H K : Subgroup S3, H.index = K.index → Conj H K) ∧
    (∀ (G : Type u) [Group G], (∀ a b : G, a * b = b * a) →
      ∀ H K : Subgroup G, Conj H K ↔ H = K) ∧
    (∀ (G : Type u) [Group G] (a b c : G), IsFour a b c →
      (Subgroup.zpowers a).index = (Subgroup.zpowers b).index ∧
      ¬ Conj (Subgroup.zpowers a) (Subgroup.zpowers b)) ∧
    ((Subgroup.zpowers (pair 1 0)).index = (Subgroup.zpowers (pair 0 1)).index ∧
      ¬ Conj (Subgroup.zpowers (pair 1 0)) (Subgroup.zpowers (pair 0 1))) ∧
    {H : Subgroup Pairs3 | Nat.card H = 3}.ncard = 4 := by
  have cyc : ∀ (G : Type) [Group G] [IsCyclic G], SizesDecide.{0, v} G := fun G _ _ =>
    sizesDecide_of fun H K h0 h => cyclic_eq H K h0 h ▸ Conj.refl _
  have four : ∀ (G : Type u) [Group G] (a b c : G), IsFour a b c →
      (Subgroup.zpowers a).index = 2 ∧ (Subgroup.zpowers b).index = 2 ∧
      ¬ Conj (Subgroup.zpowers a) (Subgroup.zpowers b) := by
    intro G _ a b c h
    obtain ⟨h1, h2⟩ := four_system h
    refine ⟨h2 1, h2 2, fun hc => ?_⟩
    have := (h1 (Subgroup.zpowers b)).unique (y₁ := 1) (y₂ := 2) hc (Conj.refl _)
    exact absurd this (by decide)
  have p3 : ∀ p : Pairs3, p ≠ 1 → (Subgroup.zpowers p).index = 3 := fun p hp =>
    index_of_card pairs_card _ (pairs_order p hp) rfl (by norm_num)
  have pn : ¬ Conj (Subgroup.zpowers (pair 1 0)) (Subgroup.zpowers (pair 0 1)) := by
    rw [conj_iff_eq (fun a b => mul_comm a b)]
    intro e
    have := (pairs_mem (pair 0 1) (pair 1 0)).1 (e ▸ Subgroup.mem_zpowers _)
    revert this; decide
  refine ⟨cyc _, fun G _ a b c h hs => ?_, sizesDecide_of fun H K _ => s3_conj H K, cyc _, fun hs => ?_,
    fun G _ => sizesDecide_iff G, fun G _ _ H K => cyclic_eq H K, s3_conj,
    fun G _ hG H K => conj_iff_eq hG H K, fun G _ a b c h => ?_, ⟨?_, pn⟩, pairs_subgroups.2⟩
  · obtain ⟨ha, hb, hn⟩ := four G a b c h
    exact hn ((sizesDecide_iff G).1 hs _ _ (by rw [ha]; decide) (ha.trans hb.symm))
  · exact pn ((sizesDecide_iff Pairs3).1 hs _ _ (by rw [p3 _ (by decide)]; decide)
      ((p3 _ (by decide)).trans (p3 _ (by decide)).symm))
  · obtain ⟨ha, hb, hn⟩ := four G a b c h
    exact ⟨ha.trans hb.symm, hn⟩
  · exact (p3 _ (by decide)).trans (p3 _ (by decide)).symm

/-! ### One by one, or all together? -/

/-- Drill `dev.grp.actions.decomposition-into-orbits.pieces/each-leaves-one`. It is not true that a group
generated by `a` and `b`, each of which leaves exactly one point of a finite set in its place, always
leaves a point in its place. In `S₃` the element `(1 2)` leaves only `3` in its place and `(1 3)` only
`2`; together they generate `S₃`, which can carry any number to any other, so that no number is left in
its place by all of `S₃`. In every action, a point that `a` and `b` both leave in its place is left in its
place by the whole group that they generate. -/
theorem each_leaves_one :
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Finite X] (a b : G), Subgroup.closure {a, b} = ⊤ →
      (∃! x : X, a • x = x) → (∃! x : X, b • x = x) → ∃ x : X, ∀ g : G, g • x = x) ∧
    ((∀ x : Fin 3, (Equiv.swap 0 1 : S3) • x = x ↔ x = 2) ∧
      (∀ x : Fin 3, (Equiv.swap 0 2 : S3) • x = x ↔ x = 1) ∧
      Subgroup.closure {(Equiv.swap 0 1 : S3), Equiv.swap 0 2} = ⊤ ∧
      (∀ x y : Fin 3, ∃ g : S3, g • x = y) ∧ ¬ ∃ x : Fin 3, ∀ g : S3, g • x = x) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (a b : G), Subgroup.closure {a, b} = ⊤ →
      ∀ x : X, a • x = x → b • x = x → ∀ g : G, g • x = x) := by
  have h1 : ∀ x : Fin 3, (Equiv.swap 0 1 : S3) • x = x ↔ x = 2 := by decide
  have h2 : ∀ x : Fin 3, (Equiv.swap 0 2 : S3) • x = x ↔ x = 1 := by decide
  have h3 : Subgroup.closure {(Equiv.swap 0 1 : S3), Equiv.swap 0 2} = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    have ma : (Equiv.swap 0 1 : S3) ∈ Subgroup.closure {(Equiv.swap 0 1 : S3), Equiv.swap 0 2} :=
      Subgroup.subset_closure (by simp)
    have mb : (Equiv.swap 0 2 : S3) ∈ Subgroup.closure {(Equiv.swap 0 1 : S3), Equiv.swap 0 2} :=
      Subgroup.subset_closure (by simp)
    have all : ∀ g : S3, g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 ∨
        g = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ g = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
        g = Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
    rcases all g with h | h | h | h | h | h <;> rw [h]
    exacts [one_mem _, ma, mb, mul_mem ma mb, mul_mem mb ma, mul_mem (mul_mem ma mb) ma]
  have h5 : ¬ ∃ x : Fin 3, ∀ g : S3, g • x = x := by decide
  refine ⟨fun h => h5 (h S3 (Fin 3) _ _ h3 ⟨2, (h1 2).2 rfl, fun y => (h1 y).1⟩
    ⟨1, (h2 1).2 rfl, fun y => (h2 y).1⟩), ⟨h1, h2, h3, by decide, h5⟩,
    fun G X _ _ a b hab x ha hb g => ?_⟩
  have : Subgroup.closure {a, b} ≤ stabilizer G x := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    exacts [ha, hb]
  exact this (hab ▸ Subgroup.mem_top g)

end Arche.Drills.Items.PiecesOfActions
