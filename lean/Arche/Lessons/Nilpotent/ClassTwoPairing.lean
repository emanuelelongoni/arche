import Arche.Lessons.Nilpotent.ClassTwoIdentities

/-! # The commutator pairing of a group of class at most two -/

namespace Arche.Lessons.Nilpotent.ClassTwoPairing

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- `β(xZ, yZ) = [x, y]`, computed on chosen representatives; `pairing_mk` shows that the choice
does not matter. -/
noncomputable def pairing (G : Type*) [Group G] (a b : G ⧸ center G) : commutator G :=
  ⟨⁅a.out, b.out⁆, ClassTwoIdentities.commutator_mem_derived _ _⟩

theorem commutator_central_right (x z : G) (hz : z ∈ center G) : ⁅x, z⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hz x)

theorem commutator_central_left (z y : G) (hz : z ∈ center G) : ⁅z, y⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hz y).symm

section

variable (left : ∀ x y z : G, ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆)
  (right : ∀ x y z : G, ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆)
include left right

/-- Part 1: the commutator depends only on the cosets of the centre. -/
theorem commutator_mul_central (x y z z' : G) (hz : z ∈ center G) (hz' : z' ∈ center G) :
    ⁅x * z, y * z'⁆ = ⁅x, y⁆ := by
  rw [left, right, right, commutator_central_right x z' hz', commutator_central_left z y hz,
    commutator_central_left z z' hz, mul_one, mul_one, mul_one]

theorem pairing_mk (x y : G) : (pairing G x y : G) = ⁅x, y⁆ := by
  have hx := QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : G ⧸ center G)).symm
  have hy := QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : G ⧸ center G)).symm
  have := commutator_mul_central left right x y _ _ hx hy
  rwa [mul_inv_cancel_left, mul_inv_cancel_left] at this

/-- Part 4: representatives of a generating set of `G/Z` pair to a generating set of `G'`. -/
theorem derived_eq_closure {ι : Type*} [LinearOrder ι] (x : ι → G)
    (hx : closure (Set.range fun i => (x i : G ⧸ center G)) = ⊤) :
    commutator G = closure {g | ∃ i j, i < j ∧ ⁅x i, x j⁆ = g} := by
  set K := closure {g | ∃ i j, i < j ∧ ⁅x i, x j⁆ = g} with hK
  -- the pairs `(i, j)` in any order
  have pairs (i j : ι) : ⁅x i, x j⁆ ∈ K := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact subset_closure ⟨i, j, h, rfl⟩
    · rw [commutatorElement_self]; exact K.one_mem
    · rw [← commutatorElement_inv]; exact K.inv_mem (subset_closure ⟨j, i, h, rfl⟩)
  have inv_left (a b : G) : ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← left, inv_mul_cancel, commutatorElement_one_left])
  have inv_right (a b : G) : ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← right, inv_mul_cancel, commutatorElement_one_right])
  -- expand in the first variable, then in the second
  have expand_left (j : ι) (u : G) (hu : u ∈ closure (Set.range x)) : ⁅u, x j⁆ ∈ K := by
    induction hu using closure_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; exact pairs i j
    | one => rw [commutatorElement_one_left]; exact K.one_mem
    | mul a b _ _ ha hb => rw [left]; exact K.mul_mem ha hb
    | inv a _ ha => rw [inv_left]; exact K.inv_mem ha
  have expand (u v : G) (hu : u ∈ closure (Set.range x)) (hv : v ∈ closure (Set.range x)) :
      ⁅u, v⁆ ∈ K := by
    induction hv using closure_induction with
    | mem v hv => obtain ⟨j, rfl⟩ := hv; exact expand_left j u hu
    | one => rw [commutatorElement_one_right]; exact K.one_mem
    | mul a b _ _ ha hb => rw [right]; exact K.mul_mem ha hb
    | inv a _ ha => rw [inv_right]; exact K.inv_mem ha
  -- every `g` is `u z` with `z` central and `u` a product of the `x i` and their inverses
  have split (g : G) : ∃ u ∈ closure (Set.range x), ∃ z ∈ center G, g = u * z := by
    have hmap : (closure (Set.range x)).map (QuotientGroup.mk' (center G)) = ⊤ := by
      rw [MonoidHom.map_closure, ← hx, ← Set.range_comp]; rfl
    have hg : (g : G ⧸ center G) ∈ (closure (Set.range x)).map (QuotientGroup.mk' (center G)) := by
      rw [hmap]; trivial
    obtain ⟨u, hu, hug⟩ := hg
    exact ⟨u, hu, u⁻¹ * g, QuotientGroup.eq.1 hug, by group⟩
  apply le_antisymm
  · rw [commutator_eq_closure, closure_le]
    rintro _ ⟨g, h, rfl⟩
    obtain ⟨u, hu, z, hz, rfl⟩ := split g
    obtain ⟨v, hv, z', hz', rfl⟩ := split h
    rw [commutator_mul_central left right u v z z' hz hz']
    exact expand u v hu hv
  · rw [hK, closure_le]
    rintro _ ⟨i, j, _, rfl⟩
    exact ClassTwoIdentities.commutator_mem_derived _ _

end

/-- Part 5 for one exponent. -/
theorem powers_central_iff (hZ : commutator G ≤ center G)
    (power : ∀ (x y : G) (n : ℕ), ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n) (n : ℕ) :
    (∀ x : G, x ^ n ∈ center G) ↔ ∀ g ∈ commutator G, g ^ n = 1 := by
  constructor
  · intro h g hg
    rw [commutator_eq_closure] at hg
    induction hg using closure_induction with
    | mem g hg =>
      obtain ⟨x, y, rfl⟩ := hg
      rw [← power, commutator_central_left _ _ (h x)]
    | one => exact one_pow n
    | mul a b ha _ iha ihb =>
      have hab : Commute a b :=
        (mem_center_iff.1 (hZ (by rwa [commutator_eq_closure])) b).symm
      rw [hab.mul_pow, iha, ihb, one_mul]
    | inv a _ iha => rw [inv_pow, iha, inv_one]
  · intro h x
    refine mem_center_iff.2 fun y => ?_
    refine (commutatorElement_eq_one_iff_mul_comm.1 ?_).symm
    rw [power, h _ (ClassTwoIdentities.commutator_mem_derived x y)]

/-- Certifies `grp.nilpotent.class-two-commutator-pairing.proof-read-off-the-identities`. -/
theorem commutator_pairing [Group.IsNilpotent G] (h : Group.nilpotencyClass G ≤ 2) :
    -- 1. the rule is a well-defined map
    ∃ β : G ⧸ center G → G ⧸ center G → commutator G,
      (∀ x y : G, (β x y : G) = ⁅x, y⁆) ∧
      -- 2. both groups are abelian, the map is multiplicative in each variable and alternating
      ((∀ a b : G ⧸ center G, a * b = b * a) ∧ (∀ a b : commutator G, a * b = b * a) ∧
        (∀ a a' b, β (a * a') b = β a b * β a' b) ∧ (∀ a b b', β a (b * b') = β a b * β a b') ∧
        ∀ a, β a a = 1) ∧
      -- 3. the radical is trivial
      {a | ∀ b, β a b = 1} = {1} ∧
      -- 4. generators
      (closure {c | ∃ a b, β a b = c} = ⊤ ∧
        ∀ (ι : Type*) [LinearOrder ι] (x : ι → G),
          closure (Set.range fun i => (x i : G ⧸ center G)) = ⊤ →
            commutator G = closure {g | ∃ i j, i < j ∧ ⁅x i, x j⁆ = g}) ∧
      -- 5. exponents
      ((∀ n : ℕ, 1 ≤ n →
          ((∀ x : G, x ^ n ∈ center G) ↔ ∀ g ∈ commutator G, g ^ n = 1)) ∧
        (Monoid.ExponentExists (G ⧸ center G) ↔ Monoid.ExponentExists (commutator G)) ∧
        Monoid.exponent (G ⧸ center G) = Monoid.exponent (commutator G)) := by
  have hZ := ClassTwoIdentities.derived_le_center h
  obtain ⟨one, two, -, -, -⟩ := ClassTwoIdentities.identities_by_moving_one_factor h
  have left (x y z : G) := (one x y z).1
  have right (x y z : G) := (one x y z).2
  have mk := pairing_mk left right
  have power (x y : G) (n : ℕ) : ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by simpa using (two x y n).1
  have five := powers_central_iff hZ power
  have exps (n : ℕ) :
      (∀ a : G ⧸ center G, a ^ n = 1) ↔ ∀ c : commutator G, c ^ n = 1 := by
    constructor
    · intro H c
      refine Subtype.ext ((five n).1 (fun x => ?_) c c.2)
      exact (QuotientGroup.eq_one_iff _).1 (H x)
    · intro H a
      induction a using QuotientGroup.induction_on with | H x =>
      exact (QuotientGroup.eq_one_iff _).2
        ((five n).2 (fun g hg => congrArg Subtype.val (H ⟨g, hg⟩)) x)
  refine ⟨pairing G, mk, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, fun n _ => five n, ?_, ?_⟩
  · intro a b
    induction a using QuotientGroup.induction_on with | H x =>
    induction b using QuotientGroup.induction_on with | H y =>
    refine QuotientGroup.eq.2 (hZ ?_)
    have : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by rw [commutatorElement_def]; group
    rw [this]
    exact ClassTwoIdentities.commutator_mem_derived _ _
  · exact fun a b => Subtype.ext (mem_center_iff.1 (hZ b.2) a)
  · intro a a' b
    induction a using QuotientGroup.induction_on with | H x =>
    induction a' using QuotientGroup.induction_on with | H x' =>
    induction b using QuotientGroup.induction_on with | H y =>
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, mk, mk, ← QuotientGroup.mk_mul, mk, left]
  · intro a b b'
    induction a using QuotientGroup.induction_on with | H x =>
    induction b using QuotientGroup.induction_on with | H y =>
    induction b' using QuotientGroup.induction_on with | H y' =>
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, mk, mk, ← QuotientGroup.mk_mul, mk, right]
  · intro a
    induction a using QuotientGroup.induction_on with | H x =>
    exact Subtype.ext ((mk x x).trans (commutatorElement_self x))
  · ext a
    induction a using QuotientGroup.induction_on with | H x =>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [QuotientGroup.eq_one_iff, mem_center_iff]
    constructor
    · intro H y
      refine (commutatorElement_eq_one_iff_mul_comm.1 ?_).symm
      rw [← mk, H]; rfl
    · intro H b
      induction b using QuotientGroup.induction_on with | H y =>
      exact Subtype.ext ((mk x y).trans (commutatorElement_eq_one_iff_mul_comm.2 (H y).symm))
  · refine map_injective (subtype_injective (commutator G)) ?_
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, range_subtype]
    refine (congrArg Subgroup.closure ?_).trans (commutator_eq_closure G).symm
    ext g
    constructor
    · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨a.out, b.out, rfl⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨_, ⟨x, y, rfl⟩, mk x y⟩
  · intro ι _ x hx
    exact derived_eq_closure left right x hx
  · exact exists_congr fun n => and_congr_right fun _ => exps n
  · refine Nat.dvd_antisymm ?_ ?_
    · exact Monoid.exponent_dvd_of_forall_pow_eq_one ((exps _).2 Monoid.pow_exponent_eq_one)
    · exact Monoid.exponent_dvd_of_forall_pow_eq_one ((exps _).1 Monoid.pow_exponent_eq_one)

end Arche.Lessons.Nilpotent.ClassTwoPairing
