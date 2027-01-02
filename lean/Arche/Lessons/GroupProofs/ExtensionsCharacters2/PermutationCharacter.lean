import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterDetermines
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.FixedSpace
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter
open Module Representation Finset
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared (perm perm_apply perm_single perm_sum)
open scoped Classical

section
variable (G X : Type*) [Group G] [MulAction G X] [Fintype X]

/-- Part 1: the diagonal entry at `x` is `1` if `g` fixes `x` and `0` otherwise. -/
lemma fixed_points (g : G) : (perm ℂ G X).character g = Nat.card {x : X // g • x = x} := by
  rw [character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X), Matrix.trace,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp [perm_single, Pi.single_apply, eq_comm]

omit [Fintype X] in
/-- Part 2: a vector is fixed exactly when its coefficients are constant on the orbits. -/
lemma mem_invariants (a : X → ℂ) :
    a ∈ (perm ℂ G X).invariants ↔ ∀ x y, y ∈ MulAction.orbit G x → a y = a x := by
  constructor
  · rintro h x _ ⟨g, rfl⟩
    have := congrFun (h g) (g • x)
    rw [perm_apply, inv_smul_smul] at this
    exact this.symm
  · exact fun h g => funext fun x => h x _ ⟨g⁻¹, rfl⟩

/-- Part 2: the fixed vectors correspond to the functions on the set of orbits. The function that is `1` on
the orbit `O` and `0` on the others goes to `∑ e x`, summed over `x ∈ O`. -/
def fixedEquiv : (MulAction.orbitRel.Quotient G X → ℂ) ≃ₗ[ℂ] (perm ℂ G X).invariants where
  toFun f := ⟨fun x => f (Quotient.mk _ x), (mem_invariants G X _).mpr fun _ _ h =>
    congrArg f (Quotient.sound h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := Quotient.lift a.1 fun x y h => (mem_invariants G X _).mp a.2 y x h
  left_inv _ := funext fun q => Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

lemma fixedEquiv_single (O : MulAction.orbitRel.Quotient G X) :
    (fixedEquiv G X (Pi.single O 1)).1 = ∑ x with Quotient.mk _ x = O, Pi.single x 1 := by
  funext y
  change (Pi.single O 1 : _ → ℂ) (Quotient.mk _ y) = _
  simp [Pi.single_apply]

lemma finrank_invariants :
    finrank ℂ (perm ℂ G X).invariants = Nat.card (MulAction.orbitRel.Quotient G X) := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [← (fixedEquiv G X).finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- The line `L` of the vectors with all coefficients equal. -/
def L : Subrepresentation (perm ℂ G X) where
  toSubmodule :=
    { carrier := {a | ∀ x y, a x = a y}
      add_mem' := fun ha hb x y => by simp only [Pi.add_apply, ha x y, hb x y]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c a ha x y => by simp only [Pi.smul_apply, ha x y] }
  apply_mem_toSubmodule _ _ ha _ _ := ha _ _

/-- The subspace `S` of the vectors with coefficient sum `0`. -/
def S : Subrepresentation (perm ℂ G X) where
  toSubmodule :=
    { carrier := {a | ∑ x, a x = 0}
      add_mem' := fun {a b} ha hb => by
        change ∑ x, (a x + b x) = 0
        rw [sum_add_distrib, show ∑ x, a x = 0 from ha, show ∑ x, b x = 0 from hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        change ∑ x, c * a x = 0
        rw [← mul_sum, show ∑ x, a x = 0 from ha, mul_zero] }
  apply_mem_toSubmodule g a ha := (perm_sum g a).trans ha

/-- Part 3: `ℂ^X = L ⊕ S`. -/
lemma split [Nonempty X] : IsCompl (L G X).toSubmodule (S G X).toSubmodule := by
  have ne : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · rw [Submodule.disjoint_def]
    intro a (hl : ∀ x y, a x = a y) (hs : ∑ x, a x = 0)
    funext y
    rw [sum_congr rfl fun x _ => hl x y, sum_const, card_univ, nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left ne
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro a
    let c : ℂ := (∑ x, a x) / Fintype.card X
    refine Submodule.mem_sup.mpr ⟨fun _ => c, fun _ _ => rfl, a - fun _ => c, ?_, by abel⟩
    change ∑ x, (a x - c) = 0
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ ne, sub_self]

/-- Part 3: `L` is a line on which the group acts trivially, so `π = 1 + χ_S`. -/
lemma char_S [Nonempty X] (g : G) :
    finrank ℂ (L G X).toSubmodule = 1 ∧ (L G X).toRepresentation.character g = 1 ∧
    (S G X).toRepresentation.character g = (perm ℂ G X).character g - 1 := by
  have dim : finrank ℂ (L G X).toSubmodule = 1 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    refine finrank_eq_one (⟨fun _ => 1, fun _ _ => rfl⟩ : (L G X).toSubmodule)
      (fun h => one_ne_zero (congrFun (congrArg Subtype.val h) x)) fun a => ⟨a.1 x, ?_⟩
    refine Subtype.ext (funext fun y => ?_)
    change a.1 x * 1 = a.1 y
    rw [mul_one]; exact a.2 x y
  have one : (L G X).toRepresentation.character g = 1 := by
    have : (L G X).toRepresentation g = LinearMap.id :=
      LinearMap.ext fun a => Subtype.ext (funext fun x => a.2 _ x)
    rw [character, this, LinearMap.trace_id, dim, Nat.cast_one]
  let U : Bool → Subrepresentation (perm ℂ G X) := fun b => if b then L G X else S G X
  have hU : DirectSum.IsInternal fun b => (U b).toSubmodule := by
    rw [DirectSum.isInternal_submodule_iff_isCompl _ (i := true) (j := false) (by simp)
      (by ext b; cases b <;> simp)]
    exact split G X
  have total := CharacterProperties.internal_sum _ U hU g
  rw [Fintype.sum_bool] at total
  change _ = (L G X).toRepresentation.character g + (S G X).toRepresentation.character g at total
  exact ⟨dim, one, by rw [total, one]; ring⟩
end

section
variable (G : Type*) [Group G] [Fintype G]

/-- Part 4: the values of the regular character; only the identity has fixed points. -/
lemma regular_values : (perm ℂ G G).character 1 = Fintype.card G ∧
    ∀ g : G, g ≠ 1 → (perm ℂ G G).character g = 0 := by
  refine ⟨?_, fun g hg => ?_⟩
  · rw [fixed_points]; simp
  · rw [fixed_points]; simp [hg]

variable {G}

/-- Part 4: only the term `g = 1` of the inner product with an irreducible character is not zero. -/
lemma regular_ip {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ G V) :
    ExtensionsCharacters1.Shared.ip (perm ℂ G G).character τ.character = finrank ℂ V := by
  have deg : τ.character 1 = finrank ℂ V := by rw [character, map_one, LinearMap.trace_one]
  rw [ExtensionsCharacters1.Shared.ip, sum_eq_single 1, (regular_values G).1, deg, Complex.conj_natCast,
    inv_mul_cancel_left₀ (ExtensionsCharacters1.Shared.card_ne G)]
  · intro g _ hg
    rw [(regular_values G).2 g hg, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- Part 4: `χ_reg = ∑ dᵢ χᵢ` for a complete list of irreducible representations. -/
lemma regular_expansion {r : ℕ} {X : Fin r → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
    [∀ j, FiniteDimensional ℂ (X j)] (τ : ∀ j, Representation ℂ G (X j))
    (irr : ∀ j, IsIrreducible (τ j)) (sep : ∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j)
    (all : ∀ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)), IsIrreducible σ →
      ∃ j, Nonempty (σ.Equiv (τ j))) (g : G) :
    (perm ℂ G G).character g = ∑ j, (finrank ℂ (X j) : ℂ) * (τ j).character g := by
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨k, U, dec⟩ := CompleteReducibility.complete_reducibility ne (perm ℂ G G)
  have cover (i) : ∃ j, Nonempty ((U i).toRepresentation.Equiv (τ j)) := by
    obtain ⟨⟨d, σ, hσ⟩, ⟨e⟩⟩ := CharacterDetermines.coordinates _ (dec.irreducible i)
    exact (all d σ hσ).imp fun j ⟨f⟩ => ⟨e.trans f⟩
  rw [(CharacterDetermines.expansions dec irr sep cover).1 g]
  exact sum_congr rfl fun j _ => by rw [CharacterDetermines.mult_eq dec (τ j) (irr j), regular_ip]
end

/-- Certifies `grp.extensions.permutation-character.proof-read-the-diagonal-of-a-permutation-matrix`. The
first four clauses are the basis vectors and parts 1 to 3; the others are part 4: the values of the regular
character, the multiplicities, the two formulas for a complete list of irreducible representations, and the
existence of such a list. -/
theorem permutation_character (G : Type*) [Group G] [Fintype G] :
    (∀ (X : Type*) [Fintype X] [MulAction G X],
      (∀ (g : G) (x : X), perm ℂ G X g (Pi.single x 1) = Pi.single (g • x) 1) ∧
      (∀ g : G, (perm ℂ G X).character g = Nat.card {x : X // g • x = x}) ∧
      ((∀ a : X → ℂ, a ∈ (perm ℂ G X).invariants ↔ ∀ x y, y ∈ MulAction.orbit G x → a y = a x) ∧
        finrank ℂ (perm ℂ G X).invariants = Nat.card (MulAction.orbitRel.Quotient G X) ∧
        ExtensionsCharacters1.Shared.ip (perm ℂ G X).character (fun _ => 1) =
          (Fintype.card G : ℂ)⁻¹ * ∑ g, (perm ℂ G X).character g ∧
        (Fintype.card G : ℂ)⁻¹ * ∑ g, (perm ℂ G X).character g =
          Nat.card (MulAction.orbitRel.Quotient G X)) ∧
      (Nonempty X →
        (∀ a, a ∈ (L G X).toSubmodule ↔ ∀ x y, a x = a y) ∧ finrank ℂ (L G X).toSubmodule = 1 ∧
        (∀ a, a ∈ (S G X).toSubmodule ↔ ∑ x, a x = 0) ∧
        IsCompl (L G X).toSubmodule (S G X).toSubmodule ∧
        ∀ g, (S G X).toRepresentation.character g = (perm ℂ G X).character g - 1)) ∧
    ((perm ℂ G G).character 1 = Fintype.card G ∧ ∀ g : G, g ≠ 1 → (perm ℂ G G).character g = 0) ∧
    (∀ {k : ℕ} {U : Fin k → Subrepresentation (perm ℂ G G)},
      ExtensionsCharacters1.Shared.IsDecomposition (perm ℂ G G) U →
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V), IsIrreducible τ →
        CharacterDetermines.mult U τ = finrank ℂ V ∧ (finrank ℂ V : ℂ) = τ.character 1) ∧
    (∀ {r : ℕ} (X : Fin r → Type*) [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
      [∀ j, FiniteDimensional ℂ (X j)] (τ : ∀ j, Representation ℂ G (X j)),
      (∀ j, IsIrreducible (τ j)) → (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) →
      (∀ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)), IsIrreducible σ →
        ∃ j, Nonempty (σ.Equiv (τ j))) →
      ∑ j, finrank ℂ (X j) ^ 2 = Fintype.card G ∧
      ∀ g : G, g ≠ 1 → ∑ j, (finrank ℂ (X j) : ℂ) * (τ j).character g = 0) ∧
    (∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
      (∀ j, IsIrreducible (τ j)) ∧ (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) ∧
      ∀ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)), IsIrreducible σ →
        ∃ j, Nonempty (σ.Equiv (τ j))) := by
  refine ⟨fun X _ _ => ⟨fun g x => perm_single g x 1, fixed_points G X,
      ⟨mem_invariants G X, finrank_invariants G X, ?_, ?_⟩, fun _ => ⟨fun a => Iff.rfl,
        (char_S G X 1).1, fun a => Iff.rfl, split G X, fun g => (char_S G X g).2.2⟩⟩,
    regular_values G, fun {k U} dec {V} _ _ τ hτ => ?_, fun {r} X _ _ _ τ irr sep all => ?_, ?_⟩
  · simp [ExtensionsCharacters1.Shared.ip]
  · rw [← (FixedSpace.fixed_space_dimension _).1, finrank_invariants]
  · have := (Shared.finite_dimensional hτ).1
    have h := (CharacterDetermines.mult_eq dec τ hτ).trans (regular_ip τ)
    exact ⟨by exact_mod_cast h, by rw [character, map_one, LinearMap.trace_one]⟩
  · refine ⟨?_, fun g hg => by rw [← regular_expansion τ irr sep all, (regular_values G).2 g hg]⟩
    have h := (regular_expansion τ irr sep all 1).symm.trans (regular_values G).1
    have deg (j) : (τ j).character 1 = finrank ℂ (X j) := by rw [character, map_one, LinearMap.trace_one]
    simp_rw [deg, ← pow_two] at h
    exact_mod_cast h
  · obtain ⟨r, d, τ, -, irr, sep, all⟩ := CharacterDetermines.list_exists (G := G)
    exact ⟨r, d, τ, irr, sep, fun d σ hσ => all ⟨d, σ, hσ⟩⟩

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter
