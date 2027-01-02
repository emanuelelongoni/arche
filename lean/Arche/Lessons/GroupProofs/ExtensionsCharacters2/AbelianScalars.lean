import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterDetermines
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.AbelianScalars
open Module Representation
open Arche.Lessons.GroupProofs.ExtensionsCharacters1

/-- Part 1, for any abelian group and any algebraically closed field: `ρ(g)` is a homomorphism of the
representation to itself, so by Schur's lemma it is a scalar. Then every line is invariant. -/
lemma part_one {F G V : Type*} [Field F] [IsAlgClosed F] [Group G] (comm : ∀ g h : G, g * h = h * g)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V)
    (irr : IsIrreducible ρ) : (∀ g, ∃ c : F, ∀ v, ρ g v = c • v) ∧ finrank F V = 1 := by
  have scalar (g : G) : ∃ c : F, ∀ v, ρ g v = c • v := by
    let T : IntertwiningMap ρ ρ := ⟨ρ g, fun h => by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, comm, map_mul]⟩
    obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
    exact ⟨c, fun v => (DFunLike.congr_fun hc v).symm⟩
  have := Shared.nontrivial irr
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact ⟨scalar, (Shared.line irr v hv fun g => (scalar g).imp fun c h => h v).2⟩

/-- The regular representation is faithful: `ρ(h)` sends the basis vector at `1` to the one at `h`. -/
lemma faithful (F G : Type*) [Field F] [Group G] : Function.Injective (Shared.perm F G G) := by
  classical
  intro g h e
  have := LinearMap.congr_fun e (Pi.single 1 1)
  rw [Shared.perm_single, Shared.perm_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
  by_contra ne
  have := congrFun this g
  simp [ne] at this

/-- Part 2: the regular representation is a direct sum of lines, so its operators are diagonal in one basis
and commute; it is faithful. It is enough to know the irreducible representations on the spaces `ℂᵈ`. -/
lemma part_two {G : Type*} [Group G] [Finite G]
    (lines : ∀ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)), IsIrreducible τ → d = 1) (g h : G) :
    g * h = h * g := by
  have := Fintype.ofFinite G
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let ρ := Shared.perm ℂ G G
  obtain ⟨n, U, dec⟩ := CompleteReducibility.complete_reducibility ne ρ
  have dim (i) : finrank ℂ (U i).toSubmodule = 1 := by
    obtain ⟨⟨d, τ, hτ⟩, ⟨e⟩⟩ := CharacterDetermines.coordinates _ (dec.irreducible i)
    rw [e.toLinearEquiv.finrank_eq, finrank_fin_fun]
    exact lines d τ hτ
  -- the basis `u i`, one vector from each line
  let u := dec.internal.collectedBasis fun i => finBasisOfFinrankEq ℂ (U i).toSubmodule (dim i)
  have diagonal (k : G) (x) : ∃ c : ℂ, ρ k (u x) = c • u x := by
    have mem : u x ∈ (U x.1).toSubmodule := dec.internal.collectedBasis_mem _ x
    have ne : (⟨u x, mem⟩ : (U x.1).toSubmodule) ≠ 0 := fun e => u.ne_zero x (congrArg Subtype.val e)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ ne).mp (dim x.1)
      ⟨ρ k (u x), (U x.1).apply_mem_toSubmodule k mem⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  refine faithful ℂ G (u.ext fun x => ?_)
  obtain ⟨c, hc⟩ := diagonal g x
  obtain ⟨d, hd⟩ := diagonal h x
  change ρ (g * h) (u x) = ρ (h * g) (u x)
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hc, hd, map_smul, map_smul, hc, hd,
    smul_comm]

/-- Certifies `grp.extensions.irreducibles-of-abelian-groups.proof-commuting-operators-are-scalars`. The
clauses are: part 1; part 2; the two remarks of the statement (an irreducible representation of a finite
group over any field has finite dimension at most `|G|`; part 1 for any abelian group, any algebraically
closed field and finite dimension). In part 2 the hypothesis is only on representations on `ℂᵈ`. -/
theorem abelian_iff_lines :
    (∀ {G : Type*} [Group G] [Finite G], (∀ g h : G, g * h = h * g) →
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
        IsIrreducible ρ → finrank ℂ V = 1) ∧
    (∀ {G : Type*} [Group G] [Finite G],
      (∀ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)), IsIrreducible τ → finrank ℂ (Fin d → ℂ) = 1) →
        ∀ g h : G, g * h = h * g) ∧
    (∀ {F G V : Type*} [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
      (ρ : Representation F G V), IsIrreducible ρ → FiniteDimensional F V ∧ finrank F V ≤ Nat.card G) ∧
    (∀ {F G V : Type*} [Field F] [IsAlgClosed F] [Group G], (∀ g h : G, g * h = h * g) →
      ∀ [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V),
        IsIrreducible ρ → finrank F V = 1) := by
  refine ⟨fun comm _ _ _ ρ irr => ?_, fun lines => part_two fun d τ hτ => ?_,
    fun ρ irr => Shared.finite_dimensional irr, fun comm _ _ _ ρ irr => (part_one comm ρ irr).2⟩
  · have := (Shared.finite_dimensional irr).1
    exact (part_one comm ρ irr).2
  · simpa using lines d τ hτ

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.AbelianScalars
