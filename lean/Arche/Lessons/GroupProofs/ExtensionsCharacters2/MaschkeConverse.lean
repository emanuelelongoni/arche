import Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeProjection
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeConverse
open Module Finset

variable (F G : Type*) [Field F] [Group G] [Fintype G]

/-- The sum of the coordinates. -/
def eps : (G → F) →ₗ[F] F := ∑ g, LinearMap.proj g

omit [Group G] in
lemma eps_apply (a : G → F) : eps F G a = ∑ g, a g := by simp [eps]

/-- The subspace `S` of the vectors of coordinate sum `0`. -/
def S : Submodule F (G → F) := LinearMap.ker (eps F G)

omit [Group G] in
lemma mem_S (a : G → F) : a ∈ S F G ↔ ∑ g, a g = 0 := by rw [S, LinearMap.mem_ker, eps_apply]

variable {F G}

lemma S_invariant (h : G) (a : G → F) (ha : a ∈ S F G) : Shared.perm F G G h a ∈ S F G := by
  rw [mem_S] at ha ⊢
  rw [Shared.perm_sum, ha]

/-- `F[G] = S ⊕ F e₁` as vector spaces, with `v = (v - ε(v) e₁) + ε(v) e₁`. -/
lemma S_split [DecidableEq G] : IsCompl (S F G) (Submodule.span F {Pi.single 1 1}) := by
  have one : eps F G (Pi.single 1 1) = 1 := by simp [eps_apply]
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hk
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hk
    rw [S, LinearMap.mem_ker, map_smul, one, smul_eq_mul, mul_one] at hv
    rw [hv, zero_smul]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    refine Submodule.mem_sup.mpr ⟨v - eps F G v • Pi.single 1 1, ?_, eps F G v • Pi.single 1 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by abel⟩
    rw [S, LinearMap.mem_ker, map_sub, map_smul, one, smul_eq_mul, mul_one, sub_self]

lemma finrank_S : finrank F (S F G) = Fintype.card G - 1 := by
  classical
  have h := Submodule.finrank_add_eq_of_isCompl (S_split (F := F) (G := G))
  rw [finrank_span_singleton (by simp), finrank_fintype_fun_eq_card] at h
  omega

omit [Fintype G] in
/-- The fixed vectors: all coefficients are equal to the one at `1`. Conversely such a vector is fixed. -/
lemma fixed (a : G → F) : (∀ h, Shared.perm F G G h a = a) ↔ ∀ h, a h = a 1 := by
  refine ⟨fun fix h => ?_, fun eq h => funext fun x => ?_⟩
  · have := congrFun (fix h) h
    rw [Shared.perm_apply, smul_eq_mul, inv_mul_cancel] at this
    exact this.symm
  · rw [Shared.perm_apply, eq, eq x]

/-- If `|G| = 0` in `F`, then `S` has no invariant complement. -/
lemma no_complement (zero : (Fintype.card G : F) = 0) (U : Submodule F (G → F))
    (inv : ∀ h, ∀ u ∈ U, Shared.perm F G G h u ∈ U) : ¬IsCompl (S F G) U := by
  intro compl
  have trivial (u : G → F) (hu : u ∈ U) (hs : u ∈ S F G) : u = 0 :=
    (Submodule.disjoint_def.mp compl.disjoint) u hs hu
  -- `U` consists of fixed vectors
  have fix (u : G → F) (hu : u ∈ U) (h : G) : Shared.perm F G G h u = u := by
    refine sub_eq_zero.mp (trivial _ (U.sub_mem (inv h u hu) hu) ?_)
    rw [S, LinearMap.mem_ker, map_sub, eps_apply, eps_apply, Shared.perm_sum, sub_self]
  -- a fixed vector has sum `a₁ |G| = 0`
  have bot : U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine trivial u hu ((mem_S F G u).mpr ?_)
    rw [sum_congr rfl fun g _ => (fixed u).mp (fix u hu) g, sum_const, card_univ, nsmul_eq_mul, zero,
      zero_mul]
  have dim := Submodule.finrank_add_eq_of_isCompl compl
  rw [bot, finrank_bot, finrank_S, finrank_fintype_fun_eq_card] at dim
  have := Fintype.card_pos (α := G)
  omega

/-- Certifies `grp.extensions.maschke-converse.proof-a-complement-would-be-a-fixed-line`. The first clause is
the theorem on the regular representation, the second the equivalence stated after it. -/
theorem maschke_converse.{u, v} :
    (∀ (F : Type u) (G : Type v) [Field F] [Group G] [Fintype G] (p : ℕ) [CharP F p],
      p ∣ Fintype.card G →
        (∀ h, ∀ a ∈ S F G, Shared.perm F G G h a ∈ S F G) ∧
        finrank F (S F G) = Fintype.card G - 1 ∧
        ¬∃ U : Submodule F (G → F), (∀ h, ∀ u ∈ U, Shared.perm F G G h u ∈ U) ∧ IsCompl (S F G) U) ∧
    (∀ (F : Type u) (G : Type v) [Field F] [Group G] [Finite G],
      (∀ (V : Type (max u v)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (ρ : Representation F G V) (W : Submodule F V), (∀ g, ∀ w ∈ W, ρ g w ∈ W) →
          ∃ U : Submodule F V, (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ IsCompl W U) ↔ IsUnit (Nat.card G : F)) := by
  refine ⟨fun F G _ _ _ p _ hp => ⟨S_invariant, finrank_S, fun ⟨U, inv, compl⟩ =>
    no_complement ((CharP.cast_eq_zero_iff F p _).mpr hp) U inv compl⟩, fun F G _ _ _ => ⟨fun all => ?_,
    fun unit V _ _ _ ρ W inv => MaschkeProjection.maschke unit.ne_zero ρ W inv⟩⟩
  have := Fintype.ofFinite G
  rw [isUnit_iff_ne_zero, Nat.card_eq_fintype_card]
  intro zero
  obtain ⟨U, inv, compl⟩ := all (G → F) (Shared.perm F G G) (S F G) S_invariant
  exact no_complement zero U inv compl

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeConverse
