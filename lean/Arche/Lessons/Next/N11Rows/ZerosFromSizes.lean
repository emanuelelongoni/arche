import Arche.Lessons.Next.N11Rows.CoprimeZero
import Arche.Lessons.Next.N11Rows.GaloisValues
import Arche.Lessons.Induction.Support

/-!
Zeros of a character table that follow from the sizes of the classes and the degrees alone. The file
follows `x.grp.rows.zeros-from-sizes.solution`. The class `cl C` as a finite set and the set `Irr ℂ G` of the
irreducible characters are those of `Arche.Lessons.Characters` and `Arche.Lessons.Induction`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.ZerosFromSizes
open Representation Module
open Characters.Shared (cl)
open Induction.Support (Irr)

section
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The elements that act by numbers form a normal subgroup `N`. -/
def N : Subgroup G where
  carrier := {g | ∃ a : ℂ, ρ g = a • LinearMap.id}
  one_mem' := ⟨1, by rw [map_one, one_smul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, LinearMap.ext fun v => ?_⟩
    rw [map_mul, ha, hb]
    exact (mul_smul a b v).symm
  inv_mem' := by
    rintro g ⟨a, ha⟩
    have key (v : V) : a • ρ g⁻¹ v = v := by
      have : ρ g (ρ g⁻¹ v) = v := by simp
      rwa [ha] at this
    refine ⟨a⁻¹, LinearMap.ext fun v => ?_⟩
    by_cases h : a = 0
    · have z (v : V) : v = 0 := by rw [← key v, h, zero_smul]
      rw [z (ρ g⁻¹ v), z ((a⁻¹ • LinearMap.id : V →ₗ[ℂ] V) v)]
    · change ρ g⁻¹ v = a⁻¹ • v
      rw [eq_inv_smul_iff₀ h, key]

lemma mem_N {g : G} : g ∈ N ρ ↔ ∃ a : ℂ, ρ g = a • LinearMap.id := Iff.rfl

instance : (N ρ).Normal where
  conj_mem := by
    rintro n ⟨a, ha⟩ g
    refine ⟨a, LinearMap.ext fun v => ?_⟩
    simp [ha]

/-- If all elements act by numbers, every line is invariant, so an irreducible representation has the
dimension `1`. -/
lemma dimension_one [IsIrreducible ρ] (top : N ρ = ⊤) : finrank ℂ V = 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let line : Subrepresentation ρ :=
    ⟨Submodule.span ℂ {v}, fun g w hw => by
      obtain ⟨a, ha⟩ := (mem_N ρ).mp (top ▸ Subgroup.mem_top g)
      rw [ha]
      exact Submodule.smul_mem _ a hw⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top line with h | h
  · have : Submodule.span ℂ {v} = ⊥ := congrArg Subrepresentation.toSubmodule h
    exact absurd (Submodule.span_singleton_eq_bot.mp this) hv
  · have : Submodule.span ℂ {v} = ⊤ := congrArg Subrepresentation.toSubmodule h
    rw [← finrank_top, ← this, finrank_span_singleton hv]
end

/-- Step 1, which is part (a). -/
lemma zero_on_class {G V : Type*} [Group G] [Fintype G] [IsSimpleGroup G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ] (degree : finrank ℂ V ≠ 1)
    (C : ConjClasses G) (ne : C ≠ ConjClasses.mk 1) (cop : (cl C).card.Coprime (finrank ℂ V))
    (c : G) (hc : ConjClasses.mk c = C) : ρ.character c = 0 := by
  have bot : N ρ = ⊥ := (inferInstance : (N ρ).Normal).eq_bot_or_eq_top.resolve_right
    fun top => degree (dimension_one ρ top)
  have not_number : ¬ ∃ a : ℂ, ρ c = a • LinearMap.id := fun h => by
    have : c ∈ N ρ := h
    rw [bot, Subgroup.mem_bot] at this
    exact ne (by rw [← hc, this])
  exact (CoprimeZero.coprime_zero ρ C c hc cop).resolve_right not_number

/-- The sizes of the classes, in the order of the text. -/
def size : Fin 6 → ℕ := ![1, 21, 56, 42, 24, 24]

/-- The degrees, in the order of the text. -/
def deg : Fin 6 → ℕ := ![1, 3, 3, 6, 7, 8]

/-- The five entries: a row and a column, both counted from `0`. The rows `1`, `2` have the degree `3` and the
column `2` has `56` elements; the row `4` has the degree `7` and the columns `4`, `5` have `24` elements; the
row `5` has the degree `8` and the column `1` has `21` elements. -/
def entries : Finset (Fin 6 × Fin 6) := {(1, 2), (2, 2), (4, 4), (4, 5), (5, 1)}

/-- Step 2: the pairs without a common prime, for degrees above `1` and classes other than `{e}`. -/
lemma coprime_pairs : ∀ i j, (1 < deg i ∧ j ≠ 0 ∧ (size j).Coprime (deg i)) ↔ (i, j) ∈ entries := by
  decide +kernel

lemma cl_one {G : Type*} [Group G] [Fintype G] : (cl (ConjClasses.mk (1 : G))).card = 1 := by
  have : cl (ConjClasses.mk (1 : G)) = {1} := by
    ext x
    simp [cl, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, mul_inv_eq_one, mul_eq_left]
  rw [this, Finset.card_singleton]

open scoped ComplexOrder in
/-- Certifies `x.grp.rows.zeros-from-sizes.solution`. The first clause is part (a). The second takes a simple
group with `168` elements whose classes `K j` have the sizes and whose irreducible characters `X i` have the
degrees of the text. The entries to which (a) applies are exactly the five of `entries`, and they are zero;
the row of degree `6` is not among them, but it has a zero, outside the class `{e}`. -/
theorem zeros_from_sizes :
    (∀ {G V : Type*} [Group G] [Fintype G] [IsSimpleGroup G] [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ],
      (¬ ∀ a b : G, a * b = b * a) → 1 < ρ.character 1 →
      ∀ C : ConjClasses G, C ≠ ConjClasses.mk 1 →
      (∀ d : ℕ, ρ.character 1 = d → (cl C).card.Coprime d) →
      ∀ c, ConjClasses.mk c = C → ρ.character c = 0) ∧
    (∀ {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G], Nat.card G = 168 →
      ∀ (K : Fin 6 ≃ ConjClasses G) (X : Fin 6 ≃ Irr ℂ G),
      (∀ j, (cl (K j)).card = size j) → (∀ i, (X i).1 1 = deg i) →
      (∀ i j, (1 < (X i).1 1 ∧ K j ≠ ConjClasses.mk 1 ∧ (cl (K j)).card.Coprime (deg i)) ↔
        (i, j) ∈ entries) ∧
      entries.card = 5 ∧
      (∀ i j, (i, j) ∈ entries → ∀ c, ConjClasses.mk c = K j → (X i).1 c = 0) ∧
      (∀ j, (3, j) ∉ entries) ∧
      ∃ j, K j ≠ ConjClasses.mk 1 ∧ ∀ c, ConjClasses.mk c = K j → (X 3).1 c = 0) := by
  constructor
  · intro G V _ _ _ _ _ _ ρ _ _ degree C ne cop c hc
    rw [char_one] at degree
    have d : 1 < finrank ℂ V := by exact_mod_cast degree
    exact zero_on_class ρ d.ne' C ne (cop _ (char_one ρ)) c hc
  · intro G _ _ _ _ K X hK hX
    -- the class with one element is `{e}`
    have K0 (j : Fin 6) : K j ≠ ConjClasses.mk 1 ↔ j ≠ 0 := by
      have only : ∀ j, size j = 1 → j = 0 := by decide
      have : K 0 = ConjClasses.mk 1 := by
        obtain ⟨k, hk⟩ := K.surjective (ConjClasses.mk 1)
        rw [← only k (by rw [← hK, hk, cl_one]), hk]
      rw [← this, K.injective.ne_iff]
    have pairs (i j : Fin 6) : (1 < (X i).1 1 ∧ K j ≠ ConjClasses.mk 1 ∧
        (cl (K j)).card.Coprime (deg i)) ↔ (i, j) ∈ entries := by
      rw [← coprime_pairs, K0, hK, hX]
      norm_cast
    refine ⟨pairs, by decide, fun i j h c hc => ?_, by decide, ?_⟩
    · obtain ⟨d, ne, cop⟩ := (pairs i j).mpr h
      have e := hX i
      obtain ⟨n, ρ, irr, eq⟩ := (X i).2
      rw [← eq] at d e ⊢
      rw [char_one] at d e
      have e' : finrank ℂ (Fin n → ℂ) = deg i := by exact_mod_cast e
      have d' : 1 < finrank ℂ (Fin n → ℂ) := by exact_mod_cast d
      exact zero_on_class ρ d'.ne' (K j) ne (e' ▸ cop) c hc
    -- Step 3
    · have six : (X 3).1 1 = 6 := (hX 3).trans (by norm_num [deg])
      obtain ⟨n, ρ, irr, eq⟩ := (X 3).2
      rw [← eq] at six ⊢
      obtain ⟨g, hg⟩ := GaloisValues.hasZero ρ (by rw [six]; exact_mod_cast (by norm_num : 1 < 6))
      obtain ⟨j, hj⟩ := K.surjective (ConjClasses.mk g)
      refine ⟨j, fun h => ?_, fun c hc => ?_⟩
      · rw [Characters.Shared.same ρ g 1 (hj.symm.trans h), six] at hg
        norm_num at hg
      · rw [Characters.Shared.same ρ c g (hc.trans hj), hg]

end Arche.Lessons.Next.N11Rows.ZerosFromSizes
