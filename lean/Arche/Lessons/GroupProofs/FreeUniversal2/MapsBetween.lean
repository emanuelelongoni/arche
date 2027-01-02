import Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Algebra.BigOperators.Finsupp.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.MapsBetween

open Cardinal

universe u v

variable {X : Type u} {Y : Type v}

/-- Statement 1, "if": a surjection of the symbols extends to a surjection of the free groups. -/
theorem exists_surjective (h : lift.{u} #Y ≤ lift.{v} #X) :
    ∃ f : FreeGroup X →* FreeGroup Y, Function.Surjective f := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨1, fun g => ⟨1, Subsingleton.elim _ _⟩⟩
  obtain ⟨j⟩ := Cardinal.lift_mk_le'.mp h
  -- `β (j y) = y`, and `β x = y₀` outside the image of `j`
  let β : X → Y := fun x => if hx : ∃ y, j y = x then hx.choose else y₀
  have hβ : Function.Surjective β := fun y => ⟨j y, by
    have hx : ∃ y', j y' = j y := ⟨y, rfl⟩
    simp only [β, dite_eq_left hx]
    exact j.injective hx.choose_spec⟩
  exact ⟨FreeGroup.map β, FreeGroup.map_surjective hβ⟩

/-- `V(Y)`: the functions `Y → ℤ/2` with finite support, written multiplicatively. -/
abbrev V (Y : Type v) : Type v := Multiplicative (Y →₀ ZMod 2)

/-- The homomorphism `π_Y : F(Y) → V(Y)` with `π_Y(y) = δ_y`. -/
noncomputable def proj (Y : Type v) : FreeGroup Y →* V Y :=
  FreeGroup.lift fun y => Multiplicative.ofAdd (Finsupp.single y 1)

theorem proj_surjective : Function.Surjective (proj Y) := by
  intro a
  suffices h : ∀ a : Y →₀ ZMod 2, Multiplicative.ofAdd a ∈ (proj Y).range from h a.toAdd
  intro a
  induction a using Finsupp.induction_linear with
  | zero => exact one_mem _
  | add a b ha hb => exact mul_mem ha hb
  | single y c =>
    have h1 : Multiplicative.ofAdd (Finsupp.single y (1 : ZMod 2)) ∈ (proj Y).range :=
      ⟨FreeGroup.of y, FreeGroup.lift_apply_of⟩
    fin_cases c
    · change Multiplicative.ofAdd (Finsupp.single y (0 : ZMod 2)) ∈ _
      rw [Finsupp.single_zero]
      exact one_mem _
    · exact h1

/-- If `X` is finite and `f : F(X) → F(Y)` is onto, then `V(Y)` consists of the sums over finite
sets of the vectors `π_Y (f x)`, so it has at most `2 ^ |X|` elements. -/
theorem sums_surjective [Fintype X] {f : FreeGroup X →* FreeGroup Y} (hf : Function.Surjective f) :
    Function.Surjective fun c : X → ZMod 2 =>
      ∑ x, (c x).val • (proj Y (f (FreeGroup.of x))).toAdd := by
  classical
  -- `ZMod 2`-linear combinations form a subgroup that contains the image of every symbol
  have hval (c d : ZMod 2) (a : Y →₀ ZMod 2) : (c + d).val • a = c.val • a + d.val • a := by
    have h2 : (2 : ℕ) • a = 0 := by
      ext y
      rw [smul_apply, two_nsmul, zero_apply]
      exact CharTwo.add_self_eq_zero _
    revert c d
    have : ∀ c d : Fin 2, (c + d).val • a = c.val • a + d.val • a := by
      intro c d
      fin_cases c <;> fin_cases d
      · change 0 • a = 0 • a + 0 • a; simp
      · change 1 • a = 0 • a + 1 • a; simp
      · change 1 • a = 1 • a + 0 • a; simp
      · change 0 • a = 1 • a + 1 • a
        rw [← add_smul, zero_smul]; exact h2.symm
    exact this
  let σ : Multiplicative (X → ZMod 2) →* V Y := AddMonoidHom.toMultiplicative
    { toFun := fun c => ∑ x, (c x).val • (proj Y (f (FreeGroup.of x))).toAdd
      map_zero' := by simp
      map_add' := fun c d => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => hval _ _ _ }
  have hle : ((proj Y).comp f).range ≤ σ.range := by
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨Multiplicative.ofAdd (Pi.single x 1), ?_⟩
    change Multiplicative.ofAdd (∑ z, ((Pi.single x 1 : X → ZMod 2) z).val •
      (proj Y (f (FreeGroup.of z))).toAdd) = _
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp)]
    rw [Pi.single_eq_same]
    exact one_nsmul (proj Y (f (FreeGroup.of x))).toAdd
  intro a
  obtain ⟨g, hg⟩ := (proj_surjective.comp hf) (Multiplicative.ofAdd a)
  obtain ⟨c, hc⟩ := hle ⟨g, hg⟩
  exact ⟨c.toAdd, hc⟩

/-- Statement 1, "only if". -/
theorem card_le_of_surjective {f : FreeGroup X →* FreeGroup Y} (hf : Function.Surjective f) :
    lift.{u} #Y ≤ lift.{v} #X := by
  classical
  rcases finite_or_infinite X with hX | hX
  · -- `X` finite: count the vectors
    have := Fintype.ofFinite X
    have hs := sums_surjective hf
    have hVfin : Finite (Y →₀ ZMod 2) := Finite.of_surjective _ hs
    have hYfin : Finite Y := Finite.of_injective (fun y => Finsupp.single y (1 : ZMod 2))
      (Finsupp.single_left_injective one_ne_zero)
    have := Fintype.ofFinite Y
    have hcard := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_finsupp, Fintype.card_fun, ZMod.card] at hcard
    have hle : Fintype.card Y ≤ Fintype.card X := (Nat.pow_le_pow_iff_right one_lt_two).mp hcard
    rw [mk_fintype, mk_fintype, lift_natCast, lift_natCast]
    exact_mod_cast hle
  · have hX0 : ℵ₀ ≤ lift.{v} #X := aleph0_le_lift.mpr (aleph0_le_mk X)
    rcases finite_or_infinite Y with hY | hY
    · exact (lift_lt_aleph0.mpr (mk_lt_aleph0 (α := Y))).le.trans hX0
    · -- both infinite: `|F(Y)| = |Y|` and `|F(X)| = |X|`
      have h' := lift_mk_le_lift_mk_of_surjective hf
      rwa [mk_freeGroup, mk_freeGroup, max_eq_left (aleph0_le_mk X),
        max_eq_left (aleph0_le_mk Y)] at h'

/-- Statement 2: a left inverse of the extension of an injective map of symbols. The other symbols
go to the identity. -/
theorem exists_left_inverse {α : X → Y} (hα : Function.Injective α) :
    ∃ γ : FreeGroup Y →* FreeGroup X, γ.comp (FreeGroup.map α) = MonoidHom.id _ := by
  classical
  refine ⟨FreeGroup.lift fun y => if hy : ∃ x, α x = y then FreeGroup.of hy.choose else 1, ?_⟩
  ext x
  have hy : ∃ x', α x' = α x := ⟨x, rfl⟩
  simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of, dite_eq_left hy,
    MonoidHom.id_apply]
  rw [hα hy.choose_spec]

/-- A folded graph with two vertices and four edges, labelled by two symbols: each symbol labels
one edge out of each vertex, `0` a loop and `1` an edge to the other vertex. -/
def twoVertices : Graphs.XGraph (Fin 2) where
  V := Fin 2
  E := Fin 2 × Fin 2
  start e := e.1
  stop e := e.1 + e.2
  lab e := e.2

/-- `F₃` is isomorphic to a subgroup of `F₂`: the rank of the subgroup of the graph with two
vertices and four edges is `4 - 2 + 1`. -/
theorem free_three_in_free_two :
    ∃ H : Subgroup (FreeGroup (Fin 2)), Nonempty (FreeGroup (Fin 3) ≃* H) := by
  have hf : twoVertices.Folded := by
    change ∀ e e' : Fin 2 × Fin 2, e.2 = e'.2 →
      (e.1 = e'.1 → e = e') ∧ (e.1 + e.2 = e'.1 + e'.2 → e = e')
    decide
  have hc : twoVertices.Connected := by
    have h (a b : Fin 2) : ∃ s, twoVertices.IsWalk a s b := by
      refine ⟨[((a, b - a), true)], rfl, ?_⟩
      change a + (b - a) = b
      exact add_sub_cancel a b
    exact h
  have : Finite twoVertices.V := inferInstanceAs (Finite (Fin 2))
  have : Finite twoVertices.E := inferInstanceAs (Finite (Fin 2 × Fin 2))
  obtain ⟨n, hn, ⟨b⟩⟩ := Graphs.XGraph.exists_basis hf hc (0 : Fin 2)
  have hV : Nat.card twoVertices.V = 2 := (Nat.card_fin 2 : Nat.card (Fin 2) = 2)
  have hE : Nat.card twoVertices.E = 4 :=
    (by simp : Nat.card (Fin 2 × Fin 2) = 4)
  obtain rfl : n = 3 := by omega
  exact ⟨_, ⟨b.repr.symm⟩⟩

/-- `grp.free.maps-between-free-groups.proof-extend-a-map-of-bases`. The three statements, and the
remarks on their converses. `FreeGroup.map α` is `α_*`, the
homomorphism that extends `α`, and `F_n` is the free group on `Fin n`. -/
theorem maps_between_free_groups :
    -- 1. a surjective homomorphism exists exactly when `|X| ≥ |Y|`
    (∀ (X : Type u) (Y : Type v),
      (∃ f : FreeGroup X →* FreeGroup Y, Function.Surjective f) ↔ lift.{u} #Y ≤ lift.{v} #X) ∧
    -- 2. an injective map of symbols extends to an injective homomorphism with a left inverse `γ`;
    -- `F(X)` is isomorphic to its image `R`, and `r = α_* ∘ γ` is a retraction onto `R`
    (∀ (X : Type u) (Y : Type v) (α : X → Y), Function.Injective α →
      Function.Injective (FreeGroup.map α) ∧
      Nonempty (FreeGroup X ≃* (FreeGroup.map α).range) ∧
      ∃ γ : FreeGroup Y →* FreeGroup X, γ.comp (FreeGroup.map α) = MonoidHom.id _ ∧
        (∀ g, FreeGroup.map α (γ g) ∈ (FreeGroup.map α).range) ∧
        ∀ g ∈ (FreeGroup.map α).range, FreeGroup.map α (γ g) = g) ∧
    -- 3. the groups `F_m` and `F_n`, with the converse of the quotient part
    (∀ m n : ℕ,
      (m ≤ n → (∃ H : Subgroup (FreeGroup (Fin n)), Nonempty (FreeGroup (Fin m) ≃* H)) ∧
        ∃ f : FreeGroup (Fin n) →* FreeGroup (Fin m), Function.Surjective f) ∧
      (m < n → ¬ ∃ f : FreeGroup (Fin m) →* FreeGroup (Fin n), Function.Surjective f) ∧
      ((∃ f : FreeGroup (Fin n) →* FreeGroup (Fin m), Function.Surjective f) → m ≤ n)) ∧
    -- the converse of the subgroup part of 3 fails: `F₃` is isomorphic to a subgroup of `F₂`
    (∃ H : Subgroup (FreeGroup (Fin 2)), Nonempty (FreeGroup (Fin 3) ≃* H)) ∧
    -- the converse of 2
    ∀ (X : Type u) (Y : Type v) (α : X → Y), Function.Injective (FreeGroup.map α) →
      Function.Injective α := by
  have one (X : Type u) (Y : Type v) :
      (∃ f : FreeGroup X →* FreeGroup Y, Function.Surjective f) ↔ lift.{u} #Y ≤ lift.{v} #X :=
    ⟨fun ⟨_, hf⟩ => card_le_of_surjective hf, exists_surjective⟩
  have fin_iff (m n : ℕ) : (∃ f : FreeGroup (Fin n) →* FreeGroup (Fin m), Function.Surjective f) ↔
      m ≤ n := by
    constructor
    · rintro ⟨f, hf⟩
      simpa using card_le_of_surjective hf
    · intro h
      exact exists_surjective (by simpa using h)
  refine ⟨one, fun X Y α hα => ?_, fun m n => ⟨fun h => ⟨?_, (fin_iff m n).mpr h⟩, ?_,
    (fin_iff m n).mp⟩, free_three_in_free_two, fun X Y α h x x' hx => ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_left_inverse hα
    have hγ' (g : FreeGroup X) : γ (FreeGroup.map α g) = g := DFunLike.congr_fun hγ g
    have hinj : Function.Injective (FreeGroup.map α) :=
      Function.LeftInverse.injective hγ'
    refine ⟨hinj, ⟨MonoidHom.ofInjective hinj⟩, γ, hγ, fun g => ⟨γ g, rfl⟩, ?_⟩
    rintro _ ⟨h, rfl⟩
    rw [hγ']
  · obtain ⟨γ, hγ⟩ := exists_left_inverse (Fin.castLE_injective h)
    exact ⟨_, ⟨MonoidHom.ofInjective
      (Function.LeftInverse.injective (DFunLike.congr_fun hγ))⟩⟩
  · intro h hf
    exact absurd ((fin_iff n m).mp hf) (by omega)
  · refine FreeGroup.of_injective (h ?_)
    rw [FreeGroup.map.of, FreeGroup.map.of, hx]

end Arche.Lessons.GroupProofs.FreeUniversal2.MapsBetween
