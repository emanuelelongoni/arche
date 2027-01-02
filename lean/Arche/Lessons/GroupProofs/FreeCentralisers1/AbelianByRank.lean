import Arche.Lessons.GroupProofs.FreeUniversal2.MapsBetween
import Arche.Lessons.GroupProofs.FreeUniversal2.ReducedWordsDiffer
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A subgroup of a free group that is abelian has rank at most one, and two elements that do not
commute generate a free group of rank two: the proof by the theorem of Nielsen and Schreier. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeCentralisers1.AbelianByRank

universe u

open FreeUniversal2.MapsBetween FreeUniversal2.ReducedWordsDiffer

/-- A subgroup of a free group is free on some set, by Nielsen and Schreier. -/
theorem exists_basis {G : Type u} [Group G] [IsFreeGroup G] (K : Subgroup G) :
    ∃ Y : Type u, Nonempty (K ≃* FreeGroup Y) :=
  ⟨_, ⟨IsFreeGroup.toFreeGroup K⟩⟩

/-- Statement 1. -/
theorem abelian {G : Type*} [Group G] [IsFreeGroup G] (K : Subgroup G)
    (ab : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a) : K = ⊥ ∨ (IsCyclic K ∧ Infinite K) := by
  classical
  obtain ⟨Y, ⟨e⟩⟩ := exists_basis K
  obtain ⟨zero, one, -, two⟩ := small_rank Y
  -- the rank is at most one
  have small : ∀ x y : Y, x = y := by
    by_contra! h
    refine (two h).1 fun a b => e.symm.injective ?_
    rw [map_mul, map_mul]
    exact Subtype.ext (ab _ (e.symm a).2 _ (e.symm b).2)
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨x⟩⟩
  · left
    have : Subsingleton (FreeGroup Y) := (Nat.card_eq_one_iff_unique.mp (zero hY).1).1
    have : Subsingleton K := e.toEquiv.subsingleton
    exact K.eq_bot_of_subsingleton
  · right
    obtain ⟨-, -, f, -⟩ := one x fun y => small y x
    let i := f.trans e.symm
    exact ⟨isCyclic_of_surjective i.toMonoidHom i.surjective, Infinite.of_injective i i.injective⟩

/-- Statement 2. -/
theorem noncommuting {G : Type*} [Group G] [IsFreeGroup G] (u v : G) (h : u * v ≠ v * u) :
    Nonempty (FreeGroupBasis (Fin 2) (Subgroup.closure {u, v})) := by
  classical
  let K := Subgroup.closure {u, v}
  have hu : u ∈ K := Subgroup.subset_closure (by simp)
  have hv : v ∈ K := Subgroup.subset_closure (by simp)
  obtain ⟨Y, ⟨e⟩⟩ := exists_basis K
  -- the rank is at least two, by statement 1
  have large : ∃ a b : Y, a ≠ b := by
    by_contra! c
    have cyc : IsCyclic K := by
      rcases isEmpty_or_nonempty Y with hY | ⟨⟨x⟩⟩
      · have : Subsingleton (FreeGroup Y) :=
          (Nat.card_eq_one_iff_unique.mp (((small_rank Y).1) hY).1).1
        have : Subsingleton K := e.toEquiv.subsingleton
        infer_instance
      · obtain ⟨-, -, f, -⟩ := (small_rank Y).2.1 x fun y => c y x
        exact isCyclic_of_surjective (f.trans e.symm).toMonoidHom (f.trans e.symm).surjective
    obtain ⟨t, ht⟩ := cyc.exists_generator
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (ht ⟨u, hu⟩)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (ht ⟨v, hv⟩)
    refine h (congrArg Subtype.val (?_ : (⟨u, hu⟩ : K) * ⟨v, hv⟩ = ⟨v, hv⟩ * ⟨u, hu⟩))
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  obtain ⟨a, b, hab⟩ := large
  -- the rank is at most two
  have only : ∀ y : Y, y = a ∨ y = b := by
    by_contra! c
    obtain ⟨y, ya, yb⟩ := c
    have inj : Function.Injective ![a, b, y] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    -- `F(Y)` maps onto `F₃`
    obtain ⟨p, hp⟩ := (maps_between_free_groups.1 Y (Fin 3)).mpr
      (Cardinal.lift_mk_le'.mpr ⟨⟨_, inj⟩⟩)
    -- `F₂` maps onto `K`
    let q : FreeGroup (Fin 2) →* G := FreeGroup.lift ![u, v]
    have hq : q.range = K := by
      rw [FreeGroup.range_lift_eq_closure]
      simp [K, Matrix.range_cons, Set.pair_comm]
    let q' : FreeGroup (Fin 2) →* K := q.codRestrict K fun x => hq ▸ ⟨x, rfl⟩
    have hq' : Function.Surjective q' := fun ⟨x, hx⟩ => by
      obtain ⟨w, hw⟩ : x ∈ q.range := hq ▸ hx
      exact ⟨w, Subtype.ext hw⟩
    -- so two elements would generate `F₃`
    exact (maps_between_free_groups.{0, 0}.2.2.1 2 3).2.1 (by omega)
      ⟨(p.comp e.toMonoidHom).comp q', (hp.comp e.surjective).comp hq'⟩
  have bij : Function.Bijective ![a, b] := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro y
      rcases only y with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  exact ⟨(FreeGroupBasis.ofRepr e).reindex (Equiv.ofBijective _ bij).symm⟩

/-- `grp.free.abelian-subgroups-cyclic.proof-free-and-abelian-means-rank-at-most-one`. In a free
group every abelian subgroup is trivial or infinite cyclic, and two elements that do not commute
generate a subgroup that is free of rank two. -/
theorem abelian_subgroups_and_pairs (G : Type*) [Group G] [IsFreeGroup G] :
    (∀ K : Subgroup G, (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) → K = ⊥ ∨ (IsCyclic K ∧ Infinite K)) ∧
    ∀ u v : G, u * v ≠ v * u → Nonempty (FreeGroupBasis (Fin 2) (Subgroup.closure {u, v})) :=
  ⟨abelian, noncommuting⟩

end Arche.Lessons.GroupProofs.FreeCentralisers1.AbelianByRank
