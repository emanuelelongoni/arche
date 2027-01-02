import Mathlib
import Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Factors
open Arche.Lessons.GroupSeries.SimplePowers (IsInternalProduct)
open Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts
open Subgroup (center centralizer)
variable {G : Type*} [Group G] {k : ℕ} {S : Fin k → Subgroup G}

private theorem separate (h : IsInternalProduct S) {i j : Fin k} (ij : i ≠ j) :
    S i ⊓ S j = ⊥ ∧ ∀ a ∈ S i, ∀ b ∈ S j, a*b = b*a := by
  have dis : S i ⊓ S j = ⊥ := by
    apply bot_unique
    intro y hy
    have e := (coord_self h hy.1).symm.trans (coord_other h ij hy.2)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val e)
  exact ⟨dis,fun _ ha _ hb => commute_of_inf (h.normal i) (h.normal j) dis ha hb⟩

private theorem conjugate (h : IsInternalProduct S) (x : G) (i : Fin k) (a : G) (ha : a ∈ S i) :
    x*a*x⁻¹ = (coord h i x : G)*a*(coord h i x : G)⁻¹ := by
  let z := (coord h i x : G)⁻¹*x
  have hz : z ∈ part S {j | j ≠ i} := by
    apply (mem_part_iff h).mpr
    intro j hj
    have eq : j = i := by simpa using hj
    subst j
    simp [z,coord_self h (coord h i x).property]
  have sub : part S {j | j ≠ i} ≤ centralizer {a} := by
    refine iSup₂_le fun j hj b hb => Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ rfl
    exact (separate h (Ne.symm hj)).2 _ ha b hb
  have comm := Subgroup.mem_centralizer_iff.mp (sub hz) a (Set.mem_singleton _)
  have e : x = (coord h i x : G) * z := by simp [z]
  calc
    _ = ((coord h i x : G)*z)*a*((coord h i x : G)*z)⁻¹ := by rw [← e]
    _ = _ := by rw [mul_assoc _ z a, ← comm, mul_inv_rev]; group

private theorem lifted (h : IsInternalProduct S) (i : Fin k) (L : Subgroup (S i)) (hn : L.Normal) :
    (L.map (S i).subtype).Normal := by
  constructor
  rintro _ ⟨a,ha,rfl⟩ x
  exact ⟨_,hn.conj_mem a ha (coord h i x),(conjugate h x i a a.property).symm⟩

private theorem central (h : IsInternalProduct S) (x : G) (i : Fin k) :
    x ∈ centralizer (S i : Set G) ↔ coord h i x ∈ center (S i) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
  have eq (a : G) (ha : a ∈ S i) :
      a*x = x*a ↔ a*(coord h i x : G) = (coord h i x : G)*a := by
    rw [eq_comm, ← mul_inv_eq_iff_eq_mul, conjugate h x i a ha, mul_inv_eq_iff_eq_mul, eq_comm]
  exact ⟨fun hx a => Subtype.ext ((eq a a.property).mp (hx a a.property)),
    fun hx a ha => (eq a ha).mpr (congrArg Subtype.val (hx ⟨a,ha⟩))⟩

private theorem allcentral (h : IsInternalProduct S) (x : G) :
    x ∈ center G ↔ ∀ i, coord h i x ∈ center (S i) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · exact fun hx i => (central h x i).mp (Subgroup.mem_centralizer_iff.mpr (fun a _ => hx a))
  · intro hx a
    have sub : (⨆ i, S i) ≤ centralizer {x} := by
      refine iSup_le fun i b hb => Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ rfl
      exact (Subgroup.mem_centralizer_iff.mp ((central h _ i).mpr (hx i)) b hb).symm
    rw [h.generate] at sub
    exact (Subgroup.mem_centralizer_iff.mp (sub (Subgroup.mem_top a)) x (Set.mem_singleton _)).symm

private theorem product (h : IsInternalProduct S) :
    ∃ e : (∀ i, center (S i)) ≃* center G,
      ∀ u, (e u : G) = multiply h (fun i => (u i).val) := by
  let f : (∀ i, center (S i)) →* center G := {
    toFun u := ⟨multiply h (fun i => (u i).val), (allcentral h _).mpr (by
      intro i
      change (multiply h).symm (multiply h _) i ∈ _
      rw [MulEquiv.symm_apply_apply]
      exact (u i).property)⟩
    map_one' := Subtype.ext (map_one (multiply h))
    map_mul' u v := Subtype.ext (map_mul (multiply h) (fun i => (u i).val) (fun i => (v i).val)) }
  have inj : Function.Injective f := by
    intro u v eq
    have e : multiply h (fun i => (u i).val) = multiply h (fun i => (v i).val) := congrArg Subtype.val eq
    exact funext fun i => Subtype.ext (congrFun ((multiply h).injective e) i)
  have sur : Function.Surjective f := fun x =>
    ⟨fun i => ⟨coord h i x, (allcentral h x).mp x.property i⟩, Subtype.ext (multiply_coord h x)⟩
  exact ⟨MulEquiv.ofBijective f ⟨inj,sur⟩, fun _ => rfl⟩

theorem other_factors_commute (h : IsInternalProduct S) :
    (∀ i j, i ≠ j → S i ⊓ S j = ⊥ ∧ ∀ a ∈ S i, ∀ b ∈ S j, a*b = b*a) ∧
    (∀ x : G, ∀ i, ∀ a ∈ S i, x*a*x⁻¹ = (coord h i x : G)*a*(coord h i x : G)⁻¹) ∧
    (∀ i, ∀ L : Subgroup (S i), L.Normal → (L.map (S i).subtype).Normal) ∧
    (∀ x : G, ∀ i, x ∈ centralizer (S i : Set G) ↔ coord h i x ∈ center (S i)) ∧
    (∀ x : G, x ∈ center G ↔ ∀ i, coord h i x ∈ center (S i)) ∧
    ∃ e : (∀ i, center (S i)) ≃* center G, ∀ u, (e u : G) = multiply h (fun i => (u i).val) :=
  ⟨fun _ _ => separate h, conjugate h, lifted h, central h, allcentral h, product h⟩

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Factors
