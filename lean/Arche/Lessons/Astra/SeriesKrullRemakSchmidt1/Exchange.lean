import Mathlib
import Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
import Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Exchange
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.GroupSeries.RemakCentralAutomorphisms Arche.Lessons.GroupSeries.CompositionSeriesChainConditions
open Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
variable {G : Type*} [Group G]

open Arche.Lessons.GroupSeries

/- Adapt the projection calculations of RemakDecompositionTools.exchange_one
to a second family with no global indecomposability hypothesis. -/
structure Family {s : ℕ} (H : Fin s → Subgroup G) : Prop where
  normal : ∀ i, (H i).Normal
  independent : iSupIndep H
  generate : ⨆ i, H i = ⊤

variable {s : ℕ} {H L : Subgroup G} {K : Fin s → Subgroup G}

lemma Family.pair (d : Family K) (i : Fin s) : IsDirectProduct (K i) (others K i) := by
  refine ⟨d.normal i, others_normal d.normal i, eq_top_iff.2 ?_, disjoint_iff.1 (d.independent i)⟩
  rw [← d.generate]
  refine iSup_le fun j => ?_
  by_cases e : j = i
  · exact e ▸ le_sup_left
  · exact (le_others e).trans le_sup_right

lemma Family.pr_mem (d : Family K) (i : Fin s) (x : G) : pr K i x ∈ K i :=
  (proj_spec (d.pair i) x).1

lemma Family.pr_normal (d : Family K) (i : Fin s) : NormalEnd (pr K i) :=
  proj_normal (d.pair i)

lemma Family.commute (d : Family K) {i j : Fin s} (ne : i ≠ j) {x y : G}
    (hx : x ∈ K i) (hy : y ∈ K j) : x*y = y*x :=
  factors_commute (d.pair i) hx (le_others ne.symm hy)

lemma Family.prod_components (d : Family K) (x : G) : (List.ofFn fun i => pr K i x).prod = x := by
  obtain ⟨t, ht, _⟩ := exists_sum (pr K) fun i j hij u v =>
    d.commute hij (d.pr_mem i u) (d.pr_mem j v)
  have eq : (⊤ : Subgroup G) ≤ t.eqLocus (MonoidHom.id G) := by
    rw [← d.generate]
    refine iSup_le fun i y hy => ?_
    change t y = y
    rw [ht, prod_ofFn_eq i (fun j => pr K j y) fun j hj => (proj_eq_one (d.pair j)).2 (le_others hj.symm hy)]
    exact proj_left (d.pair i) hy
  rw [← ht]
  exact eq (Subgroup.mem_top x)

noncomputable def roundTrip (h : IsDirectProduct H L) (K : Fin s → Subgroup G) (j : Fin s) : H →* H :=
  (((proj H L).comp (pr K j)).comp H.subtype).codRestrict H fun _ => (proj_spec h _).1

lemma first (h : IsDirectProduct H L) (hK : Family K) :
    let f := roundTrip h K
    (∀ j, NormalEnd (f j)) ∧
    (∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x) ∧
    (∀ x : H, (List.ofFn fun j => f j x).prod = x) ∧
    (Indecomposable H → MaxOn H Subgroup.Normal → MinOn H Subgroup.Normal →
      ∃ j, Function.Bijective (f j)) := by
  intro f
  have hsum : ∀ x : H, (List.ofFn fun j => f j x).prod = x := fun x => by
    have h1 := congrArg (proj H L) (hK.prod_components (x : G))
    rw [map_list_prod, List.map_ofFn] at h1
    refine Subtype.ext ?_
    change H.subtype _ = _
    rw [map_list_prod, List.map_ofFn]
    exact h1.trans (proj_left h x.2)

  have nc : ∀ j, NormalEnd (f j) := fun j g x => Subtype.ext (by
    change proj H L (pr K j (g * x * (g : G)⁻¹)) = g * proj H L (pr K j x) * (g : G)⁻¹
    rw [hK.pr_normal,proj_normal h])
  have comm : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x :=
    fun i j hij x y => Subtype.ext (by
      change proj H L _ * proj H L _ = proj H L _ * proj H L _
      rw [← map_mul,← map_mul,hK.commute hij (hK.pr_mem i _) (hK.pr_mem j _)])
  refine ⟨nc,comm,hsum,fun hi a b => exists_bijective hi a b f comm nc ?_⟩
  rw [show (fun x => (List.ofFn fun i => f i x).prod) = id from funext hsum]
  exact Function.bijective_id

lemma selected (h : IsDirectProduct H L) (hK : Family K) [Nontrivial H]
    (j : Fin s) (ind : Indecomposable (K j)) (hj : Function.Bijective (roundTrip h K j)) :
    Set.BijOn (pr K j) H (K j) ∧ Set.BijOn (proj H L) (K j) H ∧
      IsDirectProduct (K j) L ∧ K j ⊓ L = ⊥ ∧ ¬ K j ≤ L := by
  have fval (j : Fin s) (x : H) : ((roundTrip h K j x : H) : G) = proj H L (pr K j x) := rfl
  have inj : ∀ x ∈ H, proj H L (pr K j x) = 1 → x = 1 := fun x hx e =>
    congrArg Subtype.val (hj.1 (a₁ := ⟨x, hx⟩) (a₂ := 1) (Subtype.ext (by
      rw [fval, map_one]; exact e)))
  have surj : ∀ y ∈ H, ∃ x ∈ H, proj H L (pr K j x) = y := fun y hy => by
    obtain ⟨x, hx⟩ := hj.2 ⟨y, hy⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  have hle : H.map (pr K j) ≤ K j := by rintro _ ⟨x, _, rfl⟩; exact hK.pr_mem j x
  have hd : IsDirectProduct ((H.map (pr K j)).subgroupOf (K j)) (L.subgroupOf (K j)) := by
    refine ⟨(NormalEndomorphisms.map_normal (hK.pr_normal j) h.1).subgroupOf _,
      h.2.1.subgroupOf _, eq_top_iff.2 fun k _ => ?_, (Subgroup.eq_bot_iff_forall _).2 ?_⟩
    · obtain ⟨x, hx, e⟩ := surj _ (proj_spec h k).1
      have h1 : (⟨pr K j x, hK.pr_mem j x⟩ : K j) ∈ (H.map (pr K j)).subgroupOf (K j) :=
        ⟨x, hx, rfl⟩
      have h2 : (⟨pr K j x, hK.pr_mem j x⟩ : K j)⁻¹ * k ∈ L.subgroupOf (K j) := by
        change (pr K j x)⁻¹ * (k : G) ∈ L
        rw [← proj_eq_one h, map_mul, map_inv, e, inv_mul_cancel]
      have := mul_mem (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2)
      rwa [mul_inv_cancel_left] at this
    · rintro ⟨_, hk⟩ ⟨⟨x, hx, rfl⟩, hl⟩
      refine Subtype.ext ?_
      change pr K j x = 1
      rw [inj x hx ((proj_eq_one h).2 hl), map_one]
  have hne : (H.map (pr K j)).subgroupOf (K j) ≠ ⊥ := fun e => by

    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have hm : (⟨pr K j x, hK.pr_mem j x⟩ : K j) ∈ (H.map (pr K j)).subgroupOf (K j) :=
      ⟨x, x.2, rfl⟩
    rw [e, Subgroup.mem_bot] at hm
    exact hx (Subtype.ext (inj x x.2 (by
      rw [show pr K j x = 1 from congrArg Subtype.val hm, map_one])))
  have hbot : L.subgroupOf (K j) = ⊥ := by
    by_contra hc
    exact ind.2 ⟨_, _, hne, hc, hd⟩
  have htop : (H.map (pr K j)).subgroupOf (K j) = ⊤ := by
    have := hd.2.2.1; rwa [hbot, sup_bot_eq] at this

  have dis : K j ⊓ L = ⊥ := by
    rw [inf_comm]; exact disjoint_iff.1 (Subgroup.subgroupOf_eq_bot.1 hbot)
  have notle : ¬ K j ≤ L := fun e => (Subgroup.nontrivial_iff_ne_bot (K j)).mp ind.1
    ((inf_eq_left.mpr e).symm.trans dis)
  refine ⟨⟨fun x _ => hK.pr_mem j x, fun x hx y hy e => ?_, fun k hk => ?_⟩,
    ⟨fun x _ => (proj_spec h x).1,fun x hx y hy eq => ?_,fun y hy => ?_⟩,
    ⟨hK.normal j,h.2.1,eq_top_iff.2 fun g _ => ?_,dis⟩,dis,notle⟩
  · have := inj (x * y⁻¹) (mul_mem hx (inv_mem hy)) (by
      rw [map_mul, map_inv, e, mul_inv_cancel, map_one])
    exact mul_inv_eq_one.1 this
  · exact Subgroup.subgroupOf_eq_top.1 htop hk
  · apply mul_inv_eq_one.mp
    apply Subgroup.mem_bot.mp
    rw [← dis]
    exact ⟨(K j).mul_mem hx ((K j).inv_mem hy),(proj_eq_one h).mp (by rw [map_mul,map_inv,eq,mul_inv_cancel])⟩
  · obtain ⟨x,_,e⟩ := surj y hy
    exact ⟨_,hK.pr_mem j x,e⟩
  · obtain ⟨x, _, e⟩ := surj _ (proj_spec h g).1
    have h2 : (pr K j x)⁻¹ * g ∈ L := by
      rw [← proj_eq_one h, map_mul, map_inv, e, inv_mul_cancel]
    have := mul_mem (Subgroup.mem_sup_left (hK.pr_mem j x)) (Subgroup.mem_sup_right h2)
    rwa [mul_inv_cancel_left] at this

theorem certificate :
    (type_of% (@first)) ∧ (type_of% (@selected)) ∧ (type_of% (@exchange)) :=
  ⟨@first,@selected,@exchange⟩

end Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Exchange
