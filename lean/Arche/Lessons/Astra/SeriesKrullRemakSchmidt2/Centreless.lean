import Arche.Lessons.GroupSeries.RemakDecompositionTools
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt2.Centreless

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Subgroup

universe u v w

variable {G : Type u} [Group G] {A B K M : Subgroup G}

/-- The part inside M of an element centralising M is central in the whole group. -/
lemma recover (hz : center G = ⊥) (h : IsDirectProduct K M) :
    centralizer (M : Set G) = K := by
  have inc : K ≤ centralizer (M : Set G) := fun _ hk =>
    mem_centralizer_iff.mpr fun _ hm => (factors_commute h hk hm).symm
  refine le_antisymm ?_ inc
  intro g hg
  obtain ⟨k,hk,m,hm,rfl⟩ := exists_mul h g
  have cm : m ∈ centralizer (M : Set G) := by
    simpa using (centralizer (M : Set G)).mul_mem (inv_mem (inc hk)) hg
  have z : m ∈ center G := by
    apply mem_center_iff.mpr
    intro g
    obtain ⟨a,ha,b,hb,rfl⟩ := exists_mul h g
    rw [mul_assoc, mem_centralizer_iff.mp cm b hb, ← mul_assoc, factors_commute h ha hm,
      mul_assoc]
  rw [hz, mem_bot] at z
  simpa [z] using hk

/-- The first component commutes with both parts of every element of M. -/
lemma component (hz : center G = ⊥) (h : IsDirectProduct A B)
    (h' : IsDirectProduct K M) {x : G} (hx : x ∈ K) : proj A B x ∈ K := by
  rw [← recover hz h']
  apply mem_centralizer_iff.mpr
  intro m hm
  let p := proj A B
  have e : p m * p x = p x * p m := by
    rw [← map_mul, ← map_mul, factors_commute h' hx hm]
  have f : (p m)⁻¹*m * p x = p x * ((p m)⁻¹*m) :=
    (factors_commute h (proj_spec h x).1 (proj_spec h m).2).symm
  change m * p x = p x * m
  calc
    _ = p m * (((p m)⁻¹*m) * p x) := by group
    _ = _ := by rw [f, ← mul_assoc, e]; group

/-- As subgroups of K, these are the intersections K ∩ A and K ∩ B. -/
lemma split_of_component (h : IsDirectProduct A B)
    (pres : ∀ x ∈ K, proj A B x ∈ K) :
    IsDirectProduct (A.subgroupOf K) (B.subgroupOf K) := by
  have := h.1
  have := h.2.1
  refine ⟨inferInstance, inferInstance, eq_top_iff.mpr ?_, eq_bot_iff.mpr ?_⟩
  · intro x _
    let a : K := ⟨proj A B x, pres x x.property⟩
    have ha : a ∈ A.subgroupOf K := (proj_spec h x).1
    have hb : a⁻¹*x ∈ B.subgroupOf K := (proj_spec h x).2
    have hh := (A.subgroupOf K ⊔ B.subgroupOf K).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
    simpa using hh
  · intro x hx
    have hx' : x.val ∈ A ⊓ B := ⟨hx.1,hx.2⟩
    rw [h.2.2.2, mem_bot] at hx'
    exact mem_bot.mpr (Subtype.ext hx')

lemma splitting (hz : center G = ⊥) (h : IsDirectProduct A B) (h' : IsDirectProduct K M) :
    IsDirectProduct (A.subgroupOf K) (B.subgroupOf K) :=
  split_of_component h (fun _ => component hz h h')

lemma either_side (ind : Indecomposable K)
    (s : IsDirectProduct (A.subgroupOf K) (B.subgroupOf K)) : K ≤ A ∨ K ≤ B := by
  by_cases a : A.subgroupOf K = ⊥
  · right
    apply subgroupOf_eq_top.mp
    simpa only [a, bot_sup_eq] using s.2.2.1
  have b : B.subgroupOf K = ⊥ := by
    by_contra hb
    exact ind.2 ⟨_, _, a, hb, s⟩
  left
  apply subgroupOf_eq_top.mp
  simpa only [b, sup_bot_eq] using s.2.2.1

variable {ι : Type v} {κ : Type w} {H : ι → Subgroup G} {L : κ → Subgroup G}

/-- If all components vanish then the element commutes with each factor and
    hence with G. This argument does not even require a finite index type. -/
lemma occurs (hz : center G = ⊥) (hH : IsRemak H) (ind : Indecomposable K)
    (fac : IsDirectFactor K) : K ∈ Set.range H := by
  obtain ⟨M,h⟩ := fac
  have nz : K ≠ ⊥ := (nontrivial_iff_ne_bot K).mp ind.1
  have inside : ∃ i, K ≤ H i := by
    by_contra! hn
    have other (i) : K ≤ others H i :=
      (either_side ind (splitting hz (hH.isDirectProduct i) h)).resolve_left (hn i)
    apply nz
    rw [← hz]
    refine le_antisymm ?_ (by rw [hz]; exact bot_le)
    intro x hx
    have cj : (⊤ : Subgroup G) ≤ centralizer ({x} : Set G) := by
      rw [← hH.generate]
      refine iSup_le fun i y hy => mem_centralizer_iff.mpr ?_
      rintro _ rfl
      exact (factors_commute (hH.isDirectProduct i) hy (other i hx)).symm
    exact mem_center_iff.mpr fun y => (mem_centralizer_iff.mp (cj (mem_top y)) x rfl).symm
  obtain ⟨i,ki⟩ := inside
  -- Dedekind's step. In H i the K-component is in H i since K ≤ H i.
  have split : IsDirectProduct (K.subgroupOf (H i)) (M.subgroupOf (H i)) :=
    split_of_component h (fun x _ => ki (proj_spec h x).1)
  refine ⟨i,le_antisymm ((either_side (hH.indecomposable i) split).resolve_right ?_) ki⟩
  intro im
  exact nz (eq_bot_iff.mpr ((le_inf le_rfl (ki.trans im)).trans h.2.2.2.le))

theorem certificate (hz : center G = ⊥) :
    (∀ A B K M : Subgroup G, IsDirectProduct A B → IsDirectProduct K M →
      IsDirectProduct (A.subgroupOf K) (B.subgroupOf K)) ∧
    (∀ H : ι → Subgroup G, IsRemak H → ∀ K : Subgroup G, Indecomposable K →
      IsDirectFactor K → K ∈ Set.range H) ∧
    ∀ (H : ι → Subgroup G) (L : κ → Subgroup G), IsRemak H → IsRemak L →
      Set.range H = Set.range L := by
  refine ⟨fun _ _ _ _ => splitting hz, fun _ h _ => occurs hz h, ?_⟩
  intro H L h l
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact occurs hz l (h.indecomposable i) ⟨_,h.isDirectProduct i⟩
  · rintro _ ⟨i,rfl⟩
    exact occurs hz h (l.indecomposable i) ⟨_,l.isDirectProduct i⟩

end Arche.Lessons.Astra.SeriesKrullRemakSchmidt2.Centreless
