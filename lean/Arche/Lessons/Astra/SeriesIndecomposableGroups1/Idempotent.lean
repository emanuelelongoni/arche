import Arche.Lessons.GroupSeries.RemakDecompositionTools

namespace Arche.Lessons.Astra.SeriesIndecomposableGroups1.Idempotent

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open scoped Pointwise

variable {G : Type*} [Group G] {H K : Subgroup G} {f : G →* G}

def Projects (H K : Subgroup G) (f : G →* G) : Prop :=
  NormalEnd f ∧ (∀ x, f (f x) = f x) ∧ f.range = H ∧ f.ker = K

lemma split (e : ∀ x, f (f x) = f x) :
    f.ker.Normal ∧ f.ker ⊓ f.range = ⊥ ∧
    (f.ker : Set G) * (f.range : Set G) = Set.univ ∧
    (NormalEnd f ↔ f.range.Normal) := by
  have meet : f.ker ⊓ f.range = ⊥ := by
    apply bot_unique
    rintro x ⟨hx, y, rfl⟩
    exact Subgroup.mem_bot.mpr ((e y).symm.trans (MonoidHom.mem_ker.mp hx))
  have full : f.range ⊔ f.ker = ⊤ := by
    apply top_unique
    intro x _
    have hk : (f x)⁻¹ * x ∈ f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
    simpa using (f.range ⊔ f.ker).mul_mem
      (Subgroup.mem_sup_left (show f x ∈ f.range from ⟨x,rfl⟩)) (Subgroup.mem_sup_right hk)
  refine ⟨inferInstance, meet, ?_, ?_⟩
  · rw [← Subgroup.normal_mul, sup_comm, full, Subgroup.coe_top]
  · constructor
    · intro hn
      constructor
      rintro _ ⟨x,rfl⟩ g
      exact ⟨_, hn g x⟩
    · intro hn
      have d : IsDirectProduct f.range f.ker :=
        ⟨hn, inferInstance, full, (inf_comm _ _).trans meet⟩
      have eq : proj f.range f.ker = f := by
        ext x
        exact proj_unique d ⟨x,rfl⟩ (by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])
      exact eq ▸ proj_normal d

lemma coords (h : Projects H K f) (a b : G) (ha : a ∈ H) (hb : b ∈ K) :
    f (a*b) = a := by
  rw [← h.2.2.1] at ha
  rw [← h.2.2.2] at hb
  obtain ⟨x,rfl⟩ := ha
  rw [map_mul, h.2.1, MonoidHom.mem_ker.mp hb, mul_one]

lemma fromProjection (h : Projects H K f) : IsDirectProduct H K := by
  obtain ⟨hn,e,rfl,rfl⟩ := h
  obtain ⟨_,meet,full,n⟩ := split e
  have := n.mp hn
  rw [← Subgroup.mul_normal] at full
  exact ⟨this,inferInstance,(sup_comm _ _).trans (SetLike.coe_injective full),
    (inf_comm _ _).trans meet⟩

lemma projection (d : IsDirectProduct H K) : Projects H K (proj H K) := by
  refine ⟨proj_normal d, fun x => proj_left d (proj_spec d x).1, ?_, ?_⟩
  · ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact (proj_spec d y).1, fun hx => ⟨_,proj_left d hx⟩⟩
  · ext x
    exact proj_eq_one d

theorem certificate (G : Type*) [Group G] :
    (∀ H K : Subgroup G, (IsDirectProduct H K ↔ ∃! f, Projects H K f) ∧
      (∀ f, Projects H K f → IsDirectProduct H K ∧
        ∀ a b, a ∈ H → b ∈ K → f (a*b) = a)) ∧
    (∀ f : G →* G, (∀ x, f (f x) = f x) →
      f.ker.Normal ∧ f.ker ⊓ f.range = ⊥ ∧
      (f.ker : Set G) * (f.range : Set G) = Set.univ ∧ (NormalEnd f ↔ f.range.Normal)) ∧
    (Nontrivial G → (Indecomposable G ↔ ∀ f : G →* G, NormalEnd f →
      (∀ x, f (f x) = f x) → f = MonoidHom.id G ∨ f = 1)) := by
  refine ⟨fun H K => ⟨⟨fun d => ⟨_,projection d,?_⟩,fun h => fromProjection h.exists.choose_spec⟩,
    fun _ e => ⟨fromProjection e, coords e⟩⟩, fun _ => split, ?_⟩
  · intro f hf
    ext x
    obtain ⟨a,ha,b,hb,rfl⟩ := exists_mul d x
    exact (coords hf a b ha hb).trans (coords (projection d) a b ha hb).symm
  · intro nt
    constructor
    · intro ind f hn e
      have d := fromProjection (show Projects f.range f.ker f from ⟨hn,e,rfl,rfl⟩)
      by_cases h : f.range = ⊥
      · right
        ext x
        exact Subgroup.mem_bot.mp (h ▸ (show f x ∈ f.range from ⟨x,rfl⟩))
      · left
        have k : f.ker = ⊥ := Classical.byContradiction fun hk => ind.2 ⟨_,_,h,hk,d⟩
        ext x
        exact ((MonoidHom.ker_eq_bot_iff f).mp k) (e x)
    · intro test
      refine ⟨nt, ?_⟩
      rintro ⟨H,K,hh,hk,d⟩
      have p := projection d
      rcases test _ p.1 p.2.1 with h|h
      · apply hk
        rw [← p.2.2.2,h]
        exact (MonoidHom.ker_eq_bot_iff _).mpr Function.injective_id
      · apply hh
        rw [← p.2.2.1,h]
        simp

end Arche.Lessons.Astra.SeriesIndecomposableGroups1.Idempotent
