import Mathlib
import Arche.Lessons.GroupSeries.Defs

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Intersect
open Arche.Lessons.GroupSeries.Defs
universe u
variable {A S : Type u} [Group A] [Group S]

private lemma chooseK [Finite A] [Nontrivial A] :
    ∃ (K : Subgroup A) (_ : K.Normal), IsSimpleGroup (A ⧸ K) := by
  classical
  let := Fintype.ofFinite (Subgroup A)
  let C := Finset.univ.filter fun L : Subgroup A => L.Normal ∧ L ≠ ⊤
  obtain ⟨K,hK,maxK⟩ := C.exists_max_image (fun L => Nat.card L)
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, bot_ne_top⟩⟩
  obtain ⟨_, hn, hp⟩ := Finset.mem_filter.mp hK
  refine ⟨K, hn, (isSimpleGroup_iff _).mpr ⟨QuotientGroup.nontrivial_iff.mpr hp, ?_⟩⟩
  intro Q hQ
  let f := QuotientGroup.mk' K
  have sur := QuotientGroup.mk'_surjective K
  have le : K ≤ Q.comap f := by
    intro x hx
    change f x ∈ Q
    rw [show f x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Q.one_mem
  by_cases eq : Q.comap f = ⊤
  · right
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := sur y
    exact (show x ∈ Q.comap f by rw [eq]; trivial)
  left
  have bound := maxK (Q.comap f) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hQ.comap f, eq⟩)
  have e := le.eq_of_not_lt fun h => (Subgroup.card_lt_of_lt h).not_ge bound
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := sur y
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr
    (e.symm ▸ (show x ∈ Q.comap f from hy)))

private lemma maximal [IsSimpleGroup S] (f : A →* S) (sur : Function.Surjective f) :
    MaximalNormal f.ker := by
  refine ⟨inferInstance, ?_, fun M hn le => ?_⟩
  · intro e
    obtain ⟨y,hy⟩ := exists_ne (1 : S)
    obtain ⟨x,rfl⟩ := sur y
    exact hy (show x ∈ f.ker by rw [e]; trivial)
  let := hn.map f sur
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (M.map f) with h|h
  · exact Or.inl (le_antisymm (fun x hx =>
      Subgroup.mem_bot.mp (h ▸ (show f x ∈ M.map f from ⟨x,hx,rfl⟩))) le)
  · right
    have e := Subgroup.comap_map_eq_self le
    rw [h, Subgroup.comap_top] at e
    exact e.symm

def D (s : Finset (A →* S)) := ⨅ f ∈ s, MonoidHom.ker f

lemma memD (s : Finset (A →* S)) (x : A) :
    x ∈ D s ↔ ∀ f ∈ s, f x = 1 := by simp [D, Subgroup.mem_iInf, MonoidHom.mem_ker]

private lemma simultaneous [IsSimpleGroup S] (s : Finset (A →* S))
    (sur : ∀ f ∈ s, Function.Surjective f)
    (short : ∀ t : Finset (A →* S), t ⊆ s → D t = ⊥ → s.card ≤ t.card)
    (y : (A →* S) → S) (t : Finset (A →* S)) (sub : t ⊆ s)
    (triv : D s = ⊥) : ∃ x : A, ∀ f ∈ t, f x = y f := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert f t hf ih =>
    obtain ⟨x,hx⟩ := ih ((Finset.insert_subset_iff.mp sub).2)
    have fs := (Finset.insert_subset_iff.mp sub).1
    have outside : ¬ D t ≤ f.ker := by
      intro le
      have e : D (s.erase f) = ⊥ := by
        apply bot_unique
        rw [← triv]
        intro z hz
        rw [memD] at hz ⊢
        intro g hg
        by_cases eq : g = f
        · subst g
          exact le ((memD t z).mpr fun a ha => hz a (Finset.mem_erase.mpr
            ⟨fun e => hf (e ▸ ha), sub (Finset.mem_insert_of_mem ha)⟩))
        exact hz g (Finset.mem_erase.mpr ⟨eq,hg⟩)
      exact (Finset.card_erase_lt_of_mem fs).not_ge (short _ (Finset.erase_subset _ _) e)
    have dn : (D t).Normal := by
      constructor
      intro z hz a
      exact (memD _ _).mpr fun g hg => by rw [map_mul,map_mul,map_inv,(memD _ _).mp hz g hg,mul_one,mul_inv_cancel]
    have top : D t ⊔ f.ker = ⊤ :=
      ((maximal f (sur f fs)).2.2 _ (by infer_instance) le_sup_right).resolve_left
        (fun e => outside (sup_eq_right.mp e))
    obtain ⟨w,hw⟩ := sur f fs (y f)
    obtain ⟨d,hd,k,hk,e⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show x⁻¹*w ∈ D t ⊔ f.ker by rw [top]; trivial)
    refine ⟨x*d, fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl|h
    · rw [← hw, show w = x*d*k by rw [mul_assoc,e,mul_inv_cancel_left], map_mul _ _ k,
        MonoidHom.mem_ker.mp hk, mul_one]
    · rw [map_mul, (memD _ _).mp hd g h, mul_one, hx g h]

private lemma power [IsSimpleGroup S] [Nontrivial A] (F : Finset (A →* S))
    (sur : ∀ f ∈ F, Function.Surjective f) (triv : D F = ⊥) :
    ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃* (Fin n → S)) := by
  classical
  obtain ⟨s,hs,minimal⟩ := (F.powerset.filter fun t => D t = ⊥).exists_min_image
    Finset.card ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,triv⟩⟩
  obtain ⟨sub,ds⟩ := Finset.mem_filter.mp hs
  have sub' := Finset.mem_powerset.mp sub
  have short (t) (ht : t ⊆ s) (dt : D t = ⊥) : s.card ≤ t.card :=
    minimal _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.trans sub'), dt⟩)
  have ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at ds
    simp [D] at ds
  let e := s.equivFin
  let ψ : A →* (Fin s.card → S) := MonoidHom.pi fun i => (e.symm i).val
  have ker : ψ.ker = ⊥ := by
    apply bot_unique
    rw [← ds]
    intro a ha
    apply (memD _ _).mpr
    intro f hf
    have eq := congrFun (MonoidHom.mem_ker.mp ha) (e ⟨f,hf⟩)
    change (e.symm (e ⟨f,hf⟩)).val a = 1 at eq
    simpa using eq
  refine ⟨s.card, Finset.card_pos.mpr ne, ⟨MulEquiv.ofBijective ψ
    ⟨ψ.ker_eq_bot_iff.mp ker, ?_⟩⟩⟩
  intro v
  let y (f : A →* S) := if h : f ∈ s then v (e ⟨f,h⟩) else 1
  obtain ⟨x,hx⟩ := simultaneous s (fun f hf => sur f (sub' hf)) short y s le_rfl ds
  refine ⟨x, funext fun i => ?_⟩
  change (e.symm i).val x = v i
  rw [hx _ (e.symm i).property]
  simp [y]

theorem intersect {G : Type u} [Group G] (N : Subgroup G) [Finite N] (mn : MinimalNormal N) :
    ∃ (K : Subgroup N) (_ : K.Normal), IsSimpleGroup (N ⧸ K) ∧
      ∃ n : ℕ, 1 ≤ n ∧ Nonempty (N ≃* (Fin n → N ⧸ K)) := by
  classical
  let : N.Normal := mn.1
  let : Nontrivial N := N.nontrivial_iff_ne_bot.mpr mn.2.1
  obtain ⟨K,hn,hs⟩ := chooseK (A := N)
  let q := QuotientGroup.mk' K
  let f (g : G) := q.comp (MulAut.conjNormal g : MulAut N).toMonoidHom
  let : Finite (N →* (N ⧸ K)) := Finite.of_injective (fun p : N →* (N ⧸ K) => (p : N → N ⧸ K)) (fun p q h => MonoidHom.ext (congrFun h))
  let : Fintype (N →* (N ⧸ K)) := Fintype.ofFinite _
  let F := (Set.range f).toFinset
  have mem (g : G) : f g ∈ F := Set.mem_toFinset.mpr ⟨g,rfl⟩
  have sur (g : G) : Function.Surjective (f g) :=
    (QuotientGroup.mk'_surjective K).comp (MulAut.conjNormal g : MulAut N).surjective
  -- Here ker (f g) is the conjugate by g⁻¹. Its quotient coordinates
  -- are already transported back to the fixed simple group N/K.
  have conjugate (g : G) :
      (f g).ker = K.map (MulAut.conjNormal g : MulAut N).symm.toMonoidHom ∧
      ∃ e : N ⧸ (f g).ker ≃* N ⧸ K, ∀ x : N, e (↑x) = f g x := by
    refine ⟨?_, QuotientGroup.quotientKerEquivOfSurjective _ (sur g), fun _ => rfl⟩
    ext x
    change q ((MulAut.conjNormal g : MulAut N) x) = 1 ↔ _
    rw [show ∀ a : N, q a = 1 ↔ a ∈ K from fun a => QuotientGroup.eq_one_iff a]
    constructor
    · intro hx
      exact ⟨_,hx,MulEquiv.symm_apply_apply _ _⟩
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
  refine ⟨K,hn,hs,power F ?_ ?_⟩
  · intro a ha
    obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp ha
    obtain ⟨_,e,val⟩ := conjugate g
    intro y
    obtain ⟨u,rfl⟩ := e.surjective y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (f g).ker u
    exact ⟨x,(val x).symm⟩
  have norm : ((D F).map N.subtype).Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    refine ⟨MulAut.conjNormal g x, (memD _ _).mpr ?_, rfl⟩
    intro a ha
    obtain ⟨u,rfl⟩ := Set.mem_toFinset.mp ha
    have e := (memD _ _).mp hx _ (mem (u*g))
    simpa [f,map_mul] using e
  have le : (D F).map N.subtype ≤ N := by rintro _ ⟨x,_,rfl⟩; exact x.property
  rcases mn.2.2 _ norm le with bot|top
  · apply bot_unique
    intro x hx
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp
      (bot ▸ (show (x : G) ∈ (D F).map N.subtype from ⟨x,hx,rfl⟩))))
  · obtain ⟨y,hy⟩ := exists_ne (1 : N ⧸ K)
    obtain ⟨x,rfl⟩ := sur 1 y
    obtain ⟨z,hz,eq⟩ := (show (x : G) ∈ (D F).map N.subtype by rw [top]; exact x.property)
    have zx : z = x := Subtype.ext eq
    exact (hy (zx ▸ (memD _ _).mp hz _ (mem 1))).elim

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Intersect
