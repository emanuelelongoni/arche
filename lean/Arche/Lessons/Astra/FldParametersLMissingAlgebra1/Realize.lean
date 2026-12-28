import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Regular
import Arche.Lessons.RiemannSurfaces.MonodromyCycles

namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Realize

open Set Topology Arche.Lessons.RiemannSurfaces MonodromyPlace MonodromyStandard
  MonodromyRestrict MonodromyLists MonodromyCycles
open scoped Manifold ContDiff

variable {k : ℕ} {G : Type*} [Group G]

theorem punctures (z : Fin k → ℂ) (hz : Function.Injective z) :
    ∃ s : Fin (k+1) → Sph, Function.Injective s ∧
      range s = insert OnePoint.infty (OnePoint.some '' range z) := by
  let s : Fin (k+1) → Sph := Fin.snoc (fun i => OnePoint.some (z i)) OnePoint.infty
  have last : s (Fin.last k) = OnePoint.infty := by simp [s]
  have init (i : Fin k) : s i.castSucc = OnePoint.some (z i) := by simp [s]
  refine ⟨s, ?_, ?_⟩
  · intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · rw [last,init] at h
      exact (OnePoint.infty_ne_coe _ h).elim
    · rw [last,init] at h
      exact (OnePoint.coe_ne_infty _ h).elim
    · rw [init,init] at h
      exact congrArg Fin.castSucc (hz (OnePoint.coe_injective h))
  · ext y
    constructor
    · rintro ⟨i,rfl⟩
      induction i using Fin.lastCases with
      | last => exact Or.inl last
      | cast i => exact Or.inr ⟨z i, ⟨i,rfl⟩, (init i).symm⟩
    · rintro (rfl | ⟨_,⟨i,rfl⟩,rfl⟩)
      · exact ⟨_,last⟩
      · exact ⟨_,init i⟩

/-- Removing infinity identifies the unbranched base with the punctured plane. -/
theorem plane {s : Fin (k+1) → Sph} {Z : Set ℂ}
    (hs : range s = insert OnePoint.infty (OnePoint.some '' Z)) :
    ∃ e : ↥(Zᶜ) ≃ₜ ↥(range s)ᶜ, ∀ z, (e z).1 = OnePoint.some z.1 := by
  let ι : ↥(Zᶜ) → Sph := fun z => z.1
  have emb : IsEmbedding ι := OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  have eq : range ι = (range s)ᶜ := by
    rw [hs]
    ext y
    constructor
    · rintro ⟨z,rfl⟩ (h | ⟨w,hw,e⟩)
      · exact OnePoint.coe_ne_infty _ h
      · exact z.2 (OnePoint.coe_injective e ▸ hw)
    · intro hy
      obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show y ≠ OnePoint.infty from
        fun h => hy (Or.inl h))
      exact ⟨⟨w, fun h => hy (Or.inr ⟨w,h,rfl⟩)⟩,rfl⟩
  exact ⟨emb.toHomeomorph.trans (Homeomorph.setCongr eq),fun _ => rfl⟩

theorem numbered (a : Fin k → G) (ha : Subgroup.closure (range a) = ⊤)
    {d : ℕ} (e : G ≃ Fin d) :
    Admissible (fun i => e.permCongr (Regular.perms a i)) := by
  obtain ⟨prod, -, trans⟩ := Regular.admissible a ha
  let φ := e.permCongrHom.toMonoidHom
  change Admissible (φ ∘ Regular.perms a)
  constructor
  · rw [← List.map_ofFn, ← map_list_prod, prod, map_one]
  · intro x y
    obtain ⟨p,hp,eq⟩ := trans (e.symm x) (e.symm y)
    rw [range_comp, ← MonoidHom.map_closure]
    refine ⟨φ p,⟨p,hp,rfl⟩,?_⟩
    change e (p (e.symm x)) = y
    rw [eq,e.apply_symm_apply]

theorem surface [Finite G] (a : Fin k → G) (ha : Subgroup.closure (range a) = ⊤) :
    ∃ (s : Fin (k + 1) → Sph), Function.Injective s ∧
      range s = insert OnePoint.infty (OnePoint.some '' range (fun i : Fin k => (i.val : ℂ))) ∧
      ∃ (b : ↥(range s)ᶜ) (γ : Fin (k + 1) → FundamentalGroup ↥(range s)ᶜ b), Standard s b γ ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
        (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (f : X → Sph),
        Ramified (range s) (Nat.card G) f ∧
        Describes γ f (fun i => (Finite.equivFin G).permCongr (Regular.perms a i)) := by
  obtain ⟨s,hs,r⟩ := punctures (fun i : Fin k => (i.val : ℂ))
    (fun i j h => Fin.ext (by simpa using h))
  let b : ↥(range s)ᶜ := ⟨OnePoint.some Complex.I, by
    rw [r]
    rintro (h | ⟨_,⟨i,rfl⟩,e⟩)
    · exact OnePoint.coe_ne_infty _ h
    · simpa using congrArg Complex.im (OnePoint.coe_injective e)⟩
  obtain ⟨γ,hγ⟩ := exists_standard hs b
  exact ⟨s,hs,r,b,γ,hγ,realised Nat.card_pos hγ (numbered a ha (Finite.equivFin G))⟩

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Realize
