import Arche.Lessons.Astra.ExtensionsExtensionProblem1.Shared

namespace Arche.Lessons.Astra.ExtensionsExtensionProblem1.Total

open Arche.Lessons.Astra.ExtensionsExtensionProblem1.Shared

variable {N G Q F ι : Type*} [Group N] [Group G] [Group Q] [Group F]

theorem realise (D : GroupExtension N F Q) (u : F ≃* G) {K : Subgroup G}
    (h : D.inl.range.map u.toMonoidHom = K) :
    ∃ E : GroupExtension N G Q, E.inl.range = K ∧ ∃ f : D.Equiv E, f.toMulEquiv = u := by
  obtain ⟨E,f,hf⟩ := transport D u
  refine ⟨E,?_,f,hf⟩
  rw [← carry f,hf,h]

/-- Every class has a representative lying over precisely one chosen kernel.
The sum of the local indices is therefore a disjoint sum, even for infinite groups. -/
theorem total (R : ι → Subgroup G) [∀ i, (R i).Normal] (_j : ∀ i, Names (R i) N Q)
    (cover : ∀ E : GroupExtension N G Q, ∃ i, ∃ u : MulAut G, E.inl.range.map u.toMonoidHom = R i)
    (apart : ∀ i k, ∀ u : MulAut G, (R i).map u.toMonoidHom = R k → i = k)
    (localCount : ∀ i, Nonempty (Cosets (R i) ≃
      {c : Classes N G Q // ∃ E : GroupExtension N G Q, E.inl.range = R i ∧ cls E = c})) :
    Nonempty ((Σ i, Cosets (R i)) ≃ Classes N G Q) := by
  let e := fun i => (localCount i).some
  let join : (Σ i, Cosets (R i)) → Classes N G Q := fun x => (e x.1 x.2).val
  refine ⟨Equiv.ofBijective join ⟨?_,?_⟩⟩
  · rintro ⟨i,x⟩ ⟨k,y⟩ h
    change (e i x).val = (e k y).val at h
    obtain ⟨E,hE,hx⟩ := (e i x).property
    obtain ⟨D,hD,hy⟩ := (e k y).property
    obtain ⟨f⟩ := (cls_eq E D).mp (hx.trans (h.trans hy.symm))
    have same := apart i k f.toMulEquiv (by rw [← hE,← hD]; exact carry f)
    subst k
    exact congrArg (Sigma.mk i) ((e i).injective (Subtype.ext h))
  · intro c
    obtain ⟨D,rfl⟩ := Quotient.exists_rep c
    obtain ⟨i,u,hu⟩ := cover D
    obtain ⟨E,hE,f,_⟩ := realise D u hu
    have eq := (cls_eq E D).mpr ⟨f.symm⟩
    obtain ⟨x,hx⟩ := (e i).surjective ⟨cls D,E,hE,eq⟩
    exact ⟨⟨i,x⟩,congrArg Subtype.val hx⟩

end Arche.Lessons.Astra.ExtensionsExtensionProblem1.Total
