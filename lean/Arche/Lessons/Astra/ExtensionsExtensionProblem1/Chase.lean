import Mathlib

namespace Arche.Lessons.Astra.ExtensionsExtensionProblem1.Chase

section
universe u v w
variable {N : Type v} {Q : Type w} [Group N] [Group Q]
variable {E F : Type*} [Group E] [Group F]

def Commutes (S : GroupExtension N E Q) (T : GroupExtension N F Q) (f : E →* F) : Prop :=
  (∀ n, f (S.inl n) = T.inl n) ∧ (∀ x, T.rightHom (f x) = S.rightHom x)

private theorem chase (S : GroupExtension N E Q) (T : GroupExtension N F Q)
    (f : E →* F) (h : Commutes S T f) :
    ∃ e : E ≃* F, e.toMonoidHom = f ∧ Commutes T S e.symm.toMonoidHom := by
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro x hx
    have mem : x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← h.2, hx, map_one]
    obtain ⟨n, rfl⟩ := mem
    have eq : n = 1 := T.inl_injective (by rw [← h.1, hx, map_one])
    rw [eq, map_one]
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := S.rightHom_surjective (T.rightHom y)
    have mem : (f x)⁻¹ * y ∈ T.inl.range := by
      rw [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h.2, hx, inv_mul_cancel]
    obtain ⟨n, hn⟩ := mem
    exact ⟨x * S.inl n, by rw [map_mul, h.1, hn, mul_inv_cancel_left]⟩
  let e := MulEquiv.ofBijective f ⟨inj, sur⟩
  refine ⟨e, rfl, fun n => ?_, fun y => ?_⟩
  · exact e.symm_apply_eq.mpr (h.1 n).symm
  · exact (h.2 (e.symm y)).symm.trans (congrArg T.rightHom (e.apply_symm_apply y))

structure Extension (N : Type v) (Q : Type w) [Group N] [Group Q] where
  middle : Type u
  [group : Group middle]
  seq : GroupExtension N middle Q

attribute [instance] Extension.group

def Related (S T : Extension.{u,v,w} N Q) : Prop :=
  ∃ f : S.middle →* T.middle, Commutes S.seq T.seq f

theorem certificate (N : Type v) (Q : Type w) [Group N] [Group Q] :
    (∀ {E F : Type*} [Group E] [Group F] (S : GroupExtension N E Q) (T : GroupExtension N F Q)
      (f : E →* F), Commutes S T f →
      ∃ e : E ≃* F, e.toMonoidHom = f ∧ Commutes T S e.symm.toMonoidHom) ∧
    Equivalence (Related.{u,v,w} (N := N) (Q := Q)) ∧
    (∀ S T : Extension.{u,v,w} N Q, Related S T → Nonempty (S.middle ≃* T.middle)) := by
  refine ⟨fun S T f h => chase S T f h, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun S => ⟨MonoidHom.id _, fun _ => rfl, fun _ => rfl⟩
  · rintro S T ⟨f, hf⟩
    obtain ⟨e, _, he⟩ := chase S.seq T.seq f hf
    exact ⟨e.symm.toMonoidHom, he⟩
  · rintro S T U ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨g.comp f, fun n => (congrArg g (hf.1 n)).trans (hg.1 n),
      fun x => (hg.2 (f x)).trans (hf.2 x)⟩
  · rintro S T ⟨f, hf⟩
    obtain ⟨e, _⟩ := chase S.seq T.seq f hf
    exact ⟨e⟩


end
end Arche.Lessons.Astra.ExtensionsExtensionProblem1.Chase
