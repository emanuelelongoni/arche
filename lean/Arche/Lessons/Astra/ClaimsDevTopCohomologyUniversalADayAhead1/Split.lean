import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Split

theorem split {E R : Type*} [Field R] [Finite E] (p : E → Prop)
    (D : Submodule R (E → R))
    (h : ∀ f : E → R, (∀ e, p e → f e = 0) → f ∈ D → f = 0)
    (dim : Module.finrank R D = Nat.card {e // p e}) :
    (∀ q : (E → R) ⧸ D, ∃! f : E → R, D.mkQ f = q ∧ ∀ e, p e → f e = 0) ∧
    ∃ L : ((E → R) ⧸ D) ≃ₗ[R] ({e // ¬ p e} → R),
      ∀ f : E → R, (∀ e, p e → f e = 0) → ∀ e, L (D.mkQ f) e = f e := by
  classical
  have uniq (f g : E → R) (hf : ∀ e, p e → f e = 0) (hg : ∀ e, p e → g e = 0)
      (eq : D.mkQ f = D.mkQ g) : f = g := by
    apply sub_eq_zero.mp
    apply h
    · intro e he
      simp [hf e he, hg e he]
    · rw [← Submodule.ker_mkQ D, LinearMap.mem_ker, map_sub, eq, sub_self]
  let r : D →ₗ[R] ({e // p e} → R) :=
    { toFun := fun f e => f.val e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective r := by
    intro f g eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact h _ (fun e he => sub_eq_zero.mpr (congrFun eq ⟨e,he⟩)) (D.sub_mem f.2 g.2)
  have surj : Function.Surjective r := by
    have := Fintype.ofFinite {e // p e}
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [dim, Module.finrank_pi, Nat.card_eq_fintype_card])).mp inj
  have rep (q : (E → R) ⧸ D) : ∃! f : E → R, D.mkQ f = q ∧ ∀ e, p e → f e = 0 := by
    obtain ⟨g, rfl⟩ := D.mkQ_surjective q
    obtain ⟨d,hd⟩ := surj (fun e => g e)
    have hz : ∀ e, p e → (g - d.val) e = 0 :=
      fun e he => sub_eq_zero.mpr (congrFun hd ⟨e,he⟩).symm
    have eq : D.mkQ (g - d.val) = D.mkQ g := by
      have hd0 : D.mkQ d.val = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact d.property
      rw [map_sub, hd0, sub_zero]
    exact ⟨_, ⟨eq,hz⟩, fun f hf => uniq _ _ hf.2 hz (hf.1.trans eq.symm)⟩
  let ext : ({e // ¬ p e} → R) →ₗ[R] (E → R) :=
    { toFun := fun f e => if he : p e then 0 else f ⟨e,he⟩
      map_add' := by intro f g; funext e; by_cases he : p e <;> simp [he]
      map_smul' := by intro a f; funext e; by_cases he : p e <;> simp [he] }
  have hz (f) : ∀ e, p e → ext f e = 0 := by
    intro e he
    simp [ext,he]
  have lift (f : E → R) (hf : ∀ e, p e → f e = 0) : ext (fun e => f e) = f := by
    funext e
    by_cases he : p e <;> simp [ext,he, hf]
  have bij : Function.Bijective (D.mkQ.comp ext) := by
    constructor
    · intro f g eq
      have hfg := uniq _ _ (hz f) (hz g) eq
      funext e
      simpa [ext, e.property] using congrFun hfg e.val
    · intro q
      obtain ⟨f,⟨he,hf⟩,_⟩ := rep q
      exact ⟨fun e => f e, by rw [LinearMap.comp_apply, lift _ hf, he]⟩
  let A := LinearEquiv.ofBijective (D.mkQ.comp ext) bij
  refine ⟨rep, A.symm, fun f hf => ?_⟩
  have eq : A (fun e => f e) = D.mkQ f := by
    change D.mkQ (ext (fun e => f e)) = _
    rw [lift _ hf]
  rw [← eq, A.symm_apply_apply]
  exact fun _ => rfl

end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Split

