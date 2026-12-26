import Arche.Lessons.LocalChoices.Classes

/-! Certificate for `top.choices.refine.proof`: the first cohomology group of a cover embeds in that
of a finer cover, read off from torsors. -/

namespace Arche.Lessons.LocalChoices.Refine
open TopologicalSpace Arche.Lessons.Sheaves

variable {X : Type} [TopologicalSpace X] {F : Presheaf X} {m n : ℕ} {U : Fin m → Opens X}
  {V : Fin n → Opens X}

/-- `(τ^*f)_{ab} = f_{τ(a)τ(b)}` on `V_a ∩ V_b`. It respects sums. -/
def pull (F : Presheaf X) (τ : Fin n → Fin m) (hτ : ∀ a, V a ≤ U (τ a)) : Z1 F U →+ Z1 F V where
  toFun f := ⟨fun a b => F.res (inf_le_inf (hτ a) (hτ b)) (f.1 (τ a) (τ b)), fun a b c => by
    simp only [F.res_res]
    exact Z1.rule f.2 _ _ _⟩
  map_zero' := by apply Subtype.ext; funext a b; exact map_zero _
  map_add' f g := by apply Subtype.ext; funext a b; exact map_add _ _ _

/-- Step 1: if `f` is the cocycle of `T` for the choices `t_i`, then `τ^*f` is the cocycle of `T` for
the choices `t_{τ(a)}|_{V_a}`. -/
lemma differences_pull {T : Torsor F} {t : ∀ i, T.sec (U i)} {f : Z1 F U}
    (h : T.Differences t f.1) (τ : Fin n → Fin m) (hτ : ∀ a, V a ≤ U (τ a)) :
    T.Differences (fun a => T.res (hτ a) (t (τ a))) (pull F τ hτ f).1 := fun a b => by
  rw [T.res_res, T.res_res]
  exact h.rule _ _

lemma nonempty_finer (hVU : ∀ a, ∃ i, V a ≤ U i) {T : Torsor F}
    (hT : ∀ i, Nonempty (T.sec (U i))) (a : Fin n) : Nonempty (T.sec (V a)) := by
  obtain ⟨i, hi⟩ := hVU a
  exact ⟨T.res hi (hT i).some⟩

/-- Step 1 for classes: if `f` is in the class of `T` for `U`, then `τ^*f` is in the class of `T` for
`V`. -/
lemma cls_pull {T : Torsor F} (hT : ∀ i, Nonempty (T.sec (U i)))
    (hT' : ∀ a, Nonempty (T.sec (V a))) {f : Z1 F U} (hf : cls F U f = T.cls hT)
    (τ : Fin n → Fin m) (hτ : ∀ a, V a ≤ U (τ a)) : cls F V (pull F τ hτ f) = T.cls hT' := by
  obtain ⟨t, ht⟩ := Classes.exists_choice T hT hf
  exact (Classes.cls_eq (differences_pull ht τ hτ) hT').symm

/-- Every class for `U` is the class of a torsor. -/
lemma exists_torsor (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) (c : H F U 1) :
    ∃ (T : Torsor F) (hT : ∀ i, Nonempty (T.sec (U i))), T.cls hT = c := by
  obtain ⟨q, rfl⟩ := (Classes.classMap_bijective hF hU).2 c
  induction q using Quotient.inductionOn with
  | h T => exact ⟨T.1, T.2, rfl⟩

/-- Certifies `top.choices.refine.proof`. Let `U` and `V` be finite open covers such that each `V_a`
lies in some `U_i`. There is exactly one homomorphism `ρ : Ȟ¹(U, F) → Ȟ¹(V, F)` that is given by
`f ↦ τ^*f` for every choice of `τ`; it is injective, and it sends the class of an `F`-torsor with
sections over all `U_i` to its class for `V`. -/
theorem certify (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) (hV : ⨆ a, V a = ⊤)
    (hVU : ∀ a, ∃ i, V a ≤ U i) :
    ∃! ρ : H F U 1 →+ H F V 1,
      (∀ (τ : Fin n → Fin m) (hτ : ∀ a, V a ≤ U (τ a)) (f : Z1 F U),
        ρ (cls F U f) = cls F V (pull F τ hτ f)) ∧
      Function.Injective ρ ∧
      ∀ (T : Torsor F) (hT : ∀ i, Nonempty (T.sec (U i))),
        ∃ hT' : ∀ a, Nonempty (T.sec (V a)), ρ (T.cls hT) = T.cls hT' := by
  -- each class is the class of a torsor `T`; its image is the class of `T` for `V`
  choose T hT hc using exists_torsor hF hU
  have hT' := fun c => nonempty_finer hVU (hT c)
  have key : ∀ (τ : Fin n → Fin m) (hτ : ∀ a, V a ≤ U (τ a)) (f : Z1 F U),
      (T (cls F U f)).cls (hT' _) = cls F V (pull F τ hτ f) := fun τ hτ f =>
    (cls_pull (hT _) (hT' _) (hc _).symm τ hτ).symm
  choose τ hτ using hVU
  let ρ : H F U 1 →+ H F V 1 := AddMonoidHom.mk' (fun c => (T c).cls (hT' c)) fun c d => by
    obtain ⟨f, rfl⟩ := cls_surjective F U c
    obtain ⟨g, rfl⟩ := cls_surjective F U d
    rw [← map_add, key τ hτ, key τ hτ, key τ hτ, map_add, map_add]
  refine ⟨ρ, ⟨key, (injective_iff_map_eq_zero ρ).2 fun c h0 => ?_, fun S hS => ?_⟩, fun ρ' h' => ?_⟩
  · -- the image is `0`, so `T(X) ≠ ∅`, so the class of `T` for `U` is `0`
    rw [← hc c]
    exact (Classes.global_iff hU (T c) (hT c)).1 ((Classes.global_iff hV (T c) (hT' c)).2 h0)
  · have hS' : ∀ a, Nonempty (S.sec (V a)) := nonempty_finer (fun a => ⟨τ a, hτ a⟩) hS
    obtain ⟨f, hf⟩ := cls_surjective F U (S.cls hS)
    refine ⟨hS', ?_⟩
    rw [← hf]
    exact (key τ hτ f).trans (cls_pull hS hS' hf τ hτ)
  · refine DFunLike.ext _ _ fun c => ?_
    obtain ⟨f, rfl⟩ := cls_surjective F U c
    exact (h'.1 τ hτ f).trans (key τ hτ f).symm

end Arche.Lessons.LocalChoices.Refine
