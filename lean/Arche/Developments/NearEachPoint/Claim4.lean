import Arche.Lessons.Sheaves.Sheafify

set_option autoImplicit false

namespace Arche.Developments.NearEachPoint.Claim4

open TopologicalSpace Arche.Lessons.Sheaves

/-!
Certificate for the claim `m4` of `dev.top.sheaves.sheaf.near-each-point`, stated in the section
"What a section is made of": "So every sheaf consists of functions after all".

Presheaf, sheaf, germ, stalk and `F⁺` (`Sheafify.plus`) are those of the lessons on sheaves, and
`Sheafify.θ F` is the map `F → F⁺` that sends `s` to the family of its germs.
-/

/-- The claim `m4`. -/
theorem certificate {X : Type} [TopologicalSpace X] (F : Presheaf X) (hF : F.IsSheaf)
    (U : Opens X) :
    -- a section is known if its germs are known
    Function.Injective (fun (s : F.sec U) (a : U) => F.germ a.2 s) ∧
    -- a family of germs belongs to a section over `U` exactly if near each point it comes from one
    (∀ g : ∀ a : U, F.Stalk a.1,
      (∃ s : F.sec U, (fun a : U => F.germ a.2 s) = g) ↔
        ∀ a : U, ∃ (V : Opens X) (_ : a.1 ∈ V) (h : V ≤ U) (s : F.sec V),
          ∀ (b : X) (hb : b ∈ V), g ⟨b, h hb⟩ = F.germ hb s) ∧
    -- that is, `F(U) → F⁺(U)` is bijective
    Function.Bijective ((Sheafify.θ F).app U) := by
  have hb : Function.Bijective ((Sheafify.θ F).app U) :=
    Stalks.app_bijective hF (Sheafify.plus_isSheaf F) _ (Sheafify.θ_stalk_bijective F) U
  refine ⟨fun s t h => hb.1 (Subtype.ext h), fun g => ⟨?_, fun hg => ?_⟩, hb⟩
  · rintro ⟨s, rfl⟩ a
    exact ⟨U, a.2, le_rfl, s, fun _ _ => rfl⟩
  · obtain ⟨s, hs⟩ := hb.2 ⟨g, hg⟩
    exact ⟨s, congrArg Subtype.val hs⟩

end Arche.Developments.NearEachPoint.Claim4
