import Arche.Developments.OneEquationOrNone.Claim6
import Arche.Lessons.First.W7Embeddings.FourthRoot

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim6

/-!
Certificate for the claim `m6` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the question on the cube roots of 2 in the section "What exactly is a matter of choice?".
`ℚ⟮b⟯` is the smallest field of complex numbers that contains `ℚ` and `b`.
-/

open IntermediateField
open Arche.Lessons.First

/-- The only cube root of 2 in `ℚ(b)` is `b`. As in the reading, `ℚ(b)` is a copy of `ℚ(c)` for the
real cube root `c`, and a real number has only one real cube root. -/
theorem only_root {b : ℂ} (hb : b ^ 3 = 2) (z : ℚ⟮b⟯) (hz : z ^ 3 = 2) : (z : ℂ) = b := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 3 = 2 := ⟨_, W7Extensions.CubeRoots.root_cube⟩
  obtain ⟨e, -⟩ := Arche.Developments.OneEquationOrNone.Claim6.isomorphic hb
    (b := (c : ℂ)) (by exact_mod_cast hc)
  -- the image in `ℚ(c)` of each cube root of 2 is `c`
  have image (y : ℚ⟮b⟯) (hy : y ^ 3 = 2) : (e y : ℂ) = c := by
    have cube : (e y : ℂ) ^ 3 = 2 := by
      have : e y ^ 3 = 2 := by rw [← map_pow, hy, map_ofNat]
      exact congrArg Subtype.val this
    have real : (e y : ℂ) = ((e y : ℂ).re : ℂ) :=
      Complex.ext rfl (W7Embeddings.FourthRoot.real_of_mem (e y).2)
    rw [real] at cube ⊢
    have cube' : (e y : ℂ).re ^ 3 = 2 := by exact_mod_cast cube
    rw [(show Odd 3 by decide).strictMono_pow.injective (cube'.trans hc.symm)]
  have := e.injective (Subtype.ext ((image z hz).trans
    (image ⟨b, mem_adjoin_simple_self ℚ b⟩ (Subtype.ext hb)).symm))
  exact congrArg Subtype.val this

/-- The claim `m6`. -/
theorem certificate (a b : ℂ) (ha : a ^ 3 = 2) (hb : b ^ 3 = 2) :
    -- `b` is the only root of `X³ - 2` in `ℚ(b)`
    (b ∈ ℚ⟮b⟯ ∧ ∀ z ∈ ℚ⟮b⟯, z ^ 3 = 2 ↔ z = b) ∧
    -- there is exactly one isomorphism from `ℚ(a)` to `ℚ(b)` over `ℚ`, and it sends `a` to `b`
    ∃ e : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮b⟯, (e ⟨a, mem_adjoin_simple_self ℚ a⟩ : ℂ) = b ∧
      ∀ e' : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮b⟯, e' = e := by
  have image (e : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮b⟯) : (e ⟨a, mem_adjoin_simple_self ℚ a⟩ : ℂ) = b := by
    refine only_root hb _ ?_
    rw [← map_pow, show (⟨a, mem_adjoin_simple_self ℚ a⟩ : ℚ⟮a⟯) ^ 3 = 2 from Subtype.ext ha,
      map_ofNat]
  refine ⟨⟨mem_adjoin_simple_self ℚ b, fun z hz => ⟨fun h => only_root hb ⟨z, hz⟩ (Subtype.ext h),
    fun h => h ▸ hb⟩⟩, ?_⟩
  obtain ⟨e, -⟩ := Arche.Developments.OneEquationOrNone.Claim6.isomorphic ha hb
  refine ⟨e, image e, fun e' => ?_⟩
  have : e'.toAlgHom = e.toAlgHom := adjoin_algHom_ext ℚ fun x hx => by
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Subtype.ext ((image e').trans (image e).symm)
  exact AlgEquiv.ext fun z => DFunLike.congr_fun this z

end Arche.Developments.NoPreferredRoot.Claim6
