import Mathlib

namespace Arche.Lessons.ExactSequences.Baer

open Function
open Module.Baer
variable {R E B : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup B] [Module R B]

/-- mod.exact.baer.proof. Extend across an arbitrary submodule. -/
theorem certificate (h : Module.Baer R E) (A : Submodule R B) (f : A →ₗ[R] E) :
    ∃ g : B →ₗ[R] E, g.comp A.subtype = f := by
  let i := A.subtype
  let : Fact (Injective i) := ⟨A.subtype_injective⟩
  -- The union of each nonempty chain is an upper bound.
  have chains : ∀ c : Set (ExtensionOf i f), IsChain (· ≤ ·) c → c.Nonempty →
      ∃ b, ∀ a ∈ c, a ≤ b :=
    fun _ hc hn => ⟨ExtensionOf.max hc hn, ExtensionOf.le_max hc hn⟩
  have maximal : ∀ a : ExtensionOf i f, extensionOfMax i f ≤ a →
      a = extensionOfMax i f :=
    fun _ => (@zorn_le_nonempty (ExtensionOf i f) _ ⟨Inhabited.default⟩ chains).choose_spec.eq_of_ge
  have full (x : B) : x ∈ (extensionOfMax i f).domain := by
    -- Adjoin uses the ideal of coefficients taking x into the domain.
    let H := ExtensionOfMaxAdjoin.extendIdealTo i f h x
    let e := H 1
    have mul (r : R) : H r = r • e := by
      change H r = r • H 1
      rw [← map_smul,smul_eq_mul,mul_one]
    have formula (z : (extensionOfMaxAdjoin i f h x).domain)
        (a : (extensionOfMax i f).domain) (r : R) (hz : z.val = a.val + r • x) :
        (extensionOfMaxAdjoin i f h x).toLinearPMap z =
          (extensionOfMax i f).toLinearPMap a + r • e := by
      rw [← mul]
      exact ExtensionOfMaxAdjoin.extensionToFun_wd i f h (y := x) z a r hz
    have larger : extensionOfMax i f ≤ extensionOfMaxAdjoin i f h x := by
      refine ⟨le_sup_left,fun a z hz => ?_⟩
      rw [formula z a 0 (by simp [hz]),zero_smul,add_zero]
    rw [← maximal _ larger]
    exact (show Submodule.span R {x} ≤ (extensionOfMaxAdjoin i f h x).domain
      from le_sup_right) (Submodule.mem_span_singleton_self x)
  let j : B →ₗ[R] (extensionOfMax i f).domain := LinearMap.id.codRestrict _ full
  exact ⟨(extensionOfMax i f).toLinearPMap.toFun.comp j,
    LinearMap.ext fun a => ((extensionOfMax i f).is_extension a).symm⟩
end Arche.Lessons.ExactSequences.Baer
