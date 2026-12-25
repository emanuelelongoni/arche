import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Int.Cast.Lemmas

set_option autoImplicit false

namespace Arche.Developments.WriteItOnce.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.universal.initial.write-it-once`, the problem "The kernel, seen through maps". `j.comp h` is `j ∘ h`, and `1 : B →* K` sends everything to the neutral element.
The groups may lie in different universes, and the solutions `B` in any universe `w`.
-/

universe w u v t

/-- `j : M → H` is terminal among the homomorphisms `g : B → H` with `f ∘ g` trivial: it is one of them,
and for each of them there is exactly one homomorphism `h : B → M` with `j ∘ h = g`. -/
def TerminalSolution {H : Type u} [Group H] {K : Type v} [Group K] (f : H →* K) {M : Type t} [Group M]
    (j : M →* H) : Prop :=
  f.comp j = 1 ∧ ∀ (B : Type w) [Group B] (g : B →* H), f.comp g = 1 → ∃! h : B →* M, j.comp h = g

/-- The integers in the universe `w`, and the homomorphism `n ↦ xⁿ` from them. -/
def powers {G : Type u} [Group G] (x : G) : ULift.{w} (Multiplicative ℤ) →* G :=
  (zpowersHom G x).comp MulEquiv.ulift.toMonoidHom

theorem powers_one {G : Type u} [Group G] (x : G) :
    powers.{w} x ⟨Multiplicative.ofAdd 1⟩ = x :=
  zpow_one x

theorem comp_powers {G : Type u} [Group G] {G' : Type v} [Group G'] (k : G →* G') (x : G) :
    k.comp (powers.{w} x) = powers (k x) := by
  ext n
  simp [powers]

theorem powers_neutral (G : Type u) [Group G] : powers.{w} (1 : G) = 1 := by
  ext n
  simp [powers]

/-- The claim `m4`. The last part is the isomorphism of the solution: exactly one isomorphism `k` from
`M` to the kernel `N` satisfies `i ∘ k = j`. -/
theorem certificate {H : Type u} [Group H] {K : Type v} [Group K] (f : H →* K) :
    TerminalSolution.{w} f f.ker.subtype ∧
    ∀ (M : Type t) [Group M] (j : M →* H), TerminalSolution.{w} f j →
      Function.Injective j ∧ j.range = f.ker ∧ ∃! k : M ≃* f.ker, f.ker.subtype.comp k.toMonoidHom = j := by
  refine ⟨⟨MonoidHom.ext fun x => x.2, fun B _ g hg => ?_⟩, fun M _ j hj => ?_⟩
  · refine ⟨g.codRestrict f.ker fun b => DFunLike.congr_fun hg b, rfl, fun h hh => ?_⟩
    exact MonoidHom.ext fun b => Subtype.ext (DFunLike.congr_fun hh b)
  · have inj : Function.Injective j := by
      refine (injective_iff_map_eq_one j).2 fun x hx => ?_
      have e : powers.{w} x = 1 := by
        refine (hj.2 _ 1 (MonoidHom.comp_one f)).unique ?_ (MonoidHom.comp_one j)
        rw [comp_powers, hx, powers_neutral]
      rw [← powers_one.{w} x, e, MonoidHom.one_apply]
    have image : j.range = f.ker := by
      refine le_antisymm ?_ fun x hx => ?_
      · rintro _ ⟨m, rfl⟩
        exact DFunLike.congr_fun hj.1 m
      · have trivial : f.comp (powers.{w} x) = 1 := by
          rw [comp_powers, show f x = 1 from hx, powers_neutral]
        obtain ⟨h, hh, -⟩ := hj.2 _ _ trivial
        exact ⟨h ⟨Multiplicative.ofAdd 1⟩, (DFunLike.congr_fun hh _).trans (powers_one.{w} x)⟩
    refine ⟨inj, image, (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr image), rfl, ?_⟩
    exact fun k hk => MulEquiv.ext fun m => Subtype.ext (DFunLike.congr_fun hk m)

end Arche.Developments.WriteItOnce.Claim4
