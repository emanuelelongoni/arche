import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Branches
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Trace
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Extend
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Artin
import Arche.Lessons.RiemannSurfaces.MonodromyRestrict
import Arche.Lessons.Coverings.Deck
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Riemann
noncomputable section
open Filter Set Arche.Lessons.RiemannSurfaces
open Arche.Lessons.RiemannSurfaces.Shared Functions PuncturesUnique MonodromyRestrict
open Arche.Lessons.Coverings.Deck
open scoped Topology Manifold ContDiff
set_option linter.unusedSectionVars false
variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X] [TopologicalSpace E] [ConnectedSpace E]
  {S : Set (OnePoint ℂ)} {p : E → ↥Sᶜ} {ι : E → X} {f : X → OnePoint ℂ}
  {d : ℕ} (hS : S.Finite) (hp : IsCoveringMap p) (h : Filled p ι f)
  (fin : ∀ y, Finite (p ⁻¹' {y})) (card : ∀ y, Nat.card (p ⁻¹' {y}) = d)

include hS h fin card in
lemma sheets : IsDegree f d := by
  have hn : ¬ ∃ q, ∀ x, f x = q := by
    rintro ⟨q,hq⟩
    have e : f ⁻¹' {q} = univ := eq_univ_of_forall hq
    exact Set.infinite_univ (e ▸ h.fibre fin q)
  obtain ⟨n,_,hd⟩ := (Arche.Lessons.RiemannSurfaces.Degree.stepTwo h.holo hn).2.2
  let T := f '' {x | ¬ (ram f x = 1 ∧ HoloAt (fun _ => (0:ℂ)) x)}
  have ft : T.Finite := (AlgebraicTrace.bad_finite h.holo hn (h := fun _ => 0)
    (fun _ => MeromorphicAt.const 0 _)).image f
  obtain ⟨z,hz⟩ := ((ft.union hS).union (h.cofinite.image f)).infinite_compl.nonempty
  obtain ⟨⟨t,s⟩,o⟩ := show (z ∉ T ∧ z ∉ S) ∧ z ∉ f '' (range ι)ᶜ by
    simpa only [mem_compl_iff,mem_union,not_or] using hz
  have c := (RiemannHurwitzCount.off_finite h.holo hn hd ft
    (fun x hx => ⟨x,fun e => hx.ne' e.1,rfl⟩)).2 z t
  let b : ↥Sᶜ := ⟨z,s⟩
  let u : Fib p b → ↥(f ⁻¹' {z}) := fun e =>
    ⟨ι e.1,(h.agrees e.1).trans (congrArg Subtype.val e.2)⟩
  have bi : Function.Bijective u := by
    refine ⟨fun x y e => Subtype.ext (h.emb.injective (congrArg Subtype.val e)), ?_⟩
    rintro ⟨x,hx⟩
    have ex : x ∈ range ι := Classical.byContradiction fun e => o ⟨x,e,hx⟩
    obtain ⟨e,rfl⟩ := ex
    exact ⟨⟨e,Subtype.ext ((h.agrees e).symm.trans hx)⟩,rfl⟩
  have eq := Nat.card_congr (Equiv.ofBijective u bi)
  rw [Fib,card,Nat.card_coe_set_eq,c] at eq
  exact eq.symm ▸ hd

include hp in
lemma deckSize (b : ↥Sᶜ) (x : Fib p b)
    (tr : ∀ y : Fib p b, ∃ a, move a x = y) :
    Nonempty (deck p ≃ Fib p b) := by
  refine ⟨Equiv.ofBijective (fun a => move a x) ⟨?_,tr⟩⟩
  intro a c he
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (hp.eq_of_comp_eq a.val.continuous c.val.continuous
    ((deck.comp_eq a).trans (deck.comp_eq c).symm) x.val (congrArg Subtype.val he))

/-- Riemann's quoted point separation, kept distinct from the proved consequence. -/
def Separation (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  ∀ x y : X, x ≠ y → ∃ g : X → OnePoint ℂ, Holo g ∧ g x ≠ g y

include hS hp h fin card in
theorem consequence (sep : Separation X) :
    let φ := Shared.pull (toC ∘ f) (mero_toC h.holo) (Extend.cof h fin)
    letI := φ.toAlgebra
    Function.Injective φ ∧ φ RatFunc.X = Shared.mk _ (mero_toC h.holo) ∧
      (∀ c, φ (RatFunc.C c) = Shared.mk (fun _ => c) (fun _ => MeromorphicAt.const c _)) ∧
      FiniteDimensional (RatFunc ℂ) (Shared.M X) ∧ Module.finrank (RatFunc ℂ) (Shared.M X) = d ∧
      (∀ b : ↥Sᶜ, ∀ x : Fib p b, (∀ y : Fib p b, ∃ a, move a x = y) →
        IsGalois (RatFunc ℂ) (Shared.M X) ∧ Nonempty (Gal(Shared.M X / RatFunc ℂ) ≃* deck p)) := by
  let φ := Shared.pull (toC ∘ f) (mero_toC h.holo) (Extend.cof h fin)
  let := φ.toAlgebra
  have hd := sheets hS h fin card
  obtain ⟨fd,rank⟩ := Branches.certificate f h.holo (Canonical.not_constant hd) hd sep
    (Extend.cof h fin) (Trace.annihilators h.holo (Canonical.not_constant hd) hd)
  refine ⟨φ.injective, Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x =>
    RatFunc.eval_X _ _)), fun c => Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x =>
    RatFunc.eval_C _ _)), fd, rank, ?_⟩
  intro b x tr
  obtain ⟨e⟩ := deckSize hp b x tr
  have := fin b
  have : Finite (deck p) := Finite.of_injective _ e.injective
  obtain ⟨ρ,inj⟩ := Extend.certificate h fin sep
  exact (Artin.artin ρ inj ((Nat.card_congr e).trans ((card b).trans rank.symm))).2
end
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Riemann
