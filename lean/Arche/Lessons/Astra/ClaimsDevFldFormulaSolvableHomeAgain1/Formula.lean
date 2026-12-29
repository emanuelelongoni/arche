import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Home

/-! No formula gives a root, even with arbitrary finite choice depth. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Formula

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs (uniquePath)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines (valueContinuous)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Permutations (Fibre)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Home (home)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rerouting (Q root)
open Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (cyc two_more)
open Set Filter Topology

local notation "J" => unitInterval

/-- An equation of germs holds along every initial part of a path. -/
lemma equation {p : J → ℂ} {U : J → ℂ → ℂ} (hc : Continuous p) (hu : Along p U)
    (e : Q ∘ U 0 =ᶠ[𝓝 (p 0)] id) (t : J) : Q (U t (p t)) = p t := by
  let a := fun s : J => s * t
  have ha : Continuous a := by unfold a; fun_prop
  have h : Along (p ∘ a) (fun s => Q ∘ U (a s)) := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · have hq : AnalyticAt ℂ Q (U (a s) (p (a s))) :=
        (analyticAt_const.mul analyticAt_id).sub (analyticAt_id.pow _)
      exact hq.comp (hu.an _)
    · exact (ha.continuousAt.eventually (hu.near (a s))).mono fun _ eq => eq.fun_comp Q
  have hi : Along (p ∘ a) (fun _ => id) :=
    ⟨fun _ => analyticAt_id, fun _ => Eventually.of_forall fun _ => .rfl⟩
  have eq := uniquePath (hc.comp ha) h hi (by simpa [a] using e)
  simpa [a] using eq.self_of_nhds

variable {x : ℂ} {D : Set ℂ} {f : ℂ → ℂ} {n : ℕ}

lemma fixed {p : Path x x} (h : Follows p f f) (e : Q ∘ f =ᶠ[𝓝 x] id) :
    Moves 5 p (f x) (f x) := by
  obtain ⟨U, hu, h0, h1⟩ := h
  have ee : Q ∘ U 0 =ᶠ[𝓝 (p 0)] id := by
    rw [p.source]
    exact (h0.fun_comp Q).trans e
  exact ⟨⟨_, valueContinuous p.continuous hu⟩, by simpa using h0.self_of_nhds,
    by simpa using h1.self_of_nhds, fun t => root.mpr (equation p.continuous hu ee t)⟩

theorem impossible (hd : IsOpen D) (cv : Convex ℝ D) (ne : D.Nonempty) (hf : Line D n f) :
    ¬ ∀ z ∈ D, f z ^ 5 - 5 * f z + z = 0 := by
  classical
  intro h
  have r (z) (hz : z ∈ D) : (fam 5 z).IsRoot (f z) := by
    rw [root_iff]
    simpa using h z hz
  obtain ⟨⟨x, hx, card⟩, loops⟩ := home.2 D hd cv ne n [f] (by simpa)
  have : Finite (Fibre x) := Nat.finite_of_card_ne_zero (by omega)
  let a : Fibre x := ⟨f x, r x hx⟩
  obtain ⟨b, c, ba, _, _, ca, _, _, cb⟩ := two_more card.ge a a a
  obtain ⟨p, hp, ret, move⟩ := loops x hx card a b c ba.symm ca.symm cb.symm
  have e : Q ∘ f =ᶠ[𝓝 x] id :=
    eventuallyEq_of_mem (hd.mem_nhds hx) fun {z} hz => root.mp (r z hz)
  have m := move a
  rw [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ba.symm ca.symm,
    Equiv.swap_apply_left] at m
  exact ba (Subtype.ext (moves_unique (by decide) hp m (fixed (ret f (by simp)) e)))

/-- In particular, if every choice uses inputs free of choices, the output
is a line of depth at most one, and cannot solve the quintic on the disc. -/
theorem oneLayer (hd : IsOpen D) (cv : Convex ℝ D) (ne : D.Nonempty) (hf : Line D 1 f) :
    ¬ ∀ z ∈ D, f z ^ 5 - 5 * f z + z = 0 :=
  impossible hd cv ne hf

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Formula
