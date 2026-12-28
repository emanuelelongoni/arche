import Arche.Lessons.Next.N4Turns.HomotopyInvariance
import Arche.Lessons.Loops.Degree
import Arche.Lessons.Loops.GroupLaws

set_option autoImplicit false

/-!
`top.turns.free-homotopy.proof`: when the maps of the circle that belong to two loops are homotopic.
`e t = exp (2 π i t)`, and `Path.trans` runs through its first path first.
-/

noncomputable section

namespace Arche.Lessons.Next.N4Turns.FreeHomotopy

open scoped unitInterval
open Path.Homotopic.Quotient
open Arche.Lessons.Topology.Cylinder
open Arche.Lessons.Loops Lifting HomotopyInvariance

universe u
variable {X : Type u} [TopologicalSpace X] {a b : X}

/-- The map of the circle that belongs to a loop. -/
theorem circleMap (α : Path a a) : ∃! f : C(Circle, X), ∀ s : I, f (e s) = α s := by
  obtain ⟨f, hf⟩ := Degree.descend Degree.lap Degree.clap Degree.onto α α.continuous
    (Degree.ends _ (α.target.trans α.source.symm))
  refine ⟨f, hf, fun g hg => ContinuousMap.ext fun z => ?_⟩
  obtain ⟨s, rfl⟩ := Degree.onto z
  exact (hg s).trans (hf s).symm

/-! ### Step 1 -/

/-- The loop `s ↦ e(s)` in the circle. -/
def once : Path (1 : Circle) 1 := ⟨⟨Degree.lap, Degree.clap⟩, Degree.lap0, Degree.lap1⟩

/-- Step 1. The base point draws the path `γ(t) = H(1,t)`, and the two ways around the border of the
square give `α · γ ≃ γ · β`. -/
theorem step1 (α : Path a a) (β : Path b b) {α' β' : C(Circle, X)}
    (hα : ∀ s : I, α' (e s) = α s) (hβ : ∀ s : I, β' (e s) = β s) (h : Homotopic α' β') :
    ∃ γ : Path a b, β.Homotopic ((γ.symm.trans α).trans γ) := by
  obtain ⟨H⟩ := h
  obtain rfl : α' 1 = a := by simpa using hα 0
  obtain rfl : β' 1 = b := by simpa using hβ 0
  have eα : once.map α'.continuous = α := by ext s; exact hα s
  have eβ : once.map β'.continuous = β := by ext s; exact hβ s
  have ways := border H once
  rw [eα, eβ] at ways
  refine ⟨track H 1, Path.Homotopic.Quotient.eq.1 ?_⟩
  have w := Path.Homotopic.Quotient.eq.2 ways
  rw [mk_trans, mk_trans] at w
  rw [mk_trans, mk_trans, trans_assoc, w]
  exact (BasePoint.cancel' _ _).symm

/-! ### Step 2 -/

/-- A map `G` from the square with `G(t,0) = G(t,1)` gives a homotopy of maps of the circle, because
`(t,s) ↦ (t,e(s))` sends closed sets to closed sets. -/
theorem sweep {G : I × I → X} (cG : Continuous G) (closed : ∀ t, G (t, 1) = G (t, 0))
    {f g : C(Circle, X)} (hf : ∀ s : I, f (e s) = G (0, s)) (hg : ∀ s : I, g (e s) = G (1, s)) :
    Homotopic f g := by
  obtain ⟨v, hv⟩ := Degree.descend (fun p : I × I => (p.1, Degree.lap p.2)) (by fun_prop)
    (fun ⟨t, z⟩ => by obtain ⟨s, rfl⟩ := Degree.onto z; exact ⟨(t, s), rfl⟩) G cG (by
      rintro ⟨t, s⟩ ⟨t', s'⟩ h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      exact Degree.ends (fun i => G (t, i)) (closed t) s s' h)
  refine ⟨⟨⟨fun z => v (z.2, z.1), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := Degree.onto z
    exact (hv (0, s)).trans (hf s).symm
  · obtain ⟨s, rfl⟩ := Degree.onto z
    exact (hv (1, s)).trans (hg s).symm

/-- A homotopy of loops with fixed ends is also a homotopy of the maps of the circle. -/
theorem fixedEnds {α β : Path a a} (h : α.Homotopic β) {f g : C(Circle, X)}
    (hf : ∀ s : I, f (e s) = α s) (hg : ∀ s : I, g (e s) = β s) : Homotopic f g := by
  obtain ⟨H⟩ := h
  exact sweep H.continuous (fun t => (H.target t).trans (H.source t).symm)
    (fun s => (hf s).trans (H.apply_zero s).symm) (fun s => (hg s).trans (H.apply_one s).symm)

/-- The path `γ_t(s) = γ(ts)` from `a` to `γ(t)`. -/
def part (γ : Path a b) (t : I) : Path a (γ t) :=
  ⟨⟨fun s => γ (t * s), by fun_prop⟩, by simp, by simp⟩

/-- Step 2. The loops `(γ̄_t · α) · γ_t` lead from `(γ̄_0 · α) · γ_0` to `(γ̄ · α) · γ`. -/
theorem step2 (α : Path a a) (β : Path b b) {α' β' : C(Circle, X)}
    (hα : ∀ s : I, α' (e s) = α s) (hβ : ∀ s : I, β' (e s) = β s) (γ : Path a b)
    (h : β.Homotopic ((γ.symm.trans α).trans γ)) : Homotopic α' β' := by
  let G (x : I × I) : X := (((part γ x.1).symm.trans α).trans (part γ x.1)) x.2
  have cpart : Continuous fun x : I × I => part γ x.1 x.2 := by
    change Continuous fun x : I × I => γ (x.1 * x.2)
    fun_prop
  have cG : Continuous G :=
    Path.trans_continuous_family (fun t => (part γ t).symm.trans α)
      (Path.trans_continuous_family (fun t => (part γ t).symm)
        (Path.symm_continuous_family (part γ) cpart) (fun _ => α)
        (α.continuous.comp continuous_snd)) (part γ) cpart
  -- the loop for `t = 0`, with the constant path `γ_0`
  let rest := ((Path.refl a).symm.trans α).trans (Path.refl a)
  have G0 (s : I) : G (0, s) = rest s := by
    simp only [G, rest, Path.trans_apply]
    split_ifs <;> simp [part]
  have G1 (s : I) : G (1, s) = ((γ.symm.trans α).trans γ) s := by
    simp only [G, Path.trans_apply]
    split_ifs <;> simp [part]
  have back : rest.Homotopic α := by
    refine (GroupLaws.pause _).trans ?_
    rw [Path.refl_symm]
    exact (GroupLaws.laws α α α α α).2.2.1
  obtain ⟨f₀, h₀, -⟩ := circleMap rest
  obtain ⟨f₁, h₁, -⟩ := circleMap ((γ.symm.trans α).trans γ)
  have first := fixedEnds back.symm hα h₀
  have middle : Homotopic f₀ f₁ := sweep cG (fun t => by simp [G])
    (fun s => (h₀ s).trans (G0 s).symm) (fun s => (h₁ s).trans (G1 s).symm)
  have last := fixedEnds h.symm h₁ hβ
  rw [homotopic_iff] at first middle last ⊢
  exact first.trans (middle.trans last)

/-- Certifies `top.turns.free-homotopy.proof`. Each loop `α` belongs to exactly one map `α'` of the
circle with `α'(e(s)) = α(s)`. For loops `α` at `a` and `β` at `b` the maps `α'` and `β'` are
homotopic if and only if `[β] = [γ̄ · α · γ]` for some path `γ` from `a` to `b`. For `a = b` this says
that `[α]` and `[β]` are conjugate in the group of the classes of loops at `b`, in which the first
factor is run through first. -/
theorem freeHomotopy (X : Type u) [TopologicalSpace X] :
    (∀ (a : X) (α : Path a a), ∃! α' : C(Circle, X), ∀ s : I, α' (e s) = α s) ∧
    (∀ (a b : X) (α : Path a a) (β : Path b b) (α' β' : C(Circle, X)),
      (∀ s : I, α' (e s) = α s) → (∀ s : I, β' (e s) = β s) →
        (Homotopic α' β' ↔ ∃ γ : Path a b, mk β = mk ((γ.symm.trans α).trans γ))) ∧
    ∀ (b : X) (α β : Path b b) (α' β' : C(Circle, X)),
      (∀ s : I, α' (e s) = α s) → (∀ s : I, β' (e s) = β s) →
        (Homotopic α' β' ↔ letI := GroupLaws.loopGroup b; IsConj (mk α) (mk β)) := by
  have main (a b : X) (α : Path a a) (β : Path b b) (α' β' : C(Circle, X))
      (hα : ∀ s : I, α' (e s) = α s) (hβ : ∀ s : I, β' (e s) = β s) :
      Homotopic α' β' ↔ ∃ γ : Path a b, mk β = mk ((γ.symm.trans α).trans γ) := by
    constructor
    · intro h
      obtain ⟨γ, hγ⟩ := step1 α β hα hβ h
      exact ⟨γ, Path.Homotopic.Quotient.eq.2 hγ⟩
    · rintro ⟨γ, hγ⟩
      exact step2 α β hα hβ γ (Path.Homotopic.Quotient.eq.1 hγ)
  refine ⟨fun a α => circleMap α, main, fun b α β α' β' hα hβ => ?_⟩
  rw [main b b α β α' β' hα hβ]
  let := GroupLaws.loopGroup b
  rw [isConj_iff]
  constructor
  · rintro ⟨γ, h⟩
    refine ⟨(mk γ)⁻¹, ?_⟩
    rw [inv_inv]
    exact h.symm
  · rintro ⟨c, h⟩
    obtain ⟨γ, hγ⟩ := mk_surjective c⁻¹
    refine ⟨γ, ?_⟩
    rw [← h, ← inv_inv c, ← hγ, inv_inv]
    rfl

end Arche.Lessons.Next.N4Turns.FreeHomotopy
