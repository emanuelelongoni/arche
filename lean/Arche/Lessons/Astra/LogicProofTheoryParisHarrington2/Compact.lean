import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Finite
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Power
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Segment

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compact
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1 Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Blocks Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Finite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Power Filter

open scoped Classical

/-- An ultrafilter containing every cone of fragments extending one
given finite fragment. -/
def U : Ultrafilter Fragment := Ultrafilter.of atTop

lemma eventually (S : Finset Demand) (l : ℕ) :
    ∀ᶠ D in (U : Filter Fragment), S ⊆ D.1 ∧ l ≤ D.2 :=
  (eventually_ge_atTop (S,l)).filter_mono (Ultrafilter.of_le _)

abbrev M := model U
abbrev Z := X U

lemma four (g : Sym 4) (x y z w : Fragment → ℕ) :
    M.fn g ![cls U x,cls U y,cls U z,cls U w] = M.zero ↔
      ∀ᶠ i in (U : Filter Fragment), g.ev ![x i,y i,z i,w i] = 0 := by
  have e : ![cls U x,cls U y,cls U z,cls U w] =
      pack U (fun i => ![x i,y i,z i,w i]) := by
    funext j
    fin_cases j <;> rfl
  rw [e,M,fn,zero,same]

variable (v : Fragment → Values)

def H (j : ℕ) := cls U (fun D => (v D).h j)

lemma eval {k : ℕ} (g : Sym (k+1)) (u : Fragment → ℕ) (a : Fin k → ℕ) :
    M.fn g (Fin.cons (cls U u) (H v ∘ a)) = M.zero ↔
    ∀ᶠ D in (U : Filter Fragment), g.ev (Fin.cons (u D) ((v D).h ∘ a)) = 0 := by
  have e : Fin.cons (α := fun _ : Fin (k+1) => Z) (cls U u) (H v ∘ a) =
      pack U (fun D => Fin.cons (u D) ((v D).h ∘ a)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pack]
    simp [pack,H]
  rw [e,M,fn,zero,same]

variable {P q : Sym 4} (hv : ∀ D, Meets P q D (v D))

include hv in
theorem seq : Sequence M (H v) := by
  classical
  constructor
  · intro i j ij
    apply (lt U _ _).mpr
    exact (eventually ∅ j).mono (fun D h => (hv D).inc i j ij h.2)
  · rw [H,M,zero,succ,succ,lt]
    intro h
    obtain ⟨D,e⟩ := h.exists
    exact (not_lt.mpr (hv D).start) e
  intro k g i a b x low la lb
  obtain ⟨u,rfl⟩ := exists_rep U x
  rw [eval,eval]
  rw [H,M,lt] at low
  let d : Demand := ⟨k,g⟩
  let l := max i (max (Finset.univ.sup a) (Finset.univ.sup b))
  have ok : ∀ᶠ D in (U : Filter Fragment),
      (g.ev (Fin.cons (u D) ((v D).h ∘ a)) = 0 ↔
       g.ev (Fin.cons (u D) ((v D).h ∘ b)) = 0) := by
    filter_upwards [eventually {d} l,low] with D h e
    have mem : d ∈ D.1 := h.1 (Finset.mem_singleton_self _)
    have h1 := h.2
    unfold l at h1
    refine (hv D).same d mem i (by omega) a b la lb ?_ ?_ _ e
    · intro j
      exact (Finset.le_sup (f := a) (Finset.mem_univ j)).trans (by omega)
    intro j
    exact (Finset.le_sup (f := b) (Finset.mem_univ j)).trans (by omega)
  exact ⟨fun h => (h.and ok).mono fun _ e => e.2.mp e.1,
    fun h => (h.and ok).mono fun _ e => e.2.mpr e.1⟩

theorem compact (P q : Sym 4) (desc : Describes P) (often : Often q) : Below P q := by
  choose v hv using finite P q desc often
  let r := fun D => (v D).ρ
  let c := fun D => (v D).γ
  let m := fun D => (v D).μ
  let b := fun D => (v D).b
  have ar : M.Arithmetic := fun A => (truth U A).mpr
  have sg := Segment.certificate M ar _ (seq v hv)
  refine ⟨Z,M,cls U r,cls U c,cls U m,cls U b,M.Segment (H v),truth U,?_,?_,?_,?_,?_,
    sg,⟨0,?_⟩,⟨0,?_⟩,⟨0,?_⟩,?_⟩
  · unfold Vld M
    rw [zero,succ,lt,lt,lt]
    refine ⟨?_,?_,?_⟩
    · intro e
      obtain ⟨D,h⟩ := e.exists
      exact (not_lt.mpr (hv D).valid.1) h
    · intro e
      obtain ⟨D,h⟩ := e.exists
      exact (not_lt.mpr (hv D).valid.2.1) h
    intro e
    obtain ⟨D,h⟩ := e.exists
    exact (not_lt.mpr (hv D).valid.2.2) h
  · exact (four _ _ _ _ _).mpr (Eventually.of_forall fun D => (hv D).yes)
  · intro y low e
    obtain ⟨f,rfl⟩ := exists_rep U y
    obtain ⟨D,h,g⟩ := (((lt U f b).mp low).and ((four _ _ _ _ _).mp e)).exists
    exact (hv D).minimal _ h g
  · exact (four _ _ _ _ _).mpr (Eventually.of_forall fun D => (hv D).extra)
  · rintro x y ⟨i,hi⟩ hy
    exact ⟨i,(Facts.ordered ar).trans _ _ _ hy hi⟩
  · exact (lt U _ _).mpr (Eventually.of_forall fun D => (hv D).params.1)
  · exact (lt U _ _).mpr (Eventually.of_forall fun D => (hv D).params.2.1)
  · exact (lt U _ _).mpr (Eventually.of_forall fun D => (hv D).params.2.2)
  rintro ⟨i,hi⟩
  obtain ⟨D,e,g⟩ := ((eventually ∅ i).and ((lt U b _).mp hi)).exists
  exact ((hv D).below i e.2).not_gt g

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compact
