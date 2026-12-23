import Mathlib
open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Loops.Product
open FundamentalGroup Path.Homotopic.Quotient
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (a : X) (b : Y)

def projections : FundamentalGroup (X × Y) (a,b) →* FundamentalGroup X a × FundamentalGroup Y b :=
  (FundamentalGroup.map ⟨Prod.fst,continuous_fst⟩ (a,b)).prod
    (FundamentalGroup.map ⟨Prod.snd,continuous_snd⟩ (a,b))

lemma onto : Function.Surjective (projections a b) := by
  rintro ⟨x,y⟩
  obtain ⟨p,hp⟩ := mk_surjective x.toPath
  obtain ⟨q,hq⟩ := mk_surjective y.toPath
  refine ⟨fromPath (mk (p.prod q)),Prod.ext ?_ ?_⟩
  · exact congrArg fromPath hp
  · exact congrArg fromPath hq

lemma pairHomotopies (p q : Path (a,b) (a,b))
    (h : (p.map continuous_fst).Homotopic (q.map continuous_fst))
    (k : (p.map continuous_snd).Homotopic (q.map continuous_snd)) : p.Homotopic q := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  refine ⟨{ toFun := fun x => (H x,K x)
            continuous_toFun := by fun_prop
            map_zero_left := by simp
            map_one_left := by simp
            prop' := ?_ }⟩
  intro t s hs
  exact Prod.ext (H.prop t s hs) (K.prop t s hs)

lemma faithful : Function.Injective (projections a b) := by
  intro x y he
  obtain ⟨p,hp⟩ := mk_surjective x.toPath
  obtain ⟨q,hq⟩ := mk_surjective y.toPath
  have E : projections a b (fromPath (mk p)) = projections a b (fromPath (mk q)) := by
    rw [hp,hq]; exact he
  have fst : mk (p.map continuous_fst) = mk (q.map continuous_fst) :=
    congrArg (fun z => toPath z.1) E
  have snd : mk (p.map continuous_snd) = mk (q.map continuous_snd) :=
    congrArg (fun z => toPath z.2) E
  have H := pairHomotopies a b p q (eq.mp fst) (eq.mp snd)
  exact congrArg fromPath (hp.symm.trans ((eq.mpr H).trans hq))

/-- top.loops.product.proof -/
theorem product : Function.Bijective (projections a b) :=
  ⟨faithful a b,onto a b⟩


