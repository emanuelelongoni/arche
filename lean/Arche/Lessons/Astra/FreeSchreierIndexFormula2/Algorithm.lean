import Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared
import Arche.Lessons.Astra.FreeSchreierIndexFormula2.Readout
import Arche.Lessons.Astra.FreeSchreierIndexFormula2.Coset
import Arche.Lessons.Astra.FreeSchreierIndexFormula2.Steps

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula2.Algorithm

open Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1.CoreDetermines
open Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared

universe u v w v' w'
variable {X : Type u} {G : XGraph.{u,v,w} X} {D : XGraph.{u,v',w'} X}
  {a : G.V} {b : D.V}

variable {H : Subgroup (FreeGroup X)}

private lemma descend {A B C : Type*} (q : A → B) (onto : Function.Surjective q)
    (k : A → C) (h : ∀ x y, q x = q y → k x = k y) :
    ∃ j : B → C, ∀ x, j (q x) = k x := by
  choose r hr using onto
  exact ⟨k ∘ r, fun x => h _ _ (hr _)⟩

/-- Factor the map through the fold using determinism in the coset graph. -/
theorem factor {f : BasedHom G a D b} (F : Fold f)
    (k : BasedHom G a (cosetGraph H) (coset H 1)) :
    ∃ j : BasedHom D b (cosetGraph H) (coset H 1), f.trans j = k := by
  have lab := (k.lab_eq F.e).trans (F.same.trans (k.lab_eq F.e').symm)
  have both := cosetGraph_folded H _ _ lab
  have src := F.source
  have eq : k.onE F.e = k.onE F.e' := by
    cases t : F.dir
    · rw [t] at src
      exact both.2 (by rw [k.stop_eq,k.stop_eq,show G.stop F.e = G.stop F.e' from src])
    · rw [t] at src
      exact both.1 (by rw [k.start_eq,k.start_eq,show G.start F.e = G.start F.e' from src])
  have ends : k.onV (G.to' (F.e,F.dir)) = k.onV (G.to' (F.e',F.dir)) := by
    cases F.dir
    · exact (k.start_eq _).symm.trans ((congrArg _ eq).trans (k.start_eq _))
    · exact (k.stop_eq _).symm.trans ((congrArg _ eq).trans (k.stop_eq _))
  obtain ⟨V,hV⟩ := descend f.onV F.ontoV k.onV (by
    intro x y he
    rcases (F.vertices _ _).mp he with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [rfl,ends,ends.symm])
  obtain ⟨E,hE⟩ := descend f.onE F.ontoE k.onE (by
    intro x y he
    rcases (F.edges _ _).mp he with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [rfl,eq,eq.symm])
  refine ⟨⟨V,E,?_,?_,?_,by rw [← f.base,hV,k.base]⟩, ?_⟩
  · intro d
    obtain ⟨e,rfl⟩ := F.ontoE d
    rw [hE,k.start_eq,f.start_eq,hV]
  · intro d
    obtain ⟨e,rfl⟩ := F.ontoE d
    rw [hE,k.stop_eq,f.stop_eq,hV]
  · intro d
    obtain ⟨e,rfl⟩ := F.ontoE d
    rw [hE,k.lab_eq,f.lab_eq]
  · exact BasedHom.ext (funext hV) (funext hE)

/-- All finite fold sequences, with their actual number of steps. -/
inductive Run (G : XGraph.{u,v,w} X) (a : G.V) :
    (D : XGraph.{u,v,w} X) → D.V → ℕ → Prop where
  | start : Run G a G a 0
  | step {D T : XGraph.{u,v,w} X} {b : D.V} {c : T.V} {n}
      (past : Run G a D b n) {f : BasedHom D b T c} (F : Fold f) : Run G a T c (n+1)

section
variable {T : XGraph.{u,v,w} X} {c : T.V} {n : ℕ}

private lemma transport [Finite G.E] (R : Run G a T c n)
    (k : BasedHom G a (cosetGraph H) (coset H 1)) :
    Finite T.E ∧ Nat.card G.E = Nat.card T.E + n ∧
    Nonempty (BasedHom T c (cosetGraph H) (coset H 1)) ∧
    ∃ j : BasedHom G a T c, Function.Surjective j.onV ∧ Function.Surjective j.onE := by
  induction R with
  | start =>
    exact ⟨inferInstance, by simp, ⟨k⟩,
      ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩,
      Function.surjective_id, Function.surjective_id⟩
  | @step D T b c n _ f F ih =>
    obtain ⟨fin,count,⟨j⟩,q,qv,qe⟩ := ih
    obtain ⟨k',_⟩ := factor F j
    have size := Steps.size F
    exact ⟨Finite.of_surjective _ F.ontoE, by omega, ⟨k'⟩, q.trans f,
      F.ontoV.comp qv, F.ontoE.comp qe⟩

private lemma terminate {T : XGraph.{u,v,w} X} {c : T.V} {n : ℕ} [Finite T.E] (R : Run G a T c n) :
    ∃ (U : XGraph.{u,v,w} X) (d : U.V) (l : ℕ), Run G a U d l ∧ n ≤ l ∧ U.Folded := by
  by_cases hf : T.Folded
  · exact ⟨T,c,n,R,le_rfl,hf⟩
  obtain ⟨U,d,f,⟨F⟩⟩ := Steps.possible hf c
  have : Finite U.E := Finite.of_surjective _ F.ontoE
  have lt : Nat.card U.E < Nat.card T.E := by rw [Steps.size F]; omega
  obtain ⟨V,e,l,r,h,folded⟩ := terminate (R.step F)
  exact ⟨V,e,l,r,by omega,folded⟩
termination_by Nat.card T.E

variable {m : ℕ} {p : Fin m → List (G.E × Bool)}

private lemma count (B : Coset.Bouquet G a p) :
    Finite G.E ∧ Nat.card G.E = ∑ i, (G.label (p i)).length := by
  classical
  let es := (List.finRange m).flatMap fun i => (p i).map Prod.fst
  let : Fintype G.E := ⟨es.toFinset, fun e => List.mem_toFinset.mpr (B.once.2 e)⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  change es.toFinset.card = _
  rw [List.toFinset_card_of_nodup B.once.1, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange m)]
  simp [XGraph.label, List.toFinset_finRange]

/-- Every prefix has the right subgroup and strict length bound. At a
terminal graph the core isomorphism and all read-off assertions hold. -/
theorem certificate (hm : 0 < m) (B : Coset.Bouquet G a p)
    (ne : ∀ i, G.label (p i) ≠ []) (red : ∀ i, IsReduced (G.label (p i)))
    (gen : Subgroup.closure (Set.range fun i => mk (G.label (p i))) = H)
    (R : Run G a T c n) :
    n < ∑ i, (G.label (p i)).length ∧
    T.Connected ∧ T.loops c = H ∧ EdgesOnCircuits T c ∧
    (∃ (U : XGraph.{u,v,w} X) (d : U.V) (l : ℕ), Run G a U d l ∧ n ≤ l ∧ U.Folded) ∧
    (T.Folded → Readout.Result T c H (fun i => mk (G.label (p i)))) := by
  obtain ⟨fin,card⟩ := count B
  obtain ⟨k⟩ := Coset.initial (H := H) B (by
    intro i
    rw [← gen]
    exact Subgroup.subset_closure ⟨i,rfl⟩)
  obtain ⟨finiteT,size,⟨j⟩,q,qv,qe⟩ := transport R k
  have hc : T.Connected := by
    intro x y
    obtain ⟨u,rfl⟩ := qv x
    obtain ⟨v,rfl⟩ := qv y
    obtain ⟨l,hl,_⟩ := B.cover u
    obtain ⟨r,hr,_⟩ := B.cover v
    exact ⟨_,q.walk (XGraph.isWalk_append.mpr ⟨a,XGraph.isWalk_invRev hl,hr⟩)⟩
  have walks (i) : T.IsWalk c (q.onSteps (p i)) c := by
    simpa only [q.base] using q.walk (B.walk i)
  have nonempty : Nonempty T.E := by
    have h := ne ⟨0,hm⟩
    cases t : p ⟨0,hm⟩ with
    | nil => exact (h (by rw [t]; rfl)).elim
    | cons s _ => exact ⟨q.onE s.1⟩
  have pos : 0 < Nat.card T.E := Nat.card_pos
  have loops : T.loops c = H := by
    apply le_antisymm
    · exact j.loops_le.trans (loops_base H).le
    · rw [← gen,Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨_,walks i,by rw [q.label]⟩
  have edges : EdgesOnCircuits T c := by
    intro e
    obtain ⟨e,rfl⟩ := qe e
    obtain ⟨i,l,d,r,h⟩ := Coset.uses B e
    refine ⟨_,d,walks i,XGraph.reduced_of_label (by rw [q.label]; exact red i),?_⟩
    exact List.mem_map.mpr ⟨(e,d),by simp [h],rfl⟩
  have : Finite T.V := finite_vertices hc c
  exact ⟨by omega,hc,loops,edges,terminate R,fun hf => Readout.readout hc hf loops edges gen⟩

end


end Arche.Lessons.Astra.FreeSchreierIndexFormula2.Algorithm
