import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Sound
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Cut

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Growth
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1 Arche.Lessons.Astra.LogicProofTheoryParisHarrington2
open Arche.Lessons.TypesAndTruth Arche.Lessons.TypesAndTruth.Models

def total (g : Sym 2) : Form 0 := .all (.ex (.eq (.app g x_) .zero))

lemma total_iff {X : Type} (M : Str X) (g : Sym 2) :
    M.trueIn (total g) ↔ ∀ x, ∃ y, M.fn g ![x,y] = M.zero := by
  simp only [Str.trueIn,total,Str.sat,Semantics.val_zero]
  apply forall_congr'
  intro x
  apply exists_congr
  intro y
  rw [Str.val]
  have e : (fun i : Fin 2 => M.val (Fin.snoc (Fin.snoc Fin.elim0 x) y) (x_ i)) = ![x,y] := by
    funext j
    fin_cases j <;> rfl
  rw [e]

open Represent in
lemma search (g : Sym 2) : ∃ q : Sym 4, ∀ (X : Type) (M : Str X), M.Arithmetic →
    ∀ r c m b, M.fn q ![r,c,m,b] = M.zero ↔
      ¬∃ y, M.lt y b ∧ M.fn g ![m,y] = M.zero := by
  classical
  have p : PrimrecRel (fun y m : ℕ => g.ev ![m,y] = 0) := by
    apply Primrec.eq.comp _ (.const 0)
    apply (Primitive.ev_pr g).comp
    apply Primitive.pr_vec
    intro i
    fin_cases i
    · exact Primrec.snd
    exact Primrec.fst
  have pr := p.exists_mem_list.comp (Primrec.list_range.comp (proj_pr (3 : Fin 4))) (proj_pr 2)
  obtain ⟨q,e⟩ := symbol_exists (Primrec.ite pr.not (Primrec.const (0:ℕ)) (.const 1))
  refine ⟨q,fun X M ar r c m b => ?_⟩
  have s := (((var (Fin.last 4)).lt (var (3 : Fin 4).castSucc)).and
    (((var (2 : Fin 4).castSucc).binary g (var (Fin.last 4))).eq (zero (M := M)))).ex
  simp only [Fin.snoc_last,Fin.snoc_castSucc] at s
  apply (((fn q).eq zero).iff s.neg).pass ar _ ![r,c,m,b]
  intro a
  rw [e]
  simp [List.mem_range]

def Earlier (g : Sym 2) := ∃ r c m₀ : ℕ, Valid r c m₀ ∧
  ∀ m ≥ m₀, ∃ y < R r c m, g.ev ![m,y] = 0

theorem earlier (g : Sym 2) (proof : PA (total g)) : Earlier g := by
  classical
  by_contra fail
  obtain ⟨q,eq⟩ := search g
  have often : Often q := by
    intro r c hr hc
    apply Set.infinite_of_forall_exists_gt
    intro a
    by_contra! h
    apply fail
    refine ⟨r,c,max r (a+1),⟨hr,hc,by omega⟩,fun m hm => ?_⟩
    by_contra none
    have e := (eq ℕ standard (fun _ x => x) r c m (R r c m)).mpr (by
      simpa only [Str.lt,standard,Str.zero,Sym.ev,less_ev] using none)
    have := h m ⟨by omega,e⟩
    omega
  obtain ⟨P,hP⟩ := Cut.certificate.1
  obtain ⟨X,M,r,c,m,b,I,trueM,_,_,_,hit,down,⟨cl,pa⟩,_,_,mi,bo⟩ := Cut.certificate.2 P q hP often
  have ar : M.Arithmetic := fun A => (trueM A).mpr
  obtain ⟨y,hy⟩ := (total_iff _ _).mp (Sound.sound pa proof) ⟨m,mi⟩
  apply (eq X M ar r c m b).mp hit
  refine ⟨y.val,Sound.smaller ar down y.property bo,?_⟩
  have := congrArg Subtype.val hy
  rwa [Sound.two,Sound.zero] at this

def graph (f : Sym 1) : Sym 2 := lam (a2 eqt (a1 f (x_ 0)) (x_ 1))

lemma graph_model (f : Sym 1) (I : Mod) (x y : I.M) :
    I.fn (graph f) ![x,y] = I.fn eqt ![I.fn f ![x],y] := by
  simp [graph,fn_lam]

lemma graph_total (f : Sym 1) : PA (total (graph f)) := by
  apply Sound.complete
  intro I
  apply (total_iff _ _).mpr
  intro x
  exact ⟨I.fn f ![x],(graph_model f I x _).trans (eqt_self _)⟩

theorem primitive (f : ℕ → ℕ) (pr : Primrec f) :
    ∃ r c m₀ : ℕ, Valid r c m₀ ∧ ∀ m ≥ m₀, f m < R r c m := by
  obtain ⟨s,e⟩ := symbol_exists (pr.comp (proj_pr (0 : Fin 1)))
  obtain ⟨r,c,m₀,h,a⟩ := earlier _ (graph_total s)
  refine ⟨r,c,m₀,h,fun m hm => ?_⟩
  obtain ⟨y,low,hy⟩ := a m hm
  have eq : eqt.ev ![s.ev ![m],y] = 0 := (graph_model s Models.N m y).symm.trans hy
  rw [Recognise.ev_eqt,e] at eq
  exact lt_of_eq_of_lt eq low

def D (m : ℕ) := (Finset.Icc 1 m).sup (fun r => (Finset.Icc 1 m).sup (fun c => R r c m))

theorem diagonal (g : Sym 2) (proof : PA (total g)) :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, ∃ y < D m, g.ev ![m,y] = 0 := by
  obtain ⟨r,c,m₀,⟨hr,hc,rm⟩,h⟩ := earlier g proof
  refine ⟨max m₀ c,fun m hm => ?_⟩
  obtain ⟨y,low,hy⟩ := h m (by omega)
  refine ⟨y,low.trans_le ?_,hy⟩
  exact (Finset.le_sup (f := fun c => R r c m)
    (Finset.mem_Icc.mpr ⟨hc,by omega⟩)).trans
      (Finset.le_sup (f := fun r => (Finset.Icc 1 m).sup (fun c => R r c m))
        (Finset.mem_Icc.mpr ⟨hr,by omega⟩))

theorem certificate :
    (∀ g : Sym 2, PA (total g) → Earlier g) ∧
    (∀ f : ℕ → ℕ, Primrec f → ∃ r c m₀ : ℕ, Valid r c m₀ ∧ ∀ m ≥ m₀, f m < R r c m) ∧
    ∀ g : Sym 2, PA (total g) → ∃ m₁ : ℕ, ∀ m ≥ m₁, ∃ y < D m, g.ev ![m,y] = 0 :=
  ⟨earlier,primitive,diagonal⟩

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Growth
