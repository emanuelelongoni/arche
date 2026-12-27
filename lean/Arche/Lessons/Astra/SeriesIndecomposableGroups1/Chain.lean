import Mathlib
import Arche.Lessons.GroupSeries.RemakDecompositionTools
import Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

namespace Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain

open Subgroup Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

variable {G : Type*} [Group G] {A B C K L M X : Subgroup G}

/-- All factors are viewed in the original group. -/
structure Split (M A B : Subgroup G) : Prop where
  left : A.Normal
  right : B.Normal
  dis : Disjoint A B
  join : A ⊔ B = M

def Factor (A : Subgroup G) : Prop := ∃ B, Split ⊤ A B

lemma Split.symm (h : Split M A B) : Split M B A :=
  ⟨h.right,h.left,h.dis.symm,(sup_comm _ _).trans h.join⟩

lemma Split.le (h : Split M A B) : A ≤ M := le_sup_left.trans_eq h.join

lemma Split.lt (h : Split M A B) (b : B ≠ ⊥) : A < M := by
  refine lt_of_le_of_ne h.le fun e => b ?_
  exact h.dis.symm.eq_bot_of_le (h.symm.le.trans_eq e.symm)

lemma Split.grow (h : Split M A B) (a : A ≠ ⊥) : B < M := h.symm.lt a

lemma separate (h : Disjoint A B) (a : X ≤ A) (c : C ≤ A)
    (d : Disjoint X C) (b : B.Normal) : Disjoint X (C ⊔ B) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx he
  change x ∈ (↑(C ⊔ B) : Set G) at he
  rw [Subgroup.mul_normal] at he
  obtain ⟨y,hy,z,hz,rfl⟩ := he
  have ez := Subgroup.disjoint_def.mp h ((A.mul_mem_cancel_left (c hy)).mp (a hx)) hz
  simp only [ez,mul_one] at hx ⊢
  exact Subgroup.disjoint_def.mp d hx hy

lemma Split.compose (h : Split X M K) (s : Split M A B) :
    Split X A (B ⊔ K) ∧ Split (B ⊔ K) B K := by
  have := s.right
  have := h.right
  exact ⟨⟨s.left,inferInstance,separate h.dis s.le s.symm.le s.dis h.right,
    by rw [← sup_assoc,s.join,h.join]⟩,⟨s.right,h.right,h.dis.mono_left s.symm.le,rfl⟩⟩

lemma Factor.part (f : Factor M) (h : Split M A B) : Factor A := by
  obtain ⟨K,hK⟩ := f
  exact ⟨_,(hK.compose h).1⟩

lemma Factor.normal (f : Factor M) : M.Normal := f.choose_spec.left

lemma split_of_decomposable (f : Factor M) (m : M ≠ ⊥) (bad : ¬ Indecomposable M) :
    ∃ A B, Split M A B ∧ A ≠ ⊥ ∧ B ≠ ⊥ := by
  obtain ⟨K,h⟩ := f
  have d : IsDirectProduct M K := ⟨h.left,h.right,h.join,disjoint_iff.mp h.dis⟩
  obtain ⟨U,V,u,v,nu,nv,s,i⟩ := not_not.mp
    (fun no => bad ⟨M.nontrivial_iff_ne_bot.mpr m,no⟩)
  refine ⟨U.map M.subtype,V.map M.subtype,⟨normal_of_factor d nu,normal_of_factor d nv,
    disjoint_iff.mpr ?_,?_⟩,mt (U.map_eq_bot_iff_of_injective M.subtype_injective).mp u,
    mt (V.map_eq_bot_iff_of_injective M.subtype_injective).mp v⟩
  · rw [← Subgroup.map_inf _ _ _ M.subtype_injective,i,Subgroup.map_bot]
  · rw [← Subgroup.map_sup,s,Subgroup.map_top,range_subtype]

/-- The empty family is allowed for the trivial subgroup. -/
def Good (M : Subgroup G) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (H : ι → Subgroup G),
    (∀ i, (H i).Normal) ∧ (∀ i, Indecomposable (H i)) ∧ iSupIndep H ∧ (⨆ i, H i) = M

lemma good_bot : Good (⊥ : Subgroup G) :=
  ⟨Empty,inferInstance,fun _ => ⊥,fun i => i.elim,fun i => i.elim,
    iSupIndep_subsingleton _,by simp⟩

lemma good_one (f : M.Normal) (h : Indecomposable M) : Good M :=
  ⟨Unit,inferInstance,fun _ => M,fun _ => f,fun _ => h,iSupIndep_subsingleton _,by simp⟩

lemma combine (s : Split M A B) (a : Good A) (b : Good B) : Good M := by
  obtain ⟨ι,_,H,hn,hi,hd,rfl⟩ := a
  obtain ⟨κ,_,L,ln,li,ld,rfl⟩ := b
  let T := Sum.elim H L
  refine ⟨ι ⊕ κ,inferInstance,T,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact hn i
    · exact ln i
  · rintro (i|i)
    · exact hi i
    · exact li i
  · rintro (i|i)
    · apply (separate s.dis (le_iSup H i) (iSup_le fun j => iSup_le fun _ => le_iSup H j)
        (hd i) s.right).mono_right
      refine iSup_le fun j => iSup_le fun h => ?_
      cases j with
      | inl j => exact le_sup_of_le_left (le_iSup₂_of_le j (fun e => h (congrArg Sum.inl e)) le_rfl)
      | inr j => exact le_sup_of_le_right (le_iSup L j)
    · apply (separate s.dis.symm (le_iSup L i) (iSup_le fun j => iSup_le fun _ => le_iSup L j)
        (ld i) s.left).mono_right
      refine iSup_le fun j => iSup_le fun h => ?_
      cases j with
      | inr j => exact le_sup_of_le_left (le_iSup₂_of_le j (fun e => h (congrArg Sum.inr e)) le_rfl)
      | inl j => exact le_sup_of_le_right (le_iSup H j)
  · rw [iSup_sum]
    exact s.join

lemma split_bad (f : Factor M) (bad : ¬ Good M) :
    ∃ A B, Split M A B ∧ ¬ Good A ∧ B ≠ ⊥ := by
  obtain ⟨A,B,s,a,b⟩ := split_of_decomposable f (fun e => bad (e.symm ▸ good_bot))
    (fun h => bad (good_one f.normal h))
  by_cases ha : Good A
  · exact ⟨B,A,s.symm,fun hb => bad (combine s ha hb),a⟩
  · exact ⟨A,B,s,ha,b⟩

lemma trivialSplit (h : M.Normal) : Split M M ⊥ :=
  ⟨h,inferInstance,disjoint_bot_right,sup_bot_eq _⟩

lemma topFactor : Factor (⊤ : Subgroup G) := ⟨⊥,trivialSplit inferInstance⟩

def HasRemak (G : Type*) [Group G] :=
  ∃ r : ℕ, 1 ≤ r ∧ ∃ H : Fin r → Subgroup G, IsRemak H

lemma conclude [Nontrivial G] (good : Good (⊤ : Subgroup G)) : HasRemak G := by
  obtain ⟨ι,_,H,hn,hi,hd,hs⟩ := good
  have ne : Nonempty ι := by
    by_contra! h
    exact bot_ne_top ((iSup_of_empty H).symm.trans hs)
  let _ := Fintype.ofFinite ι
  have d : IsRemak H := ⟨hn,hi,hd,hs⟩
  exact ⟨Fintype.card ι,Fintype.card_pos,_,d.comp (Fintype.equivFin ι).symm⟩

/-- Under the descending condition take a minimal bad direct factor. -/
lemma minGood (h : MinOn G Subgroup.Normal) : Good (⊤ : Subgroup G) := by
  have minimal {S : Set (Subgroup G)} (sn : ∀ X ∈ S, X.Normal) (ne : S.Nonempty) :
      ∃ M ∈ S, ∀ X ∈ S, ¬ X < M := by
    by_contra! no
    choose! next hn lt using no
    obtain ⟨X,hx⟩ := ne
    let f (n : ℕ) := next^[n] X
    have mem (n : ℕ) : f n ∈ S := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [show f (n+1) = next (f n) from Function.iterate_succ_apply' ..]; exact hn _ ih
    have step (n : ℕ) : f (n+1) < f n := by
      simpa only [f,Function.iterate_succ_apply'] using lt _ (mem n)
    obtain ⟨n,e⟩ := h f (fun i => sn _ (mem i)) (antitone_nat_of_succ_le fun i => (step i).le)
    exact (step n).ne (e _ n.le_succ)
  by_contra bad
  let S := {M : Subgroup G | Factor M ∧ ¬ Good M}
  obtain ⟨M,⟨f,b⟩,small⟩ := minimal (S := S) (fun _ hx => hx.1.normal) ⟨⊤,topFactor,bad⟩
  obtain ⟨A,B,s,a,hb⟩ := split_bad f b
  exact small A ⟨f.part s,a⟩ (s.lt hb)

/-- A maximal proper factor has an indecomposable complement. -/
lemma findPiece (h : MaxOn G Subgroup.Normal) (f : Factor L) (l : L ≠ ⊥) :
    ∃ M K, Split L M K ∧ Indecomposable M := by
  let S := {K : Subgroup G | ∃ M, Split L M K ∧ M ≠ ⊥}
  obtain ⟨K,⟨M,s,m⟩,max⟩ := exists_maximal_member h (F := S)
    (fun _ hx => hx.choose_spec.1.right) ⟨⊥,L,trivialSplit f.normal,l⟩
  refine ⟨M,K,s,?_⟩
  by_contra bad
  obtain ⟨A,B,d,a,b⟩ := split_of_decomposable (f.part s) m bad
  obtain ⟨large,more⟩ := s.compose d
  exact max (B ⊔ K) ⟨A,large,a⟩ (more.grow b)

/-- A largest good direct factor leaves no nontrivial complement. -/
lemma maxGood (h : MaxOn G Subgroup.Normal) : Good (⊤ : Subgroup G) := by
  let S := {N : Subgroup G | Factor N ∧ Good N}
  obtain ⟨N,⟨⟨L,s⟩,good⟩,max⟩ := exists_maximal_member h (F := S)
    (fun _ hx => hx.1.normal)
    ⟨⊥,⟨⊤,(trivialSplit inferInstance).symm⟩,good_bot⟩
  by_cases l : L = ⊥
  · have e := s.join
    rw [l,sup_bot_eq] at e
    exact e ▸ good
  obtain ⟨M,K,d,m⟩ := findPiece h ⟨N,s.symm⟩ l
  obtain ⟨large,more⟩ := s.symm.compose d.symm
  exact (max (M ⊔ N) ⟨⟨K,large.symm⟩,combine more (good_one d.left m) good⟩
    (more.grow (M.nontrivial_iff_ne_bot.mp m.1))).elim

theorem extremal [Nontrivial G] (h : MaxOn G Subgroup.Normal ∨ MinOn G Subgroup.Normal) :
    HasRemak G := conclude (h.elim maxGood minGood)

/-- Simultaneous descent in the bad component and ascent in the product of
the discarded components. Every stage is a splitting of the ambient group. -/
theorem sequences (bad : ¬ Good (⊤ : Subgroup G)) :
    ∃ U V : ℕ → Subgroup G, (∀ n, Split ⊤ (U n) (V n) ∧ ¬ Good (U n)) ∧
      (∀ n, U (n+1) < U n) ∧ (∀ n, V n < V (n+1)) := by
  let State := {p : Subgroup G × Subgroup G // Split ⊤ p.1 p.2 ∧ ¬ Good p.1}
  let initial : State := ⟨(⊤,⊥),trivialSplit inferInstance,bad⟩
  have advance (p : State) : ∃ q : State, q.val.1 < p.val.1 ∧ p.val.2 < q.val.2 := by
    obtain ⟨A,B,d,a,b⟩ := split_bad ⟨p.val.2,p.property.1⟩ p.property.2
    obtain ⟨large,more⟩ := p.property.1.compose d
    exact ⟨⟨(A,B ⊔ p.val.2),large,a⟩,d.lt b,more.grow b⟩
  choose next step using advance
  let f (n : ℕ) := next^[n] initial
  refine ⟨fun n => (f n).val.1,fun n => (f n).val.2,fun n => (f n).property,?_,?_⟩
  · intro n
    simpa only [f, Function.iterate_succ_apply'] using (step (f n)).1
  · intro n
    simpa only [f, Function.iterate_succ_apply'] using (step (f n)).2

theorem splitting [Nontrivial G] (h : MaxOn G Subgroup.Normal ∨ MinOn G Subgroup.Normal) :
    HasRemak G := by
  apply conclude
  by_contra bad
  obtain ⟨U,V,s,down,up⟩ := sequences bad
  rcases h with max|min
  · obtain ⟨n,e⟩ := max V (fun n => (s n).1.right) (monotone_nat_of_le_succ fun i => (up i).le)
    exact (up n).ne (e _ n.le_succ).symm
  · obtain ⟨n,e⟩ := min U (fun n => (s n).1.left) (antitone_nat_of_succ_le fun i => (down i).le)
    exact (down n).ne (e _ n.le_succ)

theorem consequences (proof : MaxOn G Subgroup.Normal ∨ MinOn G Subgroup.Normal → HasRemak G) :
    (Finite G → HasRemak G) ∧ ((∃ S : Series G, S.IsChief) → HasRemak G) := by
  constructor
  · intro h
    apply proof
    left
    intro H _ hm
    obtain ⟨n,hn⟩ := WellFoundedGT.monotone_chain_condition ⟨H,hm⟩
    exact ⟨n,fun i hi => (hn i hi).symm⟩
  · exact fun h => proof (.inl (((composition_and_chief_series G).2.1.1.mp h).1))

def Result (G : Type*) [Group G] :=
  (MaxOn G Subgroup.Normal ∨ MinOn G Subgroup.Normal → HasRemak G) ∧
  (Finite G → HasRemak G) ∧ ((∃ S : Series G, S.IsChief) → HasRemak G)

theorem extremalCertificate (G : Type*) [Group G] [Nontrivial G] : Result G :=
  ⟨extremal,consequences extremal⟩

theorem splittingCertificate (G : Type*) [Group G] [Nontrivial G] : Result G :=
  ⟨splitting,consequences splitting⟩

end Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
