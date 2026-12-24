import Mathlib
import Arche.Lessons.Games.Hierarchy
import Arche.Lessons.Games.UniversalSpace

namespace Arche.Lessons.Games.Analytic
open Set MeasureTheory Hierarchy Function
variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

def proj (F : Set (X × N)) : Set X := {x | ∃ y, (x,y) ∈ F}

lemma projection (A : Set X) :
    AnalyticSet A ↔ ∃ F : Set (X × N), IsClosed F ∧ proj F = A := by
  rw [AnalyticSet]
  constructor
  · rintro (rfl|⟨f,hf,rfl⟩)
    · exact ⟨∅,isClosed_empty,by ext; simp [proj]⟩
    exact ⟨{p | f p.2 = p.1},isClosed_eq (hf.comp continuous_snd) continuous_fst,rfl⟩
  rintro ⟨F,cl,rfl⟩
  rcases F.eq_empty_or_nonempty with h|h
  · left; ext; simp [h,proj]
  have := cl.polishSpace
  have := h.to_subtype
  obtain ⟨f,hf,sur⟩ := UniversalSpace.cert F
  right
  refine ⟨fun y => (f y).val.1,(continuous_subtypeVal.comp hf).fst,?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(f y).property⟩
  rintro ⟨y,h⟩
  obtain ⟨z,e⟩ := sur ⟨(x,y),h⟩
  exact ⟨z,by dsimp; rw [e]⟩

lemma unions (A : ℕ → Set X) (h : ∀ i, AnalyticSet (A i)) :
    AnalyticSet (⋃ i, A i) := by
  choose F cl eq using fun i => (projection _).mp (h i)
  let tail := fun p : X × N => (p.1,fun k : ℕ => p.2 (k+1))
  let T := {p : X × N | tail p ∈ F (p.2 0)}
  apply (projection _).mpr
  refine ⟨T,?_,?_⟩
  · have e : T = ⋂ i, ({p : X × N | p.2 0 = i}ᶜ ∪ tail ⁻¹' F i) := by
      ext p
      simp only [mem_iInter,mem_union,mem_compl_iff,mem_ofPred_eq,mem_preimage,T]
      exact ⟨fun h i => or_iff_not_imp_left.mpr fun hi => by
        rw [← not_not.mp hi]; exact h,fun h => (h _).resolve_left (not_not.mpr rfl)⟩
    rw [e]
    apply isClosed_iInter
    intro i
    have op : IsOpen {p : X × N | p.2 0 = i} :=
      (isOpen_discrete ({i} : Set ℕ)).preimage (show Continuous (fun p : X × N => p.2 0) by fun_prop)
    exact op.isClosed_compl.union ((cl i).preimage (by unfold tail; fun_prop))
  ext x
  simp only [mem_iUnion,← eq,proj,mem_ofPred_eq]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y 0,fun k => y (k+1),hy⟩
  rintro ⟨i,y,h⟩
  exact ⟨fun n => Nat.casesOn (motive := fun _ => ℕ) n i y,h⟩

lemma intersections (A : ℕ → Set X) (h : ∀ i, AnalyticSet (A i)) :
    AnalyticSet (⋂ i, A i) := by
  choose F cl eq using fun i => (projection _).mp (h i)
  let f := fun i (p : X × N) => (p.1,row i p.2)
  apply (projection _).mpr
  refine ⟨⋂ i, f i ⁻¹' F i,isClosed_iInter fun i =>
    (cl i).preimage (by unfold f row; fun_prop),?_⟩
  ext x
  simp only [mem_iInter,← eq,proj,mem_ofPred_eq,mem_preimage,f]
  constructor
  · exact fun ⟨y,h⟩ i => ⟨row i y,h i⟩
  intro h
  choose z hz using h
  obtain ⟨y,hy⟩ := pack z
  exact ⟨y,fun i => by rw [hy]; exact hz i⟩

lemma closedAnalytic {A : Set X} (h : IsClosed A) : AnalyticSet A := by
  apply (projection _).mpr
  exact ⟨Prod.fst ⁻¹' A,h.preimage continuous_fst,by ext; simp [proj]⟩

lemma countableOps {I : Type*} [Countable I] (A : I → Set X) (h : ∀ i, AnalyticSet (A i)) :
    AnalyticSet (⋃ i, A i) ∧ AnalyticSet (⋂ i, A i) := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    rw [iUnion_of_empty,iInter_of_empty]
    exact ⟨closedAnalytic isClosed_empty,closedAnalytic isClosed_univ⟩
  | inr ne =>
    obtain ⟨v,hv⟩ := exists_surjective_nat I
    rw [← hv.iUnion_comp A,← hv.iInter_comp A]
    exact ⟨unions _ (fun n => h (v n)),intersections _ (fun n => h (v n))⟩

lemma borelPair {A : Set X} (h : MeasurableSet[borel X] A) :
    AnalyticSet A ∧ AnalyticSet Aᶜ := by
  have base (S : Set X) (op : IsOpen S) : AnalyticSet S ∧ AnalyticSet Sᶜ := by
    refine ⟨?_,closedAnalytic op.isClosed_compl⟩
    obtain ⟨F,cl,e⟩ := balls op
    rw [← e]
    exact unions F (fun i => closedAnalytic (cl i))
  refine MeasurableSpace.generateFrom_induction {U : Set X | IsOpen U}
    (fun S _ => AnalyticSet S ∧ AnalyticSet Sᶜ) (fun S op _ => base S op)
    (base _ isOpen_empty) ?_ ?_ A h
  · intro S _ p
    exact ⟨p.2,by simpa using p.1⟩
  intro S _ p
  rw [compl_iUnion]
  exact ⟨unions S (fun i => (p i).1),intersections _ (fun i => (p i).2)⟩

lemma diagonalSet : ∃ A : Set N, AnalyticSet A ∧ ¬AnalyticSet Aᶜ ∧ ¬MeasurableSet[borel N] A := by
  obtain ⟨U,op,names⟩ := universalOpen (N × N)
  let V := Uᶜ
  let d := fun p : N × N => (p.1,p)
  let A := proj (d ⁻¹' V)
  have an : AnalyticSet A := (projection _).mpr
    ⟨_,op.isClosed_compl.preimage (show Continuous d by unfold d; fun_prop),rfl⟩
  have bad : ¬AnalyticSet Aᶜ := by
    intro ha
    obtain ⟨F,cl,e⟩ := (projection _).mp ha
    obtain ⟨z,hz⟩ := names _ cl.isOpen_compl
    have diag : z ∈ A ↔ z ∈ Aᶜ := by
      rw [← e]
      simp [A,proj,d,V,hz]
    exact iff_not_self diag
  exact ⟨A,an,bad,fun h => bad (borelPair h).2⟩

/-- logic.games.analytic.proof -/
theorem cert (Z : Type*) [TopologicalSpace Z] [PolishSpace Z] :
    (∀ A : Set Z, AnalyticSet A ↔ ∃ F : Set (Z × N), IsClosed F ∧ proj F = A) ∧
    (∀ (I : Type*) [Countable I] (A : I → Set Z), (∀ i, AnalyticSet (A i)) →
      AnalyticSet (⋃ i, A i) ∧ AnalyticSet (⋂ i, A i)) ∧
    (∀ A : Set Z, MeasurableSet[borel Z] A → AnalyticSet A) ∧
    (∃ A : Set N, AnalyticSet A ∧ ¬AnalyticSet Aᶜ ∧ ¬MeasurableSet[borel N] A) :=
  ⟨projection,fun _ _ => countableOps,fun _ h => (borelPair h).1,diagonalSet⟩

end Arche.Lessons.Games.Analytic
