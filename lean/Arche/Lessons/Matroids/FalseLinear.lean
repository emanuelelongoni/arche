import Mathlib
import Arche.Lessons.Matroids.Fano
import Arche.Lessons.Matroids.Incidence

namespace Arche.Lessons.Matroids.FalseLinear
open Finset
open Fano (P pts Matches tri triDet triSet coordinates binaryLine)

open Matrix Submodule

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]

lemma model (F : Type) [Field F] : tri F (pts F 4) (pts F 5) (pts F 6) ↔ (2 : F) ≠ 0 := by
  rw [triDet]
  norm_num [pts,Matrix.det_fin_three]

lemma obstruction {v : P → V} (h : Matches F K v) : (2 : F) ≠ 0 ↔ (2 : K) ≠ 0 := by
  rw [← model,← coordinates h,triSet _ _ _ _ (by decide) (by decide) (by decide),
      triSet _ _ _ _ (by decide) (by decide) (by decide),h]

abbrev Ground := Bool × P
def half (b : Bool) (S : Finset Ground) := univ.filter fun i => (b,i) ∈ S

def independent (S : Finset Ground) :=
  LinearIndepOn (ZMod 2) (pts (ZMod 2)) (half false S) ∧
  LinearIndepOn ℚ (pts ℚ) (half true S)

lemma dimension {A : Finset P} (h : LinearIndepOn F (pts F) A) :
    Module.finrank F (span F (pts F '' (↑A : Set P))) = A.card := by
  classical
  have l := h.id_image
  rw [← coe_image] at l ⊢
  rw [finrank_span_finset_eq_card l,card_image_iff.mpr h.injOn]

lemma augment {A B : Finset P} (h : LinearIndepOn F (pts F) A)
    (g : LinearIndepOn F (pts F) B) (lt : A.card < B.card) :
    ∃ i ∈ B \ A, LinearIndepOn F (pts F) (insert i (↑A : Set P)) := by
  by_contra! n
  have l : span F (pts F '' (↑B : Set P)) ≤ span F (pts F '' (↑A : Set P)) := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_contra ne
    have na : i ∉ A := fun ha => ne (subset_span (Set.mem_image_of_mem _ ha))
    exact n i (mem_sdiff.mpr ⟨hi,na⟩) (h.insert ne)
  have := Submodule.finrank_mono l
  rw [dimension h,dimension g] at this
  omega

lemma pieces (S : Finset Ground) : S.card = (half false S).card + (half true S).card := by
  let L := (half false S).image (Prod.mk false)
  let R := (half true S).image (Prod.mk true)
  have e : S = L ∪ R := by
    ext ⟨b,i⟩
    cases b <;> simp [L,R,half]
  have d : Disjoint L R := by
    apply disjoint_left.mpr
    rintro ⟨b,i⟩
    cases b <;> simp [L,R]
  exact (congrArg card e).trans ((card_union_of_disjoint d).trans (congrArg₂ (· + ·)
    (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
    (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))))

lemma exchange {A B : Finset Ground} (a : independent A) (b : independent B)
    (lt : A.card < B.card) : ∃ x ∈ B \ A, independent (insert x A) := by
  rw [pieces A,pieces B] at lt
  by_cases l : (half false A).card < (half false B).card
  · obtain ⟨i,hi,p⟩ := augment a.1 b.1 l
    refine ⟨(false,i),by simpa [half] using hi,?_⟩
    have e : half false (insert (false,i) A) = insert i (half false A) := by ext; simp [half]
    have f : half true (insert (false,i) A) = half true A := by ext; simp [half]
    unfold independent
    rw [e,f,coe_insert]
    exact ⟨p,a.2⟩
  obtain ⟨i,hi,p⟩ := augment a.2 b.2 (by omega)
  refine ⟨(true,i),by simpa [half] using hi,?_⟩
  have e : half true (insert (true,i) A) = insert i (half true A) := by ext; simp [half]
  have f : half false (insert (true,i) A) = half false A := by ext; simp [half]
  unfold independent
  rw [e,f,coe_insert]
  exact ⟨a.1,p⟩

lemma restrictPart (v : Ground → V) (b : Bool) (S : Set P) :
    LinearIndepOn K v (Prod.mk b '' S) ↔ LinearIndepOn K (v ∘ Prod.mk b) S := by
  let f : ↥S → Ground := fun i => (b,i.val)
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.snd h)
  have eq : Prod.mk b '' S = Set.range f := by ext; simp [f]
  rw [eq,linearIndepOn_range_iff inj]
  rfl

/-- comb.matroids.false-linear.witness -/
theorem certificate :
    independent ∅ ∧ (∀ A B, A ⊆ B → independent B → independent A) ∧
    (∀ A B, independent A → independent B → A.card < B.card →
      ∃ x ∈ B \ A, independent (insert x A)) ∧
    (∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] (v : Ground → W),
      ¬ (∀ S : Finset Ground, independent S ↔ LinearIndepOn L v S)) ∧
    ∀ (D X : Type) [Fintype D] [Fintype X] [DecidableEq X] (a b : D → X)
      (Y : Finset D) (L : Type) [Field L], LinearIndepOn L (Incidence.edgeVec a b L) (↑Y : Set D) ↔
        Y.card + Incidence.cc a b Y = Fintype.card X := by
  classical
  refine ⟨by simp [independent,half],?_,fun _ _ => exchange,?_,fun _ _ _ _ _ a b Y L _ => Incidence.forest a b Y L⟩
  · intro A B s h
    have m (b) : (half b A : Set P) ⊆ half b B :=
      fun _ hi => mem_filter.mpr ⟨mem_univ _,s (mem_filter.mp hi).2⟩
    exact ⟨h.1.mono (m _),h.2.mono (m _)⟩
  intro L W _ _ _ v h
  have first : Matches (ZMod 2) L (v ∘ Prod.mk false) := by
    intro S
    rw [← restrictPart]
    have e : half false (Prod.mk false '' S).toFinset = S.toFinset := by ext; simp [half]
    have z : half true (Prod.mk false '' S).toFinset = ∅ := by ext; simp [half]
    have l := h (Prod.mk false '' S).toFinset
    unfold independent at l
    rw [e,z] at l
    simpa using l
  have zero := binaryLine first
  have second : Matches ℚ L (v ∘ Prod.mk true) := by
    intro S
    rw [← restrictPart]
    have e : half true (Prod.mk true '' S).toFinset = S.toFinset := by ext; simp [half]
    have z : half false (Prod.mk true '' S).toFinset = ∅ := by ext; simp [half]
    have l := h (Prod.mk true '' S).toFinset
    unfold independent at l
    rw [e,z] at l
    simpa using l
  exact (obstruction second).mp (by norm_num) zero

end Arche.Lessons.Matroids.FalseLinear
