import Arche.Lessons.Next.LinCanonical.FieldOfTwo

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Small
open Matrix Polynomial
open Arche.Lessons.Next.LinCanonical.SizeThree
open Arche.Lessons.Next.LinCanonical.FieldOfTwo (F exists_of_list unit_iff_last)
open Arche.Lessons.ModulesPid.RationalForm (Similar)

abbrev M := Matrix (Fin 2) (Fin 2) F
abbrev Code := (F × F) ⊕ F

def label : Code → List F[X]
  | .inl (a,b) => [X^2 + C a * X + C b]
  | .inr c => [X + C c, X + C c]

def constant : Code → F
  | .inl (_,b) => b
  | .inr c => c

lemma inj : Function.Injective label := by
  rintro (⟨a,b⟩|a) (⟨c,d⟩|c) e <;> simp [label] at e ⊢
  · have h := congrArg (fun p : F[X] => p.coeff 1) e
    have g := congrArg (fun p : F[X] => p.coeff 0) e
    simp [coeff_X, coeff_C, coeff_X_pow] at h g
    exact ⟨h,g⟩
  · exact e

lemma realize (c : Code) : ∃ A : M, HasList A (label c) := by
  apply exists_of_list
  rcases c with ⟨a,b⟩|a
  · have h : (X^2 + C a * X + C b).natDegree = 2 := by compute_degree!
    have hm : (X^2 + C a * X + C b).Monic := by monicity!
    simpa only [label, List.mem_singleton, forall_eq] using
      (show (X^2 + C a * X + C b).Monic ∧ 0 < (X^2 + C a * X + C b).natDegree from
        ⟨hm, by rw [h]; decide⟩)
  · simp [label, monic_X_add_C]
  · cases c <;> simp [label]
  · rcases c with ⟨a,b⟩|a
    · simp [label]; compute_degree!
    · simp [label]

lemma units {A : M} {c : Code} (h : HasList A (label c)) :
    IsUnit A ↔ constant c ≠ 0 := by
  rcases c with ⟨a,b⟩|a
  · simpa [constant] using unit_iff_last h (f := X^2 + C a * X + C b) rfl
  · simpa [constant] using unit_iff_last h (f := X + C a) rfl

lemma classify (A : M) : ∃! c, HasList A (label c) := by
  obtain ⟨l,h,_⟩ := list_unique A
  obtain ⟨as,rfl,hc⟩ := list_polys h
  obtain ⟨ma,da⟩ := list_members h
  set m := minpoly F A
  obtain ⟨mon,pos⟩ := ma m (by simp)
  rw [List.pairwise_append] at da
  have ha : ∀ f ∈ as, f.Monic ∧ 0 < f.natDegree ∧ f ∣ m := fun f hf =>
    ⟨(ma f (by simp [hf])).1, (ma f (by simp [hf])).2, da.2.2 f hf m (by simp)⟩
  have deg : (as ++ [m]).prod.natDegree = 2 := by
    rw [hc, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have code : ∃ c, label c = as ++ [m] := by
    rcases before (by decide : 2 ≤ 3) mon pos ha deg with ⟨d,rfl⟩ | ⟨d,rfl⟩ | ⟨_,bad,_⟩
    · refine ⟨.inl (m.coeff 1,m.coeff 0), ?_⟩
      have h2 : m.coeff 2 = 1 := by simpa only [d] using (show m.coeff m.natDegree = 1 from mon)
      have e := m.as_sum_range_C_mul_X_pow
      rw [d] at e
      simp [Finset.sum_range_succ,h2] at e
      simp only [label,List.nil_append,List.cons.injEq,and_true]
      exact (by linear_combination -e)
    · refine ⟨.inr (m.coeff 0), ?_⟩
      change [X + C (m.coeff 0), X + C (m.coeff 0)] = [m,m]
      rw [← mon.eq_X_add_C d]
    · contradiction
  obtain ⟨c,eq⟩ := code
  have hc' : HasList A (label c) := eq.symm ▸ h
  exact ⟨c,hc',fun _ h' => inj ((list_unique A).unique h' hc')⟩

theorem certificate :
    Fintype.card M = 16 ∧
    (∀ A : M, ∃! c, HasList A (label c)) ∧
    (∀ (A : M) c, HasList A (label c) → ∀ B : M, Similar A B ↔ HasList B (label c)) ∧
    {c | ∃ A : M, HasList A (label c)}.ncard = 6 ∧
    {c | ∃ A : M, HasList A (label c) ∧ IsUnit A}.ncard = 3 := by
  have all : {c | ∃ A : M, HasList A (label c)} = Set.univ := Set.eq_univ_of_forall realize
  have inv : {c | ∃ A : M, HasList A (label c) ∧ IsUnit A} =
      {c | constant c ≠ 0} := by
    ext c
    obtain ⟨A,h⟩ := realize c
    exact ⟨fun ⟨_,h',u⟩ => (units h').mp u, fun e => ⟨A,h,(units h).mpr e⟩⟩
  rw [all,inv,Set.ncard_univ,Nat.card_eq_fintype_card]
  refine ⟨?_,classify,fun _ _ h _ => ⟨fun e => list_of_similar e.symm h,similar_of_list h⟩, ?_, ?_⟩
  · simp [Matrix, F, ZMod.card]
  · decide
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    decide

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Small
