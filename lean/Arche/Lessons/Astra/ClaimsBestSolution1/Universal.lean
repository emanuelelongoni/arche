import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsBestSolution1.Universal
noncomputable section

theorem walk {X : Type*} (base : X) (step : X → X) :
    ∃! f : ℕ → X, f 0 = base ∧ ∀ n, f (n+1) = step (f n) := by
  refine ⟨fun n => step^[n] base, ⟨rfl, fun n => Function.iterate_succ_apply' step n base⟩, ?_⟩
  rintro f ⟨h0,hs⟩
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ih, Function.iterate_succ_apply']

variable {X : Type*}

def Least (C : Set (Set X)) : Prop :=
  ∀ s : Set X, ∃ t ∈ C, s ⊆ t ∧ ∀ u ∈ C, s ⊆ u → t ⊆ u

def Closed (C : Set (Set X)) : Prop :=
  Set.univ ∈ C ∧ ∀ s ∈ C, ∀ t ∈ C, s ∩ t ∈ C

def Rules (C : Set (Set X)) : Prop :=
  ∃ L : Finset (Set X × X), ∀ s, s ∈ C ↔ ∀ r ∈ L, r.1 ⊆ s → r.2 ∈ s

theorem lamps [Finite X] (C : Set (Set X)) :
    (Least C ↔ Closed C) ∧ (Closed C ↔ Rules C) := by
  classical
  have cl : Closed C → Least C := by
    intro h s
    let D := {u ∈ C | s ⊆ u}
    refine ⟨⋂₀ D, ?_, Set.subset_sInter (fun u hu => hu.2),
      fun u hu su => Set.sInter_subset_of_mem (show u ∈ D from ⟨hu,su⟩)⟩
    suffices ∀ E : Set (Set X), E.Finite → E ⊆ C → ⋂₀ E ∈ C from
      this D (Set.toFinite _) (fun _ hu => hu.1)
    intro E he
    induction E, he using Set.Finite.induction_on with
    | empty => simpa using fun _ : (∅ : Set (Set X)) ⊆ C => h.1
    | @insert a E _ _ ih =>
      intro sub
      rw [Set.sInter_insert]
      exact h.2 _ (sub (Set.mem_insert _ _)) _ (ih ((Set.subset_insert _ _).trans sub))
  have lr : Least C → Rules C := by
    intro h
    let D : Set (Set X × X) := {r | ∀ u ∈ C, r.1 ⊆ u → r.2 ∈ u}
    refine ⟨(Set.toFinite D).toFinset, fun s => ⟨fun hs r hr =>
      ((Set.Finite.mem_toFinset _).mp hr) s hs, ?_⟩⟩
    intro obey
    obtain ⟨t,ht,st,minimal⟩ := h s
    have ts : t ⊆ s := fun x hx => obey (s,x)
      ((Set.Finite.mem_toFinset _).mpr (show (s,x) ∈ D from
        fun u hu su => minimal u hu su hx)) le_rfl
    rwa [Set.Subset.antisymm st ts]
  have rc : Rules C → Closed C := by
    rintro ⟨L,h⟩
    refine ⟨(h _).mpr (fun _ _ _ => Set.mem_univ _), fun s hs t ht => (h _).mpr ?_⟩
    intro r hr sub
    exact ⟨(h s).mp hs r hr (sub.trans Set.inter_subset_left),
      (h t).mp ht r hr (sub.trans Set.inter_subset_right)⟩
  exact ⟨⟨rc ∘ lr, cl⟩, ⟨lr ∘ cl, rc⟩⟩

end
end Arche.Lessons.Astra.ClaimsBestSolution1.Universal
