import Arche.Lessons.Next.N8Choice.Switches
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace Arche.Lessons.Astra.SetChoiceChoice1.Overlook

open Set Filter
open Arche.Lessons.Next.N8Choice.Switches

abbrev Seq := ℕ → Bool

def overlooks (A : Set Seq) (u : Seq) (K : Set ℕ) : Prop :=
  ∀ v, (diff v u).Finite → Disjoint (diff v u) K → (v ∈ A ↔ u ∈ A)

def O : Prop :=
  ∀ A : ℕ → Set Seq, ∃ u, ∀ k, ∃ K : Set ℕ, K.Finite ∧ overlooks (A k) u K

def Plan (g : ℕ → Seq → Bool) : Prop :=
  (∀ n u v, (∀ j, j ≠ n → u j = v j) → g n u = g n v) ∧
  ∀ u, {n | g n u ≠ u n}.Finite

def Transversal (T : Set Seq) : Prop :=
  ∀ u : Seq, ∃! v, v ∈ T ∧ (close ℕ).r v u

def Free (U : Ultrafilter ℕ) : Prop :=
  ∀ s : Set ℕ, s.Finite → s ∉ U

lemma disjoint_move {K : Set ℕ} {n : ℕ} (h : n ∉ K) (u : Seq) :
    Disjoint (diff (move n u) u) K := by
  refine disjoint_left.mpr fun j hj hK => ?_
  have e : j = n := by by_contra hn; exact hj (move_ne hn u)
  exact h (e ▸ hK)

lemma noLamp (hO : O) : ¬ ∃ L : Seq → Bool, Perfect L := by
  rintro ⟨L, hL⟩
  obtain ⟨u, hu⟩ := hO (fun _ => {v | L v = true})
  obtain ⟨K, hK, look⟩ := hu 0
  obtain ⟨n, hn⟩ := hK.exists_notMem
  have he := look (move n u) (close_move n u) (disjoint_move hn u)
  change L (move n u) = true ↔ L u = true at he
  rw [hL] at he
  cases L u <;> simp_all

lemma noPlan (hO : O) : ¬ ∃ g, Plan g := by
  rintro ⟨g, hblind, hfinite⟩
  let A (k : ℕ) : Set Seq := {u | ∀ n ≥ k, g n u = u n}
  obtain ⟨u, hu⟩ := hO A
  obtain ⟨k, hk⟩ := (hfinite u).bddAbove
  have hA : u ∈ A (k + 1) := by
    intro n hn
    by_contra hne
    have := hk (show n ∈ {n | g n u ≠ u n} from hne)
    omega
  obtain ⟨K, hK, look⟩ := hu (k + 1)
  obtain ⟨m, hm⟩ := hK.bddAbove
  let n := max (k + 1) (m + 1)
  have hn : n ∉ K := fun hmem => by
    have := hm hmem
    have := le_max_right (k + 1) (m + 1)
    omega
  have new : move n u ∈ A (k + 1) :=
    (look _ (close_move n u) (disjoint_move hn u)).mpr hA
  have same := hblind n (move n u) u (fun _ hj => move_ne hj u)
  have he := (new n (le_max_left _ _)).symm.trans (same.trans (hA n (le_max_left _ _)))
  rw [move_same] at he
  cases u n <;> simp_all

noncomputable def transversalLamp (T : Set Seq) (u : Seq) : Bool := by
  classical
  exact decide (∃ v ∈ T, (close ℕ).r v u ∧ Even (diff u v).ncard)

lemma transversal_perfect {T : Set Seq} (hT : Transversal T) :
    Perfect (transversalLamp T) := by
  classical
  intro u n
  obtain ⟨v, hv, uniq⟩ := hT u
  have test (w : Seq) (hw : (close ℕ).r w u) :
      transversalLamp T w = decide (Even (diff w v).ncard) := by
    unfold transversalLamp
    congr 1
    apply propext
    constructor
    · rintro ⟨t, ht, htclose, he⟩
      have e := uniq t ⟨ht, (close ℕ).trans htclose hw⟩
      simpa only [e] using he
    · intro he
      exact ⟨v, hv.1, (close ℕ).trans hv.2 ((close ℕ).symm hw), he⟩
  rw [test _ (close_move n u), test u ((close ℕ).refl u)]
  simp only [parity_move v u n ((close ℕ).symm hv.2), decide_not]

def oddPrefixes (u : Seq) : Set ℕ :=
  {m | oddLamp (m + 1) (fun i => u i)}

lemma oddPrefixes_move {u : Seq} {n m : ℕ} (hm : n ≤ m) :
    m ∈ oddPrefixes (move n u) ↔ m ∈ (oddPrefixes u)ᶜ := by
  let i : Fin (m + 1) := ⟨n, Nat.lt_succ_of_le hm⟩
  have e : (fun j : Fin (m + 1) => move n u j) = move i (fun j => u j) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [i, move_same]
    · have hji : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
      simp [move_ne hj, move_ne hji]
  have perfect : Perfect (oddLamp (m + 1)) := by
    intro x j
    rw [odd_eq, odd_eq, perfect_even _ x j]
  change oddLamp (m + 1) (fun j => move n u j) = true ↔
    ¬ oddLamp (m + 1) (fun j => u j) = true
  rw [e, perfect]
  cases oddLamp (m + 1) (fun j => u j) <;> simp

noncomputable def ultrafilterLamp (U : Ultrafilter ℕ) (u : Seq) : Bool := by
  classical
  exact decide (oddPrefixes u ∈ U)

lemma ultrafilter_perfect {U : Ultrafilter ℕ} (hU : Free U) :
    Perfect (ultrafilterLamp U) := by
  classical
  intro u n
  have htail : Ioi n ∈ U := by
    rw [← compl_Iic, Ultrafilter.compl_mem_iff_notMem]
    exact hU _ (finite_Iic n)
  have same : oddPrefixes (move n u) ∈ U ↔ (oddPrefixes u)ᶜ ∈ U := by
    constructor
    · intro h
      exact mem_of_superset (inter_mem h htail) fun m hm =>
        (oddPrefixes_move hm.2.le).mp hm.1
    · intro h
      exact mem_of_superset (inter_mem h htail) fun m hm =>
        (oddPrefixes_move hm.2.le).mpr hm.1
  unfold ultrafilterLamp
  simp only [same.trans Ultrafilter.compl_mem_iff_notMem, decide_not]

theorem excludes (hO : O) :
    (¬ ∃ L : Seq → Bool, Perfect L) ∧ (¬ ∃ g, Plan g) ∧
      (¬ ∃ T, Transversal T) ∧ (¬ ∃ U, Free U) := by
  refine ⟨noLamp hO, noPlan hO, ?_, ?_⟩
  · rintro ⟨T, hT⟩
    exact noLamp hO ⟨transversalLamp T, transversal_perfect hT⟩
  · rintro ⟨U, hU⟩
    exact noLamp hO ⟨ultrafilterLamp U, ultrafilter_perfect hU⟩

lemma transversalOfChoice :
    ∃ T : Set Seq, Transversal T := by
  classical
  let pick (q : Quotient (close ℕ)) : Seq :=
    Classical.choose (Quotient.exists_rep q)
  have rep (q : Quotient (close ℕ)) : Quotient.mk (close ℕ) (pick q) = q :=
    Classical.choose_spec (Quotient.exists_rep q)
  refine ⟨range pick, fun u => ⟨pick (Quotient.mk (close ℕ) u), ?_, ?_⟩⟩
  · exact ⟨mem_range_self _, Quotient.exact (rep _)⟩
  · rintro _ ⟨⟨q, rfl⟩, h⟩
    have e := (rep q).symm.trans (Quotient.sound h)
    rw [e]

lemma planOfTransversal {T : Set Seq} (hT : Transversal T) : ∃ g, Plan g := by
  classical
  let pick (u : Seq) : Seq := Classical.choose (hT u).exists
  have pick_spec (u : Seq) : pick u ∈ T ∧ (close ℕ).r (pick u) u :=
    Classical.choose_spec (hT u).exists
  have uniq (u v : Seq) (h : (close ℕ).r v u) : pick v = pick u :=
    (hT u).unique ⟨(pick_spec v).1, (close ℕ).trans (pick_spec v).2 h⟩ (pick_spec u)
  refine ⟨fun n u => pick u n, ⟨?_, fun u => (pick_spec u).2⟩⟩
  intro n u v h
  have hv : (close ℕ).r v u := (finite_singleton n).subset fun j hj => by
    by_contra hn
    exact hj (h j hn).symm
  change pick u n = pick v n
  rw [uniq u v hv]

/-- set.choice.overlook.proof. The four exclusions, and existence using ambient choice. -/
theorem certificate :
    (O → (¬ ∃ L : Seq → Bool, Perfect L) ∧ (¬ ∃ g, Plan g) ∧
      (¬ ∃ T, Transversal T) ∧ (¬ ∃ U, Free U)) ∧
    ((∃ L : Seq → Bool, Perfect L) ∧ (∃ g, Plan g) ∧
      (∃ T, Transversal T) ∧ (∃ U, Free U) ∧ ¬ O) := by
  obtain ⟨T, hT⟩ := transversalOfChoice
  have lamp := Exists.intro (transversalLamp T) (transversal_perfect hT)
  exact ⟨excludes, lamp, planOfTransversal hT, ⟨T, hT⟩,
    ⟨hyperfilter ℕ, fun _ hs => hs.notMem_hyperfilter⟩, fun hO => (noLamp hO) lamp⟩

end Arche.Lessons.Astra.SetChoiceChoice1.Overlook
