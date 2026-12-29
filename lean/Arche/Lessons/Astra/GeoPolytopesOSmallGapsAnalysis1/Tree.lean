import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Tree
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared


open scoped Classical
variable {S D V : Type*}

/-- Walking with two commuting flips stays inside a square. -/
theorem square {a c : Flip S} (comm : ∀ x, a (c x) = c (a x))
    {x y : S} (e : key a c y = key a c x) :
    y = x ∨ y = c x ∨ y = a x ∨ y = c (a x) := by
  let p := fun z => z = x ∨ z = c x ∨ z = a x ∨ z = c (a x)
  have ha : Holds a p := by
    apply holds
    rintro z (rfl|rfl|rfl|rfl) <;> simp [p, comm, a.twice _]
  have hc : Holds c p := by
    apply holds
    rintro z (rfl|rfl|rfl|rfl) <;> simp [p, c.twice _]
  exact (same.mp e p ha hc).mpr (.inl rfl)

/-- Add one new vertex and one edge at a time, keeping an invariant `P`
of the chosen edges. Only an edge crossing the cut can be chosen. -/
theorem span [Nonempty S] [Finite V] [Finite D] [DecidableEq D]
    (a b c : Flip S) (comm : ∀ x, a (c x) = c (a x))
    (v : S → V) (e : S → D) (hv : Labels b c v) (he : Labels a c e)
    (allowed : Finset D)
    (connected : ∀ p : S → Prop, (∀ x, e x ∈ allowed → (p (a x) ↔ p x)) →
      Holds b p → Holds c p → ∀ x y, p x ↔ p y)
    (P : Finset D → Prop) (start : P ∅)
    (grow : ∀ (T : Finset D) x, P T → v (a x) ≠ v x →
      (∀ y, v y = v x → e y ∉ T) → P (insert (e x) T)) :
    ∃ T : Finset D, T ⊆ allowed ∧ T.card + 1 = Nat.card V ∧ P T := by
  let := Fintype.ofFinite V
  have ea (x) : e (a x) = e x := (he.labels _ _).mpr (first _ _ x)
  have vb (x) : v (b x) = v x := (hv.labels _ _).mpr (first _ _ x)
  have vc (x) : v (c x) = v x := (hv.labels _ _).mpr (second _ _ x)
  let ok (R : Finset V) := ∃ T : Finset D, T ⊆ allowed ∧ T.card + 1 = R.card ∧
    P T ∧ ∀ x, e x ∈ T → v x ∈ R
  let sets := Finset.univ.filter ok
  have non : sets.Nonempty := by
    let x := Classical.arbitrary S
    refine ⟨{v x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ∅, Finset.empty_subset _,
      by simp, start, by simp⟩⟩
  obtain ⟨R, hR, mx⟩ := sets.exists_max_image Finset.card non
  obtain ⟨T, ha, ht, hP, ends⟩ := (Finset.mem_filter.mp hR).2
  have closed (x) (hx : e x ∈ allowed) (h : v (a x) ∈ R) : v x ∈ R := by
    by_contra out
    have fresh (y) (eq : v y = v x) : e y ∉ T :=
      fun hy => out (eq ▸ ends y hy)
    have h' : ok (insert (v x) R) := by
      refine ⟨insert (e x) T, Finset.insert_subset hx ha, ?_,
        grow T x hP (fun heq => out (heq ▸ h)) fresh, ?_⟩
      · rw [Finset.card_insert_of_notMem out, Finset.card_insert_of_notMem (fresh _ rfl), ht]
      · intro y hy
        rcases Finset.mem_insert.mp hy with eq | old
        · rcases square comm ((he.labels _ _).mp eq) with rfl|rfl|rfl|rfl <;>
            simp [vc, h]
        · exact Finset.mem_insert_of_mem (ends y old)
    have bad := mx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    rw [Finset.card_insert_of_notMem out] at bad
    omega
  have const := connected (fun x => v x ∈ R)
    (fun x hx => ⟨closed x hx, fun h => closed (a x) (by rwa [ea]) (by rwa [a.twice _])⟩)
    (fun x => by simp only [vb]) (fun x => by simp only [vc])
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  obtain ⟨x, rfl⟩ := hv.onto u
  have full : R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    obtain ⟨y, rfl⟩ := hv.onto w
    exact (const x y).mp hu
  rw [full, Finset.card_univ] at ht
  exact ⟨T, ha, ht.trans Nat.card_eq_fintype_card.symm, hP⟩
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits

variable [Finite S] (G : Sheet S)

abbrev E := Block G.a G.c
abbrev Vtx := Block G.b G.c
abbrev Side := Block G.a G.b
abbrev edge := key G.a G.c
abbrev vertex := key G.b G.c

def openWalk (T : Finset (E G)) : Prop :=
  ∀ p : S → Prop, Holds G.a p → Holds G.b p →
    (∀ x, edge G x ∉ T → (p (G.c x) ↔ p x)) → ∀ x y, p x ↔ p y

/-- At the fresh leaf the rest of the circuit replaces the forbidden step.
At the other end use the two vertex exchanges to transport this detour. -/
theorem leaf (T : Finset (E G)) (x : S) (ht : openWalk G T)
    (diff : vertex G (G.a x) ≠ vertex G x)
    (new : ∀ y, vertex G y = vertex G x → edge G y ∉ T) :
    openWalk G (insert (edge G x) T) := by
  intro p ha hb hc
  apply ht p ha hb
  intro y old
  by_cases e : edge G y = edge G x
  · have bypass : p (G.c x) ↔ p x := by
      let t := turn G.b G.c
      let k := minimalPeriod t x
      have pos : 0 < k := period_pos _ _ x
      have alt (i : ℕ) (hi : i < k) : p (t^[i+1] x) ↔ p (G.c x) := by
        induction i with
        | zero => exact hb (G.c x)
        | succ i ih =>
          let z := t^[i+1] x
          have vz : vertex G z = vertex G x := same_turn _ _ _ _
          have other : edge G z ≠ edge G x := by
            intro eq
            rcases square G.commute eq with h|h|h|h
            · have hp : IsPeriodicPt t (i+1) x := h
              exact (Nat.not_le.mpr hi) (hp.minimalPeriod_le (Nat.succ_pos _))
            · exact no_return G.b G.c x _ h
            · exact diff (h ▸ vz)
            · rw [h] at vz
              exact diff ((second G.b G.c _).symm.trans vz)
          have ok : edge G z ∉ insert (edge G x) T :=
            fun h => (Finset.mem_insert.mp h).elim other (new z vz)
          rw [iterate_succ_apply']
          exact (hb (G.c z)).trans ((hc z ok).trans (ih (by omega)))
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have last := alt i (by omega)
      have ret : t^[k] x = x := iterate_minimalPeriod
      rw [hi] at ret
      rw [show t^[i+1] x = x from ret] at last
      exact last.symm
    have opposite : p (G.c (G.a x)) ↔ p (G.a x) := by
      rw [← G.commute, ha, ha]
      exact bypass
    rcases square G.commute e with rfl|rfl|rfl|rfl
    · exact bypass
    · rw [G.c.twice _]
      exact bypass.symm
    · exact opposite
    · rw [G.c.twice _]
      exact opposite.symm
  · exact hc y (fun h => (Finset.mem_insert.mp h).elim e old)

omit [Finite S] in
theorem reverse {a b : Flip S} : Labels b a (key a b) :=
  ⟨key_onto _ _, fun _ _ => ⟨fun h => same.mpr fun p i j => same.mp h p j i,
    fun h => same.mpr fun p i j => same.mp h p j i⟩⟩

/-- Primal and dual spanning trees are disjoint. -/
theorem bound [Nonempty S] :
    Nat.card (Vtx G) + Nat.card (Side G) ≤ Nat.card (E G) + 2 := by
  let := Fintype.ofFinite (E G)
  have init : openWalk G ∅ :=
    fun p a b c => G.connected p a b fun x => c x (Finset.notMem_empty _)
  obtain ⟨T, -, nT, walk⟩ := span G.a G.b G.c G.commute (vertex G) (edge G)
    ⟨key_onto _ _, fun _ _ => Iff.rfl⟩ ⟨key_onto _ _, fun _ _ => Iff.rfl⟩
    Finset.univ (fun p a => G.connected p (fun x => a x (Finset.mem_univ _)))
    (openWalk G) init (leaf G)
  obtain ⟨D, sub, nD, -⟩ := span G.c G.b G.a (fun x => (G.commute x).symm)
    (key G.a G.b) (edge G) reverse reverse Tᶜ
    (fun p c b a => walk p a b fun x h => c x (Finset.mem_compl.mpr h))
    (fun _ => True) trivial (by intros; trivial)
  have h := Finset.card_le_card sub
  have sum := Finset.card_add_card_compl T
  rw [← Nat.card_eq_fintype_card] at sum
  unfold Vtx Side E at *
  omega
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Tree

