import Arche.Lessons.Astra.LogicProceduresComputation1.Reduction

namespace Arche.Lessons.Astra.LogicProceduresComputation1.Programs
open Arche.Lessons.Undecidable Universal Halting Listable Computable
open Arche.Lessons.Astra.LogicProceduresComputation1.Reduction

open scoped Classical
/-- Both reductions use the program which waits for the diagonal computation
and then returns zero, independently of its own argument. -/
private theorem waitZero : ∃ r : ℕ → ℕ, Computable r ∧
    ∀ x y, φ (r x) y = if _ : K x then Part.some 0 else Part.none := by
  classical
  obtain ⟨r,hr,h⟩ := specializeInput (g := fun x _ => (φ x x).map (fun _ => 0))
    ((universal.comp fst fst).map (Computable.const 0).to₂)
  refine ⟨r,hr,fun x y => ?_⟩
  rw [h]
  split
  · rename_i hx
    rw [← Part.some_get (show (φ x x).Dom from hx)]
    rfl
  · rename_i hx
    rw [Part.eq_none_iff'.mpr (show ¬(φ x x).Dom from hx)]
    simp

def harmful (e : ℕ) := ∃ x, 0 ∈ φ e x

theorem scanner : Listed harmful ∧ ¬ Listed (fun e => ¬ harmful e) ∧
    ∀ L : Set ℕ, Listed (· ∈ L) → (∀ e ∈ L, ¬ harmful e) →
      {e | ¬ harmful e ∧ e ∉ L}.Infinite := by
  classical
  have pos : Listed harmful := by
    let R (p : ℕ × ℕ) := clock ((p.1,p.2.unpair.1),p.2.unpair.2) = 1
    have d : ComputablePred R := by
      apply Computable.computablePred
      exact Primrec.eq.decide.to_comp.comp (timed.1.to_comp.comp
        ((fst.pair (fst.comp (unpair.comp snd))).pair (snd.comp (unpair.comp snd)))) (Computable.const 1)
    apply listProjection
    refine ⟨R,d,fun e => ?_⟩
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨t,ht⟩ := timed.2.1 e x 0 hx
      exact ⟨Nat.pair x t,by simpa [R] using ht t le_rfl⟩
    · rintro ⟨z,hz⟩
      exact ⟨z.unpair.1,timed.2.2.2.1 e _ z.unpair.2 0 hz⟩
  obtain ⟨r,hr,h⟩ := waitZero
  have neg : ¬ Listed (fun e => ¬ harmful e) := by
    intro listing
    apply haltListed.2
    exact (pull (R := fun e => ¬ harmful e) hr (fun x => by
      by_cases hx : K x <;> simp [harmful,h,hx])).2.1 listing
  refine ⟨pos,neg,?_⟩
  intro L hl safe fin
  have missed := (both.mp (finiteDec _ fin)).1
  apply neg
  have he : (fun e => ¬ harmful e) = (fun e => e ∈ L ∨ e ∈ {e | ¬ harmful e ∧ e ∉ L}) := by
    funext e
    apply propext
    change (¬ harmful e) ↔ e ∈ L ∨ (¬ harmful e ∧ e ∉ L)
    specialize safe e
    tauto
  rw [he]
  exact unionListed hl missed

private theorem untilStop : ∃ s : ℕ → ℕ, Computable s ∧
    ∀ x, (∀ y, φ (s x) y = Part.some 0) ↔ ¬ K x := by
  let g (x y : ℕ) := cond (decide (clock ((x,x),y) = 0)) (Part.some 0) Part.none
  have hg : Partrec₂ g := Partrec.cond
    (Primrec.eq.decide.to_comp.comp (timed.1.to_comp.comp ((fst.pair fst).pair snd)) (Computable.const 0))
    (Computable.const 0).partrec Partrec.none
  obtain ⟨s,hs,h⟩ := specializeInput hg
  refine ⟨s,hs,fun x => ⟨?_,?_⟩⟩
  · intro he hx
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨k,hk⟩ := timed.2.1 x x y hy
    specialize he k
    simp [h,g,hk k le_rfl] at he
  · intro hx y
    simp [h,g,timed.2.2.1 x x hx y]

def equalPair (z : ℕ) := φ z.unpair.1 = φ z.unpair.2

theorem sameFunction :
    (¬ Listed equalPair ∧ ¬ Listed (fun z => ¬ equalPair z)) ∧
    ∀ c, (∀ y, φ c y = Part.some 0) →
      ¬ Listed (fun e => φ e = φ c) ∧ ¬ Listed (fun e => φ e ≠ φ c) := by
  classical
  obtain ⟨s,hs,hspec⟩ := untilStop
  obtain ⟨r,hr,hrspec⟩ := waitZero
  have fixed (c : ℕ) (hc : ∀ y, φ c y = Part.some 0) :
      ¬ Listed (fun e => φ e = φ c) ∧ ¬ Listed (fun e => φ e ≠ φ c) := by
    have extc (i : ℕ) : φ i = φ c ↔ ∀ y, φ i y = Part.some 0 := by
      exact ⟨fun h y => by rw [h,hc],fun h => funext fun y => (h y).trans (hc y).symm⟩
    constructor
    · intro l
      exact haltListed.2 ((pull (R := fun e => φ e = φ c) hs
        (fun x => by simpa only [extc] using (hspec x).symm)).2.1 l)
    · intro l
      exact haltListed.2 ((pull (R := fun e => φ e ≠ φ c) hr
        (fun x => by by_cases hx : K x <;> simp [Ne,extc,hrspec,hx])).2.1 l)
  obtain ⟨c,hc⟩ := indexOfPart (Computable.const (0:ℕ) (α := ℕ)).partrec
  have f := fixed c (fun y => by rw [hc]; rfl)
  have pc : Computable (fun e => Nat.pair e c) :=
    Computable.encode.comp (Computable.id.pair (Computable.const c))
  exact ⟨⟨fun l => f.1 ((pull (R := equalPair) pc (fun x => by simp [equalPair])).2.1 l),
    fun l => f.2 ((pull (R := fun z => ¬ equalPair z) pc (fun x => by simp [equalPair])).2.1 l)⟩,fixed⟩

end Arche.Lessons.Astra.LogicProceduresComputation1.Programs
