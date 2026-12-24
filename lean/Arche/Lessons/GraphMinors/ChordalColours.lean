import Arche.Lessons.GraphMinors.Chordal
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! The number of colours of a chordal graph. -/

namespace Arche.Lessons.GraphMinors.ChordalColours
open SimpleGraph Chordal

variable {V : Type*} {G : SimpleGraph V}

/-- `ω` is the largest number of vertices any two of which are neighbours. -/
def LargestClique (G : SimpleGraph V) (ω : ℕ) : Prop :=
  IsGreatest {n | ∃ s : Finset V, G.IsClique s ∧ s.card = n} ω

/-- `n` is the least number of colours in a colouring in which neighbours have different colours. -/
def LeastColours (G : SimpleGraph V) (n : ℕ) : Prop :=
  IsLeast {n | ∃ c : V → Fin n, ∀ u v, G.Adj u v → c u ≠ c v} n

/-- Step 1. The least number of colours of a chordal graph is `ω`. -/
lemma step1 [Finite V] [Nonempty V] (hG : IsChordal G) {ω : ℕ} (hω : LargestClique G ω) :
    LeastColours G ω := by
  classical
  constructor
  · obtain ⟨e, he⟩ := (chordal G).2.1.mp ((chordal G).1.mp hG)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos : 0 < ω := hω.2 ⟨{v₀}, by simp, by simp⟩
    -- the last `d` vertices can be coloured
    have key : ∀ d, d ≤ Nat.card V → ∃ c : V → Fin ω, ∀ i j : Fin (Nat.card V),
        Nat.card V ≤ i + d → Nat.card V ≤ j + d → G.Adj (e i) (e j) → c (e i) ≠ c (e j) := by
      intro d
      induction d with
      | zero => exact fun _ => ⟨fun _ => ⟨0, hpos⟩, fun i j hi => by have := i.2; omega⟩
      | succ d ih =>
        intro hd
        obtain ⟨c, hc⟩ := ih (by omega)
        let i₀ : Fin (Nat.card V) := ⟨Nat.card V - (d + 1), by omega⟩
        -- the coloured neighbours are a complete set, together with `e i₀` at most `ω` vertices
        let N : Finset V := (Finset.univ.filter fun j => i₀ < j ∧ G.Adj (e i₀) (e j)).image e
        have hN : ∀ u ∈ N, G.Adj (e i₀) u ∧ ∃ j, i₀ < j ∧ u = e j := by
          intro u hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨(Finset.mem_filter.mp hj).2.2, j, (Finset.mem_filter.mp hj).2.1, rfl⟩
        have hcl : G.IsClique (insert (e i₀) N : Finset V) := by
          rw [Finset.coe_insert, isClique_insert]
          exact ⟨clique_mono (he i₀) fun u hu => hN u hu, fun u hu _ => (hN u hu).1⟩
        have hcard : N.card < ω := by
          have h1 := hω.2 ⟨_, hcl, rfl⟩
          rwa [Finset.card_insert_of_notMem fun h => (hN _ h).1.ne rfl] at h1
        -- one of the `ω` colours is free
        obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (N.image c).card < (Finset.univ : Finset (Fin ω)).card by
            rw [Finset.card_univ, Fintype.card_fin]; exact Finset.card_image_le.trans_lt hcard)
        have hfree : ∀ j, i₀ < j → G.Adj (e i₀) (e j) → c (e j) ≠ f := fun j hj hadj h =>
          hf (Finset.mem_image.mpr ⟨e j, Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hadj⟩, rfl⟩, h⟩)
        have hlt : ∀ j : Fin (Nat.card V), Nat.card V ≤ j + (d + 1) → j ≠ i₀ → i₀ < j := by
          intro j hj hne
          have h1 : (j : ℕ) ≠ Nat.card V - (d + 1) := fun h => hne (Fin.ext h)
          exact Fin.lt_def.mpr (show Nat.card V - (d + 1) < (j : ℕ) by omega)
        refine ⟨Function.update c (e i₀) f, fun i j hi hj hadj => ?_⟩
        by_cases h1 : i = i₀
        · have h2 : j ≠ i₀ := by rintro rfl; exact hadj.ne (by rw [h1])
          rw [h1, Function.update_self, Function.update_of_ne fun h => h2 (e.injective h)]
          exact (hfree j (hlt j hj h2) (h1 ▸ hadj)).symm
        · by_cases h2 : j = i₀
          · rw [h2, Function.update_self, Function.update_of_ne fun h => h1 (e.injective h)]
            exact hfree i (hlt i hi h1) (h2 ▸ hadj.symm)
          · rw [Function.update_of_ne fun h => h1 (e.injective h),
              Function.update_of_ne fun h => h2 (e.injective h)]
            have h3 : Nat.card V - (d + 1) < (i : ℕ) := hlt i hi h1
            have h4 : Nat.card V - (d + 1) < (j : ℕ) := hlt j hj h2
            exact hc i j (by omega) (by omega) hadj
    obtain ⟨c, hc⟩ := key _ le_rfl
    refine ⟨c, fun u v huv => ?_⟩
    simpa using hc (e.symm u) (e.symm v) (by omega) (by omega) (by simpa using huv)
  · -- vertices that are all neighbours of each other need different colours
    rintro n ⟨c, hc⟩
    obtain ⟨s, hs, rfl⟩ := hω.1
    have := Finset.card_le_card_of_injOn (s := s) (t := Finset.univ) c (by simp)
      fun a ha b hb h => by_contra fun hab => hc a b (hs ha hb hab) h
    simpa using this

/-- Step 2. The cycle of length 5 has `ω = 2`, but needs 3 colours. -/
lemma step2 : LargestClique (cycleGraph 5) 2 ∧ LeastColours (cycleGraph 5) 3 := by
  refine ⟨⟨⟨{0, 1}, by decide, by decide⟩, ?_⟩, ⟨![0, 1, 0, 1, 2], by decide⟩, ?_⟩
  · -- no three vertices are neighbours of each other
    rintro n ⟨s, hs, rfl⟩
    revert s; decide
  · rintro n ⟨c, hc⟩
    by_contra! hn
    -- two colours would alternate along the cycle
    have h01 := hc 0 1 (by decide)
    have h12 := hc 1 2 (by decide)
    have h23 := hc 2 3 (by decide)
    have h34 := hc 3 4 (by decide)
    have h40 := hc 4 0 (by decide)
    omega

/-- x.comb.minors.chordal-colours.solution. For a finite chordal graph with at least one vertex the
least number of colours is the largest number `ω` of vertices that are neighbours of each other.
The cycle of length 5 is not chordal, has `ω = 2` and needs 3 colours. -/
theorem chordal_colours :
    (∀ {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V), IsChordal G →
      ∀ ω, LargestClique G ω → LeastColours G ω) ∧
    ¬ IsChordal (cycleGraph 5) ∧ LargestClique (cycleGraph 5) 2 ∧
      LeastColours (cycleGraph 5) 3 := by
  refine ⟨fun G hG ω hω => step1 hG hω, fun h => ?_, step2⟩
  have := (step1 h step2.1).unique step2.2
  omega

end Arche.Lessons.GraphMinors.ChordalColours
