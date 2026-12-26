import Arche.Lessons.Undecidable.BusyBeaver
import Arche.Lessons.Undecidable.Halting

/-! A bound for the busy beaver function decides the halting problem. -/

namespace Arche.Lessons.Next.N8Self.BoundDecides

open Arche.Lessons.Undecidable
open Universal Halting BusyBeaver Computable

/-- `φ e e` stops within `t` steps. -/
def Stops (e t : ℕ) : Prop := 0 < clock ((e, e), t)

instance (e t : ℕ) : Decidable (Stops e t) := inferInstanceAs (Decidable (0 < _))

theorem stops_computable : Computable fun p : ℕ × ℕ => decide (Stops p.1 p.2) :=
  Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
    (timed.1.to_comp.comp ((fst.pair fst).pair snd))

theorem mem_K_iff (e : ℕ) : K e ↔ ∃ t, Stops e t := by
  obtain ⟨-, late, -, sound, -⟩ := timed
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k, hk⟩ := late _ _ _ hy
    exact ⟨k, by unfold Stops; rw [hk k le_rfl]; exact Nat.succ_pos y⟩
  · rintro ⟨t, ht⟩
    obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
    exact (sound e e t y hy).fst

/-- Step 1. The least `t` for which `φ e e` stops within `t` steps; the input `y` is not used. -/
def g (e _y : ℕ) : Part ℕ := Nat.rfind fun t => Part.some (decide (Stops e t))

theorem g_partrec : Partrec₂ g :=
  Partrec.rfind (stops_computable.comp ((fst.comp fst).pair snd)).partrec

theorem mem_g (e y t : ℕ) : t ∈ g e y ↔ Stops e t ∧ ∀ u < t, ¬ Stops e u := by
  refine Nat.mem_rfind.trans ?_
  simp

theorem g_dom (e y : ℕ) : (g e y).Dom ↔ K e := by
  rw [mem_K_iff, Part.dom_iff_mem]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, ((mem_g e y t).mp ht).1⟩
  · intro h
    exact ⟨Nat.find h, (mem_g e y _).mpr ⟨Nat.find_spec h, fun u hu => Nat.find_min h hu⟩⟩

/-- `B n` is the largest value `φ e 0` with `e ≤ n`: it is at least each of them. -/
theorem le_B {i n v : ℕ} (hi : i ≤ n) (hv : v ∈ φ i 0) : v ≤ B n := by
  have out : output i = v := by
    unfold output
    rw [dite_eq_left hv.fst]
    exact Part.get_eq_of_mem hv _
  rw [← out]
  exact Finset.le_sup (f := output) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Step 1. For `e ∈ K` the value of the program `s e` at `0` is the least time within which
`φ e e` stops, and it is at most `B (s e)`. -/
theorem time_bound {s : ℕ → ℕ} (hs : ∀ e y, φ (s e) y = g e y) (e : ℕ) (he : K e) :
    ∃ t ∈ φ (s e) 0, Stops e t ∧ (∀ u < t, ¬ Stops e u) ∧ t ≤ B (s e) := by
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp ((g_dom e 0).mpr he)
  have h := (mem_g e 0 t).mp ht
  rw [← hs] at ht
  exact ⟨t, ht, h.1, h.2, le_B le_rfl ht⟩

/-- Step 2. The procedure of (b): look whether `φ e e` stops within `t` steps for some
`t ≤ m`. -/
def look (e m : ℕ) : Bool := decide (∃ t ≤ m, Stops e t)

theorem look_computable : Computable₂ look := by
  have rel : PrimrecRel fun t e : ℕ => Stops e t :=
    Primrec.nat_lt.comp (Primrec.const 0)
      (timed.1.comp ((Primrec.snd.pair Primrec.snd).pair Primrec.fst))
  have bounded : PrimrecPred fun p : ℕ × ℕ => ∃ t < p.2 + 1, Stops p.1 t :=
    rel.exists_lt.comp (Primrec.succ.comp Primrec.snd) Primrec.fst
  exact bounded.decide.to_comp.of_eq fun p => by simp [look]

/-- Step 2, part (b). -/
theorem decides {s : ℕ → ℕ} (hs : ∀ e y, φ (s e) y = g e y) (f : ℕ → ℕ)
    (hf : ∀ n, B n ≤ f n) (e : ℕ) : K e ↔ look e (f (s e)) = true := by
  simp only [look, decide_eq_true_eq]
  constructor
  · intro he
    obtain ⟨t, -, h, -, ht⟩ := time_bound hs e he
    exact ⟨t, ht.trans (hf _), h⟩
  · rintro ⟨t, -, h⟩
    exact (mem_K_iff e).mpr ⟨t, h⟩

/-- x.logic.self.bound-decides.solution. One total computable `s` serves (a) and (b). In (b) the
decision is made by a computable function `D` from `e` and the one value `f (s e)`; `D` does not
depend on `f`. (c) follows from (b) and the undecidability of `K`. -/
theorem bound_decides :
    (∃ s : ℕ → ℕ, Computable s ∧
      (∀ e, K e → ∃ t ≤ B (s e), 0 < clock ((e, e), t)) ∧
      ∃ D : ℕ → ℕ → Bool, Computable₂ D ∧
        ∀ f : ℕ → ℕ, (∀ n, B n ≤ f n) → ∀ e, K e ↔ D e (f (s e)) = true) ∧
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, B n ≤ f n := by
  obtain ⟨s, cs, hs⟩ := specializeInput g_partrec
  refine ⟨⟨s, cs, fun e he => ?_, look, look_computable, decides hs⟩, ?_⟩
  · obtain ⟨t, -, h, -, ht⟩ := time_bound hs e he
    exact ⟨t, ht, h⟩
  · -- Step 3: a computable bound would make `K` decidable.
    rintro ⟨f, cf, hf⟩
    refine halting.1 (ComputablePred.computable_iff.mpr
      ⟨fun e => look e (f (s e)), look_computable.comp Computable.id (cf.comp cs), ?_⟩)
    funext e
    exact propext (decides hs f hf e)

end Arche.Lessons.Next.N8Self.BoundDecides
