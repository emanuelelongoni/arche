import Arche.Developments.SixPromises.Claim8
import Mathlib.Analysis.Real.Hyperreal

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim16

/-!
Certificate for the claim `m16` of `dev.ana.line.equivalent-forms.six-promises`, on the sentence
"Without it they are too weak" about the companion of *Nest* and *Settle*, and on its note.

The example is the field of hyperreal numbers. Its elements are given by sequences of real numbers,
and two of them are compared at the places of a fixed ultrafilter, which contains every set that
leaves out only finitely many places.
-/

open Filter

/-- What holds from some place on holds at almost all places of the ultrafilter. -/
theorem late {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), p k :=
  Nat.hyperfilter_le_atTop h

/-- Every element is given by a sequence of real numbers. -/
theorem reps (a : ℕ → Hyperreal) : ∃ f : ℕ → ℕ → ℝ, ∀ n, a n = Hyperreal.ofSeq (f n) := by
  choose f hf using fun n => Hyperreal.ofSeq_surjective (a n)
  exact ⟨f, fun n => (hf n).symm⟩

/-- If every `a i` is at most every `b j`, there is an element between them. At the place `k` take
the largest `n ≤ k` such that the first `n + 1` of the `a i` and of the `b j` are in the right order
at this place, or `n = 0` if there is none, and there the largest of these `a i`. For each fixed `m`
the first `m + 1` are in the right order at almost all places of the ultrafilter. -/
theorem between {a b : ℕ → Hyperreal} (h : ∀ i j, a i ≤ b j) : ∃ s, ∀ n, a n ≤ s ∧ s ≤ b n := by
  classical
  obtain ⟨f, hf⟩ := reps a
  obtain ⟨g, hg⟩ := reps b
  let Good (k n : ℕ) : Prop := ∀ i ≤ n, ∀ j ≤ n, f i k ≤ g j k
  let N (k : ℕ) : ℕ := Nat.findGreatest (Good k) k
  let s (k : ℕ) : ℝ := (Finset.range (N k + 1)).sup' Finset.nonempty_range_add_one fun i => f i k
  have good (n : ℕ) : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), Good k n := by
    refine (eventually_all_finite (Set.finite_Iic n)).2 fun i _ =>
      (eventually_all_finite (Set.finite_Iic n)).2 fun j _ => ?_
    have := h i j
    rw [hf, hg] at this
    exact Hyperreal.ofSeq_le_ofSeq.1 this
  have key (n : ℕ) : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f n k ≤ s k ∧ s k ≤ g n k := by
    filter_upwards [good n, late (eventually_ge_atTop n)] with k hk hn
    have le : n ≤ N k := Nat.le_findGreatest hn hk
    have ok : Good k (N k) := Nat.findGreatest_spec (P := Good k) hn hk
    exact ⟨Finset.le_sup' (fun i => f i k) (Finset.mem_range.2 (Nat.lt_succ_of_le le)),
      Finset.sup'_le _ _ fun i hi => ok i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) n le⟩
  refine ⟨Hyperreal.ofSeq s, fun n => ?_⟩
  rw [hf, hg]
  exact ⟨Hyperreal.ofSeq_le_ofSeq.2 ((key n).mono fun _ => And.left),
    Hyperreal.ofSeq_le_ofSeq.2 ((key n).mono fun _ => And.right)⟩

/-- Every sequence of hyperreal numbers has an upper bound: at the place `k` take the largest of the
first `k + 1`. -/
theorem bounded (c : ℕ → Hyperreal) : ∃ s, ∀ n, c n ≤ s := by
  obtain ⟨f, hf⟩ := reps c
  refine ⟨Hyperreal.ofSeq fun k =>
    (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun i => f i k, fun n => ?_⟩
  rw [hf]
  refine Hyperreal.ofSeq_le_ofSeq.2 (late ?_)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact Finset.le_sup' (fun i => f i k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- Below a sequence of positive hyperreal numbers there is still a positive one. -/
theorem below (d : ℕ → Hyperreal) (hd : ∀ n, 0 < d n) : ∃ e, 0 < e ∧ ∀ n, e ≤ d n := by
  obtain ⟨s, hs⟩ := bounded fun n => (d n)⁻¹
  have pos : 0 < s := (inv_pos.2 (hd 0)).trans_le (hs 0)
  exact ⟨s⁻¹, inv_pos.2 pos, fun n => inv_le_of_inv_le₀ (hd n) (hs n)⟩

/-- A sequence that settles does not change any more from some place on: the distances of its terms
that are not `0` all lie above some `e > 0`. -/
theorem constant {x : ℕ → Hyperreal} (hx : Settles x) : ∃ N, ∀ n ≥ N, x n = x N := by
  classical
  obtain ⟨e, he, h⟩ := below
    (fun i => if x i.unpair.1 = x i.unpair.2 then 1 else |x i.unpair.1 - x i.unpair.2|) fun i => by
      split_ifs with c
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 c)
  obtain ⟨N, hN⟩ := hx e he
  refine ⟨N, fun n hn => ?_⟩
  by_contra c
  have := h (Nat.pair n N)
  rw [Nat.unpair_pair] at this
  simp only [c, ite_false] at this
  exact absurd (hN n hn N le_rfl) (not_lt.2 this)

/-- The claim `m16`. -/
theorem certificate :
    -- in the hyperreal numbers closed intervals, each inside the one before, have a common point
    Nest Hyperreal ∧
    -- every sequence that settles converges; it even stays the same from some place on
    Settle Hyperreal ∧
    (∀ x : ℕ → Hyperreal, Settles x → ∃ N, ∀ n ≥ N, x n = x N) ∧
    -- somebody is infinitely large
    (∃ w : Hyperreal, ∀ n : ℕ, (n : Hyperreal) < w) ∧ ¬ Companion Hyperreal ∧
    -- and the four other promises are broken
    ¬ Border Hyperreal ∧ ¬ Rise Hyperreal ∧ ¬ Select Hyperreal ∧ ¬ Cover Hyperreal ∧
    -- so neither *Nest* nor *Settle* alone, nor both together, give *Border* in every ordered field
    ¬ ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      Nest K → Settle K → Border K := by
  have nest : Nest Hyperreal := by
    intro a b hab sub
    have up : Monotone a := monotone_nat_of_le_succ fun n => (sub n ⟨le_rfl, hab _⟩).1
    have down : Antitone b := antitone_nat_of_succ_le fun n => (sub n ⟨hab _, le_rfl⟩).2
    exact between fun i j => (up (le_max_left i j)).trans
      ((hab _).trans (down (le_max_right i j)))
  have settle : Settle Hyperreal := fun x hx => by
    obtain ⟨N, hN⟩ := constant hx
    exact ⟨x N, fun e he => ⟨N, fun n hn => by rw [hN n hn, sub_self, abs_zero]; exact he⟩⟩
  have large : ∀ n : ℕ, (n : Hyperreal) < Hyperreal.omega := fun n => by
    exact_mod_cast Hyperreal.coe_lt_omega (n : ℝ)
  have no : ¬ Companion Hyperreal := fun h => by
    obtain ⟨n, hn⟩ := h Hyperreal.omega
    exact lt_asymm hn (large n)
  have all := Claim8.certificate.{0, 0}.1 Hyperreal
  have border : ¬ Border Hyperreal := fun h =>
    no (((all.out 1 3 : _ ↔ Companion Hyperreal ∧ Nest Hyperreal).1 h).1)
  have rise : ¬ Rise Hyperreal := fun h => border ((all.out 1 2 : _ ↔ Rise Hyperreal).2 h)
  have select : ¬ Select Hyperreal := fun h => border ((all.out 1 5 : _ ↔ Select Hyperreal).2 h)
  have cover : ¬ Cover Hyperreal := fun h => border ((all.out 1 6 : _ ↔ Cover Hyperreal).2 h)
  exact ⟨nest, settle, fun _ => constant, ⟨_, large⟩, no, border, rise, select, cover,
    fun h => border (h Hyperreal nest settle)⟩

end Arche.Developments.SixPromises.Claim16
