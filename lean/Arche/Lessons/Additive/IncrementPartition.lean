import Arche.Lessons.Additive.IncrementFourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

/-! Step 3 of nt.additive.increment.proof: the partition of `{1, …, N}` into progressions
on which a given wave is almost constant. -/

open Finset
namespace Arche.Lessons.Additive.IncrementPartition

noncomputable section
open IncrementFourier (wave)

/-- The progression `{a, a+q, …, a+(l-1)q}`. -/
def prog (a q l : ℕ) : Finset ℕ := (range l).image fun j => a + j*q

lemma mem_prog {a q l x : ℕ} : x ∈ prog a q l ↔ ∃ j < l, a + j*q = x := by
  simp [prog]

lemma card_prog (a q l : ℕ) (hq : 1 ≤ q) : (prog a q l).card = l := by
  unfold prog
  rw [card_image_of_injective, card_range]
  intro i j h
  exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel h)

/-- A progression with at least `L` elements is divided into progressions with the
same step and lengths from `L` to `2L`. -/
lemma divide (a q L : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L) (m : ℕ) (hm : L ≤ m) :
    ∃ S : Finset (Finset ℕ), (↑S : Set (Finset ℕ)).PairwiseDisjoint (fun P => P) ∧
      S.biUnion (fun P => P) = prog a q m ∧
      ∀ P ∈ S, ∃ b l, L ≤ l ∧ l ≤ 2*L ∧ P = prog b q l := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m ≤ 2*L
    · exact ⟨{prog a q m}, by simp, by simp, fun P hP => ⟨a, m, hm, h, mem_singleton.mp hP⟩⟩
    obtain ⟨S, dis, cover, form⟩ := ih (m-L) (by omega) (by omega)
    have apart : Disjoint (prog a q (m-L)) (prog (a+(m-L)*q) q L) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨i, hi, rfl⟩ := mem_prog.mp hx
      obtain ⟨j, hj, e⟩ := mem_prog.mp hy
      rw [add_assoc, ← add_mul] at e
      have := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel e)
      omega
    refine ⟨insert (prog (a+(m-L)*q) q L) S, ?_, ?_, ?_⟩
    · rw [coe_insert]
      refine dis.insert fun P hP _ => ?_
      refine (apart.mono_left ?_).symm
      rw [← cover]
      exact subset_biUnion_of_mem (fun P => P) hP
    · rw [biUnion_insert, cover]
      ext x
      rw [mem_union, mem_prog, mem_prog, mem_prog]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨m-L+j, by omega, by ring⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hjm : j < m-L
        · exact .inr ⟨j, hjm, rfl⟩
        · refine .inl ⟨j-(m-L), by omega, ?_⟩
          rw [add_assoc, ← add_mul, Nat.add_sub_cancel' (by omega)]
    · intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact ⟨_, L, le_rfl, by omega, rfl⟩
      · exact form P hP

/-- The residue classes modulo `q` in `{1, …, N}` have at least `⌊N/q⌋ ≥ L` elements, and
each of them is divided. -/
lemma partition (N q L : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L) (h : L ≤ N/q) :
    ∃ S : Finset (Finset ℕ), (↑S : Set (Finset ℕ)).PairwiseDisjoint (fun P => P) ∧
      S.biUnion (fun P => P) = Icc 1 N ∧
      ∀ P ∈ S, ∃ b l, L ≤ l ∧ l ≤ 2*L ∧ P = prog b q l := by
  have qN : q ≤ N := by
    by_contra! c
    rw [Nat.div_eq_of_lt c] at h
    omega
  let m (r : ℕ) := (N-1-r)/q + 1
  have long (r : ℕ) (hr : r < q) : L ≤ m r := by
    refine h.trans ?_
    have : N/q ≤ (N-1-r+q)/q := Nat.div_le_div_right (by omega)
    rwa [Nat.add_div_right _ hq] at this
  have ex (r : ℕ) : ∃ S : Finset (Finset ℕ), r < q →
      (↑S : Set (Finset ℕ)).PairwiseDisjoint (fun P => P) ∧
      S.biUnion (fun P => P) = prog (r+1) q (m r) ∧
      ∀ P ∈ S, ∃ b l, L ≤ l ∧ l ≤ 2*L ∧ P = prog b q l := by
    by_cases hr : r < q
    · obtain ⟨S, hS⟩ := divide (r+1) q L hq hL (m r) (long r hr)
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => (hr h).elim⟩
  choose S hS using ex
  have inside {r : ℕ} (hr : r < q) {P : Finset ℕ} (hP : P ∈ S r) : P ⊆ prog (r+1) q (m r) := by
    rw [← (hS r hr).2.1]
    exact subset_biUnion_of_mem (fun P => P) hP
  have residue {r x : ℕ} (hr : r < q) (hx : x ∈ prog (r+1) q (m r)) : (x-1) % q = r := by
    obtain ⟨j, _, rfl⟩ := mem_prog.mp hx
    rw [show r+1+j*q-1 = r+j*q by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  refine ⟨(range q).biUnion S, ?_, ?_, ?_⟩
  · intro P hP R hR ne
    simp only [coe_biUnion, coe_range, Set.mem_iUnion, Set.mem_Iio, mem_coe] at hP hR
    obtain ⟨r, hr, hP⟩ := hP
    obtain ⟨s, hs, hR⟩ := hR
    by_cases e : r = s
    · subst e
      exact (hS r hr).1 hP hR ne
    · change Disjoint P R
      rw [disjoint_left]
      intro x hx hy
      exact e ((residue hr (inside hr hP hx)).symm.trans (residue hs (inside hs hR hy)))
  · rw [biUnion_biUnion]
    rw [biUnion_congr rfl fun r hr => (hS r (mem_range.mp hr)).2.1]
    ext x
    rw [mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨r, hr, hx⟩
      rw [mem_range] at hr
      obtain ⟨j, hj, rfl⟩ := mem_prog.mp hx
      have : j*q ≤ N-1-r := (Nat.le_div_iff_mul_le hq).mp (Nat.lt_succ_iff.mp hj)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨(x-1)%q, mem_range.mpr (Nat.mod_lt _ hq), mem_prog.mpr ⟨(x-1)/q, ?_, ?_⟩⟩
      · refine Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hq).mpr ?_)
        have := Nat.mod_add_div' (x-1) q
        omega
      · have := Nat.mod_add_div' (x-1) q
        omega
  · intro P hP
    obtain ⟨r, hr, hP⟩ := mem_biUnion.mp hP
    exact (hS r (mem_range.mp hr)).2.2 P hP

lemma norm_wave (N : ℕ) (k : ZMod (2*N+1)) (x : ℕ) : ‖wave N k x‖ = 1 :=
  AddChar.norm_apply _ _

lemma wave_add (N : ℕ) (k : ZMod (2*N+1)) (x y : ℕ) :
    wave N k (x+y) = wave N k x * wave N k y := by
  unfold wave
  rw [← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

/-- `|e^{-2πiqk/n} - 1| ≤ 2π |qk/n - m|` for every integer `m`. -/
lemma turn (N : ℕ) (k : ZMod (2*N+1)) (q : ℕ) (m : ℤ) :
    ‖wave N k q - 1‖ ≤ 2 * Real.pi * |(q:ℝ) * ((k.val : ℝ) / (2*N+1 : ℕ)) - m| := by
  have e : wave N k q =
      Complex.exp (Complex.I * ((-(2 * Real.pi * ((q:ℝ) * ((k.val:ℝ) / (2*N+1 : ℕ)) - m)) : ℝ) : ℂ)) := by
    unfold wave
    have c : -((q : ZMod (2*N+1)) * k) = ((-(q * k.val : ℕ) : ℤ) : ZMod (2*N+1)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [c, ZMod.stdAddChar_coe, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    push_cast
    ring
  rw [e]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity)]

/-- Along `j` steps the wave changes by at most `j` times the change of one step. -/
lemma steps (N : ℕ) (k : ZMod (2*N+1)) (a q j : ℕ) :
    ‖wave N k (a + j*q) - wave N k a‖ ≤ j * ‖wave N k q - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : wave N k (a + (j+1)*q) - wave N k a =
        wave N k (a+j*q) * (wave N k q - 1) + (wave N k (a+j*q) - wave N k a) := by
      rw [show a + (j+1)*q = a+j*q+q by ring, wave_add N k (a+j*q)]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_wave, one_mul]
    push_cast
    linarith

/-- nt.additive.increment.proof, step 3. With `Q = ⌊√N⌋` and `L = ⌊ηQ/(8π)⌋ ≥ 1` the set
`{1, …, N}` is a disjoint union of progressions with lengths between `L` and `2L`, on each
of which the wave differs from its first value by at most `η/2`. -/
theorem slowWaves (N : ℕ) (k : ZMod (2*N+1)) (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) (Q L : ℕ)
    (hQ : Q = ⌊Real.sqrt N⌋₊) (hL : L = ⌊η * Q / (8 * Real.pi)⌋₊) (pos : 1 ≤ L) :
    ∃ S : Finset (Finset ℕ), (↑S : Set (Finset ℕ)).PairwiseDisjoint (fun P => P) ∧
      S.biUnion (fun P => P) = Icc 1 N ∧
      ∀ P ∈ S, ∃ a q l, 1 ≤ q ∧ L ≤ l ∧ l ≤ 2*L ∧ P = prog a q l ∧
        ∀ x ∈ P, ‖wave N k x - wave N k a‖ ≤ η/2 := by
  have pi := Real.pi_gt_three
  have lQ : (L:ℝ) * (8 * Real.pi) ≤ η * Q := by
    rw [← le_div_iff₀ (by positivity), hL]
    exact Nat.floor_le (by positivity)
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast pos
  have LQ : L ≤ Q := by
    have : (L:ℝ) ≤ Q := by nlinarith [(Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
    exact_mod_cast this
  have Qp : 0 < Q := by omega
  have QQ : Q * Q ≤ N := by
    have h : (Q:ℝ) ≤ Real.sqrt N := by rw [hQ]; exact Nat.floor_le (Real.sqrt_nonneg _)
    have := mul_le_mul h h (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by positivity)] at this
    exact_mod_cast this
  obtain ⟨m, q', q0, qQ, near⟩ := Real.exists_int_int_abs_mul_sub_le ((k.val : ℝ) / (2*N+1 : ℕ)) Qp
  lift q' to ℕ using q0.le with q
  have hq : 1 ≤ q := by exact_mod_cast q0
  have hqQ : q ≤ Q := by exact_mod_cast qQ
  have Qr : (0:ℝ) < Q := by exact_mod_cast Qp
  have step : ‖wave N k q - 1‖ ≤ 2 * Real.pi / Q := by
    refine (turn N k q m).trans ?_
    rw [div_eq_mul_one_div (2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have wide : 1 / ((Q:ℝ) + 1) ≤ 1 / Q := one_div_le_one_div_of_le Qr (by linarith)
    exact near.trans wide
  have room : L ≤ N/q := LQ.trans ((Nat.le_div_iff_mul_le hq).mpr
    ((Nat.mul_le_mul_left Q hqQ).trans QQ))
  obtain ⟨S, dis, cover, form⟩ := partition N q L hq pos room
  refine ⟨S, dis, cover, fun P hP => ?_⟩
  obtain ⟨a, l, hl, hl2, rfl⟩ := form P hP
  refine ⟨a, q, l, hq, hl, hl2, rfl, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_prog.mp hx
  have jl : (j:ℝ) ≤ 2*L := by exact_mod_cast (hj.le.trans hl2)
  calc _ ≤ j * ‖wave N k q - 1‖ := steps N k a q j
    _ ≤ (2*L) * (2 * Real.pi / Q) := mul_le_mul jl step (norm_nonneg _) (by positivity)
    _ ≤ η/2 := by
      rw [← mul_div_assoc, div_le_iff₀ Qr]
      linarith

end

end Arche.Lessons.Additive.IncrementPartition
