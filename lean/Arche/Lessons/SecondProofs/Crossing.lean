import Arche.Lessons.SecondProofs.Board
import Arche.Lessons.Loops.Brouwer
noncomputable section
namespace Arche.Lessons.SecondProofs.Crossing
open Set Board

/-- Brouwer's theorem for the square `[-1,1]²`, from the theorem for the disc. -/
lemma squareFixed (F : J × J → J × J) (hF : Continuous F) : ∃ p, F p = p :=
  transfer stretch.symm (fun f hf => Loops.Brouwer.coloured ⟨f, hf⟩) F hF

/-- The number `N(s,t)`. -/
def big (h v : J → ℝ × ℝ) (p : J × J) : ℝ :=
  max |(h p.1).1 - (v p.2).1| |(h p.1).2 - (v p.2).2|

lemma big_pos {h v : J → ℝ × ℝ} (no : ∀ s t, h s ≠ v t) (p : J × J) : 0 < big h v p := by
  by_contra! H
  apply no p.1 p.2
  have a := abs_nonpos_iff.mp ((le_max_left _ _).trans H)
  have b := abs_nonpos_iff.mp ((le_max_right _ _).trans H)
  exact Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b)

lemma quotient_mem {x n : ℝ} (hn : 0 < n) (h : |x| ≤ n) : x / n ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hn]
  exact (div_le_one hn).mpr h

/-- Step 1. If the paths miss each other, the map `F` is well defined and continuous, and each
of its values has a coordinate `1` or `-1`. -/
lemma step1 {h v : J → ℝ × ℝ} (ch : Continuous h) (cv : Continuous v)
    (no : ∀ s t, h s ≠ v t) : ∃ F : J × J → J × J, Continuous F ∧
      (∀ p, ((F p).1 : ℝ) = ((v p.2).1 - (h p.1).1) / big h v p) ∧
      (∀ p, ((F p).2 : ℝ) = ((h p.1).2 - (v p.2).2) / big h v p) ∧
      ∀ p, ((F p).1 : ℝ) = 1 ∨ ((F p).1 : ℝ) = -1 ∨ ((F p).2 : ℝ) = 1 ∨ ((F p).2 : ℝ) = -1 := by
  have pos := big_pos no
  have cb : Continuous (big h v) := by unfold big; fun_prop
  refine ⟨fun p => (⟨((v p.2).1 - (h p.1).1) / big h v p, quotient_mem (pos p) ?_⟩,
    ⟨((h p.1).2 - (v p.2).2) / big h v p, quotient_mem (pos p) (le_max_right _ _)⟩),
    ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · rw [abs_sub_comm]; exact le_max_left _ _
  · refine .prodMk (.subtype_mk (.div (by fun_prop) cb fun p => (pos p).ne') _)
      (.subtype_mk (.div (by fun_prop) cb fun p => (pos p).ne') _)
  · intro p
    have n0 := (pos p).ne'
    simp only [div_eq_iff n0, one_mul, neg_mul]
    rcases max_choice |(h p.1).1 - (v p.2).1| |(h p.1).2 - (v p.2).2| with e | e
    · rcases abs_choice ((h p.1).1 - (v p.2).1) with a | a
      · right; left; unfold big; rw [e, a]; ring
      · left; unfold big; rw [e, a]; ring
    · rcases abs_choice ((h p.1).2 - (v p.2).2) with a | a
      · right; right; left; unfold big; rw [e, a]
      · right; right; right; unfold big; rw [e, a]; ring

/-- top.second-proofs.crossing.proof. Two paths in the rectangle `[a,b] × [c,d]`, one from the
left side to the right side and one from the lower side to the upper side, have a common point. -/
theorem meet {a b c d : ℝ} (_hab : a < b) (_hcd : c < d) {h v : J → ℝ × ℝ}
    (ch : Continuous h) (cv : Continuous v)
    (hR : ∀ s, h s ∈ Icc a b ×ˢ Icc c d) (vR : ∀ t, v t ∈ Icc a b ×ˢ Icc c d)
    (left : (h ⟨-1, by norm_num⟩).1 = a) (right : (h ⟨1, by norm_num⟩).1 = b)
    (lower : (v ⟨-1, by norm_num⟩).2 = c) (upper : (v ⟨1, by norm_num⟩).2 = d) :
    ∃ s t, h s = v t := by
  by_contra! no
  obtain ⟨F, cF, F1, F2, edge⟩ := step1 ch cv no
  -- Step 2: the map has no fixed point.
  have step2 : ∀ p, F p ≠ p := by
    rintro ⟨s, t⟩ e
    have pos := big_pos no (s, t)
    have e1 := F1 (s, t)
    have e2 := F2 (s, t)
    have E := edge (s, t)
    rw [e] at e1 e2 E
    simp only at e1 e2 E
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hR s
    obtain ⟨⟨v1, v2⟩, v3, v4⟩ := vR t
    rcases E with E | E | E | E
    · have : s = ⟨1, by norm_num⟩ := Subtype.ext E
      have hs : (h s).1 = b := by rw [this, right]
      have := div_nonpos_of_nonpos_of_nonneg (show (v t).1 - (h s).1 ≤ 0 by linarith) pos.le
      linarith
    · have : s = ⟨-1, by norm_num⟩ := Subtype.ext E
      have hs : (h s).1 = a := by rw [this, left]
      have := div_nonneg (show 0 ≤ (v t).1 - (h s).1 by linarith) pos.le
      linarith
    · have : t = ⟨1, by norm_num⟩ := Subtype.ext E
      have ht : (v t).2 = d := by rw [this, upper]
      have := div_nonpos_of_nonpos_of_nonneg (show (h s).2 - (v t).2 ≤ 0 by linarith) pos.le
      linarith
    · have : t = ⟨-1, by norm_num⟩ := Subtype.ext E
      have ht : (v t).2 = c := by rw [this, lower]
      have := div_nonneg (show 0 ≤ (h s).2 - (v t).2 by linarith) pos.le
      linarith
  -- Step 3: this contradicts Brouwer's theorem for the square.
  obtain ⟨p, hp⟩ := squareFixed F cF
  exact step2 p hp

/-- The same for Mathlib's paths, which are parametrised by `[0,1]`. -/
theorem meetPath {a b c d : ℝ} (hab : a < b) (hcd : c < d) {p q r s : ℝ × ℝ}
    (γ : Path p q) (δ : Path r s)
    (γR : ∀ t, γ t ∈ Icc a b ×ˢ Icc c d) (δR : ∀ t, δ t ∈ Icc a b ×ˢ Icc c d)
    (left : p.1 = a) (right : q.1 = b) (lower : r.2 = c) (upper : s.2 = d) :
    ∃ t u, γ t = δ u := by
  let k : J → unitInterval := fun t => ⟨((t : ℝ) + 1) / 2, by
    have := t.2.1; have := t.2.2; constructor <;> linarith⟩
  have ck : Continuous k := by unfold k; fun_prop
  have k0 : k ⟨-1, by norm_num⟩ = 0 := by ext; simp [k]
  have k1 : k ⟨1, by norm_num⟩ = 1 := by ext; simp [k]
  obtain ⟨t, u, e⟩ := meet hab hcd (h := fun t => γ (k t)) (v := fun t => δ (k t))
    (by fun_prop) (by fun_prop) (fun _ => γR _) (fun _ => δR _)
    (by simp only [k0, γ.source, left]) (by simp only [k1, γ.target, right])
    (by simp only [k0, δ.source, lower]) (by simp only [k1, δ.target, upper])
  exact ⟨k t, k u, e⟩

end Arche.Lessons.SecondProofs.Crossing
