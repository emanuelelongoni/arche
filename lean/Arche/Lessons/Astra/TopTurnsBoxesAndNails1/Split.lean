import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Split

open Shared Set Metric Complex

variable {E : Set ℂ} {N : Finset ℝ} {r : ℝ}

private lemma within {x : ℝ} {z : ℂ} (h : z ∈ closedBall (x : ℂ) r) :
    -r ≤ z.re - x ∧ z.re - x ≤ r := by
  rw [mem_closedBall, dist_eq_norm] at h
  simpa using abs_le.mp ((abs_re_le_norm _).trans h)

/-- Split off the last nail. Two cuts on either side of the midpoint
of the gap leave both closed disc families intact and an unpunctured overlap. -/
theorem split_strip (D : Setup E N r) (p : ℝ) (hp : p ∈ N) (max : ∀ q ∈ N, q ≤ p)
    (ne : (N.erase p).Nonempty) :
    ∃ U V : Set ℂ, Setup U (N.erase p) r ∧ Setup V {p} r ∧
      space U (N.erase p) ∪ space V {p} = space E N ∧
      Convex ℝ (space U (N.erase p) ∩ space V {p}) ∧
      ∃ b : ℂ, b ∈ space U (N.erase p) ∧ b ∈ space V {p} ∧ b.im < 0 := by
  let q := (N.erase p).max' ne
  have hq : q ∈ N.erase p := Finset.max'_mem _ _
  obtain ⟨hne, hn⟩ := Finset.mem_erase.mp hq
  have gap := D.gap _ hn p hp (lt_of_le_of_ne (max q hn) hne)
  let m := (q + p) / 2
  obtain ⟨c, hqc, hcm⟩ := exists_between (show q + r < m by dsimp [m]; linarith)
  obtain ⟨d, hmd, hdp⟩ := exists_between (show m < p - r by dsimp [m]; linarith)
  have cd := hcm.trans hmd
  have dp : d < p := by linarith [D.pos]
  have low (x : ℝ) (hx : x ∈ N.erase p) : x + r < c :=
    (add_le_add_left (Finset.le_max' (N.erase p) x hx) r).trans_lt hqc
  let U := E ∩ {z : ℂ | z.re < d}
  let V := E ∩ {z : ℂ | c < z.re}
  have du : Setup U (N.erase p) r := by
    refine ⟨⟨D.isOpen.inter (isOpen_lt continuous_re continuous_const),
      D.convex.inter (convex_halfSpace_lt Complex.reLm.isLinear _), ?_⟩, D.pos, ?_, ?_⟩
    · intro z hz w hw
      exact ⟨D.vertical z hz.1 w hw, show w.re < d from hw.symm ▸ hz.2⟩
    · intro x hx z hz
      exact ⟨D.disc x (Finset.mem_of_mem_erase hx) hz,
        show z.re < d by linarith [(within hz).2, low x hx]⟩
    · intro x hx y hy
      exact D.gap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  have dv : Setup V {p} r := by
    refine ⟨⟨D.isOpen.inter (isOpen_lt continuous_const continuous_re),
      D.convex.inter (convex_halfSpace_gt Complex.reLm.isLinear _), ?_⟩, D.pos, ?_, ?_⟩
    · intro z hz w hw
      exact ⟨D.vertical z hz.1 w hw, show c < w.re from hw.symm ▸ hz.2⟩
    · intro x hx z hz
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨D.disc _ hp hz, show c < z.re by linarith [(within hz).1]⟩
    · simp
  have safeU (z : ℂ) (hz : z ∈ U) : z ≠ (p : ℂ) := by
    rintro rfl
    exact dp.not_ge (show p < d from hz.2).le
  have safeV (z : ℂ) (hz : z ∈ V) (x : ℝ) (hx : x ∈ N.erase p) : z ≠ (x : ℂ) := by
    rintro rfl
    have h : c < x := hz.2
    linarith [low x hx, D.pos]
  refine ⟨U, V, du, dv, ?_, ?_, ?_⟩
  · ext z
    rw [mem_union, mem_space, mem_space, mem_space]
    constructor
    · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
      · refine ⟨hz.1, fun x hx => ?_⟩
        by_cases e : x = p
        · exact e.symm ▸ safeU z hz
        · exact h x (Finset.mem_erase.mpr ⟨e, hx⟩)
      · refine ⟨hz.1, fun x hx => ?_⟩
        by_cases e : x = p
        · exact h x (Finset.mem_singleton.mpr e)
        · exact safeV z hz x (Finset.mem_erase.mpr ⟨e, hx⟩)
    · rintro ⟨hz, h⟩
      rcases lt_or_ge z.re d with hd | hd
      · exact Or.inl ⟨⟨hz, hd⟩, fun x hx => h _ (Finset.mem_of_mem_erase hx)⟩
      · exact Or.inr ⟨⟨hz, cd.trans_le hd⟩, fun x hx => h _ ((Finset.mem_singleton.mp hx).symm ▸ hp)⟩
  · have eq : space U (N.erase p) ∩ space V {p} = U ∩ V := by
      ext z
      rw [mem_inter_iff, mem_space, mem_space]
      exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h =>
        ⟨⟨h.1, safeV z h.2⟩, ⟨h.2, by simpa using safeU z h.1⟩⟩⟩
    rw [eq]
    exact du.convex.inter dv.convex
  · let b : ℂ := ⟨m, -1⟩
    have neg : b.im < 0 := by change (-1 : ℝ) < 0; norm_num
    have center (x : ℝ) (hx : x ∈ N) := D.disc _ hx (mem_closedBall_self D.pos.le)
    have mid := D.convex (center q hn) (center p hp) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    have hb : b ∈ E := D.vertical _ mid b (by simp [b, m]; ring)
    exact ⟨b, below ⟨hb, hmd⟩ neg, below ⟨hb, hcm⟩ neg, neg⟩

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Split
