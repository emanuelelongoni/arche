import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic

/-! Constructions with a ruler, `geo.constructions.ruler`. The drawn circle is a set `Γ` of points
of the plane `ℝ × ℝ`; without a circle `Γ = ∅`, and then the rules (3) and (5) never apply. -/

noncomputable section
namespace Arche.Lessons.Constructions.Ruler

abbrev Pt := ℝ × ℝ

/-- The line through two different points `a` and `b`, by its equation; see `line_eq_span`. -/
def Line (a b : Pt) : Set Pt := {x | (b.1 - a.1) * (x.2 - a.2) = (b.2 - a.2) * (x.1 - a.1)}

/-- The Euclidean circle with centre `o` and radius `r`. -/
def Circ (o : Pt) (r : ℝ) : Set Pt := {x | (x.1 - o.1) ^ 2 + (x.2 - o.2) ^ 2 = r ^ 2}

/-- `Con Γ S p`: the point `p` can be constructed from the marked points `S` with a ruler, where
the circle `Γ` is drawn. The five constructors are the five rules of `geo.constructions.ruler`. -/
inductive Con (Γ : Set Pt) : Set Pt → Pt → Prop
  | mem {S : Set Pt} {p : Pt} : p ∈ S → Con Γ S p
  | cross {S : Set Pt} {p a b c d q : Pt} : a ∈ S → b ∈ S → c ∈ S → d ∈ S → a ≠ b → c ≠ d →
      Line a b ≠ Line c d → q ∈ Line a b → q ∈ Line c d → Con Γ (insert q S) p → Con Γ S p
  | round {S : Set Pt} {p a b q : Pt} : a ∈ S → b ∈ S → a ≠ b → q ∈ Line a b → q ∈ Γ →
      Con Γ (insert q S) p → Con Γ S p
  | free {S : Set Pt} {p : Pt} {U : Set Pt} : IsOpen U → U.Nonempty →
      (∀ q ∈ U, Con Γ (insert q S) p) → Con Γ S p
  | freeRound {S : Set Pt} {p : Pt} {U : Set Pt} : IsOpen U → (U ∩ Γ).Nonempty →
      (∀ q ∈ U ∩ Γ, Con Γ (insert q S) p) → Con Γ S p

variable {Γ S S' : Set Pt} {a b c d p q x : Pt}

/-- First fact of `geo.constructions.ruler`: a larger set allows at least as much. -/
theorem Con.mono (h : Con Γ S p) : ∀ {S'}, S ⊆ S' → Con Γ S' p := by
  induction h with
  | mem h => exact fun s => .mem (s h)
  | cross ha hb hc hd ab cd ne h1 h2 _ ih =>
    exact fun s => .cross (s ha) (s hb) (s hc) (s hd) ab cd ne h1 h2 (ih (Set.insert_subset_insert s))
  | round ha hb ab h1 h2 _ ih =>
    exact fun s => .round (s ha) (s hb) ab h1 h2 (ih (Set.insert_subset_insert s))
  | free o n _ ih => exact fun s => .free o n fun q hq => ih q hq (Set.insert_subset_insert s)
  | freeRound o n _ ih =>
    exact fun s => .freeRound o n fun q hq => ih q hq (Set.insert_subset_insert s)

/-- Second fact of `geo.constructions.ruler`: one construction may be followed by another. -/
theorem Con.trans (h : Con Γ S p) : ∀ {S'}, S ⊆ S' → Con Γ (insert p S') q → Con Γ S' q := by
  have swap : ∀ {T : Set Pt} (r p : Pt), Con Γ (insert p T) q → Con Γ (insert p (insert r T)) q :=
    fun r p k => k.mono (Set.insert_subset_insert (Set.subset_insert _ _))
  induction h with
  | mem h => exact fun s k => by rwa [Set.insert_eq_of_mem (s h)] at k
  | cross ha hb hc hd ab cd ne h1 h2 _ ih =>
    exact fun s k => .cross (s ha) (s hb) (s hc) (s hd) ab cd ne h1 h2
      (ih (Set.insert_subset_insert s) (swap _ _ k))
  | round ha hb ab h1 h2 _ ih =>
    exact fun s k => .round (s ha) (s hb) ab h1 h2 (ih (Set.insert_subset_insert s) (swap _ _ k))
  | free o n _ ih =>
    exact fun s k => .free o n fun q hq => ih q hq (Set.insert_subset_insert s) (swap _ _ k)
  | freeRound o n _ ih =>
    exact fun s k => .freeRound o n fun q hq => ih q hq (Set.insert_subset_insert s) (swap _ _ k)

theorem Con.andThen (h : Con Γ S p) (k : Con Γ (insert p S) q) : Con Γ S q := h.trans le_rfl k

/-! ### Lines -/

theorem left_mem (a b : Pt) : a ∈ Line a b := by simp [Line]

theorem right_mem (a b : Pt) : b ∈ Line a b := by simp only [Line, Set.mem_ofPred_eq]; ring

theorem mem_of_param (a b : Pt) (t : ℝ) : a + t • (b - a) ∈ Line a b := by
  simp only [Line, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

theorem coord_ne (h : a ≠ b) : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
  by_contra! k
  exact h (Prod.ext (by linarith [k.1]) (by linarith [k.2]))

theorem param (h : a ≠ b) (hx : x ∈ Line a b) : ∃ t : ℝ, x = a + t • (b - a) := by
  simp only [Line, Set.mem_ofPred_eq] at hx
  rcases coord_ne h with k | k
  · refine ⟨(x.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩ <;> simp <;> field_simp <;>
      first | ring1 | linear_combination hx
  · refine ⟨(x.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩ <;> simp <;> field_simp <;>
      first | ring1 | linear_combination -hx

/-- `Line a b` is the usual line. -/
theorem line_eq_span (h : a ≠ b) : Line a b = (affineSpan ℝ {a, b} : Set Pt) := by
  ext x
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := param h hx
    exact ⟨t, by simp [AffineMap.lineMap_apply, add_comm]⟩
  · rintro ⟨t, rfl⟩
    simpa [AffineMap.lineMap_apply, add_comm] using mem_of_param a b t

/-- Two lines with a common point and proportional directions are equal. -/
theorem line_eq (ab : a ≠ b) (cd : c ≠ d) (h1 : q ∈ Line a b) (h2 : q ∈ Line c d)
    (h : (b.1 - a.1) * (d.2 - c.2) = (b.2 - a.2) * (d.1 - c.1)) : Line a b = Line c d := by
  have key : ∀ {a b c d : Pt}, a ≠ b → q ∈ Line a b → q ∈ Line c d →
      (b.1 - a.1) * (d.2 - c.2) = (b.2 - a.2) * (d.1 - c.1) → Line a b ⊆ Line c d := by
    intro a b c d ab h1 h2 h x hx
    simp only [Line, Set.mem_ofPred_eq] at *
    rcases coord_ne ab with k | k <;> apply mul_left_cancel₀ k
    · linear_combination (d.1 - c.1) * (hx - h1) - (x.1 - q.1) * h + (b.1 - a.1) * h2
    · linear_combination (d.2 - c.2) * (hx - h1) - (x.2 - q.2) * h + (b.2 - a.2) * h2
  exact (key ab h1 h2 h).antisymm (key cd h2 h1 (by linarith))

theorem line_ne (h : (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1)) :
    Line a b ≠ Line c d := by
  intro e
  have hc : c ∈ Line a b := e ▸ left_mem c d
  have hd : d ∈ Line a b := e ▸ right_mem c d
  simp only [Line, Set.mem_ofPred_eq] at hc hd
  exact h (by linear_combination hd - hc)

/-- The intersection of two different lines through constructed points can be constructed. -/
theorem Con.meet (ha : Con Γ S a) (hb : Con Γ S b) (hc : Con Γ S c) (hd : Con Γ S d)
    (ab : a ≠ b) (cd : c ≠ d) (ne : Line a b ≠ Line c d) (h1 : q ∈ Line a b) (h2 : q ∈ Line c d) :
    Con Γ S q := by
  refine ha.andThen ((hb.mono (Set.subset_insert _ _)).andThen
    ((hc.mono fun x hx => ?_).andThen ((hd.mono fun x hx => ?_).andThen
      (.cross (a := a) (b := b) (c := c) (d := d) ?_ ?_ ?_ ?_ ab cd ne h1 h2 (.mem ?_))))) <;>
    simp_all

end Arche.Lessons.Constructions.Ruler
