import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Arche.Lessons.First.W2Closure.PolInv

set_option autoImplicit false

namespace Arche.Developments.ReasonForEveryNo.Claim4
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Closure.PolInv

/-!
Certificate for the claim `m4` of `dev.alg.closure.pol-inv.a-reason-for-every-no`, stated in the problem
"Three colours".

The colours are the elements of `Fin 3`. The table of `f` has the cell `(a, b)` in the row `a` and the
column `b`, with the colour `f a b`.
-/

/-- Cells in different rows and in different columns have different colours. -/
def Good (f : Fin 3 → Fin 3 → Fin 3) : Prop :=
  ∀ a a' b b', a ≠ a' → b ≠ b' → f a b ≠ f a' b'

/-- Cells that pairwise share a row or a column all lie in one row or all lie in one column. -/
theorem one_line {A B : Type*} [Nonempty A] (S : Set (A × B))
    (h : ∀ c ∈ S, ∀ d ∈ S, c.1 = d.1 ∨ c.2 = d.2) :
    (∃ a, ∀ c ∈ S, c.1 = a) ∨ ∃ b, ∀ c ∈ S, c.2 = b := by
  by_cases hr : ∀ c ∈ S, ∀ d ∈ S, c.1 = d.1
  · rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact Or.inl ⟨Classical.arbitrary A, fun c hc => hc.elim⟩
    · exact Or.inl ⟨c.1, fun d hd => hr d hd c hc⟩
  · push Not at hr
    obtain ⟨c, hc, d, hd, hcd⟩ := hr
    have e : c.2 = d.2 := (h c hc d hd).resolve_left hcd
    refine Or.inr ⟨c.2, fun x hx => ?_⟩
    rcases h x hx c hc with h1 | h1
    · rcases h x hx d hd with h2 | h2
      · exact absurd (h1.symm.trans h2) hcd
      · exact h2.trans e.symm
    · exact h1

/-- The cells with the colour `k`. -/
def cells (f : Fin 3 → Fin 3 → Fin 3) (k : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun c => f c.1 c.2 = k

/-- The cells of a row, and of a column. -/
def row (a : Fin 3) : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun c => c.1 = a
def column (b : Fin 3) : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun c => c.2 = b

theorem card_row : ∀ a, (row a).card = 3 := by decide
theorem card_column : ∀ b, (column b).card = 3 := by decide

theorem mem_cells {f : Fin 3 → Fin 3 → Fin 3} {k : Fin 3} {c : Fin 3 × Fin 3} :
    c ∈ cells f k ↔ f c.1 c.2 = k := by simp [cells]

/-- Cells with the same colour lie in the same row or in the same column. -/
theorem same_colour {f : Fin 3 → Fin 3 → Fin 3} (hf : Good f) (a a' b b' : Fin 3)
    (h : f a b = f a' b') : a = a' ∨ b = b' := by
  by_contra hn
  push Not at hn
  exact hf a a' b b' hn.1 hn.2 h

/-- The cells of one colour lie in one line. -/
theorem in_line {f : Fin 3 → Fin 3 → Fin 3} (hf : Good f) (k : Fin 3) :
    (∃ a, cells f k ⊆ row a) ∨ ∃ b, cells f k ⊆ column b := by
  rcases one_line (cells f k : Set (Fin 3 × Fin 3)) (fun c hc d hd => same_colour hf _ _ _ _
    ((mem_cells.1 hc).trans (mem_cells.1 hd).symm)) with ⟨a, h⟩ | ⟨b, h⟩
  · exact Or.inl ⟨a, fun c hc => by simpa [row] using h c hc⟩
  · exact Or.inr ⟨b, fun c hc => by simpa [column] using h c hc⟩

theorem at_most {f : Fin 3 → Fin 3 → Fin 3} (hf : Good f) (k : Fin 3) : (cells f k).card ≤ 3 := by
  rcases in_line hf k with ⟨a, h⟩ | ⟨b, h⟩
  exacts [(Finset.card_le_card h).trans_eq (card_row a),
    (Finset.card_le_card h).trans_eq (card_column b)]

/-- Nine cells and three colours, each with at most three cells: so each has exactly three. -/
theorem exactly {f : Fin 3 → Fin 3 → Fin 3} (hf : Good f) (k : Fin 3) : (cells f k).card = 3 := by
  have s : ∑ k, (cells f k).card = 9 :=
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := fun c : Fin 3 × Fin 3 => f c.1 c.2) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
  rw [Fin.sum_univ_three] at s
  have h0 := at_most hf 0
  have h1 := at_most hf 1
  have h2 := at_most hf 2
  match k with
  | 0 => omega
  | 1 => omega
  | 2 => omega

/-- So the cells of a colour are a whole row or a whole column. -/
theorem whole_line {f : Fin 3 → Fin 3 → Fin 3} (hf : Good f) (k : Fin 3) :
    (∃ a, cells f k = row a) ∨ ∃ b, cells f k = column b := by
  rcases in_line hf k with ⟨a, h⟩ | ⟨b, h⟩
  exacts [Or.inl ⟨a, Finset.eq_of_subset_of_card_le h (by rw [card_row, exactly hf])⟩,
    Or.inr ⟨b, Finset.eq_of_subset_of_card_le h (by rw [card_column, exactly hf])⟩]

/-- A row and a column meet, so the three lines are all rows or all columns. -/
theorem all_rows_or_columns {f : Fin 3 → Fin 3 → Fin 3} (hf : Good f) :
    (∀ k, ∃ a, cells f k = row a) ∨ ∀ k, ∃ b, cells f k = column b := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨k, hk⟩, l, hl⟩ := hn
  obtain ⟨b, hb⟩ := (whole_line hf k).resolve_left fun ⟨a, h⟩ => hk a h
  obtain ⟨a, ha⟩ := (whole_line hf l).resolve_right fun ⟨b, h⟩ => hl b h
  have h1 : f a b = k := mem_cells (c := (a, b)).1 (hb ▸ by simp [column])
  have h2 : f a b = l := mem_cells (c := (a, b)).1 (ha ▸ by simp [row])
  exact hk a ((h1.symm.trans h2) ▸ ha)

/-- The maps `p(x)` and `p(y)` for the permutations `p`. -/
def oneSided : Equiv.Perm (Fin 3) ⊕ Equiv.Perm (Fin 3) → Fin 3 → Fin 3 → Fin 3
  | .inl p => fun x _ => p x
  | .inr p => fun _ y => p y

theorem good_iff (f : Fin 3 → Fin 3 → Fin 3) : Good f ↔
    ∃ p : Equiv.Perm (Fin 3), (∀ x y, f x y = p x) ∨ ∀ x y, f x y = p y := by
  constructor
  · intro hf
    rcases all_rows_or_columns hf with h | h
    · have e : ∀ x y, f x y = f x 0 := fun x y => by
        obtain ⟨a, ha⟩ := h (f x 0)
        have hx : x = a := by
          have : (x, (0 : Fin 3)) ∈ row a := ha ▸ mem_cells.2 rfl
          simpa [row] using this
        exact mem_cells (c := (x, y)).1 (ha ▸ by simp [row, hx])
      have inj : Function.Injective fun x => f x 0 := fun x x' hx => by
        by_contra hn
        exact hf x x' 0 1 hn (by decide) (hx.trans (e x' 1).symm)
      exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), Or.inl e⟩
    · have e : ∀ x y, f x y = f 0 y := fun x y => by
        obtain ⟨b, hb⟩ := h (f 0 y)
        have hy : y = b := by
          have : ((0 : Fin 3), y) ∈ column b := hb ▸ mem_cells.2 rfl
          simpa [column] using this
        exact mem_cells (c := (x, y)).1 (hb ▸ by simp [column, hy])
      have inj : Function.Injective fun y => f 0 y := fun y y' hy => by
        by_contra hn
        exact hf 0 1 y y' (by decide) hn (hy.trans (e 1 y').symm)
      exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), Or.inr e⟩
  · rintro ⟨p, h | h⟩ a a' b b' ha hb
    · rw [h, h]
      exact p.injective.ne ha
    · rw [h, h]
      exact p.injective.ne hb

theorem oneSided_injective : Function.Injective oneSided := by
  rintro (p | p) (q | q) h
  · exact congrArg _ (Equiv.ext fun x => congrFun (congrFun h x) 0)
  · have h0 : p 0 = q 0 := congrFun (congrFun h 0) 0
    have h1 : p 1 = q 0 := congrFun (congrFun h 1) 0
    exact absurd (p.injective (h0.trans h1.symm)) (by decide)
  · have h0 : p 0 = q 0 := congrFun (congrFun h 0) 0
    have h1 : p 0 = q 1 := congrFun (congrFun h 1) 0
    exact absurd (q.injective (h0.symm.trans h1)) (by decide)
  · exact congrArg _ (Equiv.ext fun y => congrFun (congrFun h 0) y)

/-- The claim `m4`, with the steps of the solution. -/
theorem certificate :
    -- the condition says that `f` preserves the relation of all pairs of different colours
    (∀ f : Fin 3 → Fin 3 → Fin 3,
      Preserves (fun x => f (x 0) (x 1) : Op (Fin 3) 2) {r : Fin 2 → Fin 3 | r 0 ≠ r 1} ↔ Good f) ∧
    -- these are exactly the maps `p(x)` and `p(y)` with a permutation `p`
    (∀ f, Good f ↔ ∃ p : Equiv.Perm (Fin 3), (∀ x y, f x y = p x) ∨ ∀ x y, f x y = p y) ∧
    -- there are `6 + 6 = 12` of them, and `p(x)`, `p(y)` for all `p` are twelve different maps
    ({f | Good f}.ncard = 12 ∧ Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ Function.Injective oneSided) ∧
    -- the steps: cells of one colour share a row or a column; so they lie in one line; there are
    -- exactly three, and they fill a row or a column; and the three lines are all rows or all columns
    (∀ f, Good f →
      (∀ a a' b b', f a b = f a' b' → a = a' ∨ b = b') ∧
      (∀ k, (∃ a, cells f k ⊆ row a) ∨ ∃ b, cells f k ⊆ column b) ∧
      (∀ k, (cells f k).card = 3) ∧
      ((∀ k, ∃ a, cells f k = row a) ∨ ∀ k, ∃ b, cells f k = column b)) ∧
    -- any cells that pairwise share a row or a column lie in one row or in one column
    ∀ S : Set (Fin 3 × Fin 3), (∀ c ∈ S, ∀ d ∈ S, c.1 = d.1 ∨ c.2 = d.2) →
      (∃ a, ∀ c ∈ S, c.1 = a) ∨ ∃ b, ∀ c ∈ S, c.2 = b := by
  have perms : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  refine ⟨fun f => ⟨fun h a a' b b' ha hb => ?_, fun h r hr => h _ _ _ _ (hr 0) (hr 1)⟩, good_iff,
    ⟨?_, perms, oneSided_injective⟩, fun f hf => ⟨same_colour hf, in_line hf, exactly hf,
      all_rows_or_columns hf⟩, fun S => one_line S⟩
  · exact h ![![a, a'], ![b, b']] fun i => match i with
      | 0 => ha
      | 1 => hb
  · have e : {f | Good f} = Set.range oneSided := by
      ext f
      refine (good_iff f).trans ⟨?_, ?_⟩
      · rintro ⟨p, h | h⟩
        exacts [⟨.inl p, funext fun x => funext fun y => (h x y).symm⟩,
          ⟨.inr p, funext fun x => funext fun y => (h x y).symm⟩]
      · rintro ⟨p | p, rfl⟩
        exacts [⟨p, Or.inl fun _ _ => rfl⟩, ⟨p, Or.inr fun _ _ => rfl⟩]
    rw [e, ← Nat.card_coe_set_eq,
      ← Nat.card_congr (Equiv.ofInjective oneSided oneSided_injective), Nat.card_sum, perms]

end Arche.Developments.ReasonForEveryNo.Claim4
