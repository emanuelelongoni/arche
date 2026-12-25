import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.affine.ceva.masses-and-water`: the problem "Rates and
prices", and the market in the section "Once round the triangle".

The goods are the elements of a type `ι`, finite or not. A rate `r i j` is only used for the pairs
that are traded. Goods that are joined by a line are adjacent in a Mathlib `SimpleGraph`.
-/

namespace Arche.Developments.MassesAndWater.Claim8

open SimpleGraph

section
variable {ι : Type*}

/-- The prices `p` are positive, and `r i j = p i / p j` for all pairs of different goods. -/
def GivesRates (p : ι → ℝ) (r : ι → ι → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∀ i j, i ≠ j → r i j = p i / p j

/-- The prices `p` are positive, and `r i j = p i / p j` for all goods that are joined in `G`. -/
def GivesRatesOn (G : SimpleGraph ι) (p : ι → ℝ) (r : ι → ι → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∀ i j, G.Adj i j → r i j = p i / p j

/-- Part 1. The price of one good is 1, and the rates give the others. -/
theorem prices_iff {r : ι → ι → ℝ} (hr : ∀ i j, i ≠ j → 0 < r i j)
    (hi : ∀ i j, i ≠ j → r j i = 1 / r i j) :
    (∃ p, GivesRates p r) ↔
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → r i j * r j k * r k i = 1 := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ i j k hij hjk hki
    rw [h i j hij, h j k hjk, h k i hki]
    have := (hp i).ne'
    have := (hp j).ne'
    have := (hp k).ne'
    field_simp
  · intro h
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨o⟩⟩
    · exact ⟨fun _ => 1, fun _ => one_pos, fun i => isEmptyElim i⟩
    refine ⟨fun i => if i = o then 1 else r i o, fun i => ?_, fun i j hij => ?_⟩
    · dsimp only
      split_ifs with h1
      · exact one_pos
      · exact hr i o h1
    · dsimp only
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hij
      · rw [h1, hi j o h2]
      · rw [h2, div_one]
      · have h3 := h i j o hij h2 (Ne.symm h1)
        rw [hi i o h1] at h3
        have := (hr i o h1).ne'
        have := (hr j o h2).ne'
        field_simp at h3 ⊢
        exact h3

/-- Part 2. Two price lists for the same rates differ by one positive factor. -/
theorem prices_unique {r : ι → ι → ℝ} {p p' : ι → ℝ} (h : GivesRates p r) (h' : GivesRates p' r) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, p' i = c * p i := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨o⟩⟩
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  refine ⟨p' o / p o, div_pos (h'.1 o) (h.1 o), fun i => ?_⟩
  have h1 := (h.1 o).ne'
  have h2 := (h'.1 o).ne'
  by_cases hi : i = o
  · rw [hi, div_mul_cancel₀ _ h1]
  · have h3 := (h.2 i o hi).symm.trans (h'.2 i o hi)
    field_simp at h3 ⊢
    linarith

/-- Part 3. The product of the rates along a walk. -/
def along (r : ι → ι → ℝ) {G : SimpleGraph ι} : ∀ {i j : ι}, G.Walk i j → ℝ
  | _, _, .nil => 1
  | _, _, .cons (u := u) (v := v) _ w => r u v * along r w

theorem along_pos {r : ι → ι → ℝ} {G : SimpleGraph ι} (hr : ∀ i j, G.Adj i j → 0 < r i j) :
    ∀ {i j : ι} (w : G.Walk i j), 0 < along r w
  | _, _, .nil => one_pos
  | _, _, .cons h w => mul_pos (hr _ _ h) (along_pos hr w)

/-- In a tree, the paths of two joined goods to a third one differ by the line between the two. -/
theorem path_step {G : SimpleGraph ι} (hG : G.IsAcyclic) {i j o : ι} (h : G.Adj i j)
    {p : G.Walk i o} {q : G.Walk j o} (hp : p.IsPath) (hq : q.IsPath) :
    p = .cons h q ∨ q = .cons h.symm p := by
  classical
  have uniq : ∀ {u v : ι} {w w' : G.Walk u v}, w.IsPath → w'.IsPath → w = w' := fun hw hw' =>
    congrArg Subtype.val ((hG.subsingleton_path _ _).elim ⟨_, hw⟩ ⟨_, hw'⟩)
  by_cases hi : i ∈ q.support
  · right
    have h1 : q.dropUntil i hi = p := uniq (hq.dropUntil hi) hp
    have h2 : q.takeUntil i hi = .cons h.symm .nil :=
      uniq (hq.takeUntil hi) (by simp [Walk.cons_isPath_iff, h.ne'])
    rw [← q.take_spec hi, h1, h2]
    rfl
  · exact Or.inl (uniq hp ((Walk.cons_isPath_iff h q).2 ⟨hq, hi⟩))

/-- Part 3. In a tree all rates come from prices. -/
theorem prices_tree {G : SimpleGraph ι} (hG : G.IsTree) {r : ι → ι → ℝ}
    (hr : ∀ i j, G.Adj i j → 0 < r i j) (hi : ∀ i j, G.Adj i j → r j i = 1 / r i j) (o : ι) :
    ∃ p, GivesRatesOn G p r ∧ p o = 1 ∧ ∀ (i : ι) (w : G.Walk i o), w.IsPath → p i = along r w := by
  choose w hw hw' using fun i => hG.existsUnique_path i o
  refine ⟨fun i => along r (w i), ⟨fun i => along_pos hr _, fun i j h => ?_⟩, ?_, ?_⟩
  · have hj := (along_pos hr (w j)).ne'
    have hi' := (along_pos hr (w i)).ne'
    rcases path_step hG.isAcyclic h (hw i) (hw j) with e | e
    · simp only [e, along]
      rw [mul_div_cancel_right₀ _ hj]
    · have h1 := (hr i j h).ne'
      simp only [e, along]
      rw [hi i j h]
      field_simp
  · simp only [← hw' o .nil Walk.IsPath.nil, along]
  · intro i w' h
    simp only [← hw' i w' h]

/-- The trees are the drawings in which one can get from every dot to every other in exactly one way
without using a line twice. -/
theorem tree_iff [Nonempty ι] (G : SimpleGraph ι) :
    G.IsTree ↔ ∀ i j, i ≠ j → ∃! w : G.Walk i j, w.IsTrail := by
  classical
  constructor
  · intro hG i j _
    obtain ⟨w, hw, hu⟩ := hG.existsUnique_path i j
    exact ⟨w, hw.isTrail, fun w' h => hu w' ((hG.isAcyclic.isPath_iff_isTrail w').2 h)⟩
  · intro h
    refine isTree_iff_existsUnique_path.2 ⟨inferInstance, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨.nil, Walk.IsPath.nil, fun w hw => by simpa using hw⟩
    · obtain ⟨w, -, hu⟩ := h i j hij
      refine ⟨w.bypass, w.bypass_isPath, fun w' hw' => ?_⟩
      exact (hu w' hw'.isTrail).trans (hu _ w.bypass_isPath.isTrail).symm

end

/-- The claim `m8`. -/
theorem certificate :
    -- on a market with the goods `ι` there are rates for all pairs of different goods
    (∀ (ι : Type*) (r : ι → ι → ℝ), (∀ i j, i ≠ j → 0 < r i j) →
      (∀ i j, i ≠ j → r j i = 1 / r i j) →
      -- 1. they come from prices iff the product is 1 for any three different goods
      ((∃ p, GivesRates p r) ↔
        ∀ i j k, i ≠ j → j ≠ k → k ≠ i → r i j * r j k * r k i = 1) ∧
      -- 2. two price lists differ by one positive factor, and every such factor is allowed
      ∀ p, GivesRates p r →
        ∀ p' : ι → ℝ, GivesRates p' r ↔ ∃ c : ℝ, 0 < c ∧ ∀ i, p' i = c * p i) ∧
    -- 3. now only the goods that are joined in a tree `G` are traded
    (∀ (ι : Type*) (G : SimpleGraph ι),
      -- trees are the drawings where one can get from every dot to every other in exactly one way,
      -- without using a line twice
      (Nonempty ι → (G.IsTree ↔ ∀ i j, i ≠ j → ∃! w : G.Walk i j, w.IsTrail)) ∧
      (G.IsTree → ∀ r : ι → ι → ℝ, (∀ i j, G.Adj i j → 0 < r i j) →
        (∀ i j, G.Adj i j → r j i = 1 / r i j) →
        -- all rates come from prices: one good has the price 1, and the price of any other is the
        -- product of the rates along the way
        ∀ o : ι, ∃ p, GivesRatesOn G p r ∧ p o = 1 ∧
          ∀ (i : ι) (w : G.Walk i o), w.IsPath → p i = along r w)) ∧
    -- the market in "Once round the triangle": three rates come from prices iff their product,
    -- once round the circle, is 1
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      ((∃ p q s : ℝ, 0 < p ∧ 0 < q ∧ 0 < s ∧ x = p / q ∧ y = q / s ∧ z = s / p) ↔
        x * y * z = 1)) ∧
    -- if a goose costs three hens and a hen four loaves, the goose costs twelve loaves
    (∀ goose hen loaf : ℝ, 0 < goose → 0 < hen → 0 < loaf → goose / hen = 3 → hen / loaf = 4 →
      goose / loaf = 12) := by
  refine ⟨fun ι r hr hi => ⟨prices_iff hr hi, fun p hp p' => ⟨prices_unique hp, ?_⟩⟩,
    fun ι G => ⟨fun _ => tree_iff G, fun hG r hr hi o => prices_tree hG hr hi o⟩, ?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨fun i => by rw [h]; exact mul_pos hc (hp.1 i), fun i j hij => ?_⟩
    rw [h, h, mul_div_mul_left _ _ hc.ne', hp.2 i j hij]
  · intro x y z hx hy hz
    constructor
    · rintro ⟨p, q, s, hp, hq, hs, rfl, rfl, rfl⟩
      field_simp
    · intro h
      refine ⟨x, 1, z * x, hx, one_pos, mul_pos hz hx, (div_one x).symm, ?_, ?_⟩
      · rw [eq_div_iff (mul_pos hz hx).ne']
        linarith
      · rw [mul_div_cancel_right₀ _ hx.ne']
  · intro g h l hg hh hl h1 h2
    rw [div_eq_iff hh.ne'] at h1
    rw [div_eq_iff hl.ne'] at h2 ⊢
    rw [h1, h2]
    linarith

end Arche.Developments.MassesAndWater.Claim8
