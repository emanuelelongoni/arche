import Arche.Lessons.Matroids.Bases

/-! Certificate for comb.matroids.bases.proof-by-walking: the exchange property of bases, proved by
walking from one member of the family towards another and by looking at the walk through a window. -/

namespace Arche.Lessons.Matroids.WalkingBases
open Finset Bases
variable {E : Type} [DecidableEq E] {F : Finset E → Prop}

/-- One step of the walk keeps the number of elements. -/
lemma card_step {B C : Finset E} {x y : E} (hx : x ∈ B \ C) (hy : y ∈ C \ B) :
    (insert y (B.erase x)).card = B.card := by
  rw [card_insert_of_notMem (by grind), card_erase_add_one (mem_sdiff.mp hx).1]

/-- Step 2. The walk from `B` to `C`: all members have the same number of elements. -/
lemma walk (ex : Exchange F) {C : Finset E} (c : F C) :
    ∀ n (B : Finset E), F B → (B \ C).card = n → B.card = C.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B b hn
    by_cases h : (B \ C).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨y, hy, i⟩ := ex B C b c x hx
      rw [← card_step hx hy]
      exact ih _ (hn ▸ shrink hx (mem_sdiff.mp hy).1) _ i rfl
    · -- the walk is over, and it has reached `C`
      rw [not_nonempty_iff_eq_empty] at h
      have : C ⊆ B := by
        intro x xc
        by_contra xb
        obtain ⟨y, hy, -⟩ := ex C B c b x (mem_sdiff.mpr ⟨xc, xb⟩)
        simp [h] at hy
      rw [Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) this]

lemma sameSize (ex : Exchange F) {B C : Finset E} (b : F B) (c : F C) : B.card = C.card :=
  walk ex c _ B b rfl

/-- `V` is the view `B ∩ X` of some member `B`. -/
def View (F : Finset E → Prop) (X V : Finset E) : Prop := ∃ B, F B ∧ B ∩ X = V

/-- `V` is a view of `X` that lies in no larger view. -/
def LargestView (F : Finset E → Prop) (X V : Finset E) : Prop :=
  View F X V ∧ ∀ W, View F X W → V ⊆ W → W = V

/-- The walk through the window `X`, with steps outside of `X` only. If the view of `B` lies in no
larger one, it does not change, and at the end only elements of `X` are left in `B \ C`. -/
lemma windowWalk (ex : Exchange F) {X V C : Finset E} (c : F C) (v : LargestView F X V) :
    ∀ n (B : Finset E), F B → B ∩ X = V → (B \ C).card = n →
      ∃ D, F D ∧ D ∩ X = V ∧ D \ C ⊆ X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B b hB hn
    by_cases h : B \ C ⊆ X
    · exact ⟨B, b, hB, h⟩
    · obtain ⟨x, hx, xX⟩ := not_subset.mp h
      obtain ⟨y, hy, i⟩ := ex B C b c x hx
      exact ih _ (hn ▸ shrink hx (mem_sdiff.mp hy).1) _ i
        (v.2 _ ⟨_, i, rfl⟩ (by rw [← hB]; grind)) rfl

/-- Step 3. All views of `X` that lie in no larger one have the same number of elements. -/
lemma views (ex : Exchange F) {X V W : Finset E} (v : LargestView F X V)
    (w : LargestView F X W) : V.card = W.card := by
  obtain ⟨B₀, b₀, h₀⟩ := v.1
  obtain ⟨C, c, hC⟩ := w.1
  obtain ⟨B, b, hB, sub⟩ := windowWalk ex c v _ B₀ b₀ h₀ rfl
  have size : (B \ C).card = (C \ B).card := card_sdiff_comm (sameSize ex b c)
  have inside : C \ B ⊆ X := by
    intro x hx
    by_contra xX
    obtain ⟨y, hy, i⟩ := ex C B c b x hx
    have yX := sub hy
    have := w.2 _ ⟨_, i, rfl⟩ (by rw [← hC]; grind)
    have yW : y ∈ W := this ▸ mem_inter.mpr ⟨mem_insert_self _ _, yX⟩
    rw [← hC] at yW
    exact (mem_sdiff.mp hy).2 (mem_inter.mp yW).1
  -- `B` and `C` agree outside of `X`
  have e₁ : B \ C = V \ W := by rw [← hB, ← hC]; ext z; have := @sub z; grind
  have e₂ : C \ B = W \ V := by rw [← hB, ← hC]; ext z; have := @inside z; grind
  rw [e₁, e₂] at size
  have p := card_sdiff_add_card_inter V W
  have q := card_sdiff_add_card_inter W V
  rw [inter_comm W V] at q
  omega

/-- Every view lies in a view that lies in no larger one. -/
lemma toLargest {X V : Finset E} (v : View F X V) : ∃ W, V ⊆ W ∧ LargestView F X W := by
  classical
  have mem : ∀ {W}, View F X W → W ⊆ X := by rintro _ ⟨B, -, rfl⟩; exact inter_subset_right
  obtain ⟨W, hW, m⟩ := exists_max_image (X.powerset.filter fun W => V ⊆ W ∧ View F X W) card
    ⟨V, by simp [v, mem v]⟩
  obtain ⟨-, vw, w⟩ := mem_filter.mp hW
  exact ⟨W, vw, w, fun U u wu => (eq_of_subset_of_card_le wu
    (m U (mem_filter.mpr ⟨mem_powerset.mpr (mem u), vw.trans wu, u⟩))).symm⟩

/-- Step 4. The subsets of members satisfy the third rule. -/
lemma thirdRule (ex : Exchange F) {A C : Finset E} (a : Subsets F A) (c : Subsets F C)
    (lt : A.card < C.card) : ∃ x ∈ C \ A, Subsets F (insert x A) := by
  obtain ⟨P, p, ap⟩ := a
  obtain ⟨Q, q, cq⟩ := c
  obtain ⟨V, pv, v⟩ := toLargest (X := A ∪ C) ⟨P, p, rfl⟩
  obtain ⟨W, qw, w⟩ := toLargest (X := A ∪ C) ⟨Q, q, rfl⟩
  have cw : C ⊆ W := (subset_inter cq subset_union_right).trans qw
  have av : A ⊆ V := (subset_inter ap subset_union_left).trans pv
  have big : A.card < V.card := by
    rw [views ex v w]; exact lt.trans_le (card_le_card cw)
  obtain ⟨x, xv, xa⟩ := exists_mem_notMem_of_card_lt_card big
  obtain ⟨B, b, rfl⟩ := v.1
  have := mem_inter.mp xv
  exact ⟨x, by grind, B, b, insert_subset this.1 (av.trans inter_subset_left)⟩

/-- comb.matroids.bases.proof-by-walking. (a) The bases of a matroid have equal sizes and the
exchange property. (b) A nonempty family with the exchange property is the family of bases of
exactly one matroid, whose independent sets are the subsets of members. The last part is the claim
on which the proof rests: all views of a set `X` that lie in no larger view have equal sizes. -/
theorem basesByWalking [Fintype E] :
    (∀ I : Finset E → Prop, Rules I →
      (∀ B C, Base I B → Base I C → B.card = C.card) ∧ Exchange (Base I)) ∧
    (∀ F : Finset E → Prop, (∃ B, F B) → Exchange F →
      Rules (Subsets F) ∧ Base (Subsets F) = F ∧
      ∀ I, Rules I → Base I = F → I = Subsets F) ∧
    (∀ F : Finset E → Prop, Exchange F → ∀ X V W, LargestView F X V → LargestView F X W →
      V.card = W.card) := by
  refine ⟨fun _ => forward, ?_, fun _ ex _ _ _ => views ex⟩
  rintro F ⟨B, b⟩ ex
  refine ⟨⟨⟨B, b, empty_subset _⟩, ?_, thirdRule ex⟩, ?_, ?_⟩
  · rintro A C ac ⟨D, d, cd⟩
    exact ⟨D, d, ac.trans cd⟩
  · funext A
    refine propext ⟨?_, fun a => ⟨⟨A, a, Subset.rfl⟩, ?_⟩⟩
    · rintro ⟨⟨C, c, ac⟩, m⟩
      rwa [Subset.antisymm ac (m C ac ⟨C, c, Subset.rfl⟩)]
    · rintro C ac ⟨D, d, cd⟩
      exact cd.trans (eq_of_subset_of_card_le (ac.trans cd) (sameSize ex d a).le).symm.subset
  · rintro I h rfl
    funext A
    exact propext ⟨contained h, fun ⟨_, b, ab⟩ => h.down ab b.1⟩

end Arche.Lessons.Matroids.WalkingBases
