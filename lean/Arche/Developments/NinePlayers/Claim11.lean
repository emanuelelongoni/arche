import Arche.Lessons.GeoCoordinates.Translations
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m11` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"What a picture says about calculation".

The plane is the one over the near-field with nine elements that is not a field. The three rules are
derived from the laws of the near-field, and only these laws are checked by computation.
-/

namespace Arche.Developments.NinePlayers.Claim11
open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane

/-- The nine numbers `x + yi`, written as pairs `(x, y)` of remainders modulo `3`. -/
abbrev N := ZMod 3 × ZMod 3

/-- The multiplication of the field with nine elements, where `i · i = -1`. -/
def mul (a b : N) : N := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- The multiplication of the near-field: `a ∘ m` is `a · m` if `m` is a square in the field with
nine elements, and `a³ · m` if it is not. -/
def op (a m : N) : N := if ∃ r, mul r r = m then mul a m else mul (mul a (mul a a)) m

local infixl:70 " ∘' " => op

lemma add_op : ∀ a b m : N, (a + b) ∘' m = a ∘' m + b ∘' m := by decide +kernel
lemma op_assoc : ∀ a b c : N, (a ∘' b) ∘' c = a ∘' (b ∘' c) := by decide +kernel
lemma op_zero : ∀ a : N, a ∘' 0 = 0 := by decide +kernel
lemma zero_op : ∀ a : N, 0 ∘' a = 0 := by decide +kernel
/-- One can divide from the left. -/
lemma divide : ∀ a : N, a ≠ 0 → ∀ c, ∃ m, a ∘' m = c := by decide +kernel
lemma cancel : ∀ a : N, a ≠ 0 → ∀ m k, a ∘' m = a ∘' k → m = k := by decide +kernel

lemma sub_op (a b m : N) : (a - b) ∘' m = a ∘' m - b ∘' m := by
  rw [eq_sub_iff_add_eq, ← add_op, sub_add_cancel]

/-- For `m ≠ k` the map `x ↦ x ∘ m - x ∘ k` takes every value. -/
lemma cross {m k : N} (h : m ≠ k) (d : N) : ∃ x, x ∘' m - x ∘' k = d := by
  have inj : Function.Injective fun x : N => x ∘' m - x ∘' k := by
    intro x y e
    by_contra n
    refine h (cancel (x - y) (sub_ne_zero.mpr n) m k ?_)
    have e : x ∘' m - x ∘' k = y ∘' m - y ∘' k := e
    rw [sub_op, sub_op, sub_eq_sub_iff_sub_eq_sub, e]
  exact Finite.surjective_of_injective inj d

/-- The line `x = c`. -/
def V (c : N) : Set (N × N) := {p | p.1 = c}
/-- The line `y = x ∘ m + b`. -/
def S (m b : N) : Set (N × N) := {p | p.2 = p.1 ∘' m + b}

lemma V_meets_S (c m b : N) : ∃ p, p ∈ V c ∧ p ∈ S m b := ⟨(c, c ∘' m + b), rfl, rfl⟩
lemma S_meets_S {m k : N} (h : m ≠ k) (b d : N) : ∃ p, p ∈ S m b ∧ p ∈ S k d := by
  obtain ⟨x, hx⟩ := cross h (d - b)
  refine ⟨(x, x ∘' m + b), rfl, ?_⟩
  change x ∘' m + b = x ∘' k + d
  rw [eq_add_of_sub_eq hx]; abel

/-- The affine plane over the near-field. -/
def plane : AffinePlane (N × N) where
  lines := {l | (∃ c, l = V c) ∨ ∃ m b, l = S m b}
  join := by
    rintro ⟨x, y⟩ ⟨z, w⟩ n
    by_cases h : x = z
    · subst h
      refine ⟨V x, ⟨Or.inl ⟨x, rfl⟩, rfl, rfl⟩, ?_⟩
      rintro _ ⟨⟨c, rfl⟩ | ⟨m, b, rfl⟩, h, k⟩
      · rw [show x = c from h]
      · exact (n (Prod.ext rfl (Eq.trans h (Eq.symm k)))).elim
    · have h' := sub_ne_zero.mpr h
      obtain ⟨m, hm⟩ := divide (x - z) h' (y - w)
      have hm' : x ∘' m - z ∘' m = y - w := by rw [← sub_op, hm]
      refine ⟨S m (y - x ∘' m), ⟨Or.inr ⟨m, _, rfl⟩, ?_, ?_⟩, ?_⟩
      · change y = x ∘' m + (y - x ∘' m); abel
      · change w = z ∘' m + (y - x ∘' m)
        rw [← sub_eq_zero, ← sub_eq_zero.mpr hm']; abel
      · rintro _ ⟨⟨c, rfl⟩ | ⟨k, b, rfl⟩, e, f⟩
        · exact (h (Eq.trans e (Eq.symm f))).elim
        · have e : y = x ∘' k + b := e
          have f : w = z ∘' k + b := f
          obtain rfl : k = m := cancel (x - z) h' k m (by rw [hm, sub_op, e, f]; abel)
          rw [e, add_sub_cancel_left]
  playfair := by
    rintro _ (⟨c, rfl⟩ | ⟨m, b, rfl⟩) ⟨x, y⟩ hp
    · refine ⟨V x, ⟨Or.inl ⟨x, rfl⟩, rfl, fun q h k => hp (Eq.trans (Eq.symm h) k)⟩, ?_⟩
      rintro _ ⟨⟨d, rfl⟩ | ⟨k, d, rfl⟩, h, dis⟩
      · rw [show x = d from h]
      · obtain ⟨q, u, v⟩ := V_meets_S c k d
        exact (dis q v u).elim
    · refine ⟨S m (y - x ∘' m), ⟨Or.inr ⟨m, _, rfl⟩, ?_, fun q h k => hp ?_⟩, ?_⟩
      · change y = x ∘' m + (y - x ∘' m); abel
      · have e := add_left_cancel (Eq.trans (Eq.symm h) k)
        change y = x ∘' m + b
        rw [← e]; abel
      · rintro _ ⟨⟨d, rfl⟩ | ⟨k, d, rfl⟩, h, dis⟩
        · obtain ⟨q, u, v⟩ := V_meets_S d m b
          exact (dis q u v).elim
        · obtain rfl : k = m := by
            by_contra n
            obtain ⟨q, u, v⟩ := S_meets_S n d b
            exact dis q u v
          have h : y = x ∘' k + d := h
          rw [h, add_sub_cancel_left]
  triangle := by
    refine ⟨(0, 0), (1, 0), (0, 1), by decide, by decide, by decide, ?_⟩
    rintro _ (⟨c, rfl⟩ | ⟨m, b, rfl⟩) ⟨h, k, j⟩
    · exact absurd (Eq.trans h (Eq.symm k)) (by decide)
    · exact absurd (Eq.trans h (Eq.symm j)) (by decide)

lemma V_line (c : N) : V c ∈ plane.lines := Or.inl ⟨c, rfl⟩
lemma S_line (m b : N) : S m b ∈ plane.lines := Or.inr ⟨m, b, rfl⟩

lemma V_par (c d : N) : Par (V c) (V d) := by
  by_cases e : c = d
  · exact Or.inl (by rw [e])
  · exact Or.inr fun _ h k => e (Eq.trans (Eq.symm h) k)
lemma S_par (m b d : N) : Par (S m b) (S m d) := by
  by_cases e : b = d
  · exact Or.inl (by rw [e])
  · exact Or.inr fun _ h k => e (add_left_cancel (Eq.trans (Eq.symm h) k))
lemma S_not_par {m k : N} (h : m ≠ k) (b d : N) : ¬ Par (S m b) (S k d) := by
  intro p
  obtain ⟨q, u, v⟩ := S_meets_S h b d
  have e : S m b = S k d := p.eq u v
  -- the points of both lines over `0` and over `1` agree
  have at0 : ((0, 0 ∘' m + b) : N × N) ∈ S k d := e ▸ (rfl : _ = _)
  have at1 : (((1, 0), (1, 0) ∘' m + b) : N × N) ∈ S k d := e ▸ (rfl : _ = _)
  have at0 : 0 ∘' m + b = 0 ∘' k + d := at0
  have at1 : (1, 0) ∘' m + b = (1, 0) ∘' k + d := at1
  rw [zero_op, zero_op, zero_add, zero_add] at at0
  rw [at0] at at1
  exact h (cancel (1, 0) (by decide) m k (add_right_cancel at1))

lemma nine_points {l : Set (N × N)} (h : l ∈ plane.lines) : l.ncard = 9 := by
  have key : ∀ f : N → N × N, Function.Injective f → (Set.range f).ncard = 9 := fun f hf => by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hf]; simp
  rcases h with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
  · rw [← key (fun y => (c, y)) fun _ _ h => congrArg Prod.snd h]
    congr 1; ext ⟨x, y⟩
    exact ⟨fun h => ⟨y, Prod.ext (Eq.symm h) rfl⟩, by rintro ⟨_, h⟩; exact (congrArg Prod.fst h).symm⟩
  · rw [← key (fun x => (x, x ∘' m + b)) fun _ _ h => congrArg Prod.fst h]
    congr 1; ext ⟨x, y⟩
    refine ⟨fun h => ⟨x, Prod.ext rfl (Eq.symm h)⟩, ?_⟩
    rintro ⟨z, h⟩
    rw [← h]; rfl

/-- The claim `m11`. -/
theorem certificate :
    -- `N` with its addition and `∘` is a near-field with nine elements
    (Nat.card N = 9 ∧
      (∀ a b m : N, (a + b) ∘' m = a ∘' m + b ∘' m) ∧
      (∀ a b c : N, (a ∘' b) ∘' c = a ∘' (b ∘' c)) ∧
      (∀ a : N, (1, 0) ∘' a = a ∧ a ∘' (1, 0) = a ∧ 0 ∘' a = 0 ∧ a ∘' 0 = 0) ∧
      ∀ a : N, a ≠ 0 → ∃ b, a ∘' b = (1, 0) ∧ b ∘' a = (1, 0)) ∧
    -- it is not a field: the other distributive law and the exchange of factors fail
    ((∃ a b c : N, a ∘' (b + c) ≠ a ∘' b + a ∘' c) ∧ ∃ a b : N, a ∘' b ≠ b ∘' a) ∧
    -- the lines of the affine plane, which has 81 points, nine on each line
    plane.lines = {l | (∃ c : N, l = {p | p.1 = c}) ∨
      ∃ m b : N, l = {p | p.2 = p.1 ∘' m + b}} ∧
    Nat.card (N × N) = 81 ∧ (∀ l ∈ plane.lines, l.ncard = 9) ∧
    -- a figure with three different lines through `O` that does not close
    (let i : N := (0, 1)
      let e : N := (1, 0)
      let O : N × N := (0, 0)
      let A : N × N := (i, 0)
      let A' : N × N := (e, 0)
      let B : N × N := (0, i)
      let B' : N × N := (0, e)
      let C : N × N := (i, -e)
      let C' : N × N := (e, i)
      let a : Set (N × N) := {p | p.2 = 0}
      let b : Set (N × N) := {p | p.1 = 0}
      let c : Set (N × N) := {p | p.2 = p.1 ∘' i}
      (a ∈ plane.lines ∧ b ∈ plane.lines ∧ c ∈ plane.lines ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (O ∈ a ∧ O ∈ b ∧ O ∈ c) ∧ (A ∈ a ∧ A' ∈ a ∧ B ∈ b ∧ B' ∈ b ∧ C ∈ c ∧ C' ∈ c) ∧
      (A ≠ O ∧ A' ≠ O ∧ B ≠ O ∧ B' ≠ O ∧ C ≠ O ∧ C' ≠ O) ∧
      Par (plane.ln A B) (plane.ln A' B') ∧ Par (plane.ln A C) (plane.ln A' C') ∧
      ¬ Par (plane.ln B C) (plane.ln B' C')) ∧
    -- so the theorem of Desargues, which asks for both figures, does not hold
    ¬ D2 plane ∧ ¬ (D1 plane ∧ D2 plane) := by
  have fig : (let i : N := (0, 1)
      let e : N := (1, 0)
      let O : N × N := (0, 0)
      let A : N × N := (i, 0)
      let A' : N × N := (e, 0)
      let B : N × N := (0, i)
      let B' : N × N := (0, e)
      let C : N × N := (i, -e)
      let C' : N × N := (e, i)
      let a : Set (N × N) := {p | p.2 = 0}
      let b : Set (N × N) := {p | p.1 = 0}
      let c : Set (N × N) := {p | p.2 = p.1 ∘' i}
      (a ∈ plane.lines ∧ b ∈ plane.lines ∧ c ∈ plane.lines ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (O ∈ a ∧ O ∈ b ∧ O ∈ c) ∧ (A ∈ a ∧ A' ∈ a ∧ B ∈ b ∧ B' ∈ b ∧ C ∈ c ∧ C' ∈ c) ∧
      (A ≠ O ∧ A' ≠ O ∧ B ≠ O ∧ B' ≠ O ∧ C ≠ O ∧ C' ≠ O) ∧
      Par (plane.ln A B) (plane.ln A' B') ∧ Par (plane.ln A C) (plane.ln A' C') ∧
      ¬ Par (plane.ln B C) (plane.ln B' C')) := by
    intro i e O A A' B B' C C' a b c
    have hA : A ∈ a := rfl
    have hB : B ∈ b := rfl
    have hC : C ∈ c := by change -e = i ∘' i; decide +kernel
    have nab : a ≠ b := fun h => absurd (show A ∈ b from h ▸ hA) (by change ¬ i = 0; decide)
    have nac : a ≠ c := fun h => absurd (show C ∈ a from h ▸ hC) (by change ¬ -e = 0; decide)
    have nbc : b ≠ c := fun h => absurd (show C ∈ b from h ▸ hC) (by change ¬ i = 0; decide)
    refine ⟨⟨Or.inr ⟨0, 0, ?_⟩, V_line 0, Or.inr ⟨i, 0, ?_⟩, nab, nac, nbc⟩,
      ⟨rfl, rfl, (zero_op i).symm⟩, ⟨hA, rfl, hB, rfl, hC, ?_⟩, by decide +kernel, ?_, ?_, ?_⟩
    · ext p; simp [a, S, op_zero]
    · ext p; simp [c, S]
    · change i = e ∘' i; decide +kernel
    · rw [ln_eq (l := S (2, 0) i) (S_line _ _), ln_eq (l := S (2, 0) e) (S_line _ _)]
      · exact S_par _ _ _
      · decide
      · change (0 : N) = e ∘' (2, 0) + e; decide +kernel
      · change e = 0 ∘' (2, 0) + e; decide +kernel
      · decide
      · change (0 : N) = i ∘' (2, 0) + i; decide +kernel
      · change i = 0 ∘' (2, 0) + i; decide +kernel
    · rw [ln_eq (l := V i) (V_line _) (by decide) rfl rfl,
        ln_eq (l := V e) (V_line _) (by decide) rfl rfl]
      exact V_par _ _
    · rw [ln_eq (l := S (1, 2) i) (S_line _ _), ln_eq (l := S (2, 1) e) (S_line _ _)]
      · exact S_not_par (by decide) _ _
      · decide
      · change e = 0 ∘' (2, 1) + e; decide +kernel
      · change i = e ∘' (2, 1) + e; decide +kernel
      · decide
      · change i = 0 ∘' (1, 2) + i; decide +kernel
      · change -e = i ∘' (1, 2) + i; decide +kernel
  have no : ¬ D2 plane := fun h => by
    obtain ⟨⟨la, lb, lc, ab, ac, bc⟩, ⟨oa, ob, oc⟩, ⟨h1, h2, h3, h4, h5, h6⟩,
      ⟨n1, n2, n3, n4, n5, n6⟩, p1, p2, p3⟩ := fig
    exact p3 (h.out _ _ la _ lb _ lc ab ac bc oa ob oc _ h1 _ h2 _ h3 _ h4 _ h5 _ h6
      n1 n2 n3 n4 n5 n6 p1 p2)
  exact ⟨⟨by simp, add_op, op_assoc, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩, rfl, by simp, fun _ => nine_points, fig, no,
    fun h => no h.2⟩

end Arche.Developments.NinePlayers.Claim11
