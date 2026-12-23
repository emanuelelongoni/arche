import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-!
# Large and small Schröder paths

A path is the word of its steps. The start `(a, 0)` plays no role: after the beginning `u` of
the word the path is at the point `(a + wd u, ht u)`.
-/

namespace Arche.Lessons.Tilings.Schroeder

/-- The steps `U = (1,1)`, `D = (1,-1)` and `F = (2,0)`. -/
inductive Step | U | D | F
  deriving DecidableEq

open Step

def Step.dx : Step → ℤ | U => 1 | D => 1 | F => 2
def Step.dy : Step → ℤ | U => 1 | D => -1 | F => 0

/-- The horizontal distance covered by a word. -/
def wd (w : List Step) : ℤ := (w.map dx).sum
/-- The height gained by a word. -/
def ht (w : List Step) : ℤ := (w.map dy).sum

@[simp] lemma wd_nil : wd [] = 0 := rfl
@[simp] lemma ht_nil : ht [] = 0 := rfl
@[simp] lemma wd_cons (s : Step) (w : List Step) : wd (s :: w) = s.dx + wd w := by simp [wd]
@[simp] lemma ht_cons (s : Step) (w : List Step) : ht (s :: w) = s.dy + ht w := by simp [ht]
@[simp] lemma wd_append (u w : List Step) : wd (u ++ w) = wd u + wd w := by simp [wd]
@[simp] lemma ht_append (u w : List Step) : ht (u ++ w) = ht u + ht w := by simp [ht]

/-- A Schröder path of the width `2k`: it ends at `(a + 2k, 0)` and is never below the axis. -/
structure IsPath (k : ℕ) (w : List Step) : Prop where
  width : wd w = 2 * k
  height : ht w = 0
  above : ∀ u t, w = u ++ t → 0 ≤ ht u

/-- The path has a level step on the axis. -/
def HasFlat (w : List Step) : Prop := ∃ u t, w = u ++ F :: t ∧ ht u = 0

/-- The number of the Schröder paths from `(a, 0)` to `(a + 2k, 0)`. -/
noncomputable def r (k : ℕ) : ℕ := {w | IsPath k w}.ncard
/-- The number of those without a level step on the axis. -/
noncomputable def s (k : ℕ) : ℕ := {w | IsPath k w ∧ ¬ HasFlat w}.ncard

lemma length_le (w : List Step) : (w.length : ℤ) ≤ wd w := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp [dx] <;> omega

instance : Finite Step :=
  Finite.of_surjective (fun i : Fin 3 => if i = 0 then U else if i = 1 then D else F) (by
    rintro (_ | _ | _)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

lemma finite_paths (k : ℕ) : {w | IsPath k w}.Finite :=
  (List.finite_length_le Step (2 * k)).subset fun w hw => by
    have := length_le w
    have := hw.width
    simp only [Set.mem_ofPred_eq]
    omega

/-- The last level step on the axis, for a word that starts at the height `h`. -/
lemma last_flat (w : List Step) : ∀ h : ℤ, (∃ u t, w = u ++ F :: t ∧ h + ht u = 0) →
    ∃ A B, w = A ++ F :: B ∧ h + ht A = 0 ∧ ¬ HasFlat B := by
  induction w with
  | nil => rintro h ⟨u, t, e, -⟩; simp at e
  | cons s w ih =>
    rintro h ⟨u, t, e, hu⟩
    by_cases later : ∃ u t, w = u ++ F :: t ∧ h + s.dy + ht u = 0
    · obtain ⟨A, B, rfl, hA, hB⟩ := ih _ later
      exact ⟨s :: A, B, rfl, by rw [ht_cons]; omega, hB⟩
    · cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ : s = F ∧ w = t := by simpa using e
        refine ⟨[], w, rfl, hu, ?_⟩
        rintro ⟨u', t', e', hu'⟩
        exact later ⟨u', t', e', by simp [dy] at hu ⊢; omega⟩
      | cons s' u' =>
        obtain ⟨rfl, rfl⟩ : s = s' ∧ w = u' ++ F :: t := by simpa using e
        exact absurd ⟨u', t, rfl, by rw [ht_cons] at hu; omega⟩ later

/-- The first return to the axis, for a word that starts at the height `h + 1 ≥ 1`. -/
lemma first_return (w : List Step) : ∀ h : ℤ, 0 ≤ h → h + 1 + ht w = 0 →
    ∃ A B, w = A ++ D :: B ∧ h + ht A = 0 ∧ ∀ u t, A = u ++ t → 0 ≤ h + ht u := by
  induction w with
  | nil => intro h h0 e; simp at e; omega
  | cons s w ih =>
    intro h h0 e
    rw [ht_cons] at e
    by_cases low : h + s.dy < 0
    · obtain rfl : s = D := by cases s <;> simp [dy] at low ⊢ <;> omega
      simp only [dy] at low e
      refine ⟨[], w, rfl, by simp; omega, ?_⟩
      intro u t e'
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e'.symm
      simpa using h0
    · obtain ⟨A, B, rfl, hA, pos⟩ := ih (h + s.dy) (by omega) (by omega)
      refine ⟨s :: A, B, rfl, by rw [ht_cons]; omega, ?_⟩
      intro u t e'
      cases u with
      | nil => simpa using h0
      | cons s' u =>
        obtain ⟨rfl, e''⟩ : s = s' ∧ A = u ++ t := by simpa using e'
        have := pos u t e''
        rw [ht_cons]; omega

/-- The pairs `(A, B)` in the bijection: both parts are paths, together with one more step up
and down they have the width `2k`, and `B` has no level step on the axis. -/
structure Parts (k : ℕ) (p : List Step × List Step) : Prop where
  width : wd p.1 + wd p.2 + 2 = 2 * k
  left : ht p.1 = 0
  right : ht p.2 = 0
  aboveLeft : ∀ u t, p.1 = u ++ t → 0 ≤ ht u
  aboveRight : ∀ u t, p.2 = u ++ t → 0 ≤ ht u
  noFlat : ¬ HasFlat p.2

/-- The path `A F B`. -/
def flat (p : List Step × List Step) : List Step := p.1 ++ F :: p.2
/-- The path `U A D B`. -/
def lifted (p : List Step × List Step) : List Step := U :: p.1 ++ D :: p.2

/-- Every path with a level step on the axis is `A F B` for exactly one pair. -/
lemma flat_bij (k : ℕ) : Set.BijOn flat {p | Parts k p} {w | IsPath k w ∧ HasFlat w} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨w, hA, hB, aA, aB, -⟩
    simp only at w hA hB aA aB
    refine ⟨⟨by simp [flat, dx]; omega, by simp [flat, dy, hA, hB], ?_⟩, A, B, rfl, hA⟩
    intro u t e
    rcases List.append_eq_append_iff.1 e with ⟨c, rfl, e'⟩ | ⟨c, e', -⟩
    · cases c with
      | nil => simp [hA]
      | cons s c =>
        obtain ⟨rfl, e''⟩ : F = s ∧ B = c ++ t := by simpa using e'
        have := aB c t e''
        simp [hA, dy, this]
    · exact aA u c e'
  · have key : ∀ A B A' B' : List Step, ¬ HasFlat B → ht A = 0 → ht A' = 0 →
        ∀ c, A' = A ++ c → F :: B = c ++ F :: B' → c = [] := by
      rintro A B A' B' hB hA hA' c rfl e
      cases c with
      | nil => rfl
      | cons s c =>
        obtain ⟨rfl, rfl⟩ : F = s ∧ B = c ++ F :: B' := by simpa using e
        refine absurd ⟨c, B', rfl, ?_⟩ hB
        simpa [hA, dy] using hA'
    rintro ⟨A, B⟩ h ⟨A', B'⟩ h' e
    rcases List.append_eq_append_iff.1 e with ⟨c, ec, e'⟩ | ⟨c, ec, e'⟩
    · obtain rfl := key A B A' B' h.noFlat h.left h'.left c ec e'
      simp_all
    · obtain rfl := key A' B' A B h'.noFlat h'.left h.left c ec e'
      simp_all
  · rintro w ⟨hw, u, t, e, hu⟩
    obtain ⟨A, B, rfl, hA, hB⟩ := last_flat w 0 ⟨u, t, e, by simpa using hu⟩
    rw [zero_add] at hA
    have w1 := hw.width
    have h1 := hw.height
    simp [dx] at w1
    simp [dy, hA] at h1
    refine ⟨(A, B), ⟨by simp only; omega, hA, h1, ?_, ?_, hB⟩, rfl⟩
    · rintro u t rfl
      exact hw.above u (t ++ F :: B) (by simp)
    · rintro u t rfl
      have := hw.above (A ++ F :: u) t (by simp)
      simpa [hA, dy] using this

/-- Every path without a level step on the axis is `U A D B` for exactly one pair, if `k ≥ 1`. -/
lemma lifted_bij (k : ℕ) (hk : 1 ≤ k) :
    Set.BijOn lifted {p | Parts k p} {w | IsPath k w ∧ ¬ HasFlat w} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨w, hA, hB, aA, aB, nB⟩
    simp only at w hA hB aA aB nB
    -- the beginnings of `U A D B`
    have pre : ∀ u t, lifted (A, B) = u ++ t →
        u = [] ∨ (∃ v c, u = U :: v ∧ A = v ++ c ∧ t = c ++ D :: B) ∨
          ∃ c, u = U :: A ++ D :: c ∧ B = c ++ t := by
      intro u t e
      cases u with
      | nil => exact Or.inl rfl
      | cons s v =>
        obtain ⟨rfl, e1⟩ : U = s ∧ A ++ D :: B = v ++ t := by simpa [lifted] using e
        rcases List.append_eq_append_iff.1 e1 with ⟨c, rfl, e'⟩ | ⟨c, e', e''⟩
        · cases c with
          | nil => exact Or.inr (Or.inl ⟨A, [], by simp, by simp, by simpa using e'.symm⟩)
          | cons s c =>
            obtain ⟨rfl, e''⟩ : D = s ∧ B = c ++ t := by simpa using e'
            exact Or.inr (Or.inr ⟨c, by simp, e''⟩)
        · exact Or.inr (Or.inl ⟨v, c, rfl, e', e''⟩)
    refine ⟨⟨by simp [lifted, dx]; omega, by simp [lifted, dy, hA, hB], ?_⟩, ?_⟩
    · intro u t e
      rcases pre u t e with rfl | ⟨v, c, rfl, e', -⟩ | ⟨c, rfl, e'⟩
      · simp
      · have := aA v c e'
        simp [dy]; omega
      · have := aB c t e'
        simp [dy, hA, this]
    · rintro ⟨u, t, e, hu⟩
      rcases pre u _ e with rfl | ⟨v, c, rfl, e', -⟩ | ⟨c, rfl, e'⟩
      · simp [lifted] at e
      · have := aA v c e'
        simp [dy] at hu; omega
      · exact nB ⟨c, t, e', by simpa [dy, hA] using hu⟩
  · have key : ∀ A B A' B' : List Step, ht A = 0 → (∀ u t, A' = u ++ t → 0 ≤ ht u) →
        ∀ c, A' = A ++ c → D :: B = c ++ D :: B' → c = [] := by
      rintro A B A' B' hA hA' c rfl e
      cases c with
      | nil => rfl
      | cons s c =>
        obtain ⟨rfl, -⟩ : D = s ∧ B = c ++ D :: B' := by simpa using e
        have := hA' (A ++ [D]) c (by simp)
        simp [hA, dy] at this
    rintro ⟨A, B⟩ h ⟨A', B'⟩ h' e
    have e : A ++ D :: B = A' ++ D :: B' := by simpa [lifted] using e
    rcases List.append_eq_append_iff.1 e with ⟨c, ec, e'⟩ | ⟨c, ec, e'⟩
    · obtain rfl := key A B A' B' h.left h'.aboveLeft c ec e'
      simp_all
    · obtain rfl := key A' B' A B h'.left h.aboveLeft c ec e'
      simp_all
  · rintro w ⟨hw, nf⟩
    cases w with
    | nil => have := hw.width; simp at this; omega
    | cons s w =>
      -- as `k ≥ 1`, the path begins with `U`
      obtain rfl : s = U := by
        cases s with
        | U => rfl
        | D => have := hw.above [D] w rfl; simp [dy] at this
        | F => exact absurd ⟨[], w, rfl, rfl⟩ nf
      have w1 := hw.width
      have h1 := hw.height
      simp [dy] at h1
      obtain ⟨A, B, rfl, hA, pos⟩ := first_return w 0 le_rfl (by omega)
      rw [zero_add] at hA
      simp [dy, hA] at h1
      simp [dx] at w1
      refine ⟨(A, B), ⟨by simp only; omega, hA, h1, ?_, ?_, ?_⟩, by simp [lifted]⟩
      · intro u t e
        simpa using pos u t e
      · rintro u t rfl
        have := hw.above (U :: A ++ D :: u) t (by simp)
        simpa [hA, dy] using this
      · rintro ⟨u, t, rfl, hu⟩
        exact nf ⟨U :: A ++ D :: u, t, by simp, by simp [hA, dy, hu]⟩

/-- Step 1. For `k ≥ 1` there are as many paths with a level step on the axis as without one. -/
lemma as_many (k : ℕ) (hk : 1 ≤ k) : {w | IsPath k w ∧ HasFlat w}.ncard = s k := by
  rw [s, ← (flat_bij k).image_eq, ← (lifted_bij k hk).image_eq,
    (flat_bij k).injOn.ncard_image, (lifted_bij k hk).injOn.ncard_image]

lemma zero_iff (w : List Step) : IsPath 0 w ↔ w = [] := by
  constructor
  · intro h
    have := length_le w
    have := h.width
    exact List.length_eq_zero_iff.1 (by simp at this; omega)
  · rintro rfl
    refine ⟨rfl, rfl, ?_⟩
    intro u t e
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e.symm
    simp

/-- comb.tilings.schroeder.proof. The large Schröder paths of the width `2k` are twice as many
as the small ones if `k ≥ 1`; for `k = 0` there is one path of each kind. -/
theorem certificate : r 0 = 1 ∧ s 0 = 1 ∧ ∀ k, 1 ≤ k → r k = 2 * s k := by
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have : {w | IsPath 0 w} = {[]} := by ext w; simp [zero_iff]
    rw [r, this, Set.ncard_singleton]
  · have : {w | IsPath 0 w ∧ ¬ HasFlat w} = {[]} := by
      ext w
      simp only [zero_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl ⟨u, t, e, -⟩
      simp at e
    rw [s, this, Set.ncard_singleton]
  · have split : {w | IsPath k w} =
        {w | IsPath k w ∧ HasFlat w} ∪ {w | IsPath k w ∧ ¬ HasFlat w} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    rw [r, split, Set.ncard_union_eq ?_
      ((finite_paths k).subset (Set.ofPred_subset_ofPred.2 fun w h => h.1))
      ((finite_paths k).subset (Set.ofPred_subset_ofPred.2 fun w h => h.1)), as_many k hk, two_mul, s]
    · rw [Set.disjoint_left]
      rintro w ⟨-, h⟩ ⟨-, h'⟩
      exact h' h

end Arche.Lessons.Tilings.Schroeder
