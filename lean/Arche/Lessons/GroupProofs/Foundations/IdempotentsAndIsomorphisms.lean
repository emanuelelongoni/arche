import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Idempotents in finite semigroups and in groups; isomorphisms compose and invert
-/

namespace Arche.Lessons.GroupProofs.Foundations.IdempotentsAndIsomorphisms

/-- Positive powers in a semigroup: `pw a n` is `a ^ (n + 1)`. -/
def pw {S : Type*} [Semigroup S] (a : S) : ℕ → S
  | 0 => a
  | n + 1 => pw a n * a

/-- `a ^ (m + 1) * a ^ (n + 1) = a ^ (m + n + 2)`, by associativity. -/
theorem pw_mul {S : Type*} [Semigroup S] (a : S) (m n : ℕ) :
    pw a m * pw a n = pw a (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc pw a m * (pw a n * a) = (pw a m * pw a n) * a := (mul_assoc _ _ _).symm
      _ = pw a (m + n + 1) * a := by rw [ih]

/-- `grp.foundations.idempotent-in-finite-semigroup.proof-pigeonhole-on-powers`. Two positive
powers of `a` agree; the repetition is pushed up by right multiplication by `a`, and then in steps
of `d` from a multiple `m` of `d` to `2 m`. -/
theorem finite_semigroup_has_idempotent (S : Type*) [Semigroup S] [Finite S] [Nonempty S] :
    ∃ x : S, x * x = x := by
  obtain ⟨a⟩ := ‹Nonempty S›
  -- a repetition among the positive powers
  obtain ⟨i, d, hd, hrep⟩ : ∃ i d : ℕ, 1 ≤ d ∧ pw a i = pw a (i + d) := by
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (pw a)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j - i, by omega, by rw [hij]; congr 1; omega⟩
    · exact ⟨j, i - j, by omega, by rw [← hij]; congr 1; omega⟩
  -- it persists for every larger exponent
  have hup : ∀ t, pw a (i + t) = pw a (i + t + d) := by
    intro t
    induction t with
    | zero => exact hrep
    | succ t ih =>
      calc pw a (i + t) * a = pw a (i + t + d) * a := by rw [ih]
        _ = pw a (i + (t + 1) + d) := by
          rw [show i + (t + 1) + d = i + t + d + 1 by omega]; rfl
  -- so one may advance in steps of `d`
  have hstep : ∀ s j, i ≤ j → pw a j = pw a (j + s * d) := by
    intro s
    induction s with
    | zero => intro j _; simp
    | succ s ih =>
      intro j hj
      have h := hup (j + s * d - i)
      rw [show i + (j + s * d - i) = j + s * d by omega] at h
      rw [ih j hj, h]
      congr 1; ring
  -- the multiple `m = (i + 1) d`; its power is `pw a (m - 1)`
  obtain ⟨m, hm⟩ : ∃ m, m = (i + 1) * d := ⟨_, rfl⟩
  have hmi : i + 1 ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right _ hd
  refine ⟨pw a (m - 1), ?_⟩
  rw [pw_mul, hstep (i + 1) (m - 1) (by omega), ← hm]
  congr 1; omega

/-- `grp.foundations.idempotent-is-identity.proof-cancel`: the identity is idempotent, and
`x x = x e` gives `x = e` by cancelling `x` on the left. -/
theorem idempotent_iff_identity {G : Type*} [Group G] (x : G) : x ^ 2 = x ↔ x = 1 := by
  constructor
  · intro h
    have h' : x * x = x * 1 := by rw [← pow_two, h, mul_one]
    exact mul_left_cancel h'
  · rintro rfl
    rw [pow_two, mul_one]

/-- An isomorphism of groups: a bijection that respects products. -/
def IsIso {G H : Type*} [Group G] [Group H] (f : G → H) : Prop :=
  Function.Bijective f ∧ ∀ a b, f (a * b) = f a * f b

theorem isIso_id (G : Type*) [Group G] : IsIso (id : G → G) :=
  ⟨Function.bijective_id, fun _ _ => rfl⟩

theorem isIso_inverse {G H : Type*} [Group G] [Group H] {f : G → H} (hf : IsIso f)
    {f' : H → G} (h1 : Function.LeftInverse f' f) (h2 : Function.RightInverse f' f) :
    IsIso f' := by
  refine ⟨⟨h2.injective, h1.surjective⟩, fun x y => ?_⟩
  -- `f` sends the product of the preimages to `x y`; apply the inverse map to both sides
  have h : f (f' x * f' y) = x * y := by rw [hf.2, h2 x, h2 y]
  rw [← h, h1]

theorem isIso_comp {G H K : Type*} [Group G] [Group H] [Group K] {f : G → H} {k : H → K}
    (hf : IsIso f) (hk : IsIso k) : IsIso (k ∘ f) :=
  ⟨hk.1.comp hf.1, fun a b =>
    calc k (f (a * b)) = k (f a * f b) := by rw [hf.2]
      _ = k (f a) * k (f b) := hk.2 _ _⟩

/-- `grp.foundations.isomorphism-is-an-equivalence.proof-apply-f-to-both-sides`. Identity,
inverse and composite, and then the equivalence relation on an arbitrary family of groups. -/
theorem isomorphism_equivalence.{u, v, w, z} :
    (∀ (G : Type u) [Group G], IsIso (id : G → G)) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G → H), IsIso f →
      (∃ f' : H → G, Function.LeftInverse f' f ∧ Function.RightInverse f' f) ∧
      ∀ f' : H → G, Function.LeftInverse f' f → Function.RightInverse f' f → IsIso f') ∧
    (∀ (G : Type u) (H : Type v) (K : Type w) [Group G] [Group H] [Group K]
      (f : G → H) (k : H → K), IsIso f → IsIso k → IsIso (k ∘ f)) ∧
    (∀ (ι : Type z) (X : ι → Type u) [∀ i, Group (X i)],
      Equivalence (fun i j : ι => ∃ f : X i → X j, IsIso f)) := by
  refine ⟨fun G _ => isIso_id G, fun G H _ _ f hf =>
    ⟨Function.bijective_iff_has_inverse.mp hf.1, fun f' => isIso_inverse hf⟩,
    fun G H K _ _ _ f k => isIso_comp, fun ι X _ => ⟨fun i => ⟨id, isIso_id _⟩, ?_, ?_⟩⟩
  · rintro i j ⟨f, hf⟩
    obtain ⟨f', h1, h2⟩ := Function.bijective_iff_has_inverse.mp hf.1
    exact ⟨f', isIso_inverse hf h1 h2⟩
  · rintro i j l ⟨f, hf⟩ ⟨k, hk⟩
    exact ⟨k ∘ f, isIso_comp hf hk⟩

end Arche.Lessons.GroupProofs.Foundations.IdempotentsAndIsomorphisms
