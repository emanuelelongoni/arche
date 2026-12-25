import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Group.Opposite
import Mathlib.Tactic

/-!
# Finite monoids and semigroups with cancellation

A finite monoid with left cancellation, or with right cancellation, is a group, and a finite nonempty
semigroup with both cancellation laws is a group. Each theorem is proved twice, once through
translations and once through repeated powers.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Foundations.FiniteCancellation

universe u

/-- Every element of the monoid has a two-sided inverse: the monoid is a group. -/
def MonoidIsGroup (M : Type u) [Monoid M] : Prop :=
  ∀ a : M, ∃ b : M, a * b = 1 ∧ b * a = 1

/-- The theorem on finite cancellative monoids: with both cancellation laws, with left cancellation
alone, and with right cancellation alone. -/
def FiniteCancellativeMonoid : Prop :=
  ∀ (M : Type u) [Monoid M] [Finite M],
    ((∀ a x y : M, a * x = a * y → x = y) → (∀ a x y : M, x * a = y * a → x = y) →
      MonoidIsGroup M) ∧
    ((∀ a x y : M, a * x = a * y → x = y) → MonoidIsGroup M) ∧
    ((∀ a x y : M, x * a = y * a → x = y) → MonoidIsGroup M)

/-- The mirror image: a result for left cancellation in every finite monoid gives the whole theorem,
by reversing the multiplication. -/
theorem of_left
    (h : ∀ (M : Type u) [Monoid M] [Finite M],
      (∀ a x y : M, a * x = a * y → x = y) → MonoidIsGroup M) :
    FiniteCancellativeMonoid.{u} := by
  intro M _ _
  refine ⟨fun hl _ => h M hl, h M, fun hr a => ?_⟩
  have hop : ∀ a x y : Mᵐᵒᵖ, a * x = a * y → x = y := fun a x y hxy =>
    MulOpposite.unop_injective (hr a.unop x.unop y.unop (congrArg MulOpposite.unop hxy))
  have : Finite Mᵐᵒᵖ := Finite.of_equiv M MulOpposite.opEquiv
  obtain ⟨b, h1, h2⟩ := h Mᵐᵒᵖ hop (MulOpposite.op a)
  exact ⟨b.unop, congrArg MulOpposite.unop h2, congrArg MulOpposite.unop h1⟩

theorem left_by_translation (M : Type u) [Monoid M] [Finite M]
    (hl : ∀ a x y : M, a * x = a * y → x = y) : MonoidIsGroup M := by
  intro a
  have hinj : Function.Injective (fun x : M => a * x) := fun x y h => hl a x y h
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj 1
  have hb : a * b = 1 := hb
  refine ⟨b, hb, hl a _ _ ?_⟩
  calc a * (b * a) = (a * b) * a := (mul_assoc a b a).symm
    _ = 1 * a := by rw [hb]
    _ = a := one_mul a
    _ = a * 1 := (mul_one a).symm

/-- `grp.foundations.finite-cancellative-monoid.proof-injective-translation-is-onto`. Left translation
by `a` is injective, hence onto, so `ab = e`; then `a(ba) = ae` and cancellation gives `ba = e`. Right
cancellation is the same argument in the opposite monoid. -/
theorem monoid_injective_translation_is_onto : FiniteCancellativeMonoid.{u} :=
  of_left left_by_translation

theorem left_by_powers (M : Type u) [Monoid M] [Finite M]
    (hl : ∀ a x y : M, a * x = a * y → x = y) : MonoidIsGroup M := by
  intro a
  have := Fintype.ofFinite M
  -- the powers `a^1, …, a^(N+1)` cannot be distinct
  obtain ⟨p, q, hne, hpq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card M + 1) => a ^ (i.val + 1)) (by simp)
  have key : ∀ i j : ℕ, j < i → a ^ (i + 1) = a ^ (j + 1) → ∃ b : M, a * b = 1 ∧ b * a = 1 := by
    intro i j hji h
    have h1 : a ^ (i - j) = 1 := by
      apply hl (a ^ (j + 1))
      rw [← pow_add, mul_one, ← h]
      congr 1
      omega
    refine ⟨a ^ (i - j - 1), ?_, ?_⟩
    · rw [← pow_succ', Nat.sub_add_cancel (by omega), h1]
    · rw [← pow_succ, Nat.sub_add_cancel (by omega), h1]
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : p.val ≠ q.val) with h | h
  · exact key _ _ h hpq.symm
  · exact key _ _ h hpq

/-- `grp.foundations.finite-cancellative-monoid.proof-powers-repeat`. Two of the powers
`a, …, a^(N+1)` agree; cancelling the shorter one gives `a^k = e` with `k ≥ 1`, and `a^(k-1)` is the
inverse. Right cancellation is the same argument in the opposite monoid. -/
theorem monoid_powers_repeat : FiniteCancellativeMonoid.{u} :=
  of_left left_by_powers

/-- A nonempty finite semigroup with both cancellation laws has a two-sided identity `e`, and every
element has a two-sided inverse with respect to `e`. -/
def FiniteCancellativeSemigroup : Prop :=
  ∀ (S : Type u) [Semigroup S] [Finite S] [Nonempty S],
    (∀ a x y : S, a * x = a * y → x = y) → (∀ a x y : S, x * a = y * a → x = y) →
      ∃ e : S, (∀ b : S, e * b = b ∧ b * e = b) ∧ ∀ b : S, ∃ c : S, b * c = e ∧ c * b = e

/-- The cited theorem: a nonempty finite semigroup contains an idempotent. -/
theorem exists_idempotent (S : Type u) [Semigroup S] [Finite S] [Nonempty S] :
    ∃ e : S, e * e = e := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  exact exists_idempotent_of_compact_t2_of_continuous_mul_left
    fun _ => continuous_of_discreteTopology

/-- `pw b n` is the positive power `b^(n+1)` in a semigroup. -/
def pw {S : Type u} [Semigroup S] (b : S) : ℕ → S
  | 0 => b
  | n + 1 => pw b n * b

theorem pw_mul {S : Type u} [Semigroup S] (b : S) (m n : ℕ) :
    pw b m * pw b n = pw b (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pw b m * (pw b n * b) = pw b (m + n + 1) * b
    rw [← mul_assoc, ih]

/-- `grp.foundations.finite-cancellative-semigroup.proof-idempotent-power-is-identity`. An idempotent
is an identity by cancellation. The subsemigroup of positive powers of `b` contains an idempotent, so
some positive power of `b` is `e`, and the preceding power (or `b` itself) is the inverse. -/
theorem semigroup_idempotent_power_is_identity : FiniteCancellativeSemigroup.{u} := by
  intro S _ _ _ hl hr
  have hid : ∀ e : S, e * e = e → ∀ b : S, e * b = b ∧ b * e = b := fun e he b =>
    ⟨hl e _ _ (by rw [← mul_assoc, he]), hr e _ _ (by rw [mul_assoc, he])⟩
  obtain ⟨e, he⟩ := exists_idempotent S
  refine ⟨e, hid e he, fun b => ?_⟩
  -- the finite subsemigroup of positive powers of `b`
  let P : Subsemigroup S :=
    { carrier := Set.range (pw b)
      mul_mem' := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨m + n + 1, (pw_mul b m n).symm⟩ }
  have : Nonempty P := ⟨⟨b, 0, rfl⟩⟩
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := exists_idempotent P
  have hm : pw b m * pw b m = pw b m := congrArg Subtype.val hm
  have hme : pw b m = e := by rw [← (hid e he (pw b m)).1, (hid _ hm e).2]
  cases m with
  | zero =>
    have hb : b = e := hme
    exact ⟨b, by rw [hb, he], by rw [hb, he]⟩
  | succ m =>
    refine ⟨pw b m, ?_, hme⟩
    have h := pw_mul b 0 m
    rw [Nat.zero_add] at h
    exact h.trans hme

/-- `grp.foundations.finite-cancellative-semigroup.proof-translations-injective-hence-surjective`.
All translations are onto. A solution of `ae = a` is a right identity because every `b` is some `ya`;
it is a left identity by cancellation; and solutions of `ub = e`, `bv = e` coincide. -/
theorem semigroup_translations_surjective : FiniteCancellativeSemigroup.{u} := by
  intro S _ _ hne hl hr
  have hL : ∀ a : S, Function.Surjective (fun x : S => a * x) := fun a =>
    Finite.surjective_of_injective fun x y h => hl a x y h
  have hR : ∀ a : S, Function.Surjective (fun x : S => x * a) := fun a =>
    Finite.surjective_of_injective fun x y h => hr a x y h
  obtain ⟨a⟩ := hne
  obtain ⟨e, hae⟩ := hL a a
  have hae : a * e = a := hae
  have hright : ∀ b : S, b * e = b := by
    intro b
    obtain ⟨y, hy⟩ := hR a b
    have hy : y * a = b := hy
    rw [← hy, mul_assoc, hae]
  have hee : e * e = e := hright e
  have hleft : ∀ b : S, e * b = b := fun b => hl e _ _ (by rw [← mul_assoc, hee])
  refine ⟨e, fun b => ⟨hleft b, hright b⟩, fun b => ?_⟩
  obtain ⟨u, hu⟩ := hR b e
  obtain ⟨v, hv⟩ := hL b e
  have hu : u * b = e := hu
  have hv : b * v = e := hv
  have huv : u = v := by
    calc u = u * e := (hright u).symm
      _ = u * (b * v) := by rw [hv]
      _ = (u * b) * v := (mul_assoc u b v).symm
      _ = e * v := by rw [hu]
      _ = v := hleft v
  exact ⟨u, by rw [huv, hv], hu⟩

end Arche.Lessons.GroupProofs.Foundations.FiniteCancellation
