import Arche.Developments.OneEqualsTwo.Claim1
import Arche.Developments.OneEqualsTwo.Claim2
import Arche.Developments.OneEqualsTwo.Claim3
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneEqualsTwo

/-!
Certificates for the drills of `library/drills/dev.alg.laws.rank.one-equals-two.yaml`.
-/

open Arche.Developments.OneEqualsTwo

universe u

/-! ### Count the homomorphisms -/

/-- Drill `dev.alg.laws.rank.one-equals-two/from-two-to-three`. `G` is any group that is free on `n`
different elements, in the sense of the question. If it has `64` homomorphisms to a group with two
elements, then `n = 6`, and it has `729` homomorphisms to each group with three elements. In general
there are `2 ^ n` and `3 ^ n`. Such a group exists. -/
theorem from_two_to_three :
    (∀ (n : ℕ) (G : Type u) [Group G] (i : Fin n → G), Function.Injective i → Claim1.FreeOn i →
      ∀ (C D : Type u) [Group C] [Group D], Nat.card C = 2 → Nat.card D = 3 →
        Nat.card (G →* C) = 2 ^ n ∧ Nat.card (G →* D) = 3 ^ n ∧
        (Nat.card (G →* C) = 64 → n = 6 ∧ Nat.card (G →* D) = 729)) ∧
    (2 ^ 6 = 64 ∧ 3 ^ 6 = 729) ∧
    ∃ (G : Type) (_ : Group G) (i : Fin 6 → G), Function.Injective i ∧ Claim1.FreeOn i ∧
      Nat.card (G →* Multiplicative (ZMod 2)) = 64 ∧
      Nat.card (G →* Multiplicative (ZMod 3)) = 729 := by
  refine ⟨fun n G _ i _ hi C D _ _ hC hD => ?_, by norm_num, FreeGroup (Fin 6), inferInstance,
    FreeGroup.of, FreeGroup.of_injective, Claim1.freeOn_words _, ?_, ?_⟩
  · have h2 := Claim1.card_homs hi C
    have h3 := Claim1.card_homs hi D
    rw [hC] at h2
    rw [hD] at h3
    refine ⟨h2, h3, fun h => ?_⟩
    have n6 : n = 6 := Nat.pow_right_injective le_rfl (h2.symm.trans h)
    exact ⟨n6, by rw [h3, n6]; norm_num⟩
  · rw [Claim1.card_homs (Claim1.freeOn_words _),
      show Nat.card (Multiplicative (ZMod 2)) = 2 from Nat.card_zmod 2]
    norm_num
  · rw [Claim1.card_homs (Claim1.freeOn_words _),
      show Nat.card (Multiplicative (ZMod 3)) = 3 from Nat.card_zmod 3]
    norm_num

/-- Drill `dev.alg.laws.rank.one-equals-two/is-there-a-finite-one`. Options 0, 2 and 3 contain a
finite algebra with at least two elements: the remainders modulo `2`, the set `{0, 1}` with the
smaller of two numbers, and the same set with the identity. Option 1 contains none, because the
multiples `v, 2v, 3v, …` of a vector `v ≠ 0` are all different. Option 4 contains none, because
`c * c = c` gives `c ≤ 1`. -/
theorem is_there_a_finite_one :
    ((∃ (A : Type) (_ : CommRing A), Finite A ∧ ∃ a b : A, a ≠ b) ∧
      (¬ ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module ℚ A), Finite A ∧ ∃ a b : A, a ≠ b) ∧
      (∃ (A : Type) (op : A → A → A), (∀ x y, op x y = op y x) ∧ (∀ x, op x x = x) ∧
        Finite A ∧ ∃ a b : A, a ≠ b) ∧
      (∃ (A : Type) (f : A → A), (∀ x, f (f x) = x) ∧ Finite A ∧ ∃ a b : A, a ≠ b) ∧
      ¬ ∃ (A : Type u) (m : A × A → A), Function.Bijective m ∧ Finite A ∧ ∃ a b : A, a ≠ b) ∧
    -- the examples of the explanation
    ((∀ x y : Fin 2, min x y = min y x) ∧ (∀ x : Fin 2, min x x = x) ∧
      ∀ x : Fin 2, id (id x) = x) ∧
    -- the reasons of the explanation
    (∀ (A : Type u) [AddCommGroup A] [Module ℚ A] (v : A), v ≠ 0 →
      Function.Injective fun n : ℕ => (n : ℚ) • v) ∧
    (∀ (A : Type u) [Finite A] (m : A × A → A), Function.Bijective m →
      Nat.card A * Nat.card A = Nat.card A) ∧
    ∀ c : ℕ, c * c = c → c ≤ 1 := by
  have multiples : ∀ (A : Type u) [AddCommGroup A] [Module ℚ A] (v : A), v ≠ 0 →
      Function.Injective fun n : ℕ => (n : ℚ) • v := by
    intro A _ _ v hv a b e
    exact Nat.cast_injective (smul_left_injective ℚ hv e)
  have square : ∀ (A : Type u) [Finite A] (m : A × A → A), Function.Bijective m →
      Nat.card A * Nat.card A = Nat.card A := by
    intro A _ m hm
    rw [← Nat.card_prod]
    exact Nat.card_congr (Equiv.ofBijective m hm)
  have small : ∀ c : ℕ, c * c = c → c ≤ 1 := by
    intro c hc
    by_contra! h
    nlinarith
  refine ⟨⟨⟨ZMod 2, inferInstance, inferInstance, 0, 1, by decide⟩, ?_,
    ⟨Fin 2, min, min_comm, min_self, inferInstance, 0, 1, by decide⟩,
    ⟨Fin 2, id, fun _ => rfl, inferInstance, 0, 1, by decide⟩, ?_⟩,
    ⟨min_comm, min_self, fun _ => rfl⟩, multiples, square, small⟩
  · rintro ⟨A, _, _, fin, a, b, hab⟩
    exact (Infinite.of_injective _ (multiples A (a - b) (sub_ne_zero.2 hab))).not_finite fin
  · rintro ⟨A, m, hm, fin, a, b, hab⟩
    have := Finite.card_le_one_iff_subsingleton.1 (small _ (square A m hm))
    exact hab (Subsingleton.elim a b)

/-! ### Packing and unpacking -/

/-- The packing `m(x, y) = 2^x (2y + 1) - 1` of the drill `another-way-to-pack`. -/
def pack (x y : ℕ) : ℕ := 2 ^ x * (2 * y + 1) - 1

theorem pack_add_one (x y : ℕ) : pack x y + 1 = 2 ^ x * (2 * y + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (by positivity) (by omega))

/-- Drill `dev.alg.laws.rank.one-equals-two/another-way-to-pack`. Each number `n ≥ 1` is in exactly one
way a power of `2` times an odd number `2y + 1`, so `m` is a bijection from the pairs to the numbers
`0, 1, 2, …`. The value `m(1, 4)` is `17`, and all `l`, `r` that unpack have `l(23) = 3` and
`r(23) = 1`, because `24 = 2^3 * 3` and so `23 = m(3, 1)`. Such `l`, `r` exist. -/
theorem another_way_to_pack :
    (∀ n : ℕ, 1 ≤ n → ∃! p : ℕ × ℕ, n = 2 ^ p.1 * (2 * p.2 + 1)) ∧
    (Function.Bijective fun p : ℕ × ℕ => pack p.1 p.2) ∧
    pack 1 4 = 17 ∧
    (∀ l r : ℕ → ℕ, (∀ x y, l (pack x y) = x) → (∀ x y, r (pack x y) = y) →
      l 23 = 3 ∧ r 23 = 1) ∧
    (∃ l r : ℕ → ℕ, (∀ x y, l (pack x y) = x) ∧ ∀ x y, r (pack x y) = y) ∧
    2 * 9 - 1 = 17 ∧ 23 + 1 = 24 ∧ 24 = 2 ^ 3 * 3 ∧ pack 3 1 = 23 := by
  have unique : ∀ n : ℕ, 1 ≤ n → ∃! p : ℕ × ℕ, n = 2 ^ p.1 * (2 * p.2 + 1) := by
    intro n hn
    obtain ⟨x, k, hk, e⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
    obtain ⟨y, rfl⟩ := hk
    refine ⟨(x, y), e, ?_⟩
    rintro ⟨x', y'⟩ e'
    simp only at e'
    rw [e] at e'
    have hx : x = x' := by
      have v : ∀ a b : ℕ, (2 ^ a * (2 * b + 1)).factorization 2 = a := by
        intro a b
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.prime_two.factorization_pow]
        simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * b + 1 by omega)]
      rw [← v x y, e', v]
    subst hx
    have := Nat.eq_of_mul_eq_mul_left (by positivity) e'
    rw [Prod.mk.injEq]
    exact ⟨rfl, by omega⟩
  have bij : Function.Bijective fun p : ℕ × ℕ => pack p.1 p.2 := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ e
      have e' : pack x y + 1 = pack x' y' + 1 := congrArg (· + 1) e
      exact (unique (pack x y + 1) (by omega)).unique (pack_add_one x y)
        (e'.trans (pack_add_one x' y'))
    · intro n
      obtain ⟨p, hp, -⟩ := unique (n + 1) (by omega)
      have := pack_add_one p.1 p.2
      exact ⟨p, by simp only; omega⟩
  obtain ⟨g, hg, -⟩ := Function.bijective_iff_has_inverse.1 bij
  exact ⟨unique, bij, rfl, fun l r hl hr => ⟨hl 3 1, hr 3 1⟩,
    ⟨fun z => (g z).1, fun z => (g z).2, fun x y => congrArg Prod.fst (hg (x, y)),
      fun x y => congrArg Prod.snd (hg (x, y))⟩, rfl, rfl, rfl, rfl⟩

section Parcels

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Shared
open Arche.Lessons.First.W2Laws.JonssonTarski

/-- Drill `dev.alg.laws.rank.one-equals-two/on-which-elements`. `JT` is the class of all algebras with
`m`, `l`, `r` and the three laws, and `F` is any algebra that is free in it on the one element `z`.
Then `F` is free on the lists of the options 1 and 4, and not on those of the options 0, 2 and 3. Also
the reasons in the explanation, for all algebras `A` of the class. -/
theorem on_which_elements (F : Alg.{0,0} sig) (z : F) (hF : IsFree JT F ![z]) :
    (¬ IsFree JT F ![l z] ∧ IsFree JT F ![l (l z), r (l z), r z] ∧ ¬ IsFree JT F ![z, l z] ∧
      ¬ IsFree JT F ![m z z] ∧ IsFree JT F ![m (r z) (l z)]) ∧
    ∀ A : Alg.{0,0} sig, JT A →
      -- the second list: the wanted values `a`, `b`, `c` are reached exactly if `z` goes to
      -- `m(m(a, b), c)`
      (∀ (f : Hom F A) (a b c : A),
        (f (l (l z)) = a ∧ f (r (l z)) = b ∧ f (r z) = c) ↔ f z = m (m a b) c) ∧
      -- the last list
      (∀ (f : Hom F A) (d : A), f (m (r z) (l z)) = d ↔ f z = m (r d) (l d)) ∧
      -- the value `a` of `l(z)` leaves the value of `r(z)` open
      (∀ a b : A, ∃ f : Hom F A, f (l z) = a ∧ f (r z) = b) ∧
      -- the value of `z` decides the value of `l(z)`
      (∀ f : Hom F A, f (l z) = l (f z)) ∧
      -- `u = m(z, z)` satisfies `l(u) = r(u)`, and so does its value; if `A` has two different
      -- elements, not every element of `A` does
      l (m z z) = r (m z z) ∧ (∀ f : Hom F A, l (f (m z z)) = r (f (m z z))) ∧
      ((∃ c d : A, c ≠ d) → ∃ d : A, l d ≠ r d) := by
  have twins : l (m z z) = r (m z z) := by
    obtain ⟨h1, h2, -⟩ := jt_iff.1 hF.1
    rw [h1, h2]
  have facts : ∀ A : Alg.{0,0} sig, JT A →
      (∀ (f : Hom F A) (a b c : A),
        (f (l (l z)) = a ∧ f (r (l z)) = b ∧ f (r z) = c) ↔ f z = m (m a b) c) ∧
      (∀ (f : Hom F A) (d : A), f (m (r z) (l z)) = d ↔ f z = m (r d) (l d)) ∧
      (∀ a b : A, ∃ f : Hom F A, f (l z) = a ∧ f (r z) = b) ∧
      (∀ f : Hom F A, f (l z) = l (f z)) ∧
      l (m z z) = r (m z z) ∧ (∀ f : Hom F A, l (f (m z z)) = r (f (m z z))) ∧
      ((∃ c d : A, c ≠ d) → ∃ d : A, l d ≠ r d) := by
    intro A hA
    obtain ⟨h1, h2, h3⟩ := jt_iff.1 hA
    refine ⟨fun f a b c => ?_, fun f d => ?_, fun a b => ?_, fun f => map_l f z, twins,
      fun f => by rw [← map_l, ← map_r, twins], ?_⟩
    · rw [Claim3.halves hF.1 hA, Claim3.halves hF.1 hA, and_assoc]
    · rw [Claim3.halves hF.1 hA, map_m]
      constructor
      · rintro rfl
        exact ⟨(h2 _ _).symm, (h1 _ _).symm⟩
      · rintro ⟨e1, e2⟩
        rw [e1, e2, h3]
    · obtain ⟨f, hf, -⟩ := hF.2 A hA fun _ => m a b
      exact ⟨f, (Claim3.halves hF.1 hA f z a b).1 (hf 0)⟩
    · rintro ⟨c, d, hcd⟩
      exact ⟨m c d, by rwa [h1, h2]⟩
  refine ⟨⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_, ?_⟩, facts⟩
  · -- two homomorphisms with the same value at `l(z)` and different values at `r(z)`
    obtain ⟨A, hA, c, d, hcd⟩ := Claim3.nontrivial
    obtain ⟨-, -, open_, -⟩ := facts A hA
    obtain ⟨f, f1, f2⟩ := open_ c c
    obtain ⟨g, g1, g2⟩ := open_ c d
    have e : f = g := (h.2 A hA fun _ => c).unique (Fin.forall_fin_one.2 f1)
      (Fin.forall_fin_one.2 g1)
    exact hcd (f2.symm.trans ((congrArg (fun k : Hom F A => k (r z)) e).trans g2))
  · refine Claim3.transfer hF _ fun A hA a' => ⟨fun _ => m (m (a' 0) (a' 1)) (a' 2), fun f => ?_⟩
    rw [Fin.forall_fin_one]
    refine Iff.trans ?_ ((facts A hA).1 f (a' 0) (a' 1) (a' 2))
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    rfl
  · -- `z` and `l(z)` would have to go to `a` and to something else than `l(a)`
    obtain ⟨A, hA, c, d, hcd⟩ := Claim3.nontrivial
    obtain ⟨h1, -, -⟩ := jt_iff.1 hA
    obtain ⟨f, hf, -⟩ := h.2 A hA ![m c c, d]
    have f0 : f z = m c c := hf 0
    have f1 : f (l z) = d := hf 1
    rw [map_l, f0, h1] at f1
    exact hcd f1
  · -- `m(z, z)` would have to go to `m(c, d)`
    obtain ⟨A, hA, two⟩ := Claim3.nontrivial
    obtain ⟨-, -, -, -, -, same, some_⟩ := facts A hA
    obtain ⟨d, hd⟩ := some_ two
    obtain ⟨f, hf, -⟩ := h.2 A hA fun _ => d
    have f0 : f (m z z) = d := hf 0
    exact hd (f0 ▸ same f)
  · refine Claim3.transfer hF _ fun A hA a' => ⟨fun _ => m (r (a' 0)) (l (a' 0)), fun f => ?_⟩
    rw [Fin.forall_fin_one, Fin.forall_fin_one]
    exact (facts A hA).2.1 f (a' 0)

end Parcels

end Arche.Drills.Items.OneEqualsTwo
