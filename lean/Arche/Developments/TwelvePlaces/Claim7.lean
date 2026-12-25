import Arche.Lessons.Category.ProductExamples
import Mathlib.Dynamics.PeriodicPts.Lemmas

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim7

/-!
Certificate for the claim `m7` of `dev.cat.product-examples.slice.twelve-places`, stated in the answer to "A
thirteenth place". `s^[n] x` is `s` applied `n` times to `x`. In Lean `f ≫ g` is first `f`, then `g`.
-/

open CategoryTheory Function
open Arche.Lessons.Category.Universal (Product Coproduct)
open Arche.Lessons.Category.ProductExamples (pair_function by_cases_on_tag)

universe u v

/-- A set with a map to itself. -/
structure Stepping : Type (u + 1) where
  X : Type u
  step : X → X

/-- An arrow from `(X, s)` to `(Y, t)` is a map `f` with `f(s(x)) = t(f(x))`. Identities and composites are
those of maps. -/
instance : Category.{u} Stepping.{u} where
  Hom A B := {f : A.X → B.X // ∀ x, f (A.step x) = B.step (f x)}
  id _ := ⟨fun x => x, fun _ => rfl⟩
  comp f g := ⟨fun x => g.1 (f.1 x), fun x => (congrArg g.1 (f.2 x)).trans (g.2 _)⟩

/-- The pairs, with the step `(x, y) ↦ (s(x), t(y))`. -/
def both (A B : Stepping.{u}) : Stepping.{u} := ⟨A.X × B.X, Prod.map A.step B.step⟩

/-- The two sets side by side. Each part makes its own steps. -/
def beside (A B : Stepping.{u}) : Stepping.{u} := ⟨A.X ⊕ B.X, Sum.map A.step B.step⟩

/-- `(X, s)` is a circle of `n` points: `X` has `n` elements, and from every point one comes to every other
one in some number of steps. -/
def IsCircle {X : Type u} (s : X → X) (n : ℕ) : Prop :=
  Nat.card X = n ∧ ∀ x y, ∃ k, s^[k] x = y

/-- On a circle of `n ≥ 1` points one is back after `k` steps exactly if `n` divides `k`. -/
theorem back {X : Type u} {s : X → X} {n : ℕ} (h : IsCircle s n) (x : X) (k : ℕ) :
    s^[k] x = x ↔ n ∣ k := by
  -- Some number `m ≥ 1` of steps leads back to `x`. Let `p` be the smallest one.
  obtain ⟨j, hj⟩ := h.2 (s x) x
  have period : IsPeriodicPt s (j + 1) x := hj
  have hp : 0 < minimalPeriod s x := period.minimalPeriod_pos (Nat.succ_pos j)
  -- The first `p` points are different, and they are all points.
  have count : Bijective fun i : Fin (minimalPeriod s x) => s^[i.1] x := by
    refine ⟨fun a b e => Fin.ext (iterate_injOn_Iio_minimalPeriod a.2 b.2 e), fun y => ?_⟩
    obtain ⟨m, rfl⟩ := h.2 x y
    exact ⟨⟨m % minimalPeriod s x, Nat.mod_lt _ hp⟩, iterate_mod_minimalPeriod_eq⟩
  have size : minimalPeriod s x = n := by
    rw [← h.1, ← Nat.card_congr (Equiv.ofBijective _ count), Nat.card_fin]
  rw [← size]
  exact isPeriodicPt_iff_minimalPeriod_dvd

/-- Numbers of steps with the same remainder modulo `n` lead to the same point. -/
theorem same_remainder {X : Type u} {s : X → X} {n : ℕ} (h : IsCircle s n) (x : X) {j k : ℕ}
    (e : j ≡ k [MOD n]) : s^[j] x = s^[k] x := by
  have p : IsPeriodicPt s n x := (back h x n).mpr dvd_rfl
  rw [← p.iterate_mod_apply j, ← p.iterate_mod_apply k, show j % n = k % n from e]

/-- And only these do. -/
theorem remainder_of_same {X : Type u} {s : X → X} {n : ℕ} (h : IsCircle s n) (pos : 0 < n) (x : X)
    {j k : ℕ} (e : s^[j] x = s^[k] x) : j ≡ k [MOD n] := by
  -- After `(n - 1) j` more steps both are back at `x`.
  have total : (n - 1) * j + j = n * j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp [Nat.succ_mul]
  have one : n ∣ (n - 1) * j + j := total ▸ dvd_mul_right n j
  have two : s^[(n - 1) * j + k] x = x := by
    rw [iterate_add_apply, ← e, ← iterate_add_apply]
    exact (back h x _).mpr one
  exact Nat.ModEq.add_left_cancel' ((n - 1) * j)
    ((Nat.modEq_zero_iff_dvd.mpr one).trans (Nat.modEq_zero_iff_dvd.mpr ((back h x _).mp two)).symm)

/-- In the sum each part makes its own steps. -/
theorem steps_left {X : Type u} {Y : Type v} (s : X → X) (t : Y → Y) (k : ℕ) (x : X) :
    (Sum.map s t)^[k] (.inl x) = .inl (s^[k] x) :=
  ((Semiconj.iterate_right (f := Sum.inl) (ga := s) (gb := Sum.map s t) (fun _ => rfl) k) x).symm

theorem steps_right {X : Type u} {Y : Type v} (s : X → X) (t : Y → Y) (k : ℕ) (y : Y) :
    (Sum.map s t)^[k] (.inr y) = .inr (t^[k] y) :=
  ((Semiconj.iterate_right (f := Sum.inr) (ga := t) (gb := Sum.map s t) (fun _ => rfl) k) y).symm

/-- A pair is back exactly if both numbers of points divide the number of steps. -/
theorem pair_back {X : Type u} {Y : Type v} {s : X → X} {t : Y → Y} {m n : ℕ} (hs : IsCircle s m)
    (ht : IsCircle t n) (z : X × Y) (k : ℕ) :
    (Prod.map s t)^[k] z = z ↔ m ∣ k ∧ n ∣ k := by
  rw [Prod.map_iterate, ← back hs z.1, ← back ht z.2]
  exact Prod.ext_iff

/-- For circles of `m` and `n` points without a common divisor the pairs form one circle. -/
theorem one_circle {X : Type u} {Y : Type v} {s : X → X} {t : Y → Y} {m n : ℕ} (hs : IsCircle s m)
    (ht : IsCircle t n) (co : m.Coprime n) :
    IsCircle (Prod.map s t) (m * n) := by
  refine ⟨by rw [Nat.card_prod, hs.1, ht.1], fun z w => ?_⟩
  obtain ⟨a, ha⟩ := hs.2 z.1 w.1
  obtain ⟨b, hb⟩ := ht.2 z.2 w.2
  obtain ⟨k, ka, kb⟩ := Nat.chineseRemainder co a b
  refine ⟨k, ?_⟩
  rw [Prod.map_iterate]
  exact Prod.ext ((same_remainder hs _ ka).trans ha) ((same_remainder ht _ kb).trans hb)

theorem product (A B : Stepping.{u}) :
    Product (P := both A B) (⟨Prod.fst, fun _ => rfl⟩ : both A B ⟶ A) (⟨Prod.snd, fun _ => rfl⟩ : both A B ⟶ B) := by
  intro S a b
  obtain ⟨m, ⟨one, two⟩, only⟩ := pair_function a.1 b.1
  have step : ∀ x, m (S.step x) = (both A B).step (m x) := fun x => by
    have h₁ (x) : (m x).1 = a.1 x := congrFun one x
    have h₂ (x) : (m x).2 = b.1 x := congrFun two x
    refine Prod.ext ?_ ?_
    · exact (h₁ _).trans ((a.2 x).trans (congrArg A.step (h₁ x).symm))
    · exact (h₂ _).trans ((b.2 x).trans (congrArg B.step (h₂ x).symm))
  exact ⟨⟨m, step⟩, ⟨Subtype.ext one, Subtype.ext two⟩, fun n hn =>
    Subtype.ext (only n.1 ⟨congrArg Subtype.val hn.1, congrArg Subtype.val hn.2⟩)⟩

theorem sum (A B : Stepping.{u}) :
    Coproduct (P := beside A B) (⟨Sum.inl, fun _ => rfl⟩ : A ⟶ beside A B)
      (⟨Sum.inr, fun _ => rfl⟩ : B ⟶ beside A B) := by
  intro S a b
  obtain ⟨m, ⟨one, two⟩, only⟩ := by_cases_on_tag a.1 b.1
  have h₁ (x) : m (.inl x) = a.1 x := congrFun one x
  have h₂ (y) : m (.inr y) = b.1 y := congrFun two y
  have step : ∀ z, m ((beside A B).step z) = S.step (m z) := by
    rintro (x | y)
    · exact (h₁ _).trans ((a.2 x).trans (congrArg S.step (h₁ x).symm))
    · exact (h₂ _).trans ((b.2 y).trans (congrArg S.step (h₂ y).symm))
  exact ⟨⟨m, step⟩, ⟨Subtype.ext one, Subtype.ext two⟩, fun n hn =>
    Subtype.ext (only n.1 ⟨congrArg Subtype.val hn.1, congrArg Subtype.val hn.2⟩)⟩

/-- Claim `m7`. The pairs with the step `(x, y) ↦ (s(x), t(y))` are a product, and the two sets side by side
are a sum. For a circle of `2` and a circle of `3` points a pair is back after `k` steps exactly if `2` and
`3` divide `k`, and the pairs form one circle of `6` points. The sum has `5` points. From a point of one part
one comes to all points of this part and to no point of the other, so there are two circles. For two circles
of `2` points every pair is back after exactly `2` steps, and the `4` pairs form two circles: there are two
pairs `v`, `w` such that every pair is reached from exactly one of them. The last line shows that circles of
`2` and of `3` points exist. -/
theorem certificate :
    (∀ A B : Stepping.{u},
      Product (P := both A B) (⟨Prod.fst, fun _ => rfl⟩ : both A B ⟶ A)
        (⟨Prod.snd, fun _ => rfl⟩ : both A B ⟶ B) ∧
      Coproduct (P := beside A B) (⟨Sum.inl, fun _ => rfl⟩ : A ⟶ beside A B)
        (⟨Sum.inr, fun _ => rfl⟩ : B ⟶ beside A B)) ∧
    (∀ {X : Type u} {Y : Type v} {s : X → X} {t : Y → Y}, IsCircle s 2 → IsCircle t 3 →
      (∀ (z : X × Y) (k : ℕ), (Prod.map s t)^[k] z = z ↔ 2 ∣ k ∧ 3 ∣ k) ∧
      IsCircle (Prod.map s t) 6 ∧ Nat.card (X ⊕ Y) = 5 ∧
      (∀ x x' : X, ∃ k, (Sum.map s t)^[k] (.inl x) = .inl x') ∧
      (∀ y y' : Y, ∃ k, (Sum.map s t)^[k] (.inr y) = .inr y') ∧
      ∀ (x : X) (y : Y) (k : ℕ), (Sum.map s t)^[k] (.inl x) ≠ .inr y ∧ (Sum.map s t)^[k] (.inr y) ≠ .inl x) ∧
    (∀ {X : Type u} {Y : Type v} {s : X → X} {t : Y → Y}, IsCircle s 2 → IsCircle t 2 →
      Nat.card (X × Y) = 4 ∧ (∀ n, ¬ IsCircle (Prod.map s t) n) ∧
      (∀ z : X × Y, Prod.map s t z ≠ z ∧ Prod.map s t (Prod.map s t z) = z) ∧
      ∃ v w : X × Y, ∀ z, Xor (∃ k, (Prod.map s t)^[k] v = z) (∃ k, (Prod.map s t)^[k] w = z)) ∧
    IsCircle (fun x : Fin 2 => x + 1) 2 ∧ IsCircle (fun x : Fin 3 => x + 1) 3 := by
  refine ⟨fun A B => ⟨product A B, sum A B⟩, fun {X Y s t} hs ht => ⟨pair_back hs ht,
    one_circle hs ht (by decide), ?_, ?_, ?_, ?_⟩, fun {X Y s t} hs ht => ?_,
    ⟨by simp, fun x y => ?_⟩, ⟨by simp, fun x y => ?_⟩⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by rw [hs.1]; decide)
    have : Finite Y := Nat.finite_of_card_ne_zero (by rw [ht.1]; decide)
    rw [Nat.card_sum, hs.1, ht.1]
  · intro x x'
    obtain ⟨k, hk⟩ := hs.2 x x'
    exact ⟨k, by rw [steps_left, hk]⟩
  · intro y y'
    obtain ⟨k, hk⟩ := ht.2 y y'
    exact ⟨k, by rw [steps_right, hk]⟩
  · intro x y k
    rw [steps_left, steps_right]
    exact ⟨Sum.inl_ne_inr, Sum.inr_ne_inl⟩
  · have four : Nat.card (X × Y) = 4 := by rw [Nat.card_prod, hs.1, ht.1]
    have after := pair_back hs ht
    have twice (z : X × Y) : Prod.map s t z ≠ z ∧ Prod.map s t (Prod.map s t z) = z :=
      ⟨fun h => absurd ((after z 1).mp h).1 (by decide), (after z 2).mpr (by decide)⟩
    refine ⟨four, fun n h => ?_, twice, ?_⟩
    · obtain rfl : n = 4 := h.1.symm.trans four
      have : Finite (X × Y) := Nat.finite_of_card_ne_zero (by omega)
      obtain ⟨z⟩ : Nonempty (X × Y) := (Nat.card_pos_iff.mp (by omega)).1
      exact absurd ((back h z 2).mp (twice z).2) (by decide)
    · have : Finite (X × Y) := Nat.finite_of_card_ne_zero (by omega)
      obtain ⟨x, y⟩ : Nonempty (X × Y) := (Nat.card_pos_iff.mp (by omega)).1
      refine ⟨(x, y), (s x, y), fun z => ?_⟩
      obtain ⟨a, ha⟩ := hs.2 x z.1
      obtain ⟨b, hb⟩ := ht.2 y z.2
      -- `z` is `(sᵃ x, tᵇ y)`. It is reached from `(x, y)` exactly if `a` and `b` are both even or both odd.
      have first (k : ℕ) : (Prod.map s t)^[k] (x, y) = z ↔ k ≡ a [MOD 2] ∧ k ≡ b [MOD 2] := by
        rw [Prod.map_iterate, Prod.ext_iff, ← ha, ← hb]
        exact and_congr ⟨remainder_of_same hs (by decide) x, same_remainder hs x⟩
          ⟨remainder_of_same ht (by decide) y, same_remainder ht y⟩
      have second (k : ℕ) : (Prod.map s t)^[k] (s x, y) = z ↔ k + 1 ≡ a [MOD 2] ∧ k ≡ b [MOD 2] := by
        rw [Prod.map_iterate, Prod.ext_iff, ← ha, ← hb]
        exact and_congr ⟨remainder_of_same hs (by decide) x (j := k + 1), same_remainder hs x (j := k + 1)⟩
          ⟨remainder_of_same ht (by decide) y, same_remainder ht y⟩
      simp only [first, second, Nat.ModEq]
      by_cases e : a % 2 = b % 2
      · exact Or.inl ⟨⟨a, rfl, e⟩, fun ⟨k, h₁, h₂⟩ => by omega⟩
      · exact Or.inr ⟨⟨b, by omega, rfl⟩, fun ⟨k, h₁, h₂⟩ => by omega⟩
  · have all : ∀ x y : Fin 2, ∃ k < 2, (fun x : Fin 2 => x + 1)^[k] x = y := by decide
    exact (all x y).imp fun _ h => h.2
  · have all : ∀ x y : Fin 3, ∃ k < 3, (fun x : Fin 3 => x + 1)^[k] x = y := by decide
    exact (all x y).imp fun _ h => h.2

end Arche.Developments.TwelvePlaces.Claim7
