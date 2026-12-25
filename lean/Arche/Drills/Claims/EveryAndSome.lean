import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Certificates for the claims of `library/pages/logic.sentences.quantifiers.mathematics.yaml`.

`W x y` says that the key `x` opens the door `y`. Sets are types, and a statement about their
elements is a relation with values in `Prop`.
-/

set_option autoImplicit false

open Filter

universe u v

namespace Arche.Drills.Claims.EveryAndSome

/-- The claim `table`, one part for each row. The first row is stated for the integers and for the
natural numbers. In the row of the finite group the number of its elements serves for all; in the
next, one `x` serves for all exactly when `e` is the only element. For `0 < y < 1` no finite set of
exponents is enough either. -/
theorem table :
    (((∀ y : ℤ, ∃ x, y < x) ∧ ¬ ∃ x : ℤ, ∀ y, y < x) ∧
      ((∀ y : ℕ, ∃ x, y < x) ∧ ¬ ∃ x : ℕ, ∀ y, y < x)) ∧
    ((∀ y : ℕ, 2 ≤ y → ∃ p, p.Prime ∧ p ∣ y) ∧ ¬ ∃ p : ℕ, ∀ y, 2 ≤ y → p.Prime ∧ p ∣ y) ∧
    (∀ (G : Type u) [Group G] [Finite G], 1 ≤ Nat.card G ∧ ∀ y : G, y ^ Nat.card G = 1) ∧
    (∀ (G : Type u) [Group G], (∀ y : G, ∃ x, y * x = 1) ∧
      ((∃ x : G, ∀ y, y * x = 1) ↔ ∀ g : G, g = 1)) ∧
    ((∀ y : ℝ, 0 < y → y < 1 → ∃ n : ℕ, 1 ≤ n ∧ y ^ n < 1 / 2) ∧
      (¬ ∃ n : ℕ, 1 ≤ n ∧ ∀ y : ℝ, 0 < y → y < 1 → y ^ n < 1 / 2) ∧
      ¬ ∃ K : Finset ℕ, ∀ y : ℝ, 0 < y → y < 1 → ∃ n ∈ K, 1 ≤ n ∧ y ^ n < 1 / 2) ∧
    (∀ y : ℝ, 0 ≤ y → y ≤ 9 / 10 → y ^ 7 < 1 / 2) := by
  have finite : ¬ ∃ K : Finset ℕ, ∀ y : ℝ, 0 < y → y < 1 → ∃ n ∈ K, 1 ≤ n ∧ y ^ n < 1 / 2 := by
    rintro ⟨K, hK⟩
    have pos : (0 : ℝ) < K.sup id + 2 := by positivity
    have small : (1 : ℝ) / (2 * (K.sup id + 2)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ K.sup id := Nat.cast_nonneg _
      linarith
    have small' : (0 : ℝ) < 1 / (2 * (K.sup id + 2)) := by positivity
    obtain ⟨n, hn, -, h⟩ := hK (1 - 1 / (2 * (K.sup id + 2))) (by linarith) (by linarith)
    have le : n ≤ K.sup id := Finset.le_sup (f := id) hn
    have le' : (n : ℝ) ≤ K.sup id := by exact_mod_cast le
    have bern := one_add_mul_le_pow (a := -((1 : ℝ) / (2 * (K.sup id + 2)))) (by linarith) n
    rw [← sub_eq_add_neg] at bern
    have : (n : ℝ) * (1 / (2 * (K.sup id + 2))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  refine ⟨⟨⟨fun y => ⟨y + 1, by omega⟩, fun ⟨x, h⟩ => lt_irrefl _ (h x)⟩,
    ⟨fun y => ⟨y + 1, by omega⟩, fun ⟨x, h⟩ => lt_irrefl _ (h x)⟩⟩,
    ⟨fun y hy => Nat.exists_prime_and_dvd (by omega), ?_⟩, ?_, ?_, ⟨?_, ?_, finite⟩, ?_⟩
  · rintro ⟨p, h⟩
    have h2 := (Nat.prime_dvd_prime_iff_eq (h 2 le_rfl).1 Nat.prime_two).1 (h 2 le_rfl).2
    have h3 := (Nat.prime_dvd_prime_iff_eq (h 2 le_rfl).1 Nat.prime_three).1 (h 3 (by omega)).2
    omega
  · intro G _ _
    exact ⟨Nat.card_pos, fun y => pow_card_eq_one'⟩
  · intro G _
    refine ⟨fun y => ⟨y⁻¹, mul_inv_cancel y⟩, ?_, fun h => ⟨1, fun y => by rw [h y, one_mul]⟩⟩
    rintro ⟨x, h⟩ g
    have hx : x = 1 := by simpa using h 1
    simpa [hx] using h g
  · intro y h0 h1
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) h1
    refine ⟨n, ?_, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num at hn
    · exact h
  · rintro ⟨n, h1, h⟩
    exact finite ⟨{n}, fun y h0 hy => ⟨n, Finset.mem_singleton_self n, h1, h y h0 hy⟩⟩
  · intro y h0 h1
    calc y ^ 7 ≤ (9 / 10) ^ 7 := pow_le_pow_left₀ h0 h1 7
      _ < 1 / 2 := by norm_num

/-- The picture: the first key opens the doors 1 and 2, the second 2 and 3, the third 3 and 4.
Keys and doors are counted from 0 here. -/
def Opens (x : Fin 3) (y : Fin 4) : Prop := y.val = x.val ∨ y.val = x.val + 1

instance (x : Fin 3) (y : Fin 4) : Decidable (Opens x y) := inferInstanceAs (Decidable (_ ∨ _))

/-- The claim `picture`: every door has a key, no key opens all doors, the first and the third key
together open all, and no set of fewer than two keys does. Also what the solution of the pause says:
a map that names a right key for each door has three values exactly when it names the middle key for
the second or the third door. -/
theorem picture :
    (∀ y, ∃ x, Opens x y) ∧ (¬ ∃ x, ∀ y, Opens x y) ∧
    (∀ y, ∃ x ∈ ({0, 2} : Finset (Fin 3)), Opens x y) ∧
    IsLeast {m | ∃ K : Finset (Fin 3), (∀ y, ∃ x ∈ K, Opens x y) ∧ K.card = m} 2 ∧
    (∀ g : Fin 4 → Fin 3, (∀ y, Opens (g y) y) →
      ((Finset.univ.image g).card = 3 ↔ g 1 = 1 ∨ g 2 = 1)) := by
  refine ⟨by decide, by decide, by decide, ⟨⟨{0, 2}, by decide, by decide⟩, ?_⟩, by decide⟩
  rintro m ⟨K, hK, rfl⟩
  revert K
  decide

/-- The claim `bunch`: if finitely many keys are enough, and for any two keys there is one that opens
whatever at least one of them opens, then there is a master key. -/
theorem bunch {X : Type u} {Y : Type v} (W : X → Y → Prop) (K : Set X) (fin : K.Finite)
    (ne : K.Nonempty) (enough : ∀ y, ∃ x ∈ K, W x y)
    (join : ∀ x x', ∃ x'', ∀ y, W x y ∨ W x' y → W x'' y) : ∃ x, ∀ y, W x y := by
  have key : ∃ x, ∀ y, (∃ k ∈ K, W k y) → W x y := by
    clear enough
    induction K, fin using Set.Finite.induction_on with
    | empty => exact absurd ne Set.not_nonempty_empty
    | @insert a s _ _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, by simp⟩
      · obtain ⟨x, hx⟩ := ih hs
        obtain ⟨z, hz⟩ := join a x
        refine ⟨z, ?_⟩
        rintro y ⟨k, rfl | hk, h⟩
        · exact hz y (.inl h)
        · exact hz y (.inr (hx y ⟨k, hk, h⟩))
  obtain ⟨x, hx⟩ := key
  exact ⟨x, fun y => hx y (enough y)⟩

/-- The claim `multiply-out`: the map behind "for every `y` there is an `x`"; the constant map behind
"one `x` for all"; the number of maps and of constant maps; and, for the two keys `p`, `q` and the two
doors `1`, `2`, the two displayed sentences and the four terms. -/
theorem multiply_out :
    (∀ (X : Type u) (Y : Type v) (W : X → Y → Prop),
      ((∀ y, ∃ x, W x y) ↔ ∃ g : Y → X, ∀ y, W (g y) y) ∧
      (Nonempty Y → ((∃ x, ∀ y, W x y) ↔
        ∃ g : Y → X, (∃ x, ∀ y, g y = x) ∧ ∀ y, W (g y) y))) ∧
    (∀ (X : Type u) (Y : Type v) [Finite X] [Finite Y],
      Nat.card (Y → X) = Nat.card X ^ Nat.card Y ∧
      (1 ≤ Nat.card Y → Nat.card {g : Y → X // ∃ x, ∀ y, g y = x} = Nat.card X)) ∧
    (∀ W : Fin 2 → Fin 2 → Prop,
      let p₁ := W 0 0
      let p₂ := W 0 1
      let q₁ := W 1 0
      let q₂ := W 1 1
      ((∀ y, ∃ x, W x y) ↔ (p₁ ∨ q₁) ∧ (p₂ ∨ q₂)) ∧
      ((∃ x, ∀ y, W x y) ↔ (p₁ ∧ p₂) ∨ (q₁ ∧ q₂)) ∧
      ((p₁ ∨ q₁) ∧ (p₂ ∨ q₂) ↔ (p₁ ∧ p₂) ∨ (p₁ ∧ q₂) ∨ (q₁ ∧ p₂) ∨ (q₁ ∧ q₂))) := by
  refine ⟨fun X Y W => ⟨Classical.skolem, fun ⟨y₀⟩ => ⟨?_, ?_⟩⟩, fun X Y _ _ => ⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨x, h⟩
    exact ⟨fun _ => x, ⟨x, fun _ => rfl⟩, h⟩
  · rintro ⟨g, ⟨x, hx⟩, h⟩
    exact ⟨x, fun y => hx y ▸ h y⟩
  · exact Nat.card_fun
  · obtain ⟨⟨y₀⟩, -⟩ := Nat.card_pos_iff.1 h
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x : X => (⟨fun _ => x, x, fun _ => rfl⟩ : {g : Y → X // ∃ x, ∀ y, g y = x})) ⟨?_, ?_⟩)).symm
    · intro a b hab
      exact congrFun (congrArg Subtype.val hab) y₀
    · rintro ⟨g, x, hx⟩
      exact ⟨x, Subtype.ext (funext fun y => (hx y).symm)⟩
  · intro W
    simp only [Fin.forall_fin_two, Fin.exists_fin_two]
    tauto

/-- The claim `changes`: quantifiers of the same kind can be exchanged and speak of all pairs, or of
some pair; the case without doors; the case without doors and keys. -/
theorem changes (X : Type u) (Y : Type v) (W : X → Y → Prop) :
    (((∀ x, ∀ y, W x y) ↔ ∀ y, ∀ x, W x y) ∧ ((∀ x, ∀ y, W x y) ↔ ∀ z : X × Y, W z.1 z.2)) ∧
    (((∃ x, ∃ y, W x y) ↔ ∃ y, ∃ x, W x y) ∧ ((∃ x, ∃ y, W x y) ↔ ∃ z : X × Y, W z.1 z.2)) ∧
    (IsEmpty Y → (∀ y, ∃ x, W x y) ∧ ((∃ x, ∀ y, W x y) ↔ Nonempty X)) ∧
    (IsEmpty X → IsEmpty Y → (∀ y, ∃ x, W x y) ∧ ¬ ∃ x, ∀ y, W x y) :=
  ⟨⟨forall_comm, (Prod.forall (p := fun z => W z.1 z.2)).symm⟩,
    ⟨exists_comm, (Prod.exists (p := fun z => W z.1 z.2)).symm⟩,
    fun h => ⟨fun y => h.elim y, ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, fun y => h.elim y⟩⟩⟩,
    fun h k => ⟨fun y => k.elim y, fun ⟨x, _⟩ => h.elim x⟩⟩

/-- The claim `deny`: the laws of denial, and what it says that a sequence `a₁, a₂, …` of real numbers
is not bounded, and that it does not tend to `0`. That it does is the usual sentence with `ε`, and is Mathlib's notion. -/
theorem deny :
    (∀ (X : Type u) (A : X → Prop),
      ((¬ ∀ x, A x) ↔ ∃ x, ¬ A x) ∧ ((¬ ∃ x, A x) ↔ ∀ x, ¬ A x)) ∧
    (∀ (X : Type u) (Y : Type v) (W : X → Y → Prop),
      ((¬ ∀ y, ∃ x, W x y) ↔ ∃ y, ¬ ∃ x, W x y) ∧
      ((¬ ∀ y, ∃ x, W x y) ↔ ∃ y, ∀ x, ¬ W x y)) ∧
    (∀ a b : Prop, (¬ (a ∧ b) ↔ ¬ a ∨ ¬ b) ∧ (¬ (a ∨ b) ↔ ¬ a ∧ ¬ b)) ∧
    (∀ a : ℕ+ → ℝ, (¬ ∃ B, ∀ n, |a n| ≤ B) ↔ ∀ B, ∃ n, B < |a n|) ∧
    (∀ a : ℕ+ → ℝ,
      (Tendsto a atTop (nhds 0) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n| < ε) ∧
      (¬ Tendsto a atTop (nhds 0) ↔ ∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ |a n|)) := by
  refine ⟨fun X A => ⟨not_forall, not_exists⟩, fun X Y W => ⟨not_forall, by push Not; rfl⟩,
    fun a b => ⟨by tauto, by tauto⟩, fun a => by push Not; rfl, fun a => ?_⟩
  have h : Tendsto a atTop (nhds 0) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n| < ε := by
    simp [Metric.tendsto_atTop]
  refine ⟨h, ?_⟩
  rw [h]
  push Not
  rfl

/-- The claim `half-the-doors`. If `n ≥ 2` and for any two of `n` doors there is a key that opens
both, then some `m` keys with `2 m ≤ n + 1` open all doors. For `n ≥ 3` take the pairs of doors as
keys: for any two doors exactly one key opens both, no key opens three doors, and there is no master
key. -/
theorem half_the_doors :
    (∀ (X : Type u) (Y : Type v) [Finite Y] (W : X → Y → Prop), 2 ≤ Nat.card Y →
      (∀ y y', y ≠ y' → ∃ x, W x y ∧ W x y') →
      ∃ K : Finset X, 2 * K.card ≤ Nat.card Y + 1 ∧ ∀ y, ∃ x ∈ K, W x y) ∧
    (∀ n : ℕ, 3 ≤ n →
      let W : {P : Finset (Fin n) // P.card = 2} → Fin n → Prop := fun P y => y ∈ P.1
      (∀ y y', y ≠ y' → ∃! x, W x y ∧ W x y') ∧
      (∀ x a b c, a ≠ b → a ≠ c → b ≠ c → ¬ (W x a ∧ W x b ∧ W x c)) ∧
      ¬ ∃ x, ∀ y, W x y) := by
  classical
  constructor
  · intro X Y _ W two pair
    have : Fintype Y := Fintype.ofFinite Y
    have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.1 two
    have one : ∀ y, ∃ x, W x y := fun y => by
      obtain ⟨y', h⟩ := exists_ne y
      obtain ⟨x, hx⟩ := pair y y' h.symm
      exact ⟨x, hx.1⟩
    have key : ∀ (m : ℕ) (T : Finset Y), T.card = m →
        ∃ K : Finset X, 2 * K.card ≤ m + 1 ∧ ∀ y ∈ T, ∃ x ∈ K, W x y := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro T hT
        by_cases h1 : 1 < T.card
        · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
          have hb' : b ∈ T.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
          have hc : ((T.erase a).erase b).card = m - 2 := by
            rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
            omega
          obtain ⟨K, hK, cover⟩ := ih (m - 2) (by omega) _ hc
          obtain ⟨x, hxa, hxb⟩ := pair a b hab
          refine ⟨insert x K, ?_, fun y hy => ?_⟩
          · have := Finset.card_insert_le x K
            omega
          · by_cases hya : y = a
            · exact ⟨x, Finset.mem_insert_self _ _, hya ▸ hxa⟩
            by_cases hyb : y = b
            · exact ⟨x, Finset.mem_insert_self _ _, hyb ▸ hxb⟩
            obtain ⟨k, hk, h⟩ :=
              cover y (Finset.mem_erase.2 ⟨hyb, Finset.mem_erase.2 ⟨hya, hy⟩⟩)
            exact ⟨k, Finset.mem_insert_of_mem hk, h⟩
        · rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
          · exact ⟨∅, by simp, by simp⟩
          · obtain ⟨x, hx⟩ := one a
            have hm : T.card = 1 := le_antisymm (by omega) (Finset.card_pos.2 ⟨a, ha⟩)
            refine ⟨{x}, by simp; omega, fun y hy => ⟨x, Finset.mem_singleton_self x, ?_⟩⟩
            rwa [Finset.card_le_one.1 hm.le y hy a ha]
    obtain ⟨K, hK, cover⟩ := key _ Finset.univ rfl
    refine ⟨K, ?_, fun y => cover y (Finset.mem_univ y)⟩
    rwa [Nat.card_eq_fintype_card, ← Finset.card_univ]
  · intro n hn W
    have three : ∀ x a b c, a ≠ b → a ≠ c → b ≠ c → ¬ (W x a ∧ W x b ∧ W x c) := by
      rintro ⟨P, hP⟩ a b c hab hac hbc ⟨ha, hb, hc⟩
      have := Finset.two_lt_card.2 ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
      exact absurd hP this.ne'
    refine ⟨fun y y' h => ⟨⟨{y, y'}, Finset.card_pair h⟩, ⟨by simp [W], by simp [W]⟩, ?_⟩, three, ?_⟩
    · rintro ⟨P, hP⟩ ⟨h1, h2⟩
      refine Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact h1
        · exact Finset.mem_singleton.1 hz ▸ h2
      · rw [hP, Finset.card_pair h]
    · rintro ⟨x, h⟩
      exact three x ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
        ⟨h _, h _, h _⟩

end Arche.Drills.Claims.EveryAndSome
