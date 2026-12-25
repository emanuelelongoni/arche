import Mathlib

/-!
Certificates for the essay `docs/proposals/narrative/pages/index.md`, one theorem for each entry of
`docs/proposals/narrative/mathematics/index.yaml`. The chairs are the points of a set `X` on which a
group `G` acts, and the elements that leave the guest of the chair `x` seated are `stabilizer G x`.
-/

namespace Arche.Developments.Levels.Index

open MulAction Equiv
open scoped Pointwise Nat

/-! ### Two steps that several passages use -/

/-- If whatever keeps the first guest seated moves nobody, the stabiliser is normal. -/
theorem normal_of_moves_nobody {G X : Type*} [Group G] [MulAction G X] {x : X}
    (h : ∀ g ∈ stabilizer G x, ∀ y : X, g • y = y) : (stabilizer G x).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [mem_stabilizer_iff, mul_smul, mul_smul, h n hn, smul_inv_smul]

/-- If only `e` moves nobody, different elements give different orders. -/
theorem injective_of_faithful {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ g : G, (∀ x : X, g • x = x) → g = 1) : Function.Injective (toPermHom G X) := by
  rw [injective_iff_map_eq_one]
  exact fun g hg => h g fun x => Perm.congr_fun hg x

/-- "Opening": a chair is a coset, and the number of chairs is the index. -/
theorem m1 {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X] (x : X) :
    (∀ y : X, ∃ g : G, g • x = y ∧ {k : G | k • x = y} = g • (stabilizer G x : Set G)) ∧
    (Finite X → (stabilizer G x).index ≠ 0 ∧ (stabilizer G x).index = Nat.card X) := by
  refine ⟨fun y => ?_, fun _ => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    refine ⟨g, rfl, ?_⟩
    ext k
    rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, mem_stabilizer_iff, smul_eq_mul,
      mul_smul, inv_smul_eq_iff]
    rfl
  · have e := index_stabilizer_of_transitive G x
    have : Nonempty X := ⟨x⟩
    exact ⟨e ▸ Nat.card_pos.ne', e⟩

/-- "Two chairs". The action need not even be transitive. -/
theorem m2 {G X : Type*} [Group G] [MulAction G X] (two : Nat.card X = 2) (x : X) :
    (stabilizer G x).Normal ∧ ∀ g : G, g ∈ stabilizer G x ↔ ∀ y : X, g • y = y := by
  have key : ∀ g ∈ stabilizer G x, ∀ y : X, g • y = y := by
    intro g hg y
    obtain ⟨z, _, only⟩ := (Nat.card_eq_two_iff' x).mp two
    by_cases hy : y = x
    · rw [hy]; exact hg
    · have moved : g • y ≠ x := fun e => hy (MulAction.injective g (e.trans hg.symm))
      exact (only _ moved).trans (only _ hy).symm
  exact ⟨normal_of_moves_nobody key, fun g => ⟨key g, fun h => h x⟩⟩

/-- "Too many elements": 36 elements at four chairs, and an infinite group at finitely many. -/
theorem m3 :
    (∀ (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X],
      Nat.card G = 36 → Nat.card X = 4 →
        (∃ g : G, g ≠ 1 ∧ ∀ x : X, g • x = x) ∧
        ∃ N : Subgroup G, (∀ g, g ∈ N ↔ ∀ x : X, g • x = x) ∧ N.Normal ∧ N ≠ ⊤ ∧ N ≠ ⊥) ∧
    ∀ (G X : Type*) [Group G] [MulAction G X] [Infinite G] [Finite X],
      ∃ g : G, g ≠ 1 ∧ ∀ x : X, g • x = x := by
  constructor
  · intro G X _ _ _ hG hX
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have ex : ∃ g : G, g ≠ 1 ∧ ∀ x : X, g • x = x := by
      by_contra no
      push Not at no
      have inj := injective_of_faithful (G := G) (X := X) fun g hg => by
        by_contra ne
        obtain ⟨x, hx⟩ := no g ne
        exact hx (hg x)
      have := Nat.card_le_card_of_injective _ inj
      rw [Nat.card_perm, hG, hX] at this
      exact absurd this (by decide)
    have mem : ∀ g, g ∈ (toPermHom G X).ker ↔ ∀ x : X, g • x = x := fun g => by
      rw [MonoidHom.mem_ker, Perm.ext_iff]; rfl
    refine ⟨ex, (toPermHom G X).ker, mem, inferInstance, fun top => ?_, fun bot => ?_⟩
    · have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      obtain ⟨g, hg⟩ := exists_smul_eq G x y
      exact hxy (((mem g).mp (top ▸ Subgroup.mem_top g) x).symm.trans hg)
    · obtain ⟨g, ne, hg⟩ := ex
      exact ne (Subgroup.mem_bot.mp (bot ▸ (mem g).mpr hg))
  · intro G X _ _ _ _
    by_contra no
    push Not at no
    have inj := injective_of_faithful (G := G) (X := X) fun g hg => by
      by_contra ne
      obtain ⟨x, hx⟩ := no g ne
      exact hx (hg x)
    exact not_finite_iff_infinite.mpr ‹Infinite G› (Finite.of_injective _ inj)

/-- The argument for a prime number of chairs. -/
theorem prime_chairs {G X : Type*} [Group G] [Finite G] [MulAction G X] {p : ℕ}
    (hp : p.Prime) (points : Nat.card X = p)
    (small : ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ Nat.card G) (x : X) :
    ∀ g ∈ stabilizer G x, ∀ y : X, g • y = y := by
  intro g hg y
  have : Finite X := Nat.finite_of_card_ne_zero (points ▸ hp.ne_zero)
  by_cases hy : y = x
  · rw [hy]; exact hg
  let H := stabilizer G x
  -- under `H` the guest of `y` reaches at most the other `p - 1` chairs
  have other : orbit H y ⊆ {x}ᶜ := by
    rintro _ ⟨h, rfl⟩ (e : (h : G) • y = x)
    exact hy (MulAction.injective (h : G) (e.trans h.2.symm))
  have few : (orbit H y).ncard < p := by
    have := Set.ncard_le_ncard other (Set.toFinite _)
    rw [Set.ncard_compl, Set.ncard_singleton, points] at this
    have := hp.pos
    omega
  -- and their number divides the order
  have dvd : (orbit H y).ncard ∣ Nat.card G := by
    rw [← index_stabilizer]
    exact (Subgroup.index_dvd_card _).trans (Subgroup.card_subgroup_dvd_card H)
  have one : (orbit H y).ncard = 1 := by
    by_contra ne
    have q := Nat.minFac_prime ne
    have pos : 0 < (orbit H y).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (nonempty_orbit y)
    exact small _ q ((Nat.minFac_le pos).trans_lt few) ((Nat.minFac_dvd _).trans dvd)
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp one
  have a : g • y ∈ orbit H y := ⟨⟨g, hg⟩, rfl⟩
  have b : y ∈ orbit H y := mem_orbit_self y
  rw [hz] at a b
  exact Eq.trans a b.symm

/-- "Who can change places": a prime number of chairs, no smaller prime dividing the order; and 45
elements at three chairs. (The proof does not use that the action is transitive.) -/
theorem m4 :
    (∀ (G X : Type*) [Group G] [Finite G] [MulAction G X] [IsPretransitive G X] (p : ℕ),
      p.Prime → Nat.card X = p → (∀ q : ℕ, q.Prime → q < p → ¬ q ∣ Nat.card G) →
        ∀ x : X, (∀ g ∈ stabilizer G x, ∀ y : X, g • y = y) ∧ (stabilizer G x).Normal) ∧
    ∀ (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X],
      Nat.card G = 45 → Nat.card X = 3 →
        ∀ x : X, (∀ g ∈ stabilizer G x, ∀ y : X, g • y = y) ∧ (stabilizer G x).Normal := by
  constructor
  · intro G X _ _ _ _ p hp points small x
    have h := prime_chairs hp points small x
    exact ⟨h, normal_of_moves_nobody h⟩
  · intro G X _ _ _ hG hX x
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h := prime_chairs Nat.prime_three hX (fun q hq lt => by
      have := hq.two_le
      have : q = 2 := by omega
      rw [this, hG]; decide) x
    exact ⟨h, normal_of_moves_nobody h⟩

/-- "Two tables": the integers at tables with four and six chairs, and tables whose numbers of chairs
have no common divisor. -/
theorem m5 :
    (Nat.card (ZMod 4 × ZMod 6) = 24 ∧
      {q : ZMod 4 × ZMod 6 | ∃ k : ℤ, q = (0 + (k : ZMod 4), 0 + (k : ZMod 6))}.ncard = 12) ∧
    ∀ (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
      [IsPretransitive G X] [IsPretransitive G Y],
      (Nat.card X).Coprime (Nat.card Y) → IsPretransitive G (X × Y) := by
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · have e : {q : ZMod 4 × ZMod 6 | ∃ k : ℤ, q = (0 + (k : ZMod 4), 0 + (k : ZMod 6))} =
        ((Finset.range 12).image fun k : ℕ => ((k : ZMod 4), (k : ZMod 6)) :
          Finset (ZMod 4 × ZMod 6)) := by
      ext q
      simp only [zero_add, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.coe_range,
        Set.mem_Iio]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨(k % 12).toNat, by omega, ?_⟩
        have c : (((k % 12).toNat : ℕ) : ℤ) = k % 12 := Int.toNat_of_nonneg (by omega)
        refine Prod.ext ?_ ?_
        · change (((k % 12).toNat : ℕ) : ZMod 4) = (k : ZMod 4)
          rw [← Int.cast_natCast, c, ZMod.intCast_eq_intCast_iff_dvd_sub]
          push_cast; omega
        · change (((k % 12).toNat : ℕ) : ZMod 6) = (k : ZMod 6)
          rw [← Int.cast_natCast, c, ZMod.intCast_eq_intCast_iff_dvd_sub]
          push_cast; omega
      · rintro ⟨k, _, rfl⟩
        exact ⟨k, by simp⟩
    rw [e, Set.ncard_coe_finset]
    decide
  · intro G X Y _ _ _ _ _ _ _ co
    refine ⟨fun a b => ?_⟩
    have ha : stabilizer G a ≤ stabilizer G a.1 := fun g hg => congrArg Prod.fst hg
    have hb : stabilizer G a ≤ stabilizer G a.2 := fun g hg => congrArg Prod.snd hg
    have da := Subgroup.index_dvd_of_le ha
    have db := Subgroup.index_dvd_of_le hb
    rw [index_stabilizer_of_transitive] at da db
    rw [index_stabilizer] at da db
    have all := Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr (nonempty_orbit a))
      (co.mul_dvd_of_dvd_of_dvd da db)
    rw [← Nat.card_prod, ← Set.ncard_univ] at all
    have eq := Set.eq_of_subset_of_ncard_le (Set.subset_univ (orbit G a)) all
    have : b ∈ orbit G a := eq ▸ Set.mem_univ b
    exact this

/-- "A part of the group": what one stabiliser in `S₃` does to the three chairs. -/
theorem m6 (x : Fin 3) :
    Nat.card (orbitRel.Quotient (stabilizer (Perm (Fin 3)) x) (Fin 3)) = 2 ∧
    orbit (stabilizer (Perm (Fin 3)) x) x = {x} ∧
    (orbit (stabilizer (Perm (Fin 3)) x) x).ncard = 1 ∧
    ∀ y, y ≠ x → orbit (stabilizer (Perm (Fin 3)) x) y = {x}ᶜ ∧
      (orbit (stabilizer (Perm (Fin 3)) x) y).ncard = 2 := by
  let H := stabilizer (Perm (Fin 3)) x
  have own : orbit H x = {x} := by
    ext z
    constructor
    · rintro ⟨h, rfl⟩; exact h.2
    · rintro rfl; exact mem_orbit_self _
  have rest : ∀ y, y ≠ x → orbit H y = {x}ᶜ := by
    intro y hy
    ext z
    constructor
    · rintro ⟨h, rfl⟩ (e : (h : Perm (Fin 3)) • y = x)
      exact hy (MulAction.injective (h : Perm (Fin 3)) (e.trans h.2.symm))
    · intro hz
      exact ⟨⟨swap y z, swap_apply_of_ne_of_ne hy.symm (Ne.symm hz)⟩, swap_apply_left y z⟩
  refine ⟨?_, own, by rw [own, Set.ncard_singleton], fun y hy => ⟨rest y hy, ?_⟩⟩
  · rw [Nat.card_eq_two_iff]
    obtain ⟨y, hy⟩ := exists_ne x
    refine ⟨Quotient.mk'' x, Quotient.mk'' y, fun e => ?_, ?_⟩
    · have : x ∈ orbit H y := Quotient.exact' e
      rw [rest y hy] at this
      exact this rfl
    · refine Set.eq_univ_of_forall fun o => ?_
      induction o using Quotient.inductionOn with
      | h z =>
        by_cases hz : z = x
        · left; rw [hz]
        · right
          refine Quotient.sound' (?_ : z ∈ orbit H y)
          rw [rest y hy]; exact hz
  · rw [rest y hy, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The cyclic group `ℤ/6` sends three guests round: `k` carries `i` to `i + k mod 3`. -/
instance round : MulAction (Multiplicative (ZMod 6)) (ZMod 3) where
  smul k i := i + ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) k.toAdd
  one_smul i := by
    change i + ZMod.castHom _ (ZMod 3) 0 = i
    rw [map_zero, add_zero]
  mul_smul a b i := by
    change i + ZMod.castHom _ (ZMod 3) (a.toAdd + b.toAdd) =
      i + ZMod.castHom _ (ZMod 3) b.toAdd + ZMod.castHom _ (ZMod 3) a.toAdd
    rw [map_add]; ring

/-- "What the number does not say": two groups of six elements, each at three chairs. -/
theorem m7 :
    (Nat.card (Perm (Fin 3)) = 6 ∧ Nat.card (Fin 3) = 3 ∧ IsPretransitive (Perm (Fin 3)) (Fin 3) ∧
      ∀ x : Fin 3, ¬ (stabilizer (Perm (Fin 3)) x).Normal) ∧
    (Nat.card (Multiplicative (ZMod 6)) = 6 ∧ IsCyclic (Multiplicative (ZMod 6)) ∧
      Nat.card (ZMod 3) = 3 ∧
      (∀ (k : ZMod 6) (i : ZMod 3), Multiplicative.ofAdd k • i = i + (k.val : ZMod 3)) ∧
      IsPretransitive (Multiplicative (ZMod 6)) (ZMod 3) ∧
      ∀ x : ZMod 3, (stabilizer (Multiplicative (ZMod 6)) x).Normal) := by
  refine ⟨⟨by rw [Nat.card_perm]; simp [Nat.factorial], by simp, inferInstance, fun x h => ?_⟩,
    by simp, inferInstance, by simp, ?_, ⟨?_⟩, fun x => inferInstance⟩
  · have all : ∀ n : Perm (Fin 3), n x = x → ∀ g : Perm (Fin 3), (g * n * g⁻¹) x = x :=
      fun n hn g => h.conj_mem n hn g
    clear h
    revert x
    decide
  · change ∀ (k : ZMod 6) (i : ZMod 3),
      i + ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) k = i + (k.val : ZMod 3)
    decide
  · change ∀ x y : ZMod 3, ∃ k : ZMod 6, x + ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) k = y
    decide

/-- "Around it", the last sentence: at a table where a simple group moves anybody, there is room for
all its elements. -/
theorem m8 {G X : Type*} [Group G] [IsSimpleGroup G] [MulAction G X] [Finite X]
    (moves : ∃ (g : G) (x : X), g • x ≠ x) : Finite G ∧ Nat.card G ≤ (Nat.card X)! := by
  have bot : (toPermHom G X).ker = ⊥ := by
    refine ((inferInstance : (toPermHom G X).ker.Normal).eq_bot_or_eq_top).resolve_right fun top => ?_
    obtain ⟨g, x, h⟩ := moves
    have : g ∈ (toPermHom G X).ker := top ▸ Subgroup.mem_top g
    exact h (Perm.congr_fun this x)
  have inj := (MonoidHom.ker_eq_bot_iff _).mp bot
  exact ⟨Finite.of_injective _ inj, Nat.card_perm (α := X) ▸ Nat.card_le_card_of_injective _ inj⟩

end Arche.Developments.Levels.Index
