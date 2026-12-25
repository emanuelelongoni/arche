import Arche.Developments.WhichPermutations.Claim3
import Mathlib.FieldTheory.Minpoly.IsConjRoot

set_option autoImplicit false

namespace Arche.Developments.OneCoordinateEach.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.symmetry.tensor.one-coordinate-each`, stated in the
section "The same equation, with more coefficients".

A splitting field is any field `M` with `IsSplittingField ℚ M f`. An automorphism `σ` of `M` moves
the pair `(r, r')` to `(σ r, σ r')`. The orbit of a pair `p` is `orbit p`, and `orbit '' pairs R` is
the set of the orbits of all pairs of elements of `R`.
-/

open Polynomial IntermediateField Arche.Lessons.First
open Arche.Developments.WhichPermutations.Claim3 (root)

/-! ### The equation `X³ = 2` -/

/-- A number `w` with `w² + w + 1 = 0` does not lie in a field of degree 3 over `ℚ`. -/
theorem no_unity {s y : ℂ} (hs : s ^ 3 = 2) (hy : y ∈ ℚ⟮s⟯) : y ^ 2 + y + 1 ≠ 0 := by
  intro h
  obtain ⟨is, h3⟩ := W7Extensions.FalseFinite.finrank_root (F := ℂ) (n := 3) Nat.prime_two
    (by norm_num) (x := s) (by exact_mod_cast hs)
  have irr : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
    have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro q hq
    have h : q ^ 2 + q + 1 = 0 := by simpa using hq
    nlinarith [sq_nonneg (2 * q + 1)]
  have mon : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
  have rt : aeval y (X ^ 2 + X + 1 : ℚ[X]) = 0 := by simpa using h
  have h2 : Module.finrank ℚ ℚ⟮y⟯ = 2 := by
    rw [adjoin.finrank ⟨_, mon, rt⟩, ← minpoly.eq_of_irreducible_of_monic irr rt mon]
    compute_degree!
  have := finrank_dvd_of_le_right (adjoin_simple_le_iff.2 hy)
  rw [h2, h3] at this
  omega

/-- The second factor `X² + sX + s²` is irreducible: a root `y` in `ℚ(s)` would give the number
`y/s`. -/
theorem second_irreducible {s : ℂ} (hs : s ^ 3 = 2) (g : ℚ⟮s⟯) (hg : (g : ℂ) = s) :
    Irreducible (X ^ 2 + C g * X + C (g ^ 2) : ℚ⟮s⟯[X]) := by
  have hd : (X ^ 2 + C g * X + C (g ^ 2) : ℚ⟮s⟯[X]).natDegree = 2 := by compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
  intro y hy
  have h : y ^ 2 + g * y + g ^ 2 = 0 := by simpa using hy
  have h0 : g ≠ 0 := by
    rintro rfl
    rw [← hg] at hs
    norm_num at hs
  have h1 : (y / g) ^ 2 + y / g + 1 = 0 := by
    field_simp
    linear_combination h
  exact no_unity hs (y / g).2 (by exact_mod_cast congrArg Subtype.val h1)

/-- In the field `ℚ(∛2, ω)` an automorphism can send two different roots to any two different
roots. -/
theorem pair_concrete {x x' y y' : AllOrNone.Claim3.L} (hx : x ^ 3 = 2) (hx' : x' ^ 3 = 2)
    (hy : y ^ 3 = 2) (hy' : y' ^ 3 = 2) (h : x ≠ x') (h' : y ≠ y') :
    ∃ σ : AllOrNone.Claim3.L ≃ₐ[ℚ] AllOrNone.Claim3.L, σ x = y ∧ σ x' = y' := by
  classical
  let T := {x : AllOrNone.Claim3.L // x ^ 3 = 2}
  let a : T := ⟨x, hx⟩
  let a' : T := ⟨x', hx'⟩
  let b : T := ⟨y, hy⟩
  let b' : T := ⟨y', hy'⟩
  have ha : a ≠ a' := fun e => h (congrArg Subtype.val e)
  have hb : b ≠ b' := fun e => h' (congrArg Subtype.val e)
  obtain ⟨σ, hσ, -⟩ := WhichPermutations.Claim3.all_six
    ((Equiv.swap a b).trans (Equiv.swap (Equiv.swap a b a') b'))
  have h1 : Equiv.swap a b a' ≠ b := fun e =>
    ha ((Equiv.swap a b).injective (by rw [e, Equiv.swap_apply_left]))
  refine ⟨σ, (hσ a).trans ?_, (hσ a').trans ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm hb]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- The same in every splitting field of `X³ - 2`. -/
theorem pair {M : Type*} [Field M] [Algebra ℚ M] [IsSplittingField ℚ M (X ^ 3 - C 2 : ℚ[X])]
    {x x' y y' : M} (hx : x ^ 3 = 2) (hx' : x' ^ 3 = 2) (hy : y ^ 3 = 2) (hy' : y' ^ 3 = 2)
    (h : x ≠ x') (h' : y ≠ y') : ∃ σ : M ≃ₐ[ℚ] M, σ x = y ∧ σ x' = y' := by
  have hs : IsSplittingField ℚ AllOrNone.Claim3.L (X ^ 3 - C 2 : ℚ[X]) :=
    AllOrNone.Claim3.splitting
  let e : M ≃ₐ[ℚ] AllOrNone.Claim3.L :=
    (IsSplittingField.algEquiv M (X ^ 3 - C 2 : ℚ[X])).trans
      (IsSplittingField.algEquiv AllOrNone.Claim3.L (X ^ 3 - C 2 : ℚ[X])).symm
  have up {z : M} (hz : z ^ 3 = 2) : e z ^ 3 = 2 := by rw [← map_pow, hz, map_ofNat]
  obtain ⟨σ, h1, h2⟩ := pair_concrete (up hx) (up hx') (up hy) (up hy') (e.injective.ne h)
    (e.injective.ne h')
  exact ⟨(e.trans σ).trans e.symm, by simp [h1], by simp [h2]⟩

/-- There are three roots in every splitting field of `X³ - 2`. -/
theorem three {M : Type*} [Field M] [Algebra ℚ M] [IsSplittingField ℚ M (X ^ 3 - C 2 : ℚ[X])] :
    {x : M | x ^ 3 = 2}.ncard = 3 := by
  have hs : IsSplittingField ℚ AllOrNone.Claim3.L (X ^ 3 - C 2 : ℚ[X]) :=
    AllOrNone.Claim3.splitting
  let e : M ≃ₐ[ℚ] AllOrNone.Claim3.L :=
    (IsSplittingField.algEquiv M (X ^ 3 - C 2 : ℚ[X])).trans
      (IsSplittingField.algEquiv AllOrNone.Claim3.L (X ^ 3 - C 2 : ℚ[X])).symm
  have h : Nat.card {x : M // x ^ 3 = 2} = Nat.card {x : AllOrNone.Claim3.L // x ^ 3 = 2} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
      change x ^ 3 = 2 ↔ e x ^ 3 = 2
      rw [← map_pow, ← map_ofNat e 2, e.injective.eq_iff])
  exact h.trans ((Nat.card_congr WhichPermutations.Claim3.number).symm.trans
    ((Nat.card_eq_fintype_card).trans (Fintype.card_fin 3)))

/-! ### Orbits of pairs -/

/-- The orbit of the pair `p` of elements of `M` under the automorphisms of `M` over `ℚ`. -/
def orbit {M : Type*} [Field M] [Algebra ℚ M] (p : M × M) : Set (M × M) :=
  {q | ∃ σ : M ≃ₐ[ℚ] M, q = (σ p.1, σ p.2)}

/-- The pairs of elements of the set `R`. -/
def pairs {M : Type*} (R : Set M) : Set (M × M) := {p | p.1 ∈ R ∧ p.2 ∈ R}

theorem pairs_ncard {M : Type*} (R : Set M) : (pairs R).ncard = R.ncard * R.ncard :=
  Set.ncard_prod (s := R) (t := R)

/-- The two orbits for `X³ - 2`. -/
theorem two_orbits (M : Type*) [Field M] [Algebra ℚ M]
    [IsSplittingField ℚ M (X ^ 3 - C 2 : ℚ[X])] :
    orbit '' pairs {x : M | x ^ 3 = 2} =
      {{p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 = p.2},
        {p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 ≠ p.2}} ∧
    (orbit '' pairs {x : M | x ^ 3 = 2}).ncard = 2 := by
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard_iff_nontrivial_and_finite.1
    (by rw [three (M := M)]; norm_num : 1 < {x : M | x ^ 3 = 2}.ncard)).1
  have keep (σ : M ≃ₐ[ℚ] M) {z : M} (hz : z ^ 3 = 2) : σ z ^ 3 = 2 := by
    rw [← map_pow, hz, map_ofNat]
  have eq (p : M × M) (hp : p ∈ pairs {x : M | x ^ 3 = 2}) (h : p.1 = p.2) :
      orbit p = {p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 = p.2} := by
    obtain ⟨x, x'⟩ := p
    obtain rfl : x = x' := h
    ext ⟨y, y'⟩
    constructor
    · rintro ⟨σ, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨⟨keep σ hp.1, keep σ hp.1⟩, rfl⟩
    · rintro ⟨hy, h⟩
      obtain rfl : y = y' := h
      -- complete both roots by another one
      have other (z : M) : ∃ z' : M, z' ^ 3 = 2 ∧ z ≠ z' := by
        by_cases h : z = u
        · exact ⟨v, hv, h ▸ huv⟩
        · exact ⟨u, hu, h⟩
      obtain ⟨z, hz, hxz⟩ := other x
      obtain ⟨z', hz', hyz⟩ := other y
      obtain ⟨σ, h1, -⟩ := pair hp.1 hz hy.1 hz' hxz hyz
      exact ⟨σ, by rw [h1]⟩
  have ne (p : M × M) (hp : p ∈ pairs {x : M | x ^ 3 = 2}) (h : p.1 ≠ p.2) :
      orbit p = {p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 ≠ p.2} := by
    ext q
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨keep σ hp.1, keep σ hp.2⟩, σ.injective.ne h⟩
    · rintro ⟨hq, h'⟩
      obtain ⟨σ, h1, h2⟩ := pair hp.1 hp.2 hq.1 hq.2 h h'
      exact ⟨σ, by rw [h1, h2]⟩
  have all : orbit '' pairs {x : M | x ^ 3 = 2} =
      {{p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 = p.2},
        {p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 ≠ p.2}} := by
    ext O
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p.1 = p.2
      · exact Or.inl (eq p hp h)
      · exact Or.inr (ne p hp h)
    · rintro (rfl | rfl)
      · exact ⟨(u, u), ⟨hu, hu⟩, eq _ ⟨hu, hu⟩ rfl⟩
      · exact ⟨(u, v), ⟨hu, hv⟩, ne _ ⟨hu, hv⟩ huv⟩
  refine ⟨all, ?_⟩
  rw [all]
  refine Set.ncard_pair fun h => ?_
  have h1 : (u, u) ∈ {p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 = p.2} := ⟨⟨hu, hu⟩, rfl⟩
  rw [h] at h1
  exact h1.2 rfl

/-! ### The equation `X³ - 3X + 1 = 0` -/

/-- The three orbits for `X³ - 3X + 1`. The orbits are the sets of pairs with a fixed difference of
places in the list `a, a² - 2, -a - (a² - 2)`. -/
theorem three_orbits (M : Type*) [Field M] [Algebra ℚ M]
    [hM : IsSplittingField ℚ M (X ^ 3 - 3 * X + 1 : ℚ[X])] :
    (pairs {x : M | x ^ 3 - 3 * x + 1 = 0}).ncard = 9 ∧
    (orbit '' pairs {x : M | x ^ 3 - 3 * x + 1 = 0}).ncard = 3 ∧
    ∀ p ∈ pairs {x : M | x ^ 3 - 3 * x + 1 = 0}, (orbit p).ncard = 3 := by
  have hd : (X ^ 3 - 3 * X + 1 : ℚ[X]).natDegree = 3 := by
    rw [show (3 : ℚ[X]) = C 3 from rfl]; compute_degree!
  have mon : (X ^ 3 - 3 * X + 1 : ℚ[X]).Monic := by
    rw [show (3 : ℚ[X]) = C 3 from rfl]; monicity!
  have val (x : M) : aeval x (X ^ 3 - 3 * X + 1 : ℚ[X]) = x ^ 3 - 3 * x + 1 := by
    have : aeval x (3 : ℚ[X]) = 3 := map_ofNat _ 3
    simp [this]
  obtain ⟨a, ha⟩ : ∃ a : M, a ^ 3 - 3 * a + 1 = 0 := by
    obtain ⟨a, ha⟩ := hM.splits.exists_eval_eq_zero (by
      rw [degree_map, degree_eq_natDegree mon.ne_zero, hd]; decide)
    exact ⟨a, by rw [← val, aeval_def, ← eval_map]; exact ha⟩
  have inj := WhichPermutations.Claim3.root_injective ha
  have mem (x : M) : x ^ 3 - 3 * x + 1 = 0 ↔ ∃ i, root a i = x := by
    rw [WhichPermutations.Claim3.factors ha, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      sub_eq_zero, Fin.exists_fin_succ, Fin.exists_fin_two]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  have range : {x : M | x ^ 3 - 3 * x + 1 = 0} = Set.range (root a) := Set.ext mem
  -- each automorphism moves the list around in a circle
  have turn (σ : M ≃ₐ[ℚ] M) : ∃ k, ∀ i, σ (root a i) = root a (i + k) := by
    obtain ⟨k, hk⟩ := (mem (σ (root a 0))).1 (by
      have h := congrArg σ ((mem (root a 0)).2 ⟨0, rfl⟩)
      simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] using h)
    have step (i j : Fin 3) (h : σ (root a i) = root a j) :
        σ (root a (i + 1)) = root a (j + 1) := by
      rw [WhichPermutations.Claim3.next ha, WhichPermutations.Claim3.next ha, map_sub, map_pow, h,
        map_ofNat]
    have h1 := step 0 k hk.symm
    have h2 := step 1 (k + 1) h1
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · exact hk.symm.trans (congrArg _ (zero_add k).symm)
    · exact h1.trans (congrArg _ (add_comm k 1))
    · exact h2.trans (congrArg _ ((add_assoc k 1 1).trans (add_comm k 2)))
  -- and each turn occurs, because the polynomial is irreducible
  have exists_turn (k : Fin 3) : ∃ σ : M ≃ₐ[ℚ] M, ∀ i, σ (root a i) = root a (i + k) := by
    have : Normal ℚ M := Normal.of_isSplittingField (X ^ 3 - 3 * X + 1 : ℚ[X])
    have mp (i : Fin 3) : minpoly ℚ (root a i) = X ^ 3 - 3 * X + 1 :=
      (minpoly.eq_of_irreducible_of_monic WhichPermutations.Claim3.irreducible
        ((val _).trans ((mem _).2 ⟨i, rfl⟩)) mon).symm
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1
      (show IsConjRoot ℚ (root a k) (root a 0) from (mp k).trans (mp 0).symm)
    obtain ⟨j, hj⟩ := turn σ
    have : j = k := inj (by rw [← hσ, hj, zero_add])
    exact ⟨σ, this ▸ hj⟩
  let O (d : Fin 3) : Set (M × M) := Set.range fun k => (root a k, root a (k + d))
  have orb (i j : Fin 3) : orbit (root a i, root a j) = O (j - i) := by
    ext q
    constructor
    · rintro ⟨σ, rfl⟩
      obtain ⟨k, hk⟩ := turn σ
      exact ⟨i + k, by simp only [hk]; congr 2; abel⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_turn (k - i)
      exact ⟨σ, by simp only [hσ]; congr 2 <;> abel⟩
  have O_card (d : Fin 3) : (O d).ncard = 3 := by
    have h : Function.Injective fun k => (root a k, root a (k + d)) := fun _ _ h =>
      inj (congrArg Prod.fst h)
    change (Set.range fun k => (root a k, root a (k + d))).ncard = 3
    rw [← Set.image_univ, Set.ncard_image_of_injective _ h, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have O_inj : Function.Injective O := by
    intro d d' h
    have h1 : (root a 0, root a (0 + d)) ∈ O d' := h ▸ ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := h1
    have hk0 : k = 0 := inj (congrArg Prod.fst hk)
    have h2 : root a (k + d') = root a (0 + d) := congrArg Prod.snd hk
    rw [hk0, zero_add, zero_add] at h2
    exact (inj h2).symm
  have image : orbit '' pairs {x : M | x ^ 3 - 3 * x + 1 = 0} = Set.range O := by
    ext S
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      obtain ⟨i, rfl⟩ := (mem x).1 hx
      obtain ⟨j, rfl⟩ := (mem y).1 hy
      exact ⟨j - i, (orb i j).symm⟩
    · rintro ⟨d, rfl⟩
      exact ⟨(root a 0, root a d), ⟨(mem _).2 ⟨0, rfl⟩, (mem _).2 ⟨d, rfl⟩⟩,
        (orb 0 d).trans (by rw [sub_zero])⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [pairs_ncard, range, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [image, ← Set.image_univ, Set.ncard_image_of_injective _ O_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, rfl⟩ := (mem x).1 hx
    obtain ⟨j, rfl⟩ := (mem y).1 hy
    rw [orb, O_card]

/-- The claim `m3`. -/
theorem certificate :
    -- let `s` be any complex cube root of 2, and `g` the same number as an element of `ℚ(s)`
    (∀ s : ℂ, s ^ 3 = 2 → ∀ g : ℚ⟮s⟯, (g : ℂ) = s →
      (X ^ 3 - C 2 : ℚ⟮s⟯[X]) = (X - C g) * (X ^ 2 + C g * X + C (g ^ 2)) ∧
      Irreducible (X ^ 2 + C g * X + C (g ^ 2) : ℚ⟮s⟯[X])) ∧
    -- let `s` be a root of `X³ - 3X + 1` in any field that contains `ℚ`
    (∀ (E : Type*) [Field E] [Algebra ℚ E] (s : E), s ^ 3 - 3 * s + 1 = 0 →
      (∀ x : E, x ^ 3 - 3 * x + 1 = 0 ↔ x = s ∨ x = s ^ 2 - 2 ∨ x = -s - (s ^ 2 - 2)) ∧
      s ≠ s ^ 2 - 2 ∧ s ≠ -s - (s ^ 2 - 2) ∧ s ^ 2 - 2 ≠ -s - (s ^ 2 - 2)) ∧
    -- let `M` be any splitting field of `X³ - 2`: there are nine pairs and exactly two orbits, the
    -- pairs of equal roots and the pairs of different roots
    (∀ (M : Type*) [Field M] [Algebra ℚ M] [IsSplittingField ℚ M (X ^ 3 - C 2 : ℚ[X])],
      (pairs {x : M | x ^ 3 = 2}).ncard = 9 ∧
      orbit '' pairs {x : M | x ^ 3 = 2} =
        {{p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 = p.2},
          {p | p ∈ pairs {x : M | x ^ 3 = 2} ∧ p.1 ≠ p.2}} ∧
      (orbit '' pairs {x : M | x ^ 3 = 2}).ncard = 2) ∧
    -- let `M` be any splitting field of `X³ - 3X + 1`: there are nine pairs and exactly three
    -- orbits, each with three pairs
    ∀ (M : Type*) [Field M] [Algebra ℚ M] [IsSplittingField ℚ M (X ^ 3 - 3 * X + 1 : ℚ[X])],
      (pairs {x : M | x ^ 3 - 3 * x + 1 = 0}).ncard = 9 ∧
      (orbit '' pairs {x : M | x ^ 3 - 3 * x + 1 = 0}).ncard = 3 ∧
      ∀ p ∈ pairs {x : M | x ^ 3 - 3 * x + 1 = 0}, (orbit p).ncard = 3 := by
  refine ⟨fun s hs g hg => ⟨?_, second_irreducible hs g hg⟩, fun E _ _ s hs => ⟨fun x => ?_, ?_⟩,
    fun M _ _ _ => ⟨by rw [pairs_ncard, three], two_orbits M⟩, fun M _ _ _ => three_orbits M⟩
  · have h : (C g) ^ 3 = (C 2 : ℚ⟮s⟯[X]) := by
      rw [← C_pow]
      exact congrArg C (Subtype.ext (by rw [← hg] at hs; exact hs))
    rw [C_pow]
    linear_combination h
  · rw [WhichPermutations.Claim3.factors hs, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      sub_eq_zero]
  · have inj := WhichPermutations.Claim3.root_injective hs
    exact ⟨inj.ne (show (0 : Fin 3) ≠ 1 by decide), inj.ne (show (0 : Fin 3) ≠ 2 by decide),
      inj.ne (show (1 : Fin 3) ≠ 2 by decide)⟩

end Arche.Developments.OneCoordinateEach.Claim3
