import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim02
import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim03
import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check03
import Arche.Drills.Items.ConjugateAndCounted
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-! Certificates for the fixed drills of `dev.grp.sylow.flags.what-each-one-belongs-to`. `GL (Fin n) (ZMod p)`
is the group of the invertible matrices with `n` rows and columns and entries modulo `p`. A subspace `L` is
carried by the matrix `g` to `L.map (mulVecLin g.1)`, and `finrank` is the dimension. `ofOrder G n` is the set of
the subgroups of `G` with `n` elements, and `P.map (MulAut.conj g)` is `gPg⁻¹`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhatItBelongsTo

open Subgroup Equiv MulAction Matrix Module
open scoped Pointwise
open Arche.Drills.Items.BackInside (ofOrder of_order_prime count_prime order_of_powers mem_norm)
open Arche.Drills.Items.ConjugateAndCounted (elements_of_order prime_left)
open Arche.Developments.SylowFlagsWhatEachOneBelongsTo
open Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim02 (Line slides sylow sylow_lines card_slides
  card_line le_of_slides_eq card_GL_two)
open Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04 (U card_U index_U)
open Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check03 (upper upper_mem card_GL_three)

/-! ### Slides of the plane -/

/-- The prime `p` divides the number of invertible matrices with two rows and columns only once. -/
theorem once (p : ℕ) [hp : Fact p.Prime] : (Nat.card (GL (Fin 2) (ZMod p))).factorization p = 1 := by
  have hn : Nonempty (Line p) := (Nat.card_pos_iff.mp (by rw [card_line]; omega)).1
  obtain ⟨L⟩ := hn
  have h := (sylow L).card_eq_multiplicity
  have c : Nat.card (sylow L) = p := card_slides L.1 L.2
  rw [c] at h
  exact Nat.pow_right_injective hp.out.two_le (h.symm.trans (pow_one p).symm)

/-- Two different subgroups of prime order have only `e` in common. -/
theorem meet {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] (S T : Subgroup G) (hS : S ∈ ofOrder G p)
    (hT : T ∈ ofOrder G p) (ne : S ≠ T) : S ⊓ T = ⊥ := by
  have hS : Nat.card S = p := hS
  have hT : Nat.card T = p := hT
  have : Finite S := Nat.finite_of_card_ne_zero (by rw [hS]; exact hp.out.ne_zero)
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hT]; exact hp.out.ne_zero)
  have d := card_dvd_of_le (inf_le_left : S ⊓ T ≤ S)
  rw [hS] at d
  rcases (Nat.dvd_prime hp.out).1 d with h | h
  · exact card_eq_one.1 h
  · exact (ne ((eq_of_le_of_card_ge inf_le_left (by rw [h, hS])).symm.trans
      (eq_of_le_of_card_ge inf_le_right (by rw [h, hT])))).elim

/-- The facts of the explanation, for every prime `p`: there are `p + 1` lines through `0`; the subgroups of
order `p` are the groups of slides, one for each line, and different ones for different lines; two of them
share only the identity; there are `p + 1` subgroups and `(p + 1)(p - 1)` elements of order `p`. -/
theorem slides_count (p : ℕ) [Fact p.Prime] :
    Nat.card (Line p) = p + 1 ∧
    (∀ T : Subgroup (GL (Fin 2) (ZMod p)), Nat.card T = p ↔ ∃ L : Line p, T = slides L.1) ∧
    (∀ L K : Line p, slides L.1 = slides K.1 → L = K) ∧
    (∀ S ∈ ofOrder (GL (Fin 2) (ZMod p)) p, ∀ T ∈ ofOrder (GL (Fin 2) (ZMod p)) p, S ≠ T → S ⊓ T = ⊥) ∧
    (ofOrder (GL (Fin 2) (ZMod p)) p).ncard = p + 1 ∧
    {g : GL (Fin 2) (ZMod p) | orderOf g = p}.ncard = (p + 1) * (p - 1) := by
  have c : (ofOrder (GL (Fin 2) (ZMod p)) p).ncard = p + 1 := (prime_left (once p)).1.trans sylow_lines.2.1
  refine ⟨card_line, fun T => (of_order_prime (once p) T).trans ⟨?_, ?_⟩, fun L K h => ?_, fun S hS T hT =>
    meet S T hS hT, c, (elements_of_order p).trans (by rw [c])⟩
  · rintro ⟨S, rfl⟩
    obtain ⟨L, hL, -⟩ := sylow_lines.1 S
    exact ⟨L, congrArg Sylow.toSubgroup hL⟩
  · rintro ⟨L, rfl⟩
    exact ⟨sylow L, rfl⟩
  · exact Subtype.ext (le_antisymm (le_of_slides_eq K.1 L.1 K.2 h.symm) (le_of_slides_eq L.1 K.1 L.2 h))

/-- Drill `dev.grp.sylow.flags.what-each-one-belongs-to/count-the-slides`. The numbers are `24`, `8`, `48` and
`3`. The explanation is proved for every prime `p`: see `slides_count`. The slides along `L` are the invertible
matrices that fix every vector of `L` and move every vector by a vector of `L`. -/
theorem count_the_slides :
    ({g : GL (Fin 2) (ZMod 5) | orderOf g = 5}.ncard = 24 ∧ (ofOrder (GL (Fin 2) (ZMod 7)) 7).ncard = 8 ∧
      {g : GL (Fin 2) (ZMod 7) | orderOf g = 7}.ncard = 48 ∧ (ofOrder (GL (Fin 2) (ZMod 2)) 2).ncard = 3) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Line p) = p + 1 ∧
      (∀ T : Subgroup (GL (Fin 2) (ZMod p)), Nat.card T = p ↔ ∃ L : Line p, T = slides L.1) ∧
      (∀ L K : Line p, slides L.1 = slides K.1 → L = K) ∧
      (∀ S ∈ ofOrder (GL (Fin 2) (ZMod p)) p, ∀ T ∈ ofOrder (GL (Fin 2) (ZMod p)) p, S ≠ T → S ⊓ T = ⊥) ∧
      (ofOrder (GL (Fin 2) (ZMod p)) p).ncard = p + 1 ∧
      {g : GL (Fin 2) (ZMod p) | orderOf g = p}.ncard = (p + 1) * (p - 1) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ⟨⟨(slides_count 5).2.2.2.2.2, (slides_count 7).2.2.2.2.1, (slides_count 7).2.2.2.2.2,
    (slides_count 2).2.2.2.2.1⟩, fun p _ => slides_count p⟩

/-! ### Things and their subgroups -/

/-- The directions in which one can go round a triangle with the corners `0, 1, 2`: a direction names for each
corner the next one, which is a different corner. -/
abbrev Direction := {d : Perm (Fin 3) // ∀ i, d i ≠ i}

/-- A permutation `g` of the corners carries a direction to a direction: if `j` comes after `i`, then `g j`
comes after `g i`. -/
instance : MulAction (Perm (Fin 3)) Direction where
  smul g d := ⟨g * d.1 * g⁻¹, fun i h => d.2 (g⁻¹ i) (by
    rw [Perm.mul_apply, Perm.mul_apply] at h
    exact (Perm.eq_inv_iff_eq.2 h))⟩
  one_smul d := Subtype.ext (by change 1 * d.1 * 1⁻¹ = d.1; group)
  mul_smul g h d := Subtype.ext (by change g * h * d.1 * (g * h)⁻¹ = g * (h * d.1 * h⁻¹) * g⁻¹; group)

/-- The three rotations are the only subgroup of order `3` among the permutations of three things. -/
theorem rotations : ofOrder (Perm (Fin 3)) 3 = {zpowers c[0, 1, 2]} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c : Nat.card (zpowers (c[0, 1, 2] : Perm (Fin 3))) = 3 := order_of_powers (by decide) (by decide)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨c, fun T hT => ?_⟩
  have hT : Nat.card T = 3 := hT
  refine eq_of_le_of_card_ge (fun x hx => ?_) (by rw [c, hT])
  have o : x ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.1 ((T.orderOf_dvd_natCard hx).trans hT.dvd)
  have k : ∃ k : Fin 3, c[0, 1, 2] ^ k.1 = x := by clear hx; revert x; decide
  obtain ⟨k, rfl⟩ := k
  exact pow_mem (mem_zpowers _) _

/-- In general: if the group carries any member of a nonempty set to any other, and the subgroups go along,
every Sylow subgroup is some `P x`; there are at most as many as members, and as many exactly if different
members have different subgroups. The order of a normaliser is the order of the group, divided by the number
of Sylow subgroups. -/
theorem things {G X : Type*} [Group G] [Finite G] [MulAction G X] [IsPretransitive G X] [Nonempty X] {p : ℕ}
    [Fact p.Prime] (P : X → Sylow p G) (h : ∀ (g : G) (x : X), g • P x = P (g • x)) :
    (∀ S : Sylow p G, ∃ x, S = P x) ∧ Nat.card (Sylow p G) ≤ Nat.card X ∧
    (Nat.card (Sylow p G) = Nat.card X ↔ Function.Injective P) ∧
    ∀ S : Sylow p G, Nat.card (normalizer (S : Set G)) * Nat.card (Sylow p G) = Nat.card G := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Finite X := Finite.of_surjective (fun g : G => g • x) (exists_smul_eq G x)
  have s : Function.Surjective P := fun S => by
    obtain ⟨g, hg⟩ := exists_smul_eq G (P x) S
    exact ⟨g • x, (h g x).symm.trans hg⟩
  refine ⟨fun S => (s S).imp fun _ => Eq.symm, Nat.card_le_card_of_surjective P s, ⟨fun e => ?_, fun i =>
    (Nat.card_congr (Equiv.ofBijective P ⟨i, s⟩)).symm⟩, fun S => ?_⟩
  · exact ((Nat.bijective_iff_surjective_and_card P).2 ⟨s, e.symm⟩).1
  · rw [S.card_eq_index_normalizer]
    exact card_mul_index _

/-- Drill `dev.grp.sylow.flags.what-each-one-belongs-to/two-things-one-group`. The answer is no. The example of
the explanation: the six permutations of the corners act on the two directions round a triangle, each can be
carried to the other, to both belongs the subgroup of the three rotations, and it is the only one of order `3`.
In general every Sylow `p`-subgroup is some `P x`, so there are at most as many as members of a nonempty `X`. -/
theorem two_things_one_group :
    (¬ ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [IsPretransitive G X] [Nonempty X] (p : ℕ)
      [Fact p.Prime] (P : X → Sylow p G), (∀ (g : G) (x : X), g • P x = P (g • x)) →
        Nat.card (Sylow p G) = Nat.card X) ∧
    (Nat.card Direction = 2 ∧ IsPretransitive (Perm (Fin 3)) Direction ∧
      ofOrder (Perm (Fin 3)) 3 = {zpowers c[0, 1, 2]} ∧ Nat.card (Sylow 3 (Perm (Fin 3))) = 1 ∧
      ∃ P : Direction → Sylow 3 (Perm (Fin 3)), (∀ (g : Perm (Fin 3)) (d : Direction), g • P d = P (g • d)) ∧
        ∀ d, (P d : Subgroup (Perm (Fin 3))) = zpowers c[0, 1, 2]) ∧
    ∀ (G X : Type*) [Group G] [Finite G] [MulAction G X] [IsPretransitive G X] [Nonempty X] (p : ℕ)
      [Fact p.Prime] (P : X → Sylow p G), (∀ (g : G) (x : X), g • P x = P (g • x)) →
        (∀ S : Sylow p G, ∃ x, S = P x) ∧ Nat.card (Sylow p G) ≤ Nat.card X ∧
        (Nat.card (Sylow p G) = Nat.card X ↔ Function.Injective P) ∧
        ∀ S : Sylow p G, Nat.card (normalizer (S : Set G)) * Nat.card (Sylow p G) = Nat.card G := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have f : (Nat.card (Perm (Fin 3))).factorization 3 = 1 := by
    rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 3 ^ 1 * 2 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have one : Nat.card (Sylow 3 (Perm (Fin 3))) = 1 := by
    rw [← (prime_left f).1, rotations, Set.ncard_singleton]
  have two : Nat.card Direction = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have tr : IsPretransitive (Perm (Fin 3)) Direction := ⟨by
    have : ∀ x y : Direction, ∃ g : Perm (Fin 3), g * x.1 * g⁻¹ = y.1 := by decide
    exact fun x y => (this x y).imp fun g hg => Subtype.ext hg⟩
  have sub : Subsingleton (Sylow 3 (Perm (Fin 3))) := (Nat.card_eq_one_iff_unique.1 one).1
  obtain ⟨S⟩ : Nonempty (Sylow 3 (Perm (Fin 3))) := inferInstance
  have hS : (S : Subgroup (Perm (Fin 3))) = zpowers c[0, 1, 2] := by
    have := (of_order_prime f S.toSubgroup).2 ⟨S, rfl⟩
    rwa [rotations] at this
  have ne : Nonempty Direction := (Nat.card_pos_iff.1 (by rw [two]; norm_num)).1
  refine ⟨fun h => ?_, ⟨two, tr, rotations, one, fun _ => S, fun _ _ => Subsingleton.elim _ _, fun _ => hS⟩,
    fun G X _ _ _ _ _ p _ P h => things P h⟩
  have := h (Perm (Fin 3)) Direction 3 (fun _ => S) fun _ _ => Subsingleton.elim _ _
  rw [one, two] at this
  omega

/-! ### Lines, planes, flags -/

/-- The number of vectors of `W` outside a smaller subspace `U`, over the field with two elements. -/
theorem outside {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (U W : Submodule (ZMod 2) V)
    (h : U ≤ W) : {v : V | v ∈ W ∧ v ∉ U}.ncard = 2 ^ finrank (ZMod 2) W - 2 ^ finrank (ZMod 2) U := by
  have c : ∀ E : Submodule (ZMod 2) V, (E : Set V).ncard = 2 ^ finrank (ZMod 2) E := fun E => by
    rw [← Nat.card_coe_set_eq]
    exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E)).trans (by rw [Nat.card_zmod])
  rw [← c W, ← c U]
  exact Set.ncard_sdiff h

/-- One step of the choice: the subspaces that contain `W` and have one dimension more are the lines of the
quotient by `W`, and so there are `2ᵈ - 1` of them, where `d` is the dimension of the quotient. -/
theorem next {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (W : Submodule (ZMod 2) V) :
    {E : Submodule (ZMod 2) V | W ≤ E ∧ finrank (ZMod 2) E = finrank (ZMod 2) W + 1}.ncard =
      2 ^ (finrank (ZMod 2) V - finrank (ZMod 2) W) - 1 := by
  have dim (T : Submodule (ZMod 2) (V ⧸ W)) :
      finrank (ZMod 2) (T.comap W.mkQ) = finrank (ZMod 2) T + finrank (ZMod 2) W := by
    have h := LinearMap.finrank_range_add_finrank_ker (W.mkQ.comp (T.comap W.mkQ).subtype)
    have h1 : LinearMap.range (W.mkQ.comp (T.comap W.mkQ).subtype) = T := by
      rw [LinearMap.range_comp, Submodule.range_subtype,
        Submodule.map_comap_eq_of_surjective W.mkQ_surjective]
    have h2 : LinearMap.ker (W.mkQ.comp (T.comap W.mkQ).subtype) = W.comap (T.comap W.mkQ).subtype := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [h1, h2, (Submodule.comapSubtypeEquivOfLe (W.le_comap_mkQ T)).finrank_eq] at h
    exact h.symm
  have e : {E : Submodule (ZMod 2) V | W ≤ E ∧ finrank (ZMod 2) E = finrank (ZMod 2) W + 1} =
      (fun T => T.comap W.mkQ) '' {T : Submodule (ZMod 2) (V ⧸ W) | finrank (ZMod 2) T = 1} := by
    ext E
    constructor
    · rintro ⟨le, h⟩
      have h1 : (E.map W.mkQ).comap W.mkQ = E := by rw [Submodule.comap_map_mkQ, sup_eq_right.mpr le]
      refine ⟨E.map W.mkQ, ?_, h1⟩
      have h2 := dim (E.map W.mkQ)
      rw [h1, h] at h2
      change finrank (ZMod 2) (E.map W.mkQ) = 1
      omega
    · rintro ⟨T, h, rfl⟩
      have h : finrank (ZMod 2) T = 1 := h
      exact ⟨W.le_comap_mkQ T, by rw [dim, h, add_comm]⟩
  have q := W.finrank_quotient_add_finrank
  have l := Projectivization.card (ZMod 2) (V ⧸ W)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V ⧸ W), Nat.card_zmod,
    Nat.card_congr (Projectivization.equivSubmodule (ZMod 2) (V ⧸ W))] at l
  rw [e, Set.ncard_image_of_injective _ (Submodule.comap_injective_of_surjective W.mkQ_surjective),
    ← Nat.card_coe_set_eq, show finrank (ZMod 2) V - finrank (ZMod 2) W = finrank (ZMod 2) (V ⧸ W) by omega, l]
  exact (mul_one _).symm

/-- The lines through `0` in a space of dimension `d`. -/
theorem lines {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    {L : Submodule (ZMod 2) V | finrank (ZMod 2) L = 1}.ncard = 2 ^ finrank (ZMod 2) V - 1 := by
  have := next (⊥ : Submodule (ZMod 2) V)
  simpa using this

/-- Each vector outside `W` lies in exactly one subspace that contains `W` and has one dimension more. -/
theorem through {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (W : Submodule (ZMod 2) V)
    (v : V) (h : v ∉ W) :
    ∃! E : Submodule (ZMod 2) V, (W ≤ E ∧ finrank (ZMod 2) E = finrank (ZMod 2) W + 1) ∧ v ∈ E := by
  have d := Submodule.finrank_sup_span_singleton (K := ZMod 2) h
  refine ⟨W ⊔ Submodule.span (ZMod 2) {v}, ⟨⟨le_sup_left, d⟩,
    (le_sup_right : _ ≤ W ⊔ Submodule.span (ZMod 2) {v}) (Submodule.mem_span_singleton_self v)⟩, ?_⟩
  rintro E ⟨⟨le, dE⟩, hv⟩
  exact (Submodule.eq_of_le_of_finrank_eq
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 hv)) (d.trans dE.symm)).symm

/-- Choosing step by step: if `A` has `m` members, and for each of them there are `n` ways to go on, there are
`mn` pairs. -/
theorem steps {α β : Type*} [Finite α] [Finite β] (A : Set α) (B : α → Set β) (n : ℕ)
    (h : ∀ a ∈ A, (B a).ncard = n) : {x : α × β | x.1 ∈ A ∧ x.2 ∈ B x.1}.ncard = A.ncard * n := by
  let e : {x : α × β | x.1 ∈ A ∧ x.2 ∈ B x.1} ≃ (a : A) × B a :=
    { toFun := fun x => ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Fintype A := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun (a : A) _ =>
    (Nat.card_coe_set_eq (B a)).trans (h a a.2), Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The vectors with four coordinates modulo `2`. -/
abbrev Four := Fin 4 → ZMod 2

/-- Drill `dev.grp.sylow.flags.what-each-one-belongs-to/four-dimensions`. There are `15` lines, `7` planes
around each line, `3` three-dimensional subspaces around each plane, and `315` complete flags. The explanation:
a line has one nonzero vector, and there are `15` nonzero vectors; outside a line there are `14`, each in exactly
one of the planes around it, and two in each plane; outside a plane there are `12`, each in exactly one of the
three-dimensional subspaces around it, and four in each. -/
theorem four_dimensions :
    ({L : Submodule (ZMod 2) Four | finrank (ZMod 2) L = 1}.ncard = 15 ∧
      (∀ L : Submodule (ZMod 2) Four, finrank (ZMod 2) L = 1 →
        {E : Submodule (ZMod 2) Four | L ≤ E ∧ finrank (ZMod 2) E = 2}.ncard = 7) ∧
      (∀ E : Submodule (ZMod 2) Four, finrank (ZMod 2) E = 2 →
        {S : Submodule (ZMod 2) Four | E ≤ S ∧ finrank (ZMod 2) S = 3}.ncard = 3) ∧
      {F : Submodule (ZMod 2) Four × Submodule (ZMod 2) Four × Submodule (ZMod 2) Four |
        finrank (ZMod 2) F.1 = 1 ∧ (F.1 ≤ F.2.1 ∧ finrank (ZMod 2) F.2.1 = 2) ∧
          F.2.1 ≤ F.2.2 ∧ finrank (ZMod 2) F.2.2 = 3}.ncard = 315) ∧
    {v : Four | v ≠ 0}.ncard = 15 ∧
    (∀ L : Submodule (ZMod 2) Four, finrank (ZMod 2) L = 1 →
      {v : Four | v ∈ L ∧ v ≠ 0}.ncard = 1 ∧ {v : Four | v ∉ L}.ncard = 14 ∧
      (∀ v ∉ L, ∃! E : Submodule (ZMod 2) Four, (L ≤ E ∧ finrank (ZMod 2) E = 2) ∧ v ∈ E) ∧
      ∀ E : Submodule (ZMod 2) Four, L ≤ E → finrank (ZMod 2) E = 2 →
        {v : Four | v ∈ E ∧ v ∉ L}.ncard = 2) ∧
    ∀ E : Submodule (ZMod 2) Four, finrank (ZMod 2) E = 2 →
      {v : Four | v ∉ E}.ncard = 12 ∧
      (∀ v ∉ E, ∃! S : Submodule (ZMod 2) Four, (E ≤ S ∧ finrank (ZMod 2) S = 3) ∧ v ∈ S) ∧
      ∀ S : Submodule (ZMod 2) Four, E ≤ S → finrank (ZMod 2) S = 3 →
        {v : Four | v ∈ S ∧ v ∉ E}.ncard = 4 := by
  have d : finrank (ZMod 2) Four = 4 := by simp
  have a : {L : Submodule (ZMod 2) Four | finrank (ZMod 2) L = 1}.ncard = 15 := by rw [lines, d]; rfl
  have b : ∀ L : Submodule (ZMod 2) Four, finrank (ZMod 2) L = 1 →
      {E : Submodule (ZMod 2) Four | L ≤ E ∧ finrank (ZMod 2) E = 2}.ncard = 7 := fun L h => by
    have := next L
    rw [h, d] at this
    exact this
  have c : ∀ E : Submodule (ZMod 2) Four, finrank (ZMod 2) E = 2 →
      {S : Submodule (ZMod 2) Four | E ≤ S ∧ finrank (ZMod 2) S = 3}.ncard = 3 := fun E h => by
    have := next E
    rw [h, d] at this
    exact this
  have all : ∀ U : Submodule (ZMod 2) Four, {v : Four | v ∉ U}.ncard = 16 - 2 ^ finrank (ZMod 2) U :=
    fun U => by
      have := outside U ⊤ le_top
      rw [finrank_top, d] at this
      simpa using this
  have zero : ∀ W : Submodule (ZMod 2) Four, {v : Four | v ∈ W ∧ v ≠ 0}.ncard = 2 ^ finrank (ZMod 2) W - 1 :=
    fun W => by
      have := outside ⊥ W bot_le
      simpa using this
  refine ⟨⟨a, b, c, ?_⟩, ?_, fun L h => ⟨by rw [zero, h]; rfl, by rw [all, h]; rfl, fun v hv => ?_,
    fun E le hE => by rw [outside L E le, h, hE]; rfl⟩, fun E h => ⟨by rw [all, h]; rfl, fun v hv => ?_,
    fun S le hS => by rw [outside E S le, h, hS]; rfl⟩⟩
  · refine (steps _ (fun L => {x : Submodule (ZMod 2) Four × Submodule (ZMod 2) Four |
      (L ≤ x.1 ∧ finrank (ZMod 2) x.1 = 2) ∧ x.1 ≤ x.2 ∧ finrank (ZMod 2) x.2 = 3}) 21
      fun L h => ?_).trans (by rw [a])
    exact (steps _ (fun E => {S : Submodule (ZMod 2) Four | E ≤ S ∧ finrank (ZMod 2) S = 3}) 3
      fun E (h : L ≤ E ∧ finrank (ZMod 2) E = 2) => c E h.2).trans (by rw [b L h])
  · have := zero ⊤
    rw [finrank_top, d] at this
    simpa using this
  · have := through L v hv
    rwa [h] at this
  · have := through E v hv
    rwa [h] at this

/-! ### More than one flag -/

/-- The vectors with three coordinates modulo `2`. -/
abbrev Three := Fin 3 → ZMod 2

/-- A flag: a line and a plane that contains it. -/
def IsFlag (F : Submodule (ZMod 2) Three × Submodule (ZMod 2) Three) : Prop :=
  finrank (ZMod 2) F.1 = 1 ∧ finrank (ZMod 2) F.2 = 2 ∧ F.1 ≤ F.2

/-- Every matrix of `H` carries the line to itself and the plane to itself. -/
def Keeps (H : Subgroup (GL (Fin 3) (ZMod 2))) (F : Submodule (ZMod 2) Three × Submodule (ZMod 2) Three) : Prop :=
  ∀ g ∈ H, F.1.map (mulVecLin g.1) = F.1 ∧ F.2.map (mulVecLin g.1) = F.2

/-- A group whose order is a power of `2` keeps a flag. -/
theorem keeps_one (H : Subgroup (GL (Fin 3) (ZMod 2))) (k : ℕ) (h : Nat.card H = 2 ^ k) :
    ∃ F, IsFlag F ∧ Keeps H F := by
  obtain ⟨⟨L, hL, kL⟩, planes⟩ := Claim03.certificate H h
  obtain ⟨-, E, ⟨le, hE⟩, kE⟩ := planes L hL kL
  exact ⟨(L, E), ⟨hL, hE, le⟩, fun g hg => ⟨kL g hg, kE g hg⟩⟩

/-- The first basis vector. -/
abbrev e₁ : Three := ![1, 0, 0]
/-- The second basis vector. -/
abbrev e₂ : Three := ![0, 1, 0]

/-- The plane of the first two basis vectors. -/
def plane : Submodule (ZMod 2) Three := Submodule.span (ZMod 2) {e₁, e₂}

/-- The matrix with `1` on the diagonal and just above it, and `0` elsewhere. -/
def J : GL (Fin 3) (ZMod 2) := upper 1 1 0 1

/-- The matrix with `1` on the diagonal and `a, b, c` above it, applied to a vector. -/
theorem upper_apply (a b c : ZMod 2) (v : Three) :
    (upper 1 a b c).1 *ᵥ v = ![v 0 + a * v 1 + b * v 2, v 1 + c * v 2, v 2] := by
  ext i
  fin_cases i <;> simp [upper, mulVec, dotProduct, Fin.sum_univ_three]

/-- The plane of the first two basis vectors has dimension two. -/
theorem finrank_plane : finrank (ZMod 2) plane = 2 := by
  have i : LinearIndependent (ZMod 2) ![e₁, e₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  have := finrank_span_eq_card i
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this

/-- The only flag that `J` can keep consists of the line of `e₁` and the plane of `e₁` and `e₂`. -/
theorem only (F : Submodule (ZMod 2) Three × Submodule (ZMod 2) Three) (h : IsFlag F)
    (k1 : F.1.map (mulVecLin J.1) = F.1) (k2 : F.2.map (mulVecLin J.1) = F.2) :
    F = (Submodule.span (ZMod 2) {e₁}, plane) := by
  obtain ⟨L, E⟩ := F
  obtain ⟨hL, hE, le⟩ := h
  have stay : ∀ T : Submodule (ZMod 2) Three, T.map (mulVecLin J.1) = T → ∀ v ∈ T, J.1 *ᵥ v ∈ T :=
    fun T h v hv => h.le ⟨v, hv, rfl⟩
  have two : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  -- the nonzero vector of the line is fixed, so it is `e₁`
  have h1 : e₁ ∈ L := by
    obtain ⟨⟨v, hv⟩, n, g⟩ := finrank_eq_one_iff'.1 hL
    have n : v ≠ 0 := fun h => n (Subtype.ext h)
    obtain ⟨c, hc⟩ := g ⟨_, stay L k1 v hv⟩
    have hc : c • v = J.1 *ᵥ v := congrArg Subtype.val hc
    rw [J, upper_apply] at hc
    have fixed : ∀ (v : Three) (c : ZMod 2), v ≠ 0 →
        c • v = ![v 0 + 1 * v 1 + 0 * v 2, v 1 + 1 * v 2, v 2] → v = e₁ := by decide
    exact fixed v c n hc ▸ hv
  have h2 : e₂ ∈ E := by
    by_contra h2
    refine absurd (Submodule.finrank_mono (t := Submodule.span (ZMod 2) {e₁}) fun w hw => ?_)
      (by rw [hE, finrank_span_singleton (by decide)]; norm_num)
    have j := stay E k2 w hw
    rw [J, upper_apply] at j
    have w2 : w 2 = 0 := (two _).resolve_right fun h => h2 (by
      have a : ∀ w : Three, w 2 = 1 →
          ![w 0 + 1 * w 1 + 0 * w 2, w 1 + 1 * w 2, w 2] - w - w 1 • e₁ = e₂ := by decide
      exact a w h ▸ E.sub_mem (E.sub_mem j hw) (E.smul_mem (w 1) (le h1)))
    have w1 : w 1 = 0 := (two _).resolve_right fun h => h2 (by
      have a : ∀ w : Three, w 2 = 0 → w 1 = 1 → w - w 0 • e₁ = e₂ := by decide
      exact a w w2 h ▸ E.sub_mem hw (E.smul_mem (w 0) (le h1)))
    have a : ∀ w : Three, w 2 = 0 → w 1 = 0 → w 0 • e₁ = w := by decide
    exact Submodule.mem_span_singleton.2 ⟨w 0, a w w2 w1⟩
  refine Prod.ext ?_ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
      (by rw [finrank_span_singleton (by decide)]; exact hL.symm)).symm
  · refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) (finrank_plane.trans hE.symm)).symm
    rintro _ (rfl | rfl)
    exacts [le h1, h2]

/-- The matrices with `1` on the diagonal that have other entries only in the last column. -/
def lastColumn : Subgroup (GL (Fin 3) (ZMod 2)) where
  carrier := {g | ∃ b c, g = upper 1 0 b c}
  one_mem' := ⟨0, 0, Units.ext (by decide)⟩
  mul_mem' := by
    rintro _ _ ⟨b, c, rfl⟩ ⟨b', c', rfl⟩
    refine ⟨b + b', c + c', Units.ext ?_⟩
    rw [Units.val_mul]
    revert b c b' c'
    decide
  inv_mem' := by
    rintro _ ⟨b, c, rfl⟩
    refine ⟨b, c, inv_eq_of_mul_eq_one_right (Units.ext ?_)⟩
    rw [Units.val_mul]
    revert b c
    decide

/-- There are four of them. -/
theorem card_lastColumn : Nat.card lastColumn = 4 := by
  let f : ZMod 2 × ZMod 2 → lastColumn := fun x => ⟨upper 1 0 x.1 x.2, x.1, x.2, rfl⟩
  have b : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun ⟨g, b, c, h⟩ => ⟨(b, c), Subtype.ext h.symm⟩⟩
    have h : (upper 1 0 x.1 x.2).1 = (upper 1 0 y.1 y.2).1 := congrArg (fun g : lastColumn => g.1.1) h
    exact Prod.ext (congrFun (congrFun h 0) 2) (congrFun (congrFun h 1) 2)
  rw [← Nat.card_congr (Equiv.ofBijective f b), Nat.card_prod, Nat.card_zmod]

/-- Drill `dev.grp.sylow.flags.what-each-one-belongs-to/more-than-one-flag`. The answer is no. The group of
matrices has order `168`. Every subgroup whose order is a power of `2` keeps a flag. The four matrices with `1`
on the diagonal that have other entries only in the last column fix `e₁` and `e₂`, and they keep the plane of
these with each of its three lines. Every subgroup of order `8` keeps exactly one flag. But the powers of `J`
are a subgroup of order `4` that keeps exactly one flag too. -/
theorem more_than_one_flag :
    (¬ ∀ H : Subgroup (GL (Fin 3) (ZMod 2)), Nat.card H = 4 → ∃! F, IsFlag F ∧ Keeps H F) ∧
    Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
    (∀ (H : Subgroup (GL (Fin 3) (ZMod 2))) (k : ℕ), Nat.card H = 2 ^ k → ∃ F, IsFlag F ∧ Keeps H F) ∧
    (Nat.card lastColumn = 4 ∧ (∀ g ∈ lastColumn, g.1 *ᵥ e₁ = e₁ ∧ g.1 *ᵥ e₂ = e₂) ∧
      {L : Submodule (ZMod 2) Three | L ≤ plane ∧ finrank (ZMod 2) L = 1}.ncard = 3 ∧
      ∀ L ≤ plane, finrank (ZMod 2) L = 1 → IsFlag (L, plane) ∧ Keeps lastColumn (L, plane)) ∧
    (∀ S : Subgroup (GL (Fin 3) (ZMod 2)), Nat.card S = 8 → ∃! F, IsFlag F ∧ Keeps S F) ∧
    Nat.card (zpowers J) = 4 ∧ ∃! F, IsFlag F ∧ Keeps (zpowers J) F := by
  have fix : ∀ g ∈ lastColumn, g.1 *ᵥ e₁ = e₁ ∧ g.1 *ᵥ e₂ = e₂ := by
    rintro _ ⟨b, c, rfl⟩
    rw [upper_apply, upper_apply]
    revert b c
    decide
  have three : {L : Submodule (ZMod 2) Three | L ≤ plane ∧ finrank (ZMod 2) L = 1}.ncard = 3 := by
    have e : {L : Submodule (ZMod 2) Three | L ≤ plane ∧ finrank (ZMod 2) L = 1} =
        (fun T : Submodule (ZMod 2) plane => T.map plane.subtype) '' {T | finrank (ZMod 2) T = 1} := by
      ext L
      constructor
      · rintro ⟨le, h⟩
        exact ⟨L.comap plane.subtype, (Submodule.comapSubtypeEquivOfLe le).finrank_eq.trans h,
          (Submodule.map_comap_subtype _ _).trans (inf_eq_right.2 le)⟩
      · rintro ⟨T, h, rfl⟩
        exact ⟨Submodule.map_subtype_le _ _, (LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective _ plane.injective_subtype T)).symm.trans h⟩
    rw [e, Set.ncard_image_of_injective _ (Submodule.map_injective_of_injective plane.injective_subtype),
      lines, finrank_plane]
    rfl
  have keep : ∀ L ≤ plane, finrank (ZMod 2) L = 1 → IsFlag (L, plane) ∧ Keeps lastColumn (L, plane) := by
    intro L le hL
    refine ⟨⟨hL, finrank_plane, le⟩, fun g hg => ?_⟩
    have pt : ∀ v ∈ plane, mulVecLin g.1 v = v := fun v hv => by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
      rw [map_add, map_smul, map_smul, mulVecLin_apply, mulVecLin_apply, (fix g hg).1, (fix g hg).2]
    have k : ∀ T ≤ plane, T.map (mulVecLin g.1) = T := fun T hT => by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [pt w (hT hw)]; exact hw
      · exact fun hv => ⟨v, hv, pt v (hT hv)⟩
    exact ⟨k L le, k plane le_rfl⟩
  have oJ : orderOf J = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := J)
      (fun h => absurd (congrArg Units.val h) (by rw [Units.val_pow_eq_pow_val]; decide))
      (Units.ext (by rw [Units.val_pow_eq_pow_val]; decide))
    exact this
  have unique : ∀ H : Subgroup (GL (Fin 3) (ZMod 2)), ∀ k : ℕ, Nat.card H = 2 ^ k → J ∈ H →
      ∃! F, IsFlag F ∧ Keeps H F := fun H k h j => by
    obtain ⟨F, a, b⟩ := keeps_one H k h
    exact ⟨F, ⟨a, b⟩, fun F' ⟨a', b'⟩ => (only F' a' (b' J j).1 (b' J j).2).trans
      (only F a (b J j).1 (b J j).2).symm⟩
  refine ⟨fun h => ?_, card_GL_three, keeps_one, ⟨card_lastColumn, fix, three, keep⟩, fun S hS => ?_,
    (Nat.card_zpowers J).trans oJ, unique _ 2 ((Nat.card_zpowers J).trans oJ) (mem_zpowers J)⟩
  · obtain ⟨F, -, u⟩ := h lastColumn card_lastColumn
    have : {L : Submodule (ZMod 2) Three | L ≤ plane ∧ finrank (ZMod 2) L = 1} ⊆ {F.1} := fun L hL =>
      congrArg Prod.fst (u _ (keep L hL.1 hL.2))
    have := Set.ncard_le_ncard this
    rw [three, Set.ncard_singleton] at this
    omega
  · -- `S` is `gUg⁻¹`, so `g⁻¹` carries the flags of `S` to those of `U`
    let P : Sylow 2 (GL (Fin 3) (ZMod 2)) := (IsPGroup.of_card (card_U (p := 2) 3)).toSylow (index_U 3)
    have cP : Nat.card P = 8 := card_U (p := 2) 3
    let Q : Sylow 2 (GL (Fin 3) (ZMod 2)) :=
      Sylow.ofCard S (by rw [← P.card_eq_multiplicity, cP, hS])
    obtain ⟨g, hg⟩ := exists_smul_eq (GL (Fin 3) (ZMod 2)) P Q
    have jS : g * J * g⁻¹ ∈ S := by
      have : g * J * g⁻¹ ∈ g • P := ⟨J, upper_mem 1 0 1, rfl⟩
      rw [hg] at this
      exact this
    have back : ∀ T : Submodule (ZMod 2) Three, Claim03.image (g * J * g⁻¹) T = T →
        Claim03.image J (Claim03.image g⁻¹ T) = Claim03.image g⁻¹ T := fun T h => by
      conv_rhs => rw [← h, ← Claim03.image_mul]
      rw [← Claim03.image_mul]
      congr 1
      group
    have inj : ∀ T T' : Submodule (ZMod 2) Three, Claim03.image g⁻¹ T = Claim03.image g⁻¹ T' → T = T' :=
      fun T T' h => by
        have := congrArg (Claim03.image g) h
        rwa [← Claim03.image_mul, ← Claim03.image_mul, mul_inv_cancel, Claim03.image_one,
          Claim03.image_one] at this
    have std : ∀ F, IsFlag F → Keeps S F →
        (Claim03.image g⁻¹ F.1, Claim03.image g⁻¹ F.2) = (Submodule.span (ZMod 2) {e₁}, plane) :=
      fun F a b => only _ ⟨(Claim03.finrank_image _ _).trans a.1, (Claim03.finrank_image _ _).trans a.2.1,
        Submodule.map_mono a.2.2⟩ (back _ (b _ jS).1) (back _ (b _ jS).2)
    obtain ⟨F, a, b⟩ := keeps_one S 3 hS
    refine ⟨F, ⟨a, b⟩, fun F' ⟨a', b'⟩ => ?_⟩
    have := (std F' a' b').trans (std F a b).symm
    exact Prod.ext (inj _ _ (congrArg Prod.fst this)) (inj _ _ (congrArg Prod.snd this))

/-! ### Determinant one -/

/-- The matrices with two rows and columns, entries modulo `3` and determinant `1`. -/
abbrev G := SpecialLinearGroup (Fin 2) (ZMod 3)

noncomputable instance : Fintype (Line 3) :=
  have : Finite (Line 3) := (Nat.card_pos_iff.1 (by rw [card_line]; omega)).2
  Fintype.ofFinite _

noncomputable instance : DecidableEq (Line 3) := Classical.decEq _

/-- The permutation of the four lines that a matrix gives. -/
def onLines : G →* Perm (Line 3) :=
  (MulAction.toPermHom (GL (Fin 2) (ZMod 3)) (Line 3)).comp SpecialLinearGroup.toGL

/-- What `onLines` does: it carries `L` to the image of `L`. -/
theorem onLines_apply (g : G) (L : Line 3) : (onLines g L).1 = L.1.map (mulVecLin g.1) := rfl

/-- A matrix of determinant `1` that keeps all four lines is `1` or `-1`. -/
theorem onLines_eq_one (g : G) : onLines g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have key : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ c : ZMod 3, c • v = g.1 *ᵥ v := fun v hv => by
      have := onLines_apply g ⟨Submodule.span (ZMod 3) {v}, finrank_span_singleton hv⟩
      rw [h] at this
      have : g.1 *ᵥ v ∈ Submodule.span (ZMod 3) {v} :=
        this.ge ⟨v, Submodule.mem_span_singleton_self v, rfl⟩
      exact Submodule.mem_span_singleton.1 this
    have a := key ![1, 0] (by decide)
    have b := key ![0, 1] (by decide)
    have c := key ![1, 1] (by decide)
    clear key h
    revert g
    decide +kernel
  · rintro (rfl | rfl)
    · exact map_one _
    · refine Equiv.ext fun L => Subtype.ext ?_
      rw [onLines_apply]
      have : mulVecLin (-1 : G).1 = -LinearMap.id := by
        ext v; simp
      rw [this, Submodule.map_neg, Submodule.map_id]
      rfl

/-- The order of the group. -/
theorem card_G : Nat.card G = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- Drill `dev.grp.sylow.flags.what-each-one-belongs-to/determinant-one`. There are `4` subgroups of order `3`,
for each of them, `P`, there are `6` elements `g` with `gPg⁻¹ = P`, and there is `1` subgroup of order `8`. The
explanation: all slides have determinant `1`; the subgroups of order `3` are the same as in the group of all `48`
invertible matrices, the groups of slides along the four lines; the matrices that give the identity on the lines
are `1` and `-1`; the permutations of the four lines that `G` gives are the even ones, twelve in number, and
among these there is only one subgroup of order `4`; `-1` lies in the subgroup of order `8`. -/
theorem determinant_one :
    (Nat.card G = 24 ∧ (ofOrder G 3).ncard = 4 ∧
      (∀ P ∈ ofOrder G 3, {g : G | P.map (MulAut.conj g).toMonoidHom = P}.ncard = 6) ∧
      (ofOrder G 8).ncard = 1) ∧
    (Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧ Nat.card (Line 3) = 4 ∧
      (∀ L : Line 3, ∀ g ∈ slides L.1, g.1.det = 1) ∧
      (fun T : Subgroup G => T.map SpecialLinearGroup.toGL) '' ofOrder G 3 = ofOrder (GL (Fin 2) (ZMod 3)) 3 ∧
      ∀ T : Subgroup (GL (Fin 2) (ZMod 3)), Nat.card T = 3 ↔ ∃ L : Line 3, T = slides L.1) ∧
    (∀ g : G, (∀ L : Line 3, L.1.map (mulVecLin g.1) = L.1) ↔ g = 1 ∨ g = -1) ∧
    onLines.range = alternatingGroup (Line 3) ∧ Nat.card (alternatingGroup (Line 3)) = 12 ∧
    (ofOrder (alternatingGroup (Line 3)) 4).ncard = 1 ∧
    ∀ T ∈ ofOrder G 8, -1 ∈ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c4 : Nat.card (Line 3) = 4 := card_line
  have inj : Function.Injective (SpecialLinearGroup.toGL : G →* GL (Fin 2) (ZMod 3)) :=
    SpecialLinearGroup.toGL_injective
  have det : ∀ T : Subgroup (GL (Fin 2) (ZMod 3)), Nat.card T = 3 → ∀ g ∈ T, g.1.det = 1 := fun T hT g hg => by
    have o : g ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.1 ((T.orderOf_dvd_natCard hg).trans hT.dvd)
    have o : g.1.det ^ 3 = 1 := by
      rw [← det_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, det_one]
    revert o
    generalize g.1.det = x
    revert x
    decide
  have same : (fun T : Subgroup G => T.map SpecialLinearGroup.toGL) '' ofOrder G 3 =
      ofOrder (GL (Fin 2) (ZMod 3)) 3 := by
    ext T
    constructor
    · rintro ⟨T, h, rfl⟩
      exact (card_map_of_injective inj).trans h
    · intro h
      have e : (T.comap SpecialLinearGroup.toGL).map (SpecialLinearGroup.toGL : G →* _) = T :=
        map_comap_eq_self fun g hg => ⟨⟨g.1, det T h g hg⟩, Units.ext rfl⟩
      exact ⟨_, (card_map_of_injective inj).symm.trans ((congrArg (fun K : Subgroup _ => Nat.card K) e).trans h), e⟩
  have n3 : (ofOrder G 3).ncard = 4 := by
    have k : (ofOrder (GL (Fin 2) (ZMod 3)) 3).ncard = 4 := (slides_count 3).2.2.2.2.1
    rwa [← same, Set.ncard_image_of_injective _ (Subgroup.map_injective inj)] at k
  have f3 : (Nat.card G).factorization 3 = 1 := by rw [card_G, BackInside.powers.1]
  have f2 : (Nat.card G).factorization 2 = 3 := by rw [card_G, BackInside.powers.2.2.2.2.2.2.1]
  -- the elements whose order divides `8` are eight in number
  have eight : {g : G | g ^ 8 = 1}.ncard = 8 := by
    have e : {g : G | g ^ 8 = 1} = (Finset.univ.filter fun g : G => g ^ 8 = 1 : Finset G) := by simp
    rw [e, Set.ncard_coe_finset]
    decide +kernel
  have all : ∀ T ∈ ofOrder G 8, (T : Set G) = {g : G | g ^ 8 = 1} := fun T hT => by
    have hT : Nat.card T = 8 := hT
    refine Set.eq_of_subset_of_ncard_le (fun g hg => ?_) (by rw [eight]; exact hT.ge)
    exact orderOf_dvd_iff_pow_eq_one.1 ((T.orderOf_dvd_natCard hg).trans hT.dvd)
  have n8 : (ofOrder G 8).ncard = 1 := by
    obtain ⟨S⟩ : Nonempty (Sylow 2 G) := inferInstance
    have hS : S.toSubgroup ∈ ofOrder G 8 := by
      change Nat.card S = 8
      rw [S.card_eq_multiplicity, f2]; rfl
    exact Set.ncard_eq_one.2 ⟨S, Set.eq_singleton_iff_unique_mem.2
      ⟨hS, fun T hT => SetLike.coe_injective ((all T hT).trans (all _ hS).symm)⟩⟩
  have cA : Nat.card (alternatingGroup (Line 3)) = 12 := alternatingGroup.card_of_card_eq_four c4
  have nt : Nontrivial (Line 3) := Finite.one_lt_card_iff_nontrivial.1 (by rw [c4]; norm_num)
  have cK : Nat.card onLines.ker = 2 := by
    have : (onLines.ker : Set G) = {1, -1} := by
      ext g; exact MonoidHom.mem_ker.trans (onLines_eq_one g)
    change (onLines.ker : Set G).ncard = 2
    rw [this, Set.ncard_pair (by decide)]
  have rng : onLines.range = alternatingGroup (Line 3) := by
    refine Perm.eq_alternatingGroup_of_index_eq_two ?_
    have a := onLines.ker.card_mul_index
    have b := onLines.range.card_mul_index
    rw [index_ker, cK, card_G] at a
    rw [Nat.card_perm, c4, show Nat.factorial 4 = 24 from rfl] at b
    have a : Nat.card onLines.range = 12 := by omega
    rw [a] at b
    omega
  have n4 : (ofOrder (alternatingGroup (Line 3)) 4).ncard = 1 := by
    have f : (Nat.card (alternatingGroup (Line 3))).factorization 2 = 2 := by
      rw [cA, BackInside.powers.2.2.2.2.2.2.2.2.2.2.1]
    have key : ∀ T ∈ ofOrder (alternatingGroup (Line 3)) 4, T = alternatingGroup.kleinFour (Line 3) :=
      fun T hT => alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four c4
        (Sylow.ofCard T (by rw [f]; exact hT))
    exact Set.ncard_eq_one.2 ⟨_, Set.eq_singleton_iff_unique_mem.2
      ⟨alternatingGroup.kleinFour_card_of_card_eq_four c4, key⟩⟩
  refine ⟨⟨card_G, n3, fun P hP => ?_, n8⟩, ⟨card_GL_two, c4, fun L => det _ (card_slides L.1 L.2), same,
    (slides_count 3).2.1⟩, fun g => ?_, rng, cA, n4, fun T hT => ?_⟩
  · have e : {g : G | P.map (MulAut.conj g).toMonoidHom = P} = (normalizer (P : Set G) : Set G) :=
      Set.ext fun g => mem_norm.symm
    have a := count_prime f3 P hP
    have b := (normalizer (P : Set G)).card_mul_index
    rw [← a, n3, card_G] at b
    rw [e]
    change Nat.card (normalizer (P : Set G)) = 6
    omega
  · rw [← onLines_eq_one, Equiv.ext_iff]
    exact forall_congr' fun L => (Subtype.ext_iff (a1 := onLines g L) (a2 := L)).symm
  · have : (-1 : G) ∈ (T : Set G) := by
      rw [all T hT]
      change (-1 : G) ^ 8 = 1
      decide
    exact this

end Arche.Drills.Items.WhatItBelongsTo
