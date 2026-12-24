import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Group.Action.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Pointwise.Set.Card

set_option autoImplicit false

namespace Arche.Drills.Claims.Counting

open Pointwise

/-!
Certificates for the claims of `docs/proposals/mastery/claims.yaml` that count by fibres:
`round-table`, `three-pairs`, `necklaces` and `lines-in-a-plane`. At the end, two facts about counting
by fibres itself: `model` and `counts_back`.
-/

/-- Counting by uniform fibres, for a map that reaches everything. -/
theorem count {X Y : Type*} [Finite X] (f : X → Y) (onto : Function.Surjective f) (m : ℕ)
    (h : ∀ y, Nat.card {x // f x = y} = m) : Nat.card X = m * Nat.card Y := by
  have : Finite Y := Finite.of_surjective f onto
  have := Fintype.ofFinite Y
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    Finset.sum_congr rfl fun y _ => h y, Finset.sum_const, smul_eq_mul, mul_comm,
    Finset.card_univ, Nat.card_eq_fintype_card]

/-- A seating: `s c` is the person on chair `c`. -/
abbrev Seating := Equiv.Perm (Fin 4)

/-- Two seatings are alike when a rotation of the chairs carries one to the other. -/
def Alike (s t : Seating) : Prop := ∃ r : Fin 4, ∀ c, t c = s (c + r)

instance : DecidableRel Alike := fun s t => by unfold Alike; infer_instance

theorem alike_equivalence : Equivalence Alike where
  refl s := ⟨0, fun c => by rw [add_zero]⟩
  symm := fun {s t} ⟨r, h⟩ => ⟨-r, fun c => by rw [h, neg_add_cancel_right]⟩
  trans := fun {s t u} ⟨r, h⟩ ⟨r', h'⟩ => ⟨r' + r, fun c => by rw [h', h, add_assoc]⟩

/-- Seatings up to rotation. -/
def seatings : Setoid Seating := ⟨Alike, alike_equivalence⟩

/-- The four rotations of a seating are four seatings. -/
theorem class_of_seating (s : Seating) : Nat.card {t // Alike s t} = 4 := by
  have : Nat.card (Fin 4) = 4 := by simp
  rw [← this]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun r => ⟨(Equiv.addRight r).trans s, r, fun _ => rfl⟩) ⟨fun r r' e => ?_, ?_⟩)).symm
  · have e := congrArg (fun t : {t // Alike s t} => t.1 0) e
    have e : s (0 + r) = s (0 + r') := e
    simpa using s.injective e
  · rintro ⟨t, r, h⟩
    exact ⟨r, Subtype.ext (Equiv.ext fun c => (h c).symm)⟩

/-- The claim `round-table`. -/
theorem round_table :
    Nat.card Seating = 24 ∧ Equivalence Alike ∧
    (∀ s : Seating, Nat.card {t // Alike s t} = 4) ∧ Nat.card (Quotient seatings) = 6 := by
  have all : Nat.card Seating = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  refine ⟨all, alike_equivalence, class_of_seating, ?_⟩
  have := count (Quotient.mk seatings) Quotient.mk_surjective 4 fun q => by
    induction q using Quotient.ind with
    | _ s =>
      rw [← class_of_seating s]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
      exact Quotient.eq.trans ⟨alike_equivalence.symm, alike_equivalence.symm⟩
  omega

/-- An ordering of six people: `s i` is the person in place `i`. -/
abbrev Ordering := Equiv.Perm (Fin 6)

/-- The split into the first two, the next two and the last two. -/
def split (s : Ordering) : Finset (Finset (Fin 6)) := {{s 0, s 1}, {s 2, s 3}, {s 4, s 5}}

/-- The splits of the six into three pairs: three sets of two people that do not meet. -/
def splits : Finset (Finset (Finset (Fin 6))) :=
  ((Finset.univ.powersetCard 2).powersetCard 3).filter fun P =>
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b

/-- What it is to be a split into three pairs. The pairs then cover the six. -/
theorem mem_splits (P : Finset (Finset (Fin 6))) : P ∈ splits ↔
    P.card = 3 ∧ (∀ a ∈ P, a.card = 2) ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b := by
  simp only [splits, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_univ, implies_true, true_and]
  tauto

theorem split_mem (s : Ordering) : split s ∈ splits := by
  have d {i j k l : Fin 6} (h : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) :
      Disjoint ({s i, s j} : Finset (Fin 6)) {s k, s l} := by
    simp [s.injective.eq_iff, h, eq_comm]
  have c {i j : Fin 6} (h : i ≠ j) : ({s i, s j} : Finset (Fin 6)).card = 2 :=
    Finset.card_pair (s.injective.ne h)
  have n {i j k l : Fin 6} (h : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) :
      ({s i, s j} : Finset (Fin 6)) ≠ {s k, s l} := fun e => by
    have := d h
    rw [← e, disjoint_self] at this
    exact (Finset.insert_nonempty _ _).ne_empty this
  rw [mem_splits]
  refine ⟨Finset.card_eq_three.2 ⟨_, _, _, n (by decide), n (by decide), n (by decide), rfl⟩, ?_, ?_⟩
  · simp only [split, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl) <;> exact c (by decide)
  · simp only [split, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) ne <;>
      first | exact absurd rfl ne | exact d (by decide)

theorem split_onto (P : Finset (Finset (Fin 6))) (h : P ∈ splits) : ∃ s : Ordering, split s = P := by
  obtain ⟨three, two, dis⟩ := (mem_splits P).1 h
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.1 three
  obtain ⟨a, a', ha, rfl⟩ := Finset.card_eq_two.1 (two A (by simp))
  obtain ⟨b, b', hb, rfl⟩ := Finset.card_eq_two.1 (two B (by simp))
  obtain ⟨c, c', hc, rfl⟩ := Finset.card_eq_two.1 (two C (by simp))
  have d1 := dis _ (by simp) _ (by simp) hAB
  have d2 := dis _ (by simp) _ (by simp) hAC
  have d3 := dis _ (by simp) _ (by simp) hBC
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
    Finset.mem_singleton, not_or] at d1 d2 d3
  have inj : Function.Injective ![a, a', b, b', c, c'] := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := d1
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := d2
    obtain ⟨⟨h9, h10⟩, h11, h12⟩ := d3
    clear three two dis h hAB hAC hBC
    intro i j e
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd e ‹_›
      | exact absurd e.symm ‹_›
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), rfl⟩

/-- Renaming the people carries the fibre over one split onto the fibre over another. -/
theorem fibres_alike (s t : Ordering) :
    Nat.card {u // split u = split s} = Nat.card {u // split u = split t} := by
  have move (r u : Ordering) : split (r * u) = (split u).image (Finset.image r) := by
    simp [split, Finset.image_insert]
  refine Nat.card_congr ((Equiv.mulLeft (t * s⁻¹)).subtypeEquiv fun u => ?_)
  show _ ↔ split (t * s⁻¹ * u) = split t
  have ht : split t = split (t * s⁻¹ * s) := by rw [inv_mul_cancel_right]
  rw [ht, move _ u, move _ s]
  exact (Finset.image_injective (Finset.image_injective (Equiv.injective _))).eq_iff.symm

/-- The claim `three-pairs`. The number of splits is found by listing them. The fibres are alike,
because renaming the people carries one onto another, and so each has `720 / 15` elements. -/
theorem three_pairs :
    Nat.card Ordering = 720 ∧ (∀ s : Ordering, split s ∈ splits) ∧
    (∀ P ∈ splits, ∃ s : Ordering, split s = P) ∧ splits.card = 15 ∧
    (∀ P ∈ splits, Nat.card {s : Ordering // split s = P} = 48) ∧ 48 = 2 ^ 3 * Nat.factorial 3 := by
  have all : Nat.card Ordering = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have number : splits.card = 15 := by decide +kernel
  have same (P) (h : P ∈ splits) :
      Nat.card {s : Ordering // split s = P} = Nat.card {s : Ordering // split s = split 1} := by
    obtain ⟨s, rfl⟩ := split_onto P h
    exact fibres_alike s 1
  have total := count (fun s : Ordering => (⟨split s, split_mem s⟩ : splits))
    (fun ⟨P, h⟩ => (split_onto P h).imp fun _ e => Subtype.ext e)
    (Nat.card {s : Ordering // split s = split 1}) fun ⟨P, h⟩ => by
      rw [← same P h]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
  rw [all, Nat.card_eq_fintype_card (α := splits), Fintype.card_coe, number] at total
  refine ⟨all, split_mem, split_onto, number, fun P h => ?_, by decide⟩
  rw [same P h]
  omega

/-- A string of four beads, each of one of two colours. -/
abbrev Beads := Fin 4 → Bool

/-- The string turned by `r` places. -/
def turn (r : Fin 4) (s : Beads) : Beads := fun i => s (i + r)

/-- Two strings give the same necklace when a rotation carries one to the other. -/
def necklace : Setoid Beads where
  r s t := ∃ r, turn r s = t
  iseqv := {
    refl := fun s => ⟨0, funext fun i => by rw [turn, add_zero]⟩
    symm := by
      rintro s _ ⟨r, rfl⟩
      exact ⟨-r, funext fun i => by rw [turn, turn, neg_add_cancel_right]⟩
    trans := by
      rintro s _ _ ⟨r, rfl⟩ ⟨r', rfl⟩
      exact ⟨r' + r, funext fun i => by rw [turn, turn, turn, add_assoc]⟩ }

instance : DecidableRel necklace.r := fun s t => by
  show Decidable (∃ r, turn r s = t)
  infer_instance

instance : DecidableEq (Quotient necklace) :=
  @Quotient.decidableEq _ necklace (fun s t => by
    show Decidable (∃ r, turn r s = t)
    infer_instance)

instance : Fintype (Quotient necklace) :=
  @Quotient.fintype _ _ necklace (fun s t => by
    show Decidable (∃ r, turn r s = t)
    infer_instance)

/-- The claim `necklaces`. The third part lists the sizes of the classes, one for each necklace. -/
theorem necklaces :
    Fintype.card Beads = 16 ∧ Fintype.card (Quotient necklace) = 6 ∧
    (Finset.univ : Finset (Quotient necklace)).val.map
      (fun n => (Finset.univ.filter fun s : Beads => Quotient.mk necklace s = n).card) =
        {1, 1, 2, 4, 4, 4} ∧
    (fun r : Fin 4 => (Finset.univ.filter fun s : Beads => turn r s = s).card) = ![16, 2, 4, 2] ∧
    (∑ r : Fin 4, (Finset.univ.filter fun s : Beads => turn r s = s).card) = 4 * 6 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The claim `lines-in-a-plane`, for every finite field; `p` need not be a prime. The map from the
non-zero vectors to the lines that they span has fibres with `p - 1` elements. -/
theorem lines_in_a_plane (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (plane : Module.finrank K V = 2) (p : ℕ) (hp : Nat.card K = p) :
    (∀ L : Submodule K V, Module.finrank K L = 1 → Nat.card {v : L // v ≠ 0} = p - 1) ∧
    Nat.card {L : Submodule K V // Module.finrank K L = 1} = (p ^ 2 - 1) / (p - 1) ∧
    (p ^ 2 - 1) / (p - 1) = p + 1 ∧ (p - 1) * (p + 1) = p ^ 2 - 1 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_eq_succ plane
  have : Finite V := Module.finite_of_finite K
  have big : 1 < p := hp ▸ Finite.one_lt_card
  have nonzero (W : Type _) [AddCommGroup W] [Finite W] :
      Nat.card {w : W // w ≠ 0} = Nat.card W - 1 := by
    classical
    have := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have line (L : Submodule K V) (hL : Module.finrank K L = 1) :
      Nat.card {v : L // v ≠ 0} = p - 1 := by
    rw [nonzero, Module.natCard_eq_pow_finrank (K := K), hL, pow_one, hp]
  have product : (p - 1) * (p + 1) = p ^ 2 - 1 := by
    rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
  have quotient : (p ^ 2 - 1) / (p - 1) = p + 1 := by
    rw [← product]
    exact Nat.mul_div_cancel_left _ (by omega)
  refine ⟨line, ?_, quotient, product⟩
  have spans (L : Submodule K V) (hL : Module.finrank K L = 1) (v : V) (hv : v ≠ 0) :
      K ∙ v = L ↔ v ∈ L := by
    constructor
    · rintro rfl
      exact Submodule.mem_span_singleton_self v
    · intro h
      refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 h) ?_
      rw [finrank_span_singleton hv, hL]
  have total := count
    (fun v : {v : V // v ≠ 0} =>
      (⟨K ∙ v.1, finrank_span_singleton v.2⟩ : {L : Submodule K V // Module.finrank K L = 1}))
    (fun ⟨L, hL⟩ => by
      have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨v, hv⟩ := exists_ne (0 : L)
      have hv : (v : V) ≠ 0 := fun e => hv (Subtype.ext e)
      exact ⟨⟨v, hv⟩, Subtype.ext ((spans L hL v hv).2 v.2)⟩)
    (p - 1) (fun ⟨L, hL⟩ => by
      rw [← line L hL]
      refine Nat.card_congr {
        toFun := fun v => ⟨⟨v.1.1, (spans L hL _ v.1.2).1 (congrArg Subtype.val v.2)⟩,
          fun e => v.1.2 (congrArg Subtype.val e)⟩
        invFun := fun v => ⟨⟨v.1.1, fun e => v.2 (Subtype.ext e)⟩,
          Subtype.ext ((spans L hL _ fun e => v.2 (Subtype.ext e)).2 v.1.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  rw [nonzero, Module.natCard_eq_pow_finrank (K := K), plane, hp, ← product] at total
  rw [quotient]
  exact (Nat.eq_of_mul_eq_mul_left (by omega) total).symm

/-- Division as counting by fibres. If `m > 0` divides `|X|`, some map from `X` onto a finite set has
`m` elements in every fibre; and if every non-empty fibre of a map has `m` elements, then
`m · |f(X)| = |X|`. -/
theorem model (X : Type*) [Finite X] (m : ℕ) :
    (0 < m → m ∣ Nat.card X → ∃ (n : ℕ) (f : X → Fin n), Function.Surjective f ∧
      ∀ y, Nat.card {x // f x = y} = m) ∧
    ∀ (Y : Type*) (f : X → Y), (∀ y ∈ Set.range f, Nat.card {x // f x = y} = m) →
      m * Nat.card (Set.range f) = Nat.card X := by
  constructor
  · rintro hm ⟨n, hn⟩
    -- arrange `X` in `n` rows of `m`, and send each element to its row
    obtain ⟨e⟩ : Nonempty (X ≃ Fin n × Fin m) := Finite.card_eq.1 (by
      rw [hn, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm])
    refine ⟨n, fun x => (e x).1, fun y => ⟨e.symm (y, ⟨0, hm⟩), by simp⟩, fun y => ?_⟩
    refine (Nat.card_congr {
      toFun := fun x => (e x.1).2
      invFun := fun i => ⟨e.symm (y, i), congrArg Prod.fst (e.apply_symm_apply (y, i))⟩
      left_inv := ?_
      right_inv := fun i => congrArg Prod.snd (e.apply_symm_apply (y, i)) }).trans (Nat.card_fin m)
    rintro ⟨x, rfl⟩
    exact Subtype.ext (e.symm_apply_apply x)
  · intro Y f h
    refine (count (Set.rangeFactorization f) Set.rangeFactorization_surjective m fun y => ?_).symm
    rw [← h y.1 y.2]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Subtype.ext_iff)

/-- If finitely many subsets cover a finite set and their sizes add up to its size, then no two of
them meet. -/
theorem disjoint_of_sum (X I : Type*) [Finite X] [Fintype I] (s : I → Set X)
    (cover : ∀ x, ∃ i, x ∈ s i) (sum : ∑ i, (s i).ncard = Nat.card X) (i j : I) (ne : i ≠ j) :
    Disjoint (s i) (s j) := by
  -- `(i, x) ↦ x`, for `x` in `s i`, is onto, and both sides have the same size
  have onto : Function.Surjective (fun p : Σ i, s i => (p.2 : X)) := fun x => by
    obtain ⟨i, hi⟩ := cover x
    exact ⟨⟨i, x, hi⟩, rfl⟩
  have size : Nat.card (Σ i, s i) = Nat.card X := by
    rw [Nat.card_sigma, ← sum]
    rfl
  have inj := (onto.bijective_of_nat_card_le size.le).1
  refine Set.disjoint_left.2 fun x hi hj => ne ?_
  exact congrArg Sigma.fst (@inj ⟨i, x, hi⟩ ⟨j, x, hj⟩ rfl)

/-- Counting backwards. If finitely many subsets cover a finite set and their sizes add up to its
size, then no two of them meet. So if the number of different translates of a subset `S` of a finite
group `G`, times `|S|`, is `|G|`, then different translates are disjoint; for a subgroup `S` these are
its left cosets. -/
theorem counts_back :
    (∀ (X I : Type*) [Finite X] [Fintype I] (s : I → Set X), (∀ x, ∃ i, x ∈ s i) →
      ∑ i, (s i).ncard = Nat.card X → ∀ i j, i ≠ j → Disjoint (s i) (s j)) ∧
    ∀ (G : Type*) [Group G] [Finite G] (S : Set G),
      Nat.card (Set.range fun g : G => g • S) * S.ncard = Nat.card G →
      ∀ a b : G, a • S ≠ b • S → Disjoint (a • S) (b • S) := by
  refine ⟨disjoint_of_sum, fun G _ _ S size a b ne => ?_⟩
  have := Fintype.ofFinite (Set.range fun g : G => g • S)
  have ⟨s, hs⟩ : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Set.ncard_empty, mul_zero] at size
    exact Nat.card_pos.ne size
  refine disjoint_of_sum G (Set.range fun g : G => g • S) (fun T => T.1) (fun x => ?_) ?_
    ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ fun e => ne (congrArg Subtype.val e)
  · exact ⟨⟨_, x * s⁻¹, rfl⟩, s, hs, by simp⟩
  · rw [← size, Finset.sum_congr rfl (g := fun _ => S.ncard), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Nat.card_eq_fintype_card]
    rintro ⟨_, g, rfl⟩ -
    exact Set.ncard_smul_set g S

end Arche.Drills.Claims.Counting
