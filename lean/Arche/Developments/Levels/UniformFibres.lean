import Mathlib
import Arche.Developments.Levels.Fibres

/-!
Certificates for the claims of the essay `docs/proposals/narrative/pages/uniform-fibres.md`
(claims in `docs/proposals/narrative/mathematics/uniform-fibres.yaml`).

The six letters `1, …, 6` of the essay are `0, …, 5 : Fin 6` here.
-/

namespace Arche.Developments.Levels.UniformFibres

open Equiv Pointwise

/-- The symmetric group on six letters. -/
abbrev S6 := Perm (Fin 6)

/-- The four elements `e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)`. -/
def listA : Finset S6 :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

/-- The four elements `e, (1 2)(3 4), (1 2)(5 6), (3 4)(5 6)`. -/
def listB : Finset S6 :=
  {1, swap 0 1 * swap 2 3, swap 0 1 * swap 4 5, swap 2 3 * swap 4 5}

/-- The set `listA` is a subgroup. -/
def A : Subgroup S6 where
  carrier := listA
  one_mem' := by simp [listA]
  mul_mem' {a b} ha hb :=
    (by decide +kernel : ∀ a ∈ listA, ∀ b ∈ listA, a * b ∈ listA) a ha b hb
  inv_mem' {a} ha := (by decide +kernel : ∀ a ∈ listA, a⁻¹ ∈ listA) a ha

/-- The set `listB` is a subgroup. -/
def B : Subgroup S6 where
  carrier := listB
  one_mem' := by simp [listB]
  mul_mem' {a b} ha hb :=
    (by decide +kernel : ∀ a ∈ listB, ∀ b ∈ listB, a * b ∈ listB) a ha b hb
  inv_mem' {a} ha := (by decide +kernel : ∀ a ∈ listB, a⁻¹ ∈ listB) a ha

/-- How many `x` conjugate `a` to `g`. -/
private noncomputable def hits {G : Type*} [Group G] (g a : G) : ℕ :=
  Nat.card {x : G // x⁻¹ * g * x = a}

private lemma hits_conj {G : Type*} [Group G] (g a c : G) :
    hits g (c⁻¹ * a * c) = hits g a := by
  refine Nat.card_congr ((Equiv.mulRight c⁻¹).subtypeEquiv fun x => ?_)
  simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv]
  constructor
  · intro h
    calc c * x⁻¹ * g * (x * c⁻¹) = c * (x⁻¹ * g * x) * c⁻¹ := by group
      _ = a := by rw [h]; group
  · intro h
    rw [← h]; group

/-- The cosets of `H` that `g` fixes, each counted `|H|` times, are counted by the conjugates of `g`
that lie in `H`. -/
private lemma card_fixed {G : Type*} [Group G] [Finite G] (H : Subgroup G) (l : Finset G)
    (hl : ∀ x, x ∈ H ↔ x ∈ l) (g : G) :
    Nat.card H * Nat.card (MulAction.fixedBy (G ⧸ H) g) = ∑ a ∈ l, hits g a := by
  classical
  have := Fintype.ofFinite G
  rw [← Nat.card_prod,
    ← Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H (MulAction.fixedBy (G ⧸ H) g))]
  have e : ∀ x : G, x ∈ (QuotientGroup.mk ⁻¹' MulAction.fixedBy (G ⧸ H) g : Set G) ↔
      x⁻¹ * g * x ∈ l := fun x => by
    rw [← hl, Set.mem_preimage, MulAction.mem_fixedBy, eq_comm]
    change (x : G ⧸ H) = ((g * x : G) : G ⧸ H) ↔ _
    rw [QuotientGroup.eq, mul_assoc]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun x => x⁻¹ * g * x) (t := l)
      (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hits, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact ha

private lemma cardA : Nat.card A = 4 := by
  change Nat.card {x // x ∈ listA} = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

private lemma cardB : Nat.card B = 4 := by
  change Nat.card {x // x ∈ listB} = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

private lemma index_of (H : Subgroup S6) (h : Nat.card H = 4) : H.index = 180 := by
  have h1 := H.card_mul_index
  rw [h, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    show Nat.factorial 6 = 720 from rfl] at h1
  omega

/-- The passage "Counting orbits": `A` and `B` consist of the listed elements, have order 4 and
index 180, every element of `S6` fixes equally many left cosets of the one and of the other, and no
element of `S6` conjugates `A` to `B`. -/
theorem m1 :
    (A : Set S6) =
      {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
    (B : Set S6) =
      {1, swap 0 1 * swap 2 3, swap 0 1 * swap 4 5, swap 2 3 * swap 4 5} ∧
    Nat.card A = 4 ∧ Nat.card B = 4 ∧ A.index = 180 ∧ B.index = 180 ∧
    (∀ g : S6, Nat.card {c : S6 ⧸ A // g • c = c} = Nat.card {c : S6 ⧸ B // g • c = c}) ∧
    ¬ ∃ g : S6, MulAut.conj g • A = B := by
  refine ⟨by change ((listA : Finset S6) : Set S6) = _; simp [listA],
    by change ((listB : Finset S6) : Set S6) = _; simp [listB],
    cardA, cardB, index_of A cardA, index_of B cardB, fun g => ?_, ?_⟩
  · have hA := card_fixed A listA (fun _ => Iff.rfl) g
    have hB := card_fixed B listB (fun _ => Iff.rfl) g
    -- every product of two swaps is conjugate to `(1 2)(3 4)`; the conjugators are explicit
    have a2 : hits g (swap 0 2 * swap 1 3 : S6) = hits g (swap 0 1 * swap 2 3 : S6) := by
      rw [← hits_conj g (swap 0 1 * swap 2 3 : S6) (swap 1 2)]; congr 1; decide +kernel
    have a3 : hits g (swap 0 3 * swap 1 2 : S6) = hits g (swap 0 1 * swap 2 3 : S6) := by
      rw [← hits_conj g (swap 0 1 * swap 2 3 : S6) (swap 1 3)]; congr 1; decide +kernel
    have b2 : hits g (swap 0 1 * swap 4 5 : S6) = hits g (swap 0 1 * swap 2 3 : S6) := by
      rw [← hits_conj g (swap 0 1 * swap 2 3 : S6) (swap 2 4 * swap 3 5)]; congr 1; decide +kernel
    have b3 : hits g (swap 2 3 * swap 4 5 : S6) = hits g (swap 0 1 * swap 2 3 : S6) := by
      rw [← hits_conj g (swap 0 1 * swap 2 3 : S6) (swap 0 4 * swap 1 5)]; congr 1; decide +kernel
    have hs : ∑ a ∈ listA, hits g a = ∑ a ∈ listB, hits g a := by
      rw [listA, listB, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
        Finset.sum_insert (by decide +kernel), Finset.sum_singleton,
        Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
        Finset.sum_insert (by decide +kernel), Finset.sum_singleton, a2, a3, b2, b3]
    rw [cardA] at hA
    rw [cardB] at hB
    have : 4 * Nat.card (MulAction.fixedBy (S6 ⧸ A) g) =
        4 * Nat.card (MulAction.fixedBy (S6 ⧸ B) g) := by rw [hA, hB, hs]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
  · -- `A` fixes the letter `5`, so a conjugate of `A` fixes a letter; `B` fixes none
    rintro ⟨g, h⟩
    have hAfix : ∀ a ∈ listA, a 4 = 4 := by decide +kernel
    have hBfix : ∀ i : Fin 6, ∃ b ∈ listB, b i ≠ i := by decide +kernel
    obtain ⟨b, hb, hne⟩ := hBfix (g 4)
    have hb' : b ∈ MulAut.conj g • A := by rw [h]; exact hb
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_smul_pointwise_iff_exists _ _ _ |>.mp hb'
    apply hne
    simp [MulAut.smul_def, hAfix a ha]

/-- The passage "The index": a group of order 36 that acts transitively on four points contains an
element other than the identity that moves none of them. -/
theorem m2 (G X : Type*) [Group G] [MulAction G X] (hG : Nat.card G = 36) (hX : Nat.card X = 4)
    [MulAction.IsPretransitive G X] :
    ∃ g : G, g ≠ 1 ∧ ∀ x : X, g • x = x := by
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
  by_contra hne
  push Not at hne
  have hinj : Function.Injective (MulAction.toPermHom G X) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra h1
    obtain ⟨x, hx⟩ := hne g h1
    exact hx (congrArg (fun p : Perm X => p x) hg)
  have h := Nat.card_le_card_of_injective _ hinj
  rw [hG, Nat.card_perm, hX] at h
  exact absurd h (by decide)

/-- The passage "Fixed points": a group of order 9 that acts on 20 points fixes at least two of
them. -/
theorem m3 (G X : Type*) [Group G] [MulAction G X] (hG : Nat.card G = 9) (hX : Nat.card X = 20) :
    2 ≤ Nat.card {x : X // ∀ g : G, g • x = x} := by
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp : IsPGroup 3 G := IsPGroup.of_card (n := 2) (by rw [hG]; norm_num)
  have h := hp.card_modEq_card_fixedPoints X
  rw [hX] at h
  change 20 % 3 = Nat.card {x : X // ∀ g : G, g • x = x} % 3 at h
  omega

open Fibres in
/-- Counts on the cube for the pictures that are tried beside the text, for the rotation group `R` of the cube and the
faces, corners and `about d` (the rotations that leave the point `d` where it is) of the module
`Fibres`. Of the 24 rotations 1, 9 and 14 leave exactly 6, 2 and 0 faces where they are, and the
numbers of faces left add up to 24. Each face is left where it is by 4 rotations. For each long
diagonal (through a corner `d`) there are 3 rotations about it, no face is left where it is by all
three, and the corners left where they are by all three are exactly the two ends `d` and `-d`. -/
theorem m4 :
    Nat.card R = 24 ∧ faces.card = 6 ∧
    Nat.card {A : R // (faces.filter fun f => turn A f = f).card = 6} = 1 ∧
    Nat.card {A : R // (faces.filter fun f => turn A f = f).card = 2} = 9 ∧
    Nat.card {A : R // (faces.filter fun f => turn A f = f).card = 0} = 14 ∧
    ∑ A : R, (faces.filter fun f => turn A f = f).card = 24 ∧
    (∀ f ∈ faces, Nat.card {A : R // turn A f = f} = 4) ∧
    ∀ d ∈ corners, Nat.card (about d) = 3 ∧
      (¬ ∃ f ∈ faces, ∀ A ∈ about d, turn A f = f) ∧
      d ≠ -d ∧ ∀ v, (v ∈ corners ∧ ∀ A ∈ about d, turn A v = v) ↔ v = d ∨ v = -d := by
  obtain ⟨-, hR, hF, -, -, -, h4, h3, -⟩ := Fibres.m1
  refine ⟨hR, hF, ?_, ?_, ?_, by decide +kernel, fun f hf => h4 f hf f hf, fun d hd =>
    ⟨h3 d hd d hd, ?_, ?_, fun v => ⟨fun ⟨hv, h⟩ => ?_, ?_⟩⟩⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · revert d; decide +kernel
  · revert d; decide +kernel
  · have key : ∀ d ∈ corners, ∀ v ∈ corners, (∀ A ∈ about d, turn A v = v) → v = d ∨ v = -d := by
      decide +kernel
    exact key d hd v hv h
  · have hn : ∀ d ∈ corners, -d ∈ corners := by decide +kernel
    rintro (rfl | rfl)
    · exact ⟨hd, fun A hA => hA⟩
    · exact ⟨hn d hd, fun A hA => by rw [turn_neg, show turn A d = d from hA]⟩

end Arche.Developments.Levels.UniformFibres

#print axioms Arche.Developments.Levels.UniformFibres.m1
#print axioms Arche.Developments.Levels.UniformFibres.m2
#print axioms Arche.Developments.Levels.UniformFibres.m3
#print axioms Arche.Developments.Levels.UniformFibres.m4
