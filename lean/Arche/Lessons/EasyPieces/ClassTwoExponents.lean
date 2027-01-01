import Mathlib

/-! Certificate of `x.grp.pgroups.class-two-and-order-p-cubed.15.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.ClassTwoExponents

open scoped commutatorElement IsMulCommutative

namespace Ex50

variable {G : Type*} [Group G]

/-- Every commutator lies in the centre under the hypothesis `G' ≤ Z(G)`. -/
lemma commutator_mem_center (hG : commutator G ≤ Subgroup.center G) (x y : G) :
    ⁅x, y⁆ ∈ Subgroup.center G :=
  hG (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

/-- Under `G' ≤ Z(G)`, `x` commutes with `[x, y]`. -/
lemma commutator_commute_left (hG : commutator G ≤ Subgroup.center G) (x y : G) :
    Commute x ⁅x, y⁆ :=
  Subgroup.mem_center_iff.mp (commutator_mem_center hG x y) x

/-- The identity `[xⁿ, y] = [x, y]ⁿ` when `[x, y]` is central. -/
lemma commutator_pow_left (hG : commutator G ≤ Subgroup.center G) (x y : G) (n : ℕ) :
    ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n :=
  (Commute.commutatorElement_pow_left (commutator_commute_left hG x y) n).symm

/-- If every `xⁿ` is central, every commutator has `n`-th power `1`. -/
lemma commutator_pow_eq_one_of_pow_mem_center
    (hG : commutator G ≤ Subgroup.center G) (n : ℕ)
    (hx : ∀ x : G, x ^ n ∈ Subgroup.center G) (x y : G) :
    ⁅x, y⁆ ^ n = 1 := by
  rw [← commutator_pow_left hG x y n]
  exact commutatorElement_eq_one_iff_commute.mpr
    (Subgroup.mem_center_iff.mp (hx x) y).symm

/-- If every `xⁿ` is central, every element of `G'` has `n`-th power `1`. -/
lemma commutator_pow_eq_one_of_pow_mem_center_all
    (hG : commutator G ≤ Subgroup.center G) (n : ℕ)
    (hx : ∀ x : G, x ^ n ∈ Subgroup.center G) :
    ∀ c : commutator G, (c : G) ^ n = 1 := by
  have hP : ∀ (g : G) (hg : g ∈ Subgroup.closure (commutatorSet G)), g ^ n = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hxmem =>
        obtain ⟨a, b, h⟩ := hxmem
        rw [← h]
        exact commutator_pow_eq_one_of_pow_mem_center hG n hx a b
    | one => simp
    | mul x y hxmem hymem ihx ihy =>
        have hx_cent : x ∈ Subgroup.center G := hG (by rwa [commutator_eq_closure])
        have hy_cent : y ∈ Subgroup.center G := hG (by rwa [commutator_eq_closure])
        have hcomm : Commute x y := (Subgroup.mem_center_iff.mp hx_cent y).symm
        rw [hcomm.mul_pow n, ihx, ihy, mul_one]
    | inv x hxmem ihx =>
        rw [inv_pow, ihx, inv_one]
  intro c
  exact hP (c : G) (by rw [← commutator_eq_closure]; exact c.2)

/-- Conversely, if every element of `G'` has `n`-th power `1`, every `xⁿ` is central. -/
lemma pow_mem_center_of_commutator_pow_eq_one
    (hG : commutator G ≤ Subgroup.center G) (n : ℕ)
    (h : ∀ c : commutator G, (c : G) ^ n = 1) :
    ∀ x : G, x ^ n ∈ Subgroup.center G := by
  intro x
  rw [Subgroup.mem_center_iff]
  intro y
  have hmem : ⁅x, y⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have hc : ⁅x, y⁆ ^ n = 1 := h ⟨⁅x, y⁆, hmem⟩
  have hcomm : ⁅x ^ n, y⁆ = 1 := by
    rw [commutator_pow_left hG x y n, hc]
  exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm

/-- The equivalence in part (a), for every `n`. -/
lemma pow_mem_center_iff (hG : commutator G ≤ Subgroup.center G) (n : ℕ) :
    (∀ x : G, x ^ n ∈ Subgroup.center G) ↔
      (∀ c : commutator G, (c : G) ^ n = 1) :=
  ⟨commutator_pow_eq_one_of_pow_mem_center_all hG n,
    pow_mem_center_of_commutator_pow_eq_one hG n⟩

/-- `(xZ)ⁿ = Z` in the quotient iff `xⁿ ∈ Z(G)`. -/
lemma quotient_pow_eq_one_iff (n : ℕ) (x : G) :
    ((x : G ⧸ Subgroup.center G) ^ n = 1) ↔ x ^ n ∈ Subgroup.center G := by
  have hpow : ((x ^ n : G) : G ⧸ Subgroup.center G) = (x : G ⧸ Subgroup.center G) ^ n :=
    map_pow (QuotientGroup.mk' (Subgroup.center G)) x n
  rw [← QuotientGroup.eq_one_iff (N := Subgroup.center G) (x ^ n), hpow]

/-- For every `n`, all `n`-th powers of cosets are trivial iff all elements of `G'`
have `n`-th power `1`. -/
lemma quotient_forall_pow_iff (hG : commutator G ≤ Subgroup.center G) (n : ℕ) :
    (∀ x : G, (x : G ⧸ Subgroup.center G) ^ n = 1) ↔
      (∀ c : commutator G, (c : G) ^ n = 1) := by
  rw [← pow_mem_center_iff hG n]
  exact forall_congr' fun x => quotient_pow_eq_one_iff n x

/-- The same statement with the universal quantifier ranging over all elements of the
quotient. -/
lemma quotient_forall_pow_iff_all (hG : commutator G ≤ Subgroup.center G) (n : ℕ) :
    (∀ v : G ⧸ Subgroup.center G, v ^ n = 1) ↔
      (∀ c : commutator G, (c : G) ^ n = 1) := by
  rw [← quotient_forall_pow_iff hG n]
  constructor
  · intro h x
    exact h _
  · intro h v
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) v
    simpa using h x

/-- `cⁿ = 1` in the commutator subgroup iff its image in `G` has `n`-th power `1`. -/
lemma subtype_pow_eq_one_iff (c : commutator G) (n : ℕ) :
    c ^ n = 1 ↔ (c : G) ^ n = 1 := by
  constructor
  · intro hc
    rw [← Subgroup.coe_pow, hc]
    simp
  · intro hc
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact hc

/-- Finite exponent of the quotient is equivalent to finite exponent of `G'`. -/
lemma exponentExists_iff (hG : commutator G ≤ Subgroup.center G) :
    Monoid.ExponentExists (G ⧸ Subgroup.center G) ↔
      Monoid.ExponentExists (commutator G) := by
  constructor
  · rintro ⟨n, hnpos, hn⟩
    refine ⟨n, hnpos, ?_⟩
    have h1 : ∀ c : commutator G, (c : G) ^ n = 1 :=
      (quotient_forall_pow_iff_all hG n).mp (fun v => hn v)
    intro c
    exact (subtype_pow_eq_one_iff c n).mpr (h1 c)
  · rintro ⟨n, hnpos, hn⟩
    refine ⟨n, hnpos, ?_⟩
    have h1 : ∀ c : commutator G, (c : G) ^ n = 1 :=
      fun c => (subtype_pow_eq_one_iff c n).mp (hn c)
    intro v
    exact (quotient_forall_pow_iff_all hG n).mpr h1 v

/-- The exponents of `G/Z(G)` and `G'` are equal. -/
lemma exponent_eq (hG : commutator G ≤ Subgroup.center G) :
    Monoid.exponent (G ⧸ Subgroup.center G) =
      Monoid.exponent (commutator G) := by
  have hforall : ∀ n : ℕ,
      (∀ v : G ⧸ Subgroup.center G, v ^ n = 1) ↔
        (∀ c : commutator G, c ^ n = 1) := by
    intro n
    rw [quotient_forall_pow_iff_all hG n]
    exact forall_congr' fun c => (subtype_pow_eq_one_iff c n).symm
  by_cases hV : Monoid.ExponentExists (G ⧸ Subgroup.center G)
  · have hC : Monoid.ExponentExists (commutator G) := by
      obtain ⟨n, hnpos, hn⟩ := hV
      exact ⟨n, hnpos, (hforall n).mp hn⟩
    apply le_antisymm
    · apply Monoid.exponent_min' (n := Monoid.exponent (commutator G))
      · exact Monoid.exponent_pos.mpr hC
      · intro v
        exact (hforall (Monoid.exponent (commutator G))).mpr
          (fun c => Monoid.pow_exponent_eq_one c) v
    · apply Monoid.exponent_min' (n := Monoid.exponent (G ⧸ Subgroup.center G))
      · exact Monoid.exponent_pos.mpr hV
      · intro c
        exact (hforall (Monoid.exponent (G ⧸ Subgroup.center G))).mp
          (fun v => Monoid.pow_exponent_eq_one v) c
  · have hC : ¬ Monoid.ExponentExists (commutator G) := by
      intro hC
      obtain ⟨n, hnpos, hn⟩ := hC
      exact hV ⟨n, hnpos, (hforall n).mpr hn⟩
    rw [Monoid.exponent_eq_zero_iff.mpr hV, Monoid.exponent_eq_zero_iff.mpr hC]

/-- Multiplication on the right by a central element does not change a commutator. -/
lemma commutator_mul_right_of_mem_center {x y z : G}
    (hz : z ∈ Subgroup.center G) :
    ⁅x, y * z⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  have hcomm : Commute x z := Subgroup.mem_center_iff.mp hz x
  rw [commutatorElement_eq_one_iff_commute.mpr hcomm]
  simp

/-- Multiplication on the left by a central element does not change a commutator. -/
lemma commutator_mul_left_of_mem_center {x y z : G}
    (hz : z ∈ Subgroup.center G) :
    ⁅x * z, y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul]
  have hcomm : Commute z y := (Subgroup.mem_center_iff.mp hz y).symm
  rw [commutatorElement_eq_one_iff_commute.mpr hcomm]
  simp

/-- The commutators are parametrised by pairs of cosets modulo the centre. -/
lemma exists_surjection_quotient_prod_commutatorSet
    (hG : commutator G ≤ Subgroup.center G) :
    ∃ F : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → commutatorSet G,
      Function.Surjective F := by
  classical
  let q : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective (Subgroup.center G)
  let sec : G ⧸ Subgroup.center G → G := Function.surjInv hq
  have hsec : ∀ u, q (sec u) = u := fun u => Function.surjInv_eq hq u
  let F : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → commutatorSet G :=
    fun p => ⟨⁅sec p.1, sec p.2⁆, commutator_mem_commutatorSet (sec p.1) (sec p.2)⟩
  refine ⟨F, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨a, b, rfl⟩ := hc
  refine ⟨(q a, q b), ?_⟩
  apply Subtype.ext
  change ⁅sec (q a), sec (q b)⁆ = ⁅a, b⁆
  have hza : ∃ z ∈ Subgroup.center G, a * z = sec (q a) :=
    (QuotientGroup.mk'_eq_mk' (N := Subgroup.center G)).mp (hsec (q a)).symm
  obtain ⟨za, hza_mem, hza⟩ := hza
  have hzb : ∃ z ∈ Subgroup.center G, b * z = sec (q b) :=
    (QuotientGroup.mk'_eq_mk' (N := Subgroup.center G)).mp (hsec (q b)).symm
  obtain ⟨zb, hzb_mem, hzb⟩ := hzb
  rw [← hza, ← hzb, commutator_mul_left_of_mem_center hza_mem,
    commutator_mul_right_of_mem_center hzb_mem]

/-- Finitely many commutators when the quotient by the centre is finite. -/
lemma finite_commutatorSet_of_finite_quotient
    (hG : commutator G ≤ Subgroup.center G)
    (hfin : Finite (G ⧸ Subgroup.center G)) :
    Finite (commutatorSet G) := by
  obtain ⟨F, hF⟩ := exists_surjection_quotient_prod_commutatorSet hG
  haveI : Finite (G ⧸ Subgroup.center G) := hfin
  exact Finite.of_surjective F hF

/-- The cardinality of the commutator set is at most `|G/Z(G)|²`. -/
lemma card_commutatorSet_le (hG : commutator G ≤ Subgroup.center G)
    (hfin : Finite (G ⧸ Subgroup.center G)) :
    Nat.card (commutatorSet G) ≤ Nat.card (G ⧸ Subgroup.center G) ^ 2 := by
  obtain ⟨F, hF⟩ := exists_surjection_quotient_prod_commutatorSet hG
  haveI : Finite (G ⧸ Subgroup.center G) := hfin
  calc Nat.card (commutatorSet G)
      ≤ Nat.card ((G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G)) :=
        Nat.card_le_card_of_surjective F hF
    _ = Nat.card (G ⧸ Subgroup.center G) ^ 2 := by rw [Nat.card_prod, sq]

/-- Part (b): if `G/Z(G)` is finite then `G'` is finite. -/
lemma finite_commutator_of_finite_quotient
    (hG : commutator G ≤ Subgroup.center G)
    (hfin : Finite (G ⧸ Subgroup.center G)) :
    Finite (commutator G) := by
  haveI : Finite (commutatorSet G) := finite_commutatorSet_of_finite_quotient hG hfin
  infer_instance

/-- The explicit bound `|G'| ≤ m^{|G/Z(G)|²}` from the solution. -/
lemma card_commutator_bound (hG : commutator G ≤ Subgroup.center G)
    (hfin : Finite (G ⧸ Subgroup.center G)) :
    Nat.card (commutator G) ≤
      (Monoid.exponent (G ⧸ Subgroup.center G)) ^
        (Nat.card (G ⧸ Subgroup.center G) ^ 2) := by
  haveI : Finite (G ⧸ Subgroup.center G) := hfin
  haveI : Finite (commutatorSet G) := finite_commutatorSet_of_finite_quotient hG hfin
  haveI : Finite (commutator G) := finite_commutator_of_finite_quotient hG hfin
  haveI : IsMulCommutative (commutator G) := by
    refine IsMulCommutative.of_comm fun c d => ?_
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp (hG c.2) (d : G)).symm
  have hdvd : Nat.card (commutator G) ∣
      Monoid.exponent (commutator G) ^ Group.rank (commutator G) :=
    card_dvd_exponent_pow_rank (commutator G)
  have hEq : Monoid.exponent (G ⧸ Subgroup.center G) =
      Monoid.exponent (commutator G) := exponent_eq hG
  rw [← hEq] at hdvd
  have hrank1 : Group.rank (commutator G) ≤ Nat.card (commutatorSet G) :=
    Subgroup.rank_commutator_le_card G
  have hrank2 : Nat.card (commutatorSet G) ≤
      Nat.card (G ⧸ Subgroup.center G) ^ 2 := card_commutatorSet_le hG hfin
  have hrank : Group.rank (commutator G) ≤
      Nat.card (G ⧸ Subgroup.center G) ^ 2 := hrank1.trans hrank2
  have hVpos : 0 < Monoid.exponent (G ⧸ Subgroup.center G) :=
    Monoid.exponent_pos.mpr Monoid.ExponentExists.of_finite
  have hpow : Monoid.exponent (G ⧸ Subgroup.center G) ^ Group.rank (commutator G) ≤
      Monoid.exponent (G ⧸ Subgroup.center G) ^
        (Nat.card (G ⧸ Subgroup.center G) ^ 2) :=
    Nat.pow_le_pow_right hVpos hrank
  exact (Nat.le_of_dvd (pow_pos hVpos _) hdvd).trans hpow

end Ex50

theorem main (G : Type*) [Group G]
    (hG : commutator G ≤ Subgroup.center G) :
    (∀ n : ℕ, 1 ≤ n →
      ((∀ x : G, x ^ n ∈ Subgroup.center G) ↔
        (∀ c : commutator G, (c : G) ^ n = 1))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((∀ x : G, (x : G ⧸ Subgroup.center G) ^ n = 1) ↔
        (∀ c : commutator G, (c : G) ^ n = 1))) ∧
    (Monoid.ExponentExists (G ⧸ Subgroup.center G) ↔
      Monoid.ExponentExists (commutator G)) ∧
    Monoid.exponent (G ⧸ Subgroup.center G) = Monoid.exponent (commutator G) ∧
    (Finite (G ⧸ Subgroup.center G) → Finite (commutator G)) ∧
    (Finite (G ⧸ Subgroup.center G) →
      Nat.card (commutator G) ≤
        (Monoid.exponent (G ⧸ Subgroup.center G)) ^
          (Nat.card (G ⧸ Subgroup.center G) ^ 2)) ∧
    (Finite (G ⧸ Subgroup.center G) →
      Monoid.ExponentExists (G ⧸ Subgroup.center G) ∧
        Monoid.exponent (G ⧸ Subgroup.center G) ∣ Nat.card (G ⧸ Subgroup.center G)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _hn
    exact Ex50.pow_mem_center_iff hG n
  · intro n _hn
    exact Ex50.quotient_forall_pow_iff hG n
  · exact Ex50.exponentExists_iff hG
  · exact Ex50.exponent_eq hG
  · intro hfin
    exact Ex50.finite_commutator_of_finite_quotient hG hfin
  · intro hfin
    exact Ex50.card_commutator_bound hG hfin
  · intro hfin
    haveI : Finite (G ⧸ Subgroup.center G) := hfin
    exact ⟨Monoid.ExponentExists.of_finite, Group.exponent_dvd_nat_card⟩

end Arche.Lessons.EasyPieces.ClassTwoExponents
