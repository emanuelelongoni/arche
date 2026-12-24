import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Lessons.Actions.RotationOfTuplesWithProductE

open Equiv.Perm VectorsProdEqOne
variable {G : Type*} [Group G] {n : ℕ} [NeZero n]

abbrev X (G : Type*) [Group G] (n : ℕ) := ↥(vectorsProdEqOne G n)
abbrev C (n : ℕ) := Multiplicative (Fin n)

omit [NeZero n] in
lemma reduce (t : X G n) (k : ℕ) : rotate t (k % n) = rotate t k := by
  apply Subtype.ext
  apply Subtype.ext
  change t.val.val.rotate (k % n) = t.val.val.rotate k
  simpa only [t.val.property] using t.val.val.rotate_mod k

local instance rotation : MulAction (C n) (X G n) where
  smul k t := rotate t k.toAdd.val
  one_smul t := rotate_zero t
  mul_smul i j t := by
    change rotate t (i.toAdd + j.toAdd).val =
      rotate (rotate t j.toAdd.val) i.toAdd.val
    rw [Fin.val_add, reduce, rotate_rotate, Nat.add_comm]

lemma fixed (t : X G n) : t ∈ MulAction.fixedPoints (C n) (X G n) ↔
    ∃ a : G, t.val.val = List.replicate n a ∧ a ^ n = 1 := by
  constructor
  · intro h
    have hr : rotate t 1 = t :=
      (reduce t 1).symm.trans (h (Multiplicative.ofAdd ⟨1 % n, Nat.mod_lt _ (NeZero.pos n)⟩))
    obtain ⟨a, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp
      (Subtype.ext_iff.mp (Subtype.ext_iff.mp hr))
    rw [t.val.property] at ha
    refine ⟨a, ha, ?_⟩
    rw [← List.prod_replicate, ← ha]
    exact t.property
  · rintro ⟨a, ha, _⟩ k
    apply Subtype.ext
    apply Subtype.ext
    change t.val.val.rotate k.toAdd.val = t.val.val
    rw [ha, List.rotate_replicate]

-- Rotate the forced first entry of Mathlib's vectorEquiv to the end.
def turn (G : Type*) [Group G] (m : ℕ) : Equiv.Perm (X G (m+1)) where
  toFun t := rotate t 1
  invFun t := rotate t m
  left_inv t := by dsimp; rw [rotate_rotate, Nat.add_comm 1 m, rotate_length]
  right_inv t := by dsimp; rw [rotate_rotate, rotate_length]

def complete (G : Type*) [Group G] (m : ℕ) :=
  (vectorEquiv G m).trans (turn G m)

lemma lastEntry (m : ℕ) (u : List.Vector G m) :
    (complete G m u).val.val = u.val ++ [u.val.prod⁻¹] := by
  change (u.val.prod⁻¹ :: u.val).rotate (0+1) = _
  rw [List.rotate_cons_succ, List.rotate_zero]

lemma conjugate (a : G) (l : List G) :
    (l ++ [a]).prod = a⁻¹ * (a :: l).prod * a := by
  simp

def constant (a : {a : G // a ^ n = 1}) :
    ↥(MulAction.fixedPoints (C n) (X G n)) :=
  ⟨⟨List.Vector.replicate n a.val, (List.prod_replicate n a.val).trans a.property⟩,
    (fixed _).mpr ⟨a.val, rfl, a.property⟩⟩

def generator (n : ℕ) [NeZero n] : C n := Multiplicative.ofAdd 1

open Fin.NatCast in
lemma generated (k : C n) : generator n ^ k.toAdd.val = k := by
  unfold generator
  rw [← ofAdd_nsmul, nsmul_one]
  exact congrArg Multiplicative.ofAdd (Fin.ext (Nat.mod_eq_of_lt k.toAdd.isLt))

lemma powers (m : ℕ) (z : ℤ) (t : X G (m+1)) :
    generator (m+1) ^ z • t = (turn G m ^ z) t := by
  let φ := MulAction.toPermHom (C (m+1)) (X G (m+1))
  have hg : φ (generator (m+1)) = turn G m :=
    Equiv.Perm.ext (fun u => reduce u 1)
  change φ (generator (m+1) ^ z) t = _
  rw [map_zpow, hg]

theorem certificate (G : Type*) [Group G] (m : ℕ) :
    (∀ u : List.Vector G m, (complete G m u).val.val = u.val ++ [u.val.prod⁻¹]) ∧
    (∀ [Fintype G], Fintype.card (X G (m+1)) = Fintype.card G ^ m) ∧
    (∀ a : G, ∀ l : List G, (l ++ [a]).prod = a⁻¹ * (a :: l).prod * a) ∧
    (∀ t : X G (m+1), rotate t (m+1) = t ∧ Function.Bijective (turn G m)) ∧
    (∀ k : C (m+1), ∀ t : X G (m+1), k • t = rotate t k.toAdd.val) ∧
    Nat.card (C (m+1)) = m+1 ∧
    (∀ k : C (m+1), generator (m+1) ^ k.toAdd.val = k) ∧
    (∀ z : ℤ, ∀ t : X G (m+1), generator (m+1) ^ z • t = (turn G m ^ z) t) ∧
    Function.Bijective (constant (G := G) (n := m+1)) := by
  refine ⟨lastEntry m, fun [Fintype G] => ?_, conjugate, fun t => ⟨rotate_length t, (turn G m).bijective⟩,
    fun _ _ => rfl, (show Nat.card (Fin (m+1)) = m+1 from Nat.card_fin _),
    generated, powers m, ?_, ?_⟩
  · exact (Fintype.card_congr (complete G m).symm).trans (card_vector m)
  · intro a b h
    exact Subtype.ext (List.replicate_right_injective (Nat.succ_ne_zero m)
      (congrArg (fun t : ↥(MulAction.fixedPoints (C (m+1)) (X G (m+1))) => t.val.val.val) h))
  · intro t
    obtain ⟨a, ha, h⟩ := (fixed t.val).mp t.property
    exact ⟨⟨a, h⟩, Subtype.ext (Subtype.ext (Subtype.ext ha.symm))⟩

#print axioms certificate

section Prime
variable {p : ℕ}

private lemma rootCount [Finite G] (hp : p.Prime) (hd : p ∣ Nat.card G) :
    p ∣ Nat.card {a : G // a ^ p = 1} := by
  classical
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ m =>
    let := Fintype.ofFinite G
    let : Fact (m+1).Prime := ⟨hp⟩
    -- s1–s4: complete the last entry, rotate, act and identify fixed tuples.
    obtain ⟨_, size, _, _, _, hc, _, _, bij⟩ := certificate G m
    have hx : m+1 ∣ Nat.card (X G (m+1)) := by
      rw [Nat.card_eq_fintype_card, size]
      rw [Nat.card_eq_fintype_card] at hd
      exact dvd_pow hd (by have := hp.one_lt; omega)
    -- s5: transfer divisibility through the fixed-point congruence.
    have hg : IsPGroup (m+1) (C (m+1)) :=
      IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hc)
    rw [Nat.card_congr (Equiv.ofBijective _ bij)]
    exact Nat.modEq_zero_iff_dvd.mp
      ((hg.card_modEq_card_fixedPoints (X G (m+1))).symm.trans hx.modEq_zero_nat)

theorem cauchyByRotation [Finite G] (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ a : G, orderOf a = p ∧ Nat.card (Subgroup.zpowers a) = p := by
  -- s1–s5: the identity gives a positive multiple of p.
  let R := {a : G // a ^ p = 1}
  let e : R := ⟨1, one_pow _⟩
  let : Nonempty R := ⟨e⟩
  have h : p ≤ Nat.card R := Nat.le_of_dvd Nat.card_pos (rootCount hp hd)
  -- s6: another constant tuple yields an element and its cyclic subgroup.
  let := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card] at h
  have : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (hp.one_lt.trans_le h)
  obtain ⟨a, ha⟩ := exists_ne e
  let : Fact p.Prime := ⟨hp⟩
  have ho : orderOf a.val = p := orderOf_eq_prime a.property (fun h => ha (Subtype.ext h))
  exact ⟨a.val, ho, (Nat.card_zpowers _).trans ho⟩

private lemma lagrangePowers [Finite G] (hp : p.Prime) (h : ∃ n : ℕ, Nat.card G = p ^ n)
    (x : G) : ∃ k : ℕ, orderOf x = p ^ k := by
  obtain ⟨n, hn⟩ := h
  have hd := (Subgroup.zpowers x).card_subgroup_dvd_card
  rw [Nat.card_zpowers, hn] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨k, hk⟩

theorem powersDirect [Finite G] (hp : p.Prime) :
    (∃ n : ℕ, Nat.card G = p ^ n) ↔ ∀ x : G, ∃ k : ℕ, orderOf x = p ^ k := by
  -- s1: Lagrange on each cyclic subgroup.
  refine ⟨lagrangePowers hp, fun h => ?_⟩
  -- s2: identify every prime divisor, including the vacuous case.
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro q hq hd
  obtain ⟨x, hx, _⟩ := cauchyByRotation hq hd
  obtain ⟨k, hk⟩ := h x
  exact (hq.pow_eq_iff.mp (hk.symm.trans hx)).1.symm

theorem powersContradiction [Finite G] (hp : p.Prime) :
    (∀ x : G, ∃ k : ℕ, orderOf x = p ^ k) ↔ ∃ n : ℕ, Nat.card G = p ^ n := by
  -- s1: Lagrange on each cyclic subgroup.
  refine ⟨fun h => ?_, lagrangePowers hp⟩
  -- s2: a counterexample has a forbidden prime divisor.
  by_contra hn
  have bad : ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card G ∧ q ≠ p := by
    by_contra! hq
    exact hn ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {q} => hq q)⟩
  obtain ⟨q, hq, hd, ne⟩ := bad
  obtain ⟨x, hx, _⟩ := cauchyByRotation hq hd
  obtain ⟨k, hk⟩ := h x
  exact ne (hq.pow_eq_iff.mp (hk.symm.trans hx)).1.symm

#print axioms cauchyByRotation
#print axioms powersDirect
#print axioms powersContradiction
end Prime

section Counts
variable {p : ℕ}

private lemma deleted {T : Type*} [Finite T] (e : T) :
    Nat.card {x : T // x ≠ e} = Nat.card T - 1 := by
  classical
  let := Fintype.ofFinite T
  simp only [Nat.card_eq_fintype_card, Ne, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

abbrev Blocks (G : Type*) [Group G] (p : ℕ) := {P : Subgroup G // Nat.card P = p}
abbrev Elements (G : Type*) [Group G] (p : ℕ) := {x : G // orderOf x = p}

theorem partitionByGenerator (G : Type*) [Group G] (hp : p.Prime) :
    (∀ P : Blocks G p, Nat.card {x : P.val // x ≠ 1} = p - 1 ∧
      ∀ x : G, x ∈ P.val → x ≠ 1 → orderOf x = p ∧ Subgroup.zpowers x = P.val) ∧
    (∀ x : Elements G p, ∃! P : Blocks G p, x.val ∈ P.val) ∧
    (∀ P Q : Blocks G p, P ≠ Q → ∀ x : G, x ∈ P.val → x ∈ Q.val → x = 1) ∧
    (Finite (Elements G p) → Finite (Blocks G p) ∧
      Nat.card (Elements G p) = (p - 1) * Nat.card (Blocks G p)) := by
  classical
  have fin (P : Blocks G p) : Finite P.val :=
    Nat.finite_of_card_ne_zero (P.property.trans_ne hp.ne_zero)
  have s1 (P : Blocks G p) (x : G) (hx : x ∈ P.val) (hne : x ≠ 1) :
      orderOf x = p ∧ Subgroup.zpowers x = P.val := by
    have := fin P
    have le := Subgroup.zpowers_le_of_mem hx
    have hd := Subgroup.card_dvd_of_le le
    rw [Nat.card_zpowers, P.property] at hd
    have ho := (Nat.dvd_prime hp).mp hd |>.resolve_left (mt orderOf_eq_one_iff.mp hne)
    exact ⟨ho, Subgroup.eq_of_le_of_card_ge le (by rw [Nat.card_zpowers, ho, P.property])⟩
  have size (P : Blocks G p) : Nat.card {x : P.val // x ≠ 1} = p - 1 := by
    have := fin P
    rw [deleted, P.property]
  let f (x : Elements G p) : Blocks G p :=
    ⟨Subgroup.zpowers x.val, (Nat.card_zpowers _).trans x.property⟩
  have ne (x : Elements G p) : x.val ≠ 1 :=
    fun h => hp.ne_one (x.property.symm.trans (orderOf_eq_one_iff.mpr h))
  have s2 (x : Elements G p) (P : Blocks G p) (hx : x.val ∈ P.val) : f x = P :=
    Subtype.ext (s1 P _ hx (ne x)).2
  refine ⟨fun P => ⟨size P, s1 P⟩, fun x => ⟨f x, Subgroup.mem_zpowers _, fun P h =>
    (s2 x P h).symm⟩, ?_, ?_⟩
  · intro P Q h x hx hy
    by_contra hn
    exact h (Subtype.ext ((s1 P x hx hn).2.symm.trans (s1 Q x hy hn).2))
  -- s3: each fibre is the subgroup with its identity deleted.
  intro hfin
  have fibre (P : Blocks G p) : Nat.card {x // f x = P} = p - 1 := by
    let e : {x // f x = P} ≃ {x : P.val // x ≠ 1} := {
      toFun := fun x => ⟨⟨x.val.val, by
        exact (congrArg (fun Q : Blocks G p => x.val.val ∈ Q.val) x.property).mp
          (Subgroup.mem_zpowers _)⟩,
        fun h => ne x.val (congrArg Subtype.val h)⟩
      invFun := fun y => by
        have hn : y.val.val ≠ 1 := fun h => y.property (Subtype.ext h)
        exact ⟨⟨y.val.val, (s1 P _ y.val.property hn).1⟩, s2 _ P y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (size P)
  have onto : Function.Surjective f := by
    intro P
    have pos : 0 < Nat.card {x // f x = P} := by rw [fibre]; exact Nat.sub_pos_of_lt hp.one_lt
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨_, x.property⟩
  have := Finite.of_surjective f onto
  let := Fintype.ofFinite (Blocks G p)
  refine ⟨inferInstance, ?_⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [fibre, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    Nat.mul_comm]

#print axioms partitionByGenerator
end Counts

theorem solutionsByFixedTuples [Finite G] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    p ∣ Nat.card {x : G // x ^ p = 1} ∧
    Nat.card (Elements G p) ≡ p - 1 [MOD p] ∧
    p - 1 ≤ Nat.card (Elements G p) ∧ Nat.card (Blocks G p) ≡ 1 [MOD p] := by
  let R := {x : G // x ^ p = 1}
  let e : R := ⟨1, one_pow _⟩
  have : Nonempty R := ⟨e⟩
  have s1 : p ∣ Nat.card R := rootCount hp hd
  -- s2: remove the identity from the roots.
  have : Fact p.Prime := ⟨hp⟩
  let eqv : {x : R // x ≠ e} ≃ Elements G p := {
    toFun := fun x => ⟨x.val.val, orderOf_eq_prime x.val.property
      (fun h => x.property (Subtype.ext h))⟩
    invFun := fun y => ⟨⟨y.val, orderOf_dvd_iff_pow_eq_one.mp y.property.dvd⟩,
      fun h => hp.ne_one (y.property.symm.trans
        (orderOf_eq_one_iff.mpr (congrArg Subtype.val h)))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have count := (Nat.card_congr eqv).symm.trans (deleted e)
  have lower := Nat.le_of_dvd Nat.card_pos s1
  have hpos := hp.pos
  have plus : Nat.card (Elements G p) + 1 ≡ 0 [MOD p] := by
    rw [count, Nat.sub_add_cancel (hpos.trans_le lower)]
    exact s1.modEq_zero_nat
  refine ⟨s1, Nat.ModEq.add_right_cancel' 1 ?_, by omega, ?_⟩
  · rw [Nat.sub_add_cancel hpos]
    exact plus.trans (dvd_refl p).modEq_zero_nat.symm
  -- s3: adding t to (p-1)t gives pt, so cancel the common summand.
  have blocks := ((partitionByGenerator G hp).2.2.2 inferInstance).2
  apply Nat.ModEq.add_left_cancel' (Nat.card (Elements G p))
  apply Nat.ModEq.trans _ plus.symm
  rw [blocks, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  exact (dvd_mul_right p _).modEq_zero_nat

#print axioms solutionsByFixedTuples

end Arche.Lessons.Actions.RotationOfTuplesWithProductE
