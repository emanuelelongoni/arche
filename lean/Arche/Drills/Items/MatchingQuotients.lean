import Arche.Drills.Items.InAndOut
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion

set_option autoImplicit false

namespace Arche.Drills.Items.MatchingQuotients

open Arche.Drills.Items.InAndOut (S3 C)

/-!
Certificates for the drills of `library/drills/dev.grp.products.goursat.matching-quotients.yaml`.

`S₃` is `Equiv.Perm (Fin 3)`, with the things `0, 1, 2` in place of `1, 2, 3`. The quaternion group
is `QuaternionGroup 2`, where `i = a 1`, `-1 = a 2` and `j = xa 0`. The residues modulo `n` under
addition are `ZMod n`, or, written as a multiplicative group, `C n = Multiplicative (ZMod n)`.
-/

/-- The quaternion group. -/
abbrev Q8 : Type := QuaternionGroup 2

/-! ### The four subgroups of a subgroup of pairs -/

section Traces

variable {G H : Type*} [Group G] [Group H]

/-- The first entries of the pairs in `L`. -/
def firsts (L : Subgroup (G × H)) : Subgroup G := L.map (MonoidHom.fst G H)

/-- The second entries of the pairs in `L`. -/
def seconds (L : Subgroup (G × H)) : Subgroup H := L.map (MonoidHom.snd G H)

/-- The elements `a` with `(a, e)` in `L`. -/
def firstAxis (L : Subgroup (G × H)) : Subgroup G := L.comap (MonoidHom.inl G H)

/-- The elements `b` with `(e, b)` in `L`. -/
def secondAxis (L : Subgroup (G × H)) : Subgroup H := L.comap (MonoidHom.inr G H)

theorem mem_firsts {L : Subgroup (G × H)} {a : G} : a ∈ firsts L ↔ ∃ b, (a, b) ∈ L :=
  ⟨by rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨b, h⟩, fun ⟨b, h⟩ => ⟨(a, b), h, rfl⟩⟩

theorem mem_seconds {L : Subgroup (G × H)} {b : H} : b ∈ seconds L ↔ ∃ a, (a, b) ∈ L :=
  ⟨by rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨a, h⟩, fun ⟨a, h⟩ => ⟨(a, b), h, rfl⟩⟩

theorem mem_firstAxis {L : Subgroup (G × H)} {a : G} : a ∈ firstAxis L ↔ (a, 1) ∈ L := Iff.rfl

theorem mem_secondAxis {L : Subgroup (G × H)} {b : H} : b ∈ secondAxis L ↔ (1, b) ∈ L := Iff.rfl

theorem firstAxis_le (L : Subgroup (G × H)) : firstAxis L ≤ firsts L :=
  fun _ h => mem_firsts.2 ⟨1, h⟩

/-- `|L| = |B| · |A₀|`: each second entry stands next to equally many first ones. -/
theorem card_by_seconds (L : Subgroup (G × H)) :
    Nat.card L = Nat.card (seconds L) * Nat.card (firstAxis L) := by
  let f : L →* H := (MonoidHom.snd G H).comp L.subtype
  have r : f.range = seconds L := by
    rw [seconds, MonoidHom.range_comp, Subgroup.range_subtype]
  have k : Nat.card f.ker = Nat.card (firstAxis L) := Nat.card_congr
    { toFun := fun x => ⟨x.1.1.1, by
        have h : x.1.1.2 = 1 := x.2
        have m := x.1.2
        change (x.1.1.1, 1) ∈ L
        rw [← h]; exact m⟩
      invFun := fun a => ⟨⟨(a.1, 1), a.2⟩, rfl⟩
      left_inv := fun x => by
        have h : x.1.1.2 = 1 := x.2
        exact Subtype.ext (Subtype.ext (Prod.ext rfl h.symm))
      right_inv := fun _ => rfl }
  rw [← Subgroup.card_mul_index f.ker, Subgroup.index_ker, r, k, mul_comm]

/-- `|L| = |A| · |B₀|`: each first entry stands next to equally many second ones. -/
theorem card_by_firsts (L : Subgroup (G × H)) :
    Nat.card L = Nat.card (firsts L) * Nat.card (secondAxis L) := by
  let f : L →* G := (MonoidHom.fst G H).comp L.subtype
  have r : f.range = firsts L := by
    rw [firsts, MonoidHom.range_comp, Subgroup.range_subtype]
  have k : Nat.card f.ker = Nat.card (secondAxis L) := Nat.card_congr
    { toFun := fun x => ⟨x.1.1.2, by
        have h : x.1.1.1 = 1 := x.2
        have m := x.1.2
        change (1, x.1.1.2) ∈ L
        rw [← h]; exact m⟩
      invFun := fun a => ⟨⟨(1, a.1), a.2⟩, rfl⟩
      left_inv := fun x => by
        have h : x.1.1.1 = 1 := x.2
        exact Subtype.ext (Subtype.ext (Prod.ext h.symm rfl))
      right_inv := fun _ => rfl }
  rw [← Subgroup.card_mul_index f.ker, Subgroup.index_ker, r, k, mul_comm]

/-- If `(a, b)` is in `L`, the first entries next to `b` are the `a x` with `(x, e)` in `L`. -/
theorem partners {L : Subgroup (G × H)} {a : G} {b : H} (h : (a, b) ∈ L) (a' : G) :
    (a', b) ∈ L ↔ ∃ x, (x, 1) ∈ L ∧ a' = a * x := by
  constructor
  · intro h'
    refine ⟨a⁻¹ * a', ?_, by simp⟩
    simpa using L.mul_mem (L.inv_mem h) h'
  · rintro ⟨x, hx, rfl⟩
    simpa using L.mul_mem h hx

/-- Goursat's lemma: the elements `a` with `(a, e)` in `L` are normal among the first entries, the
elements `b` with `(e, b)` in `L` are normal among the second entries, and there is an isomorphism
between the quotients such that `L` consists of the pairs with corresponding cosets. -/
theorem match_quotients (L : Subgroup (G × H)) :
    ∃ (_ : ((firstAxis L).subgroupOf (firsts L)).Normal)
      (_ : ((secondAxis L).subgroupOf (seconds L)).Normal)
      (θ : firsts L ⧸ (firstAxis L).subgroupOf (firsts L) ≃*
        seconds L ⧸ (secondAxis L).subgroupOf (seconds L)),
      ∀ (a : firsts L) (b : seconds L), ((a : G), (b : H)) ∈ L ↔
        θ (QuotientGroup.mk a) = QuotientGroup.mk b := by
  have n1 : ((firstAxis L).subgroupOf (firsts L)).Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨b, hb⟩ := mem_firsts.1 a.2
    have h : ((x : G), (1 : H)) ∈ L := hx
    change ((a : G) * x * (a : G)⁻¹, (1 : H)) ∈ L
    simpa using L.mul_mem (L.mul_mem hb h) (L.inv_mem hb)
  have n2 : ((secondAxis L).subgroupOf (seconds L)).Normal := by
    refine ⟨fun x hx b => ?_⟩
    obtain ⟨a, ha⟩ := mem_seconds.1 b.2
    have h : ((1 : G), (x : H)) ∈ L := hx
    change ((1 : G), (b : H) * x * (b : H)⁻¹) ∈ L
    simpa using L.mul_mem (L.mul_mem ha h) (L.inv_mem ha)
  let p : L →* firsts L := (MonoidHom.fst G H).subgroupMap L
  let q : L →* seconds L := (MonoidHom.snd G H).subgroupMap L
  let P := (QuotientGroup.mk' ((firstAxis L).subgroupOf (firsts L))).comp p
  let Q := (QuotientGroup.mk' ((secondAxis L).subgroupOf (seconds L))).comp q
  have sP : Function.Surjective P :=
    (QuotientGroup.mk'_surjective _).comp ((MonoidHom.fst G H).subgroupMap_surjective L)
  have sQ : Function.Surjective Q :=
    (QuotientGroup.mk'_surjective _).comp ((MonoidHom.snd G H).subgroupMap_surjective L)
  have kP : ∀ x : L, x ∈ P.ker ↔ (x.1.1, (1 : H)) ∈ L := fun x =>
    QuotientGroup.eq_one_iff (N := (firstAxis L).subgroupOf (firsts L)) (p x)
  have kQ : ∀ x : L, x ∈ Q.ker ↔ ((1 : G), x.1.2) ∈ L := fun x =>
    QuotientGroup.eq_one_iff (N := (secondAxis L).subgroupOf (seconds L)) (q x)
  have k : P.ker = Q.ker := by
    ext x
    rw [kP, kQ]
    constructor
    · intro h
      have e : (x.1.1, (1 : H))⁻¹ * x.1 = (1, x.1.2) := by ext <;> simp
      exact e ▸ L.mul_mem (L.inv_mem h) x.2
    · intro h
      have e : x.1 * ((1 : G), x.1.2)⁻¹ = (x.1.1, 1) := by ext <;> simp
      exact e ▸ L.mul_mem x.2 (L.inv_mem h)
  let θ := (QuotientGroup.quotientKerEquivOfSurjective P sP).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq k).trans (QuotientGroup.quotientKerEquivOfSurjective Q sQ))
  have hθ : ∀ x : L, θ (P x) = Q x := fun x => by
    have : (QuotientGroup.quotientKerEquivOfSurjective P sP).symm (P x) = QuotientGroup.mk x := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change QuotientGroup.quotientKerEquivOfSurjective Q sQ (QuotientGroup.quotientMulEquivOfEq k
      ((QuotientGroup.quotientKerEquivOfSurjective P sP).symm (P x))) = _
    rw [this]; rfl
  refine ⟨n1, n2, θ, fun a b => ?_⟩
  obtain ⟨b', hb'⟩ := mem_firsts.1 a.2
  have e : θ (QuotientGroup.mk a) = QuotientGroup.mk (⟨b', mem_seconds.2 ⟨_, hb'⟩⟩ : seconds L) :=
    hθ ⟨((a : G), b'), hb'⟩
  rw [e, QuotientGroup.eq]
  change _ ↔ ((1 : G), b'⁻¹ * (b : H)) ∈ L
  constructor
  · intro h; simpa using L.mul_mem (L.inv_mem hb') h
  · intro h; simpa using L.mul_mem hb' h

/-- The number of elements of the common quotient. -/
noncomputable def quotientSize (L : Subgroup (G × H)) : ℕ := (firstAxis L).relIndex (firsts L)

/-- `L` is a product exactly when the common quotient has one element. -/
theorem product_iff (L : Subgroup (G × H)) :
    (∃ (A : Subgroup G) (B : Subgroup H), L = A.prod B) ↔ quotientSize L = 1 := by
  rw [quotientSize, Subgroup.relIndex_eq_one]
  constructor
  · rintro ⟨A, B, rfl⟩ a ha
    obtain ⟨b, h⟩ := mem_firsts.1 ha
    exact ⟨h.1, B.one_mem⟩
  · intro h
    refine ⟨firsts L, seconds L, le_antisymm ?_ ?_⟩
    · rintro ⟨a, b⟩ m
      exact ⟨mem_firsts.2 ⟨b, m⟩, mem_seconds.2 ⟨a, m⟩⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain ⟨a', m⟩ := mem_seconds.1 hb
      have h1 : (a, (1 : H)) ∈ L := h ha
      have h2 : (a', (1 : H)) ∈ L := h (mem_firsts.2 ⟨b, m⟩)
      simpa using L.mul_mem (L.mul_mem h1 (L.inv_mem h2)) m

/-- For finite groups the quotient has `m` elements if there are `m` times as many first entries as
elements `a` with `(a, e)` in `L`. -/
theorem quotientSize_iff [Finite G] (L : Subgroup (G × H)) (m : ℕ) :
    quotientSize L = m ↔ Nat.card (firsts L) = m * Nat.card (firstAxis L) := by
  have h : quotientSize L * Nat.card (firstAxis L) = Nat.card (firsts L) := by
    have := Subgroup.relIndex_mul_card (firstAxis L) (firsts L)
    rwa [inf_eq_left.2 (firstAxis_le L)] at this
  rw [← h]
  exact ⟨fun e => by rw [e], fun e => Nat.eq_of_mul_eq_mul_right Nat.card_pos e⟩

end Traces

/-! ### Drill: four subgroups from one -/

/-- A pair of residues is a multiple of `(1, 1)` exactly when both entries are even or both odd. -/
theorem mem_diagonal_line (p : ZMod 4 × ZMod 6) :
    p ∈ AddSubgroup.zmultiples ((1, 1) : ZMod 4 × ZMod 6) ↔ p.1.val % 2 = p.2.val % 2 := by
  let K : AddSubgroup (ZMod 4 × ZMod 6) :=
    { carrier := {p | p.1.val % 2 = p.2.val % 2}
      zero_mem' := by decide
      add_mem' := fun {a b} => (by decide +kernel : ∀ a b : ZMod 4 × ZMod 6,
        a.1.val % 2 = a.2.val % 2 → b.1.val % 2 = b.2.val % 2 →
          (a + b).1.val % 2 = (a + b).2.val % 2) a b
      neg_mem' := fun {a} => (by decide +kernel : ∀ a : ZMod 4 × ZMod 6,
        a.1.val % 2 = a.2.val % 2 → (-a).1.val % 2 = (-a).2.val % 2) a }
  constructor
  · intro h
    exact (AddSubgroup.zmultiples_le_of_mem (H := K) (show _ % 2 = _ % 2 by decide)) h
  · intro h
    obtain ⟨k, hk⟩ := (by decide +kernel : ∀ p : ZMod 4 × ZMod 6, p.1.val % 2 = p.2.val % 2 →
      ∃ k : Fin 12, k.val • ((1, 1) : ZMod 4 × ZMod 6) = p) p h
    rw [← hk]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

/-- `traces-of-a-subgroup`: for the subgroup `L` of `C₄ × C₆` generated by `(1, 1)` there are `4`
first entries, `2` first entries next to `0`, `6` second entries and `3` second entries next to `0`.
The elements of `L` are the pairs `(k, k)` with an integer `k`. The entries next to `0` are `0, 2`
on the left and `0, 4, 2` on the right, since the second entry is `0` exactly when `6` divides `k`,
and the first when `4` divides `k`. The two quotients `4 / 2` and `6 / 3` are equal. -/
theorem traces_of_a_subgroup :
    let L := AddSubgroup.zmultiples ((1, 1) : ZMod 4 × ZMod 6)
    Nat.card {a : ZMod 4 // ∃ b, (a, b) ∈ L} = 4 ∧
    Nat.card {a : ZMod 4 // (a, 0) ∈ L} = 2 ∧
    Nat.card {b : ZMod 6 // ∃ a, (a, b) ∈ L} = 6 ∧
    Nat.card {b : ZMod 6 // (0, b) ∈ L} = 3 ∧
    (∀ p, p ∈ L ↔ ∃ k : ℤ, p = ((k : ZMod 4), (k : ZMod 6))) ∧
    (∀ a : ZMod 4, (a, 0) ∈ L ↔ a = 0 ∨ a = 2) ∧
    (∀ b : ZMod 6, (0, b) ∈ L ↔ b = 0 ∨ b = 4 ∨ b = 2) ∧
    (∀ k : ℤ, ((k : ZMod 6) = 0 ↔ 6 ∣ k) ∧ ((k : ZMod 4) = 0 ↔ 4 ∣ k)) ∧
    4 / 2 = 6 / 3 := by
  intro L
  refine ⟨?_, ?_, ?_, ?_, fun p => ?_, ?_, ?_, fun k => ⟨?_, ?_⟩, by decide⟩
  · simp only [L, mem_diagonal_line, Nat.card_eq_fintype_card]; decide +kernel
  · simp only [L, mem_diagonal_line, Nat.card_eq_fintype_card]; decide +kernel
  · simp only [L, mem_diagonal_line, Nat.card_eq_fintype_card]; decide +kernel
  · simp only [L, mem_diagonal_line, Nat.card_eq_fintype_card]; decide +kernel
  · rw [AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun k => ?_
    rw [Prod.smul_mk, zsmul_one, zsmul_one]
    exact eq_comm
  · simp only [L, mem_diagonal_line]; decide +kernel
  · simp only [L, mem_diagonal_line]; decide +kernel
  · exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd k 6
  · exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd k 4

/-! ### Drill: sizes that fit -/

/-- The homomorphism from `C 12 × C 6` to `C 3` that sends `(x, y)` to `x - y` modulo `3`. -/
def difference : C 12 × C 6 →* C 3 :=
  (ZMod.castHom (by norm_num : 3 ∣ 12) (ZMod 3)).toAddMonoidHom.toMultiplicative.comp
      (MonoidHom.fst _ _) /
    (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)).toAddMonoidHom.toMultiplicative.comp
      (MonoidHom.snd _ _)

/-- `sizes-of-a-subgroup-of-pairs`: let `L` be a subgroup of `G × H`, for any groups, with `12`
first entries, `6` second entries and `4` elements `a` with `(a, e)` in `L`. Then there are `2`
elements `b` with `(e, b)` in `L`, and `L` has `24` elements. In general
`|L| = |B| · |A₀| = |A| · |B₀|`, and if `(a, b)` is in `L`, the pairs of `L` with the second entry
`b` are the `(a x, b)` with `(x, e)` in `L`. The pairs in `C₁₂ × C₆` with equal remainders modulo
`3` show that the numbers occur. -/
theorem sizes_of_a_subgroup_of_pairs :
    (∀ (G H : Type*) [Group G] [Group H] (L : Subgroup (G × H)),
      (Nat.card {a : G // ∃ b, (a, b) ∈ L} = 12 → Nat.card {b : H // ∃ a, (a, b) ∈ L} = 6 →
        Nat.card {a : G // (a, 1) ∈ L} = 4 →
        Nat.card {b : H // (1, b) ∈ L} = 2 ∧ Nat.card L = 24) ∧
      Nat.card L = Nat.card {b : H // ∃ a, (a, b) ∈ L} * Nat.card {a : G // (a, 1) ∈ L} ∧
      Nat.card L = Nat.card {a : G // ∃ b, (a, b) ∈ L} * Nat.card {b : H // (1, b) ∈ L} ∧
      ∀ a b, (a, b) ∈ L → ∀ a', (a', b) ∈ L ↔ ∃ x, (x, 1) ∈ L ∧ a' = a * x) ∧
    (Nat.card {a : C 12 // ∃ b, (a, b) ∈ difference.ker} = 12 ∧
      Nat.card {b : C 6 // ∃ a, (a, b) ∈ difference.ker} = 6 ∧
      Nat.card {a : C 12 // (a, 1) ∈ difference.ker} = 4) := by
  refine ⟨fun G H _ _ L => ?_, ?_, ?_, ?_⟩
  · have e1 : Nat.card {a : G // ∃ b, (a, b) ∈ L} = Nat.card (firsts L) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_firsts.symm)
    have e2 : Nat.card {b : H // ∃ a, (a, b) ∈ L} = Nat.card (seconds L) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_seconds.symm)
    have h1 : Nat.card L =
        Nat.card {b : H // ∃ a, (a, b) ∈ L} * Nat.card {a : G // (a, 1) ∈ L} := by
      rw [e2]; exact card_by_seconds L
    have h2 : Nat.card L =
        Nat.card {a : G // ∃ b, (a, b) ∈ L} * Nat.card {b : H // (1, b) ∈ L} := by
      rw [e1]; exact card_by_firsts L
    refine ⟨fun a b c => ?_, h1, h2, fun a b h a' => partners h a'⟩
    rw [b, c] at h1
    rw [a, h1] at h2
    exact ⟨by omega, h1⟩
  · simp only [MonoidHom.mem_ker, Nat.card_eq_fintype_card]; decide +kernel
  · simp only [MonoidHom.mem_ker, Nat.card_eq_fintype_card]; decide +kernel
  · simp only [MonoidHom.mem_ker, Nat.card_eq_fintype_card]; decide +kernel

/-! ### Lists of all subgroups -/

/-- A subgroup and a finite set with the same elements have equally many. -/
theorem card_of_mem {G : Type*} [Group G] (K : Subgroup G) (F : Finset G)
    (h : ∀ x, x ∈ K ↔ x ∈ F) : Nat.card K = F.card :=
  (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (Nat.card_eq_finsetCard F)

/-- A complete list of the subgroups of `G`, without repetition, given by the sets of elements. -/
structure Catalogue (G : Type*) [Group G] (k : ℕ) where
  /-- The sets of elements. -/
  T : Fin k → Finset G
  one : ∀ i, 1 ∈ T i
  mul : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x * y ∈ T i
  inv : ∀ i, ∀ x ∈ T i, x⁻¹ ∈ T i
  inj : Function.Injective T
  all : ∀ L : Subgroup G, ∃ i, ∀ x, x ∈ L ↔ x ∈ T i

namespace Catalogue

variable {G : Type*} [Group G] {k : ℕ} (c : Catalogue G k)

/-- The subgroup with the number `i`. -/
def sub (i : Fin k) : Subgroup G where
  carrier := {x | x ∈ c.T i}
  one_mem' := c.one i
  mul_mem' := fun {a b} ha hb => c.mul i a ha b hb
  inv_mem' := fun {a} ha => c.inv i a ha

theorem sub_bijective : Function.Bijective c.sub := by
  constructor
  · intro i j h
    exact c.inj (Finset.ext fun x => (SetLike.ext_iff.1 h x : x ∈ c.sub i ↔ x ∈ c.sub j))
  · intro L
    obtain ⟨i, h⟩ := c.all L
    exact ⟨i, Subgroup.ext fun x => (h x).symm⟩

/-- The numbers and the subgroups correspond. -/
noncomputable def equiv : Fin k ≃ Subgroup G := Equiv.ofBijective c.sub c.sub_bijective

include c in
theorem card_all : Nat.card (Subgroup G) = k := by
  rw [← Nat.card_congr c.equiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Subgroups with a property are counted on the list. -/
theorem count {P : Subgroup G → Prop} {Q : Fin k → Prop} [DecidablePred Q]
    (h : ∀ i, P (c.sub i) ↔ Q i) : Nat.card {L // P L} = Fintype.card {i // Q i} := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (c.equiv.subtypeEquiv fun i => (h i).symm)).symm

theorem card_sub (i : Fin k) : Nat.card (c.sub i) = (c.T i).card :=
  card_of_mem _ _ fun _ => Iff.rfl

theorem normal_iff (i : Fin k) :
    (c.sub i).Normal ↔ ∀ x ∈ c.T i, ∀ g, g * x * g⁻¹ ∈ c.T i :=
  ⟨fun h x hx g => h.conj_mem x hx g, fun h => ⟨h⟩⟩

end Catalogue

/-- The powers of `g` with an exponent less than `n`. -/
def powers {G : Type*} [Group G] [DecidableEq G] (n : ℕ) (g : G) : Finset G :=
  (Finset.range n).image (g ^ ·)

theorem mem_powers {G : Type*} [Group G] [DecidableEq G] {n : ℕ} (hn : 0 < n)
    (hG : ∀ g : G, g ^ n = 1) (g x : G) : x ∈ Subgroup.zpowers g ↔ x ∈ powers n g := by
  rw [powers, Finset.mem_image, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have h0 : 0 ≤ k % n := Int.emod_nonneg _ (by omega)
    have h1 : k % n < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨(k % n).toNat, Finset.mem_range.2 (by omega), ?_⟩
    have e : ((k % n).toNat : ℤ) = k % n := Int.toNat_of_nonneg h0
    change g ^ (k % n).toNat = g ^ k
    rw [← zpow_natCast, e]
    conv_rhs => rw [← Int.emod_add_mul_ediv k n, zpow_add, zpow_mul, zpow_natCast, hG, one_zpow,
      mul_one]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, zpow_natCast g j⟩

/-- If each subgroup is the whole group or consists of the powers of one element, a list is complete
if it contains these. -/
theorem all_of_powers {G : Type*} [Group G] [Fintype G] [DecidableEq G] {k n : ℕ} (hn : 0 < n)
    (hG : ∀ g : G, g ^ n = 1) (T : Fin k → Finset G)
    (cyc : ∀ L : Subgroup G, L = ⊤ ∨ ∃ g, L = Subgroup.zpowers g)
    (top : ∃ i, T i = Finset.univ) (pow : ∀ g : G, ∃ i, T i = powers n g) (L : Subgroup G) :
    ∃ i, ∀ x, x ∈ L ↔ x ∈ T i := by
  rcases cyc L with rfl | ⟨g, rfl⟩
  · obtain ⟨i, hi⟩ := top
    exact ⟨i, fun x => by rw [hi]; simp⟩
  · obtain ⟨i, hi⟩ := pow g
    exact ⟨i, fun x => by rw [hi]; exact mem_powers hn hG g x⟩

/-- Every subgroup of a group of residues consists of the powers of one element. -/
theorem residue_subgroup (n : ℕ) (L : Subgroup (C n)) : ∃ g, L = Subgroup.zpowers g := by
  have : IsCyclic (C n) := inferInstance
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq L).1 inferInstance
  exact ⟨g, hg.symm⟩

/-- A subgroup with a prime number of elements consists of the powers
of one element. -/
theorem powers_of_prime {G : Type*} [Group G] {L : Subgroup G} {p : ℕ} (hp : p.Prime)
    (h : Nat.card L = p) : ∃ g, L = Subgroup.zpowers g := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic L := isCyclic_of_prime_card h
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq L).1 this
  exact ⟨g, hg.symm⟩

theorem powers_of_one {G : Type*} [Group G] {L : Subgroup G} (h : Nat.card L = 1) :
    ∃ g, L = Subgroup.zpowers g :=
  ⟨1, by rw [Subgroup.zpowers_one_eq_bot]; exact Subgroup.card_eq_one.1 h⟩

/-- A subgroup of `S₃` is the whole group or consists of the powers of one element, since its number
of elements is `1`, `2`, `3` or `6`. -/
theorem s3_subgroup (L : Subgroup S3) : L = ⊤ ∨ ∃ g, L = Subgroup.zpowers g := by
  have c6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have d : Nat.card L ∣ 6 := c6 ▸ L.card_subgroup_dvd_card
  have : Nat.card L ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨d, by norm_num⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h
  · exact Or.inr (powers_of_one h)
  · exact Or.inr (powers_of_prime Nat.prime_two h)
  · exact Or.inr (powers_of_prime Nat.prime_three h)
  · exact Or.inl (Subgroup.eq_top_of_card_eq L (h.trans c6.symm))

/-- A subgroup of the quaternion group is the whole group or consists of the powers of one element.
With four elements it contains an element that is not `1` or `-1`, and this has the order `4`. -/
theorem q8_subgroup (L : Subgroup Q8) : L = ⊤ ∨ ∃ g, L = Subgroup.zpowers g := by
  have c8 : Nat.card Q8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have d : Nat.card L ∣ 8 := c8 ▸ L.card_subgroup_dvd_card
  have : Nat.card L ∈ Nat.divisors 8 := Nat.mem_divisors.2 ⟨d, by norm_num⟩
  rw [show Nat.divisors 8 = {1, 2, 4, 8} by decide] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h
  · exact Or.inr (powers_of_one h)
  · exact Or.inr (powers_of_prime Nat.prime_two h)
  · right
    by_cases hx : ∃ x ∈ L, x ^ 2 ≠ 1
    · obtain ⟨x, hL, hx⟩ := hx
      have o : orderOf x = 4 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using hx)
          ((by decide : ∀ x : Q8, x ^ (2 ^ (1 + 1)) = 1) x)
      refine ⟨x, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hL) ?_).symm⟩
      rw [Nat.card_zpowers, o, h]
    · push Not at hx
      have le : Nat.card L ≤ ({1, QuaternionGroup.a 2} : Finset Q8).card := by
        rw [← Nat.card_eq_finsetCard]
        exact Nat.card_le_card_of_injective (fun x : L => ⟨x.1,
          (by decide : ∀ x : Q8, x ^ 2 = 1 → x ∈ ({1, QuaternionGroup.a 2} : Finset Q8)) _
            (hx x.1 x.2)⟩) fun x y e =>
            Subtype.ext (Subtype.mk.inj e)
      rw [h] at le
      exact absurd le (by decide)
  · exact Or.inl (Subgroup.eq_top_of_card_eq L (h.trans c8.symm))

/-- The list for the residues modulo `n`, from one element for each subgroup. -/
def residues (n k : ℕ) [NeZero n] (g : Fin k → C n)
    (inj : ∀ i j, powers n (g i) = powers n (g j) → i = j)
    (pow : ∀ x : C n, ∃ i, powers n (g i) = powers n x) (top : ∃ i, powers n (g i) = Finset.univ)
    (hn : ∀ x : C n, x ^ n = 1) : Catalogue (C n) k where
  T i := powers n (g i)
  one _ := (mem_powers (NeZero.pos n) hn _ _).1 (Subgroup.one_mem _)
  mul _ _ hx _ hy := (mem_powers (NeZero.pos n) hn _ _).1 (Subgroup.mul_mem _
    ((mem_powers (NeZero.pos n) hn _ _).2 hx) ((mem_powers (NeZero.pos n) hn _ _).2 hy))
  inv _ _ hx := (mem_powers (NeZero.pos n) hn _ _).1 (Subgroup.inv_mem _
    ((mem_powers (NeZero.pos n) hn _ _).2 hx))
  inj i j h := inj i j h
  all := all_of_powers (NeZero.pos n) hn _ (fun L => Or.inr (residue_subgroup n L)) top pow

/-- The subgroups of `C 2`, `C 3`, `C 4` and `C 6`, given by a generator of each. -/
def cat2 : Catalogue (C 2) 2 :=
  residues 2 2 ![1, .ofAdd 1] (by decide) (by decide) (by decide) (by decide)

@[inherit_doc cat2]
def cat3 : Catalogue (C 3) 2 :=
  residues 3 2 ![1, .ofAdd 1] (by decide) (by decide) (by decide) (by decide)

@[inherit_doc cat2]
def cat4 : Catalogue (C 4) 3 :=
  residues 4 3 ![1, .ofAdd 2, .ofAdd 1] (by decide) (by decide) (by decide) (by decide)

@[inherit_doc cat2]
def cat6 : Catalogue (C 6) 4 :=
  residues 6 4 ![1, .ofAdd 3, .ofAdd 2, .ofAdd 1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The subgroups of `S₃`: the identity, the three with an exchange, the even permutations, all. -/
def catS3 : Catalogue S3 6 where
  T := ![{1}, {1, Equiv.swap 0 1}, {1, Equiv.swap 0 2}, {1, Equiv.swap 1 2},
    Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1, Finset.univ]
  one := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  inj := by unfold Function.Injective; decide +kernel
  all := all_of_powers (n := 6) (by norm_num) (by decide +kernel) _ s3_subgroup
    (by decide +kernel) (by decide +kernel)

/-- The subgroups of the quaternion group: `{1}`, `{±1}`, those of `i`, `j`, `k`, and all. -/
def catQ8 : Catalogue Q8 6 where
  T := ![{1}, {1, .a 2}, powers 4 (.a 1), powers 4 (.xa 0), powers 4 (.xa 1), Finset.univ]
  one := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  inj := by unfold Function.Injective; decide +kernel
  all := all_of_powers (n := 4) (by norm_num) (by decide +kernel) _ q8_subgroup
    (by decide +kernel) (by decide +kernel)

/-! ### Subgroups of a product with a cyclic second factor -/

section Span

variable {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]

/-- The elements `(s, e) p ^ j` with `s` in `S` and `j < n`. -/
def span (n : ℕ) (S : Finset G) (p : G × H) : Finset (G × H) :=
  (S ×ˢ Finset.range n).image fun t => (t.1, 1) * p ^ t.2

/-- What a subgroup `L` with the elements `span n S p` satisfies: `p` carries `S` to itself, and the
powers of `p` with the second entry `e` have the first entry in `S`. -/
def Fits (n : ℕ) (S : Finset G) (p : G × H) : Prop :=
  (∀ s ∈ S, p.1 * s * p.1⁻¹ ∈ S) ∧ ∀ j ∈ Finset.range (n + 1), p.2 ^ j = 1 → p.1 ^ j ∈ S

instance (n : ℕ) (S : Finset G) (p : G × H) : Decidable (Fits n S p) := by
  unfold Fits; infer_instance

/-- If every subgroup of `H` consists of the powers of one element, each subgroup `L` of `G × H` is
found from the elements `a` with `(a, e)` in `L` and one more pair. So the subgroups of `G × H` are
found from the subgroups of `G` by trying each pair. -/
theorem all_of_span {k m n : ℕ} (hn : 0 < n) (hH : ∀ h : H, h ^ n = 1)
    (cyc : ∀ B : Subgroup H, ∃ b, B = Subgroup.zpowers b) (cG : Catalogue G m)
    (T : Fin k → Finset (G × H))
    (check : ∀ i, ∀ p : G × H, Fits n (cG.T i) p → ∃ l, T l = span n (cG.T i) p)
    (L : Subgroup (G × H)) : ∃ l, ∀ x, x ∈ L ↔ x ∈ T l := by
  obtain ⟨b, hb⟩ := cyc (seconds L)
  obtain ⟨a, hab⟩ := mem_seconds.1 (hb ▸ Subgroup.mem_zpowers b : b ∈ seconds L)
  obtain ⟨i, hi⟩ := cG.all (firstAxis L)
  have hi : ∀ s, (s, (1 : H)) ∈ L ↔ s ∈ cG.T i := hi
  have fits : Fits n (cG.T i) (a, b) := by
    refine ⟨fun s hs => (hi _).1 ?_, fun j _ hj => (hi _).1 ?_⟩
    · simpa using L.mul_mem (L.mul_mem hab ((hi s).2 hs)) (L.inv_mem hab)
    · have := L.pow_mem hab j
      rwa [Prod.pow_mk, show b ^ j = 1 from hj] at this
  obtain ⟨l, hl⟩ := check i (a, b) fits
  refine ⟨l, fun x => ?_⟩
  rw [hl, span, Finset.mem_image]
  constructor
  · intro hx
    have : x.2 ∈ Subgroup.zpowers b := hb ▸ mem_seconds.2 ⟨x.1, hx⟩
    rw [mem_powers hn hH, powers, Finset.mem_image] at this
    obtain ⟨j, hj, e⟩ := this
    have e : b ^ j = x.2 := e
    refine ⟨(x.1 * (a ^ j)⁻¹, j), Finset.mem_product.2 ⟨(hi _).1 ?_, hj⟩, ?_⟩
    · have := L.mul_mem hx (L.inv_mem (L.pow_mem hab j))
      have q : x * ((a, b) ^ j)⁻¹ = (x.1 * (a ^ j)⁻¹, 1) := by
        ext <;> simp [e]
      rwa [q] at this
    · ext <;> simp [e]
  · rintro ⟨⟨s, j⟩, h, rfl⟩
    exact L.mul_mem ((hi s).2 (Finset.mem_product.1 h).1) (L.pow_mem hab j)

omit [DecidableEq H] in
/-- The size of the common quotient, read off a list. -/
theorem quotientSize_sub [Finite G] [DecidableEq H] {k : ℕ} (c : Catalogue (G × H) k) (i : Fin k)
    (m : ℕ) : quotientSize (c.sub i) = m ↔
      ((c.T i).image Prod.fst).card =
        m * (((c.T i).filter fun p => p.2 = 1).image Prod.fst).card := by
  rw [quotientSize_iff, card_of_mem (firsts (c.sub i)) ((c.T i).image Prod.fst),
    card_of_mem (firstAxis (c.sub i)) (((c.T i).filter fun p => p.2 = 1).image Prod.fst)]
  · intro x
    rw [mem_firstAxis, Finset.mem_image]
    constructor
    · intro h; exact ⟨(x, 1), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, h, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      have h2 : b = 1 := h2
      subst h2; exact h1
  · intro x
    rw [mem_firsts, Finset.mem_image]
    constructor
    · rintro ⟨b, h⟩; exact ⟨(x, b), h, rfl⟩
    · rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨b, h⟩

end Span

/-! ### Drill: count them all -/

/-- The list for a product, from one pair `(A₀, p)` for each subgroup: the elements are
`(s, e) p ^ j` with `s` in `A₀`. -/
def pairsList {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H] {k m n : ℕ}
    (hn : 0 < n) (hH : ∀ h : H, h ^ n = 1) (cyc : ∀ B : Subgroup H, ∃ b, B = Subgroup.zpowers b)
    (cG : Catalogue G m) (d : Fin k → Fin m × G × H)
    (one : ∀ l, 1 ∈ span n (cG.T (d l).1) (d l).2)
    (mul : ∀ l, ∀ x ∈ span n (cG.T (d l).1) (d l).2, ∀ y ∈ span n (cG.T (d l).1) (d l).2,
      x * y ∈ span n (cG.T (d l).1) (d l).2)
    (inv : ∀ l, ∀ x ∈ span n (cG.T (d l).1) (d l).2, x⁻¹ ∈ span n (cG.T (d l).1) (d l).2)
    (inj : ∀ l l', span n (cG.T (d l).1) (d l).2 = span n (cG.T (d l').1) (d l').2 → l = l')
    (check : ∀ i, ∀ p : G × H, Fits n (cG.T i) p →
      ∃ l, span n (cG.T (d l).1) (d l).2 = span n (cG.T i) p) : Catalogue (G × H) k where
  T l := span n (cG.T (d l).1) (d l).2
  one := one
  mul := mul
  inv := inv
  inj l l' h := inj l l' h
  all := all_of_span hn hH cyc cG _ check

/-- The `4` subgroups of `C 3 × C 5`. -/
def cat35 : Catalogue (C 3 × C 5) 4 :=
  pairsList (n := 5) (by norm_num) (by decide +kernel) (residue_subgroup 5) cat3
    ![(0, 1), (0, 1, .ofAdd 1), (1, 1), (1, 1, .ofAdd 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The `10` subgroups of `C 2 × C 6`. The last two are not products. -/
def cat26 : Catalogue (C 2 × C 6) 10 :=
  pairsList (n := 6) (by norm_num) (by decide +kernel) (residue_subgroup 6) cat2
    ![(0, 1), (0, 1, .ofAdd 3), (0, 1, .ofAdd 2), (0, 1, .ofAdd 1),
      (1, 1), (1, 1, .ofAdd 3), (1, 1, .ofAdd 2), (1, 1, .ofAdd 1),
      (0, .ofAdd 1, .ofAdd 3), (0, .ofAdd 1, .ofAdd 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The `15` subgroups of `C 4 × C 4`: nine products, four with a common quotient of two elements,
and the graphs of the two automorphisms of `C 4`. -/
def cat44 : Catalogue (C 4 × C 4) 15 :=
  pairsList (n := 4) (by norm_num) (by decide +kernel) (residue_subgroup 4) cat4
    ![(0, 1), (0, 1, .ofAdd 2), (0, 1, .ofAdd 1), (1, 1), (1, 1, .ofAdd 2), (1, 1, .ofAdd 1),
      (2, 1), (2, 1, .ofAdd 2), (2, 1, .ofAdd 1),
      (0, .ofAdd 2, .ofAdd 2), (0, .ofAdd 2, .ofAdd 1), (1, .ofAdd 1, .ofAdd 2),
      (1, .ofAdd 1, .ofAdd 1), (0, .ofAdd 1, .ofAdd 1), (0, .ofAdd 1, .ofAdd 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The `16` subgroups of `S₃ × C 2`: twelve products and four others. -/
def catS32 : Catalogue (S3 × C 2) 16 :=
  pairsList (n := 2) (by norm_num) (by decide +kernel) (residue_subgroup 2) catS3
    ![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1),
      (0, 1, .ofAdd 1), (1, 1, .ofAdd 1), (2, 1, .ofAdd 1), (3, 1, .ofAdd 1), (4, 1, .ofAdd 1),
      (5, 1, .ofAdd 1),
      (0, Equiv.swap 0 1, .ofAdd 1), (0, Equiv.swap 0 2, .ofAdd 1), (0, Equiv.swap 1 2, .ofAdd 1),
      (4, Equiv.swap 0 1, .ofAdd 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- `(A₀, A)` is a quotient with `m` elements of a subgroup of `G`: `A₀` is a normal subgroup of `A`
and the quotient has `m` elements. -/
def IsSection {G : Type*} [Group G] (m : ℕ) (p : Subgroup G × Subgroup G) : Prop :=
  p.1 ≤ p.2 ∧ (p.1.subgroupOf p.2).Normal ∧ p.1.relIndex p.2 = m

theorem isSection_sub {G : Type*} [Group G] [Finite G] {k : ℕ} (c : Catalogue G k) (m : ℕ)
    (i j : Fin k) : IsSection m (c.sub i, c.sub j) ↔ (∀ x ∈ c.T i, x ∈ c.T j) ∧
      (∀ x ∈ c.T i, ∀ g ∈ c.T j, g * x * g⁻¹ ∈ c.T i) ∧ (c.T j).card = m * (c.T i).card := by
  unfold IsSection
  refine and_congr_right fun le => and_congr ?_ ?_
  · constructor
    · intro h x hx g hg
      exact h.conj_mem ⟨x, le hx⟩ hx ⟨g, hg⟩
    · intro h
      exact ⟨fun x hx g => h x.1 hx g.1 g.2⟩
  · have := Subgroup.relIndex_mul_card (c.sub i) (c.sub j)
    rw [inf_eq_left.2 le, c.card_sub, c.card_sub] at this
    rw [← this]
    have pos : 0 < (c.T i).card := Finset.card_pos.2 ⟨1, c.one i⟩
    exact ⟨fun e => congrArg (· * (c.T i).card) e, fun e => Nat.eq_of_mul_eq_mul_right pos e⟩

/-- The quotients with `m` elements are counted on the list. -/
theorem count_sections {G : Type*} [Group G] [Finite G] [DecidableEq G] {k : ℕ}
    (c : Catalogue G k) (m : ℕ) : Nat.card {p : Subgroup G × Subgroup G // IsSection m p} =
      Fintype.card {p : Fin k × Fin k // (∀ x ∈ c.T p.1, x ∈ c.T p.2) ∧
        (∀ x ∈ c.T p.1, ∀ g ∈ c.T p.2, g * x * g⁻¹ ∈ c.T p.1) ∧
          (c.T p.2).card = m * (c.T p.1).card} := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr ((c.equiv.prodCongr c.equiv).subtypeEquiv
    fun p => (isSection_sub c m p.1 p.2).symm)).symm

/-- In a group with six elements a quotient with two elements belongs to the whole group and a
subgroup with three elements, or to a subgroup with two elements and the identity. -/
theorem sections_of_six {G : Type*} [Group G] (h : Nat.card G = 6) (p : Subgroup G × Subgroup G)
    (hp : IsSection 2 p) :
    (Nat.card p.1 = 3 ∧ p.2 = ⊤) ∨ (p.1 = ⊥ ∧ Nat.card p.2 = 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have e := Subgroup.relIndex_mul_card p.1 p.2
  rw [inf_eq_left.2 hp.1, hp.2.2] at e
  have d : Nat.card p.2 ∣ 6 := h ▸ p.2.card_subgroup_dvd_card
  have : Nat.card p.2 ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨d, by norm_num⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h' | h' | h' | h'
  · omega
  · exact Or.inr ⟨Subgroup.card_eq_one.1 (by omega), h'⟩
  · omega
  · exact Or.inl ⟨by omega, Subgroup.eq_top_of_card_eq _ (h'.trans h.symm)⟩

/-- `count-the-subgroups-of-a-product`: `C₃ × C₅` has `4` subgroups, `C₂ × C₆` has `10`, `C₄ × C₄`
has `15` and `S₃ × C₂` has `16`. For all groups each subgroup `L` of `G × H` belongs to isomorphic
quotients `A/A₀` and `B/B₀` and is determined by the isomorphism, and it is a product exactly when
these quotients have one element. The parts of the explanation: in `C₃ × C₅` all `4` are products;
in `C₂ × C₆` there are `8` products and `2` others; in `C₄ × C₄` there are `9` products, `4` with
common quotients of two elements and `2` with four; in `S₃ × C₂` there are `12` products and `4`
others, and all others have common quotients of two elements. The numbers of the subgroups of `C₂`,
`C₃`, `C₄`, `C₅`, `C₆` and `S₃` are `2`, `2`, `3`, `2`, `4` and `6`. Quotients with two elements:
one in `C₂`, two in `C₄`, two in `C₆` and four in `S₃`; with four elements: one in `C₄`. In `C₆` and
`S₃` they are the whole group by a subgroup with three elements, and subgroups with two elements by
the identity. A finite cyclic group has as many automorphisms as generators, `C₄` has two. -/
theorem count_the_subgroups_of_a_product :
    Nat.card (Subgroup (C 3 × C 5)) = 4 ∧
    Nat.card (Subgroup (C 2 × C 6)) = 10 ∧
    Nat.card (Subgroup (C 4 × C 4)) = 15 ∧
    Nat.card (Subgroup (S3 × C 2)) = 16 ∧
    (∀ (G H : Type*) [Group G] [Group H] (L : Subgroup (G × H)),
      (∃ (_ : ((firstAxis L).subgroupOf (firsts L)).Normal)
        (_ : ((secondAxis L).subgroupOf (seconds L)).Normal)
        (θ : firsts L ⧸ (firstAxis L).subgroupOf (firsts L) ≃*
          seconds L ⧸ (secondAxis L).subgroupOf (seconds L)),
        ∀ (a : firsts L) (b : seconds L), ((a : G), (b : H)) ∈ L ↔
          θ (QuotientGroup.mk a) = QuotientGroup.mk b) ∧
      ((∃ (A : Subgroup G) (B : Subgroup H), L = A.prod B) ↔ quotientSize L = 1)) ∧
    Nat.card {L : Subgroup (C 3 × C 5) // quotientSize L = 1} = 2 * 2 ∧
    (Nat.card {L : Subgroup (C 2 × C 6) // quotientSize L = 1} = 2 * 4 ∧
      Nat.card {L : Subgroup (C 2 × C 6) // quotientSize L = 2} = 2) ∧
    (Nat.card {L : Subgroup (C 4 × C 4) // quotientSize L = 1} = 3 * 3 ∧
      Nat.card {L : Subgroup (C 4 × C 4) // quotientSize L = 2} = 2 * 2 ∧
      Nat.card {L : Subgroup (C 4 × C 4) // quotientSize L = 4} = 1 * 1 * 2) ∧
    (Nat.card {L : Subgroup (S3 × C 2) // quotientSize L = 1} = 6 * 2 ∧
      Nat.card {L : Subgroup (S3 × C 2) // quotientSize L = 2} = 4) ∧
    (Nat.card (Subgroup (C 2)) = 2 ∧ Nat.card (Subgroup (C 3)) = 2 ∧
      Nat.card (Subgroup (C 4)) = 3 ∧ Nat.card (Subgroup (C 5)) = 2 ∧
      Nat.card (Subgroup (C 6)) = 4 ∧ Nat.card (Subgroup S3) = 6) ∧
    (Nat.card {p : Subgroup (C 2) × Subgroup (C 2) // IsSection 2 p} = 1 ∧
      Nat.card {p : Subgroup (C 4) × Subgroup (C 4) // IsSection 2 p} = 2 ∧
      Nat.card {p : Subgroup (C 4) × Subgroup (C 4) // IsSection 4 p} = 1 ∧
      Nat.card {p : Subgroup (C 6) × Subgroup (C 6) // IsSection 2 p} = 2 ∧
      Nat.card {p : Subgroup S3 × Subgroup S3 // IsSection 2 p} = 4) ∧
    ((∀ p : Subgroup (C 6) × Subgroup (C 6), IsSection 2 p →
        (Nat.card p.1 = 3 ∧ p.2 = ⊤) ∨ (p.1 = ⊥ ∧ Nat.card p.2 = 2)) ∧
      ∀ p : Subgroup S3 × Subgroup S3, IsSection 2 p →
        (Nat.card p.1 = 3 ∧ p.2 = ⊤) ∨ (p.1 = ⊥ ∧ Nat.card p.2 = 2)) ∧
    ((∀ (G : Type*) [Group G] [Finite G] [IsCyclic G],
        Nat.card (MulAut G) = Nat.card {g : G // Subgroup.zpowers g = ⊤}) ∧
      Nat.card (MulAut (C 4)) = 2) := by
  have five : Nat.card (Subgroup (C 5)) = 2 :=
    (residues 5 2 ![1, .ofAdd 1] (by decide) (by decide +kernel) (by decide) (by decide)).card_all
  refine ⟨cat35.card_all, cat26.card_all, cat44.card_all, catS32.card_all,
    fun G H _ _ L => ⟨match_quotients L, product_iff L⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨cat2.card_all, cat3.card_all, cat4.card_all, five, cat6.card_all, catS3.card_all⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨sections_of_six (Nat.card_zmod 6),
      sections_of_six (by rw [Nat.card_eq_fintype_card]; decide)⟩, fun G _ _ _ => ?_, ?_⟩
  · rw [cat35.count fun i => quotientSize_sub cat35 i 1]; decide +kernel
  · rw [cat26.count fun i => quotientSize_sub cat26 i 1]; decide +kernel
  · rw [cat26.count fun i => quotientSize_sub cat26 i 2]; decide +kernel
  · rw [cat44.count fun i => quotientSize_sub cat44 i 1]; decide +kernel
  · rw [cat44.count fun i => quotientSize_sub cat44 i 2]; decide +kernel
  · rw [cat44.count fun i => quotientSize_sub cat44 i 4]; decide +kernel
  · rw [catS32.count fun i => quotientSize_sub catS32 i 1]; decide +kernel
  · rw [catS32.count fun i => quotientSize_sub catS32 i 2]; decide +kernel
  · rw [count_sections cat2]; decide +kernel
  · rw [count_sections cat4]; decide +kernel
  · rw [count_sections cat4]; decide +kernel
  · rw [count_sections cat6]; decide +kernel
  · rw [count_sections catS3]; decide +kernel
  · classical
    have := Fintype.ofFinite G
    rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card (α := G),
      ← IsCyclic.card_orderOf_eq_totient (α := G) dvd_rfl, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
    rw [Finset.mem_filter, ← Nat.card_eq_fintype_card, ← Nat.card_zpowers,
      Subgroup.card_eq_iff_eq_top]
    simp
  · rw [IsCyclic.card_mulAut, show Nat.card (C 4) = 4 from Nat.card_zmod 4]; decide

/-! ### Drill: which groups can be glued -/

section Glue

variable {G H : Type*} [Group G] [Group H]

/-- `G × H` has a subgroup, not the whole group, in whose pairs every element of `G` occurs as a
first entry and every element of `H` as a second one. -/
def CanBeGlued (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ L : Subgroup (G × H), L ≠ ⊤ ∧ (∀ g, ∃ h, (g, h) ∈ L) ∧ ∀ h, ∃ g, (g, h) ∈ L

/-- `G` and `H` have isomorphic quotients with more than one element. -/
def CommonQuotient (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (N : Subgroup G) (M : Subgroup H) (_ : N.Normal) (_ : M.Normal),
    Nontrivial (G ⧸ N) ∧ Nonempty (G ⧸ N ≃* H ⧸ M)

/-- Two homomorphisms onto the same group with more than one element give such a subgroup. -/
theorem glue_of_maps {Q : Type*} [Group Q] [Nontrivial Q] (α : G →* Q) (β : H →* Q)
    (hα : Function.Surjective α) (hβ : Function.Surjective β) : CanBeGlued G H := by
  let L : Subgroup (G × H) :=
    { carrier := {p | α p.1 = β p.2}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : α a.1 = β a.2) (hb : α b.1 = β b.2) => by
        change α (a.1 * b.1) = β (a.2 * b.2)
        rw [map_mul, map_mul, ha, hb]
      inv_mem' := fun {a} (ha : α a.1 = β a.2) => by
        change α a.1⁻¹ = β a.2⁻¹
        rw [map_inv, map_inv, ha] }
  refine ⟨L, fun h => ?_, fun g => ?_, fun k => ?_⟩
  · obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    obtain ⟨g, rfl⟩ := hα q
    have : (g, (1 : H)) ∈ L := h ▸ Subgroup.mem_top _
    exact hq (Eq.trans this (map_one β))
  · obtain ⟨k, hk⟩ := hβ (α g); exact ⟨k, hk.symm⟩
  · obtain ⟨g, hg⟩ := hα (β k); exact ⟨g, hg⟩

/-- Two groups can be glued exactly when they have isomorphic quotients with more than one
element. -/
theorem glue_iff : CanBeGlued G H ↔ CommonQuotient G H := by
  constructor
  · rintro ⟨L, ne, h1, h2⟩
    have s1 : Function.Surjective (Prod.fst ∘ L.subtype) := fun g => by
      obtain ⟨k, hk⟩ := h1 g; exact ⟨⟨_, hk⟩, rfl⟩
    have s2 : Function.Surjective (Prod.snd ∘ L.subtype) := fun k => by
      obtain ⟨g, hg⟩ := h2 k; exact ⟨⟨_, hg⟩, rfl⟩
    refine ⟨L.goursatFst, L.goursatSnd, Subgroup.normal_goursatFst s1,
      Subgroup.normal_goursatSnd s2, ?_, ?_⟩
    · rw [QuotientGroup.nontrivial_iff]
      intro t
      apply ne
      rw [eq_top_iff]
      rintro ⟨g, k⟩ -
      obtain ⟨g', hg'⟩ := h2 k
      have : g * g'⁻¹ ∈ L.goursatFst := t ▸ Subgroup.mem_top _
      simpa using L.mul_mem (Subgroup.mem_goursatFst.1 this) hg'
    · obtain ⟨e, -⟩ := Subgroup.goursat_surjective s1 s2
      exact ⟨e⟩
  · rintro ⟨N, M, _, _, _, ⟨e⟩⟩
    have : Nontrivial (H ⧸ M) := e.symm.toEquiv.nontrivial
    exact glue_of_maps (e.toMonoidHom.comp (QuotientGroup.mk' N)) (QuotientGroup.mk' M)
      (e.surjective.comp (QuotientGroup.mk'_surjective N)) (QuotientGroup.mk'_surjective M)

/-- The common quotient has a number of elements that divides both sizes. -/
theorem common_divisor [Finite G] (h : CanBeGlued G H) :
    ∃ k, k ≠ 1 ∧ k ∣ Nat.card G ∧ k ∣ Nat.card H := by
  obtain ⟨N, M, _, _, nt, ⟨e⟩⟩ := glue_iff.1 h
  refine ⟨N.index, fun h => ?_, N.index_dvd_card, ?_⟩
  · rw [Subgroup.index_eq_one] at h
    exact (QuotientGroup.nontrivial_iff.1 nt) h
  · rw [Subgroup.index, Nat.card_congr e.toEquiv]
    exact M.index_dvd_card

end Glue

/-- Reduction from the residues modulo `n` to the residues modulo `2`, for even `n`. -/
def parityOf (n : ℕ) (h : 2 ∣ n) : C n →* C 2 :=
  (ZMod.castHom h (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- The homomorphism from the quaternion group to `C 2` that sends `±1, ±i` to `0` and `±j, ±k` to
`1`. -/
def besideI : Q8 →* C 2 where
  toFun
    | .a _ => .ofAdd 0
    | .xa _ => .ofAdd 1
  map_one' := by decide
  map_mul' := by decide

/-- The index of a normal subgroup of `S₃` is `6`, `2` or `1`. -/
theorem s3_index (N : Subgroup S3) [hN : N.Normal] : N.index = 6 ∨ N.index = 2 ∨ N.index = 1 := by
  obtain ⟨i, rfl⟩ := catS3.sub_bijective.2 N
  have h := (catS3.normal_iff i).1 hN
  have c := Subgroup.card_mul_index (catS3.sub i)
  rw [catS3.card_sub, show Nat.card S3 = 6 by rw [Nat.card_eq_fintype_card]; decide] at c
  have : (catS3.T i).card = 1 ∨ (catS3.T i).card = 3 ∨ (catS3.T i).card = 6 :=
    (by decide +kernel : ∀ i, (∀ x ∈ catS3.T i, ∀ g, g * x * g⁻¹ ∈ catS3.T i) →
      (catS3.T i).card = 1 ∨ (catS3.T i).card = 3 ∨ (catS3.T i).card = 6) i h
  rcases this with e | e | e <;> rw [e] at c <;> omega

/-- `which-groups-can-be-glued`: there is such a subgroup for `S₃` and `C₂`, for `C₄` and `C₆` and
for the quaternion group and `S₃`, and there is none for `S₃` and `C₃` and for `C₅` and `C₇`. For
all groups there is one exactly when `G` and `H` have isomorphic quotients with more than one
element. The quotients of `S₃` have `6`, `2` or `1` elements, so no normal subgroup has two, and
those of `C₃` have `3` or `1`. The quaternion group has a homomorphism onto `C₂` that sends exactly
`±1` and `±i` to the identity. For finite groups the sizes must have a common divisor other than
`1`; `6` and `3` have one, `5` and `7` have none. -/
theorem which_groups_can_be_glued :
    CanBeGlued S3 (C 2) ∧ ¬ CanBeGlued S3 (C 3) ∧ CanBeGlued (C 4) (C 6) ∧
    ¬ CanBeGlued (C 5) (C 7) ∧ CanBeGlued Q8 S3 ∧
    (∀ (G H : Type*) [Group G] [Group H], CanBeGlued G H ↔ CommonQuotient G H) ∧
    (∀ N : Subgroup S3, N.Normal →
      (N.index = 6 ∨ N.index = 2 ∨ N.index = 1) ∧ Nat.card N ≠ 2) ∧
    (∀ N : Subgroup (C 3), N.index = 3 ∨ N.index = 1) ∧
    (Function.Surjective InAndOut.parity ∧ Function.Surjective (parityOf 4 (by norm_num)) ∧
      Function.Surjective (parityOf 6 (by norm_num)) ∧ Function.Surjective besideI ∧
      ∀ x, besideI x = 1 ↔ x ∈ ({1, .a 2, .a 1, .a 3} : Finset Q8)) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H], CanBeGlued G H →
      ¬ (Nat.card G).Coprime (Nat.card H)) ∧
    ¬ (Nat.card S3).Coprime (Nat.card (C 3)) ∧ (Nat.card (C 5)).Coprime (Nat.card (C 7)) := by
  have c6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card (C 3) = 3 := Nat.card_zmod 3
  have c5 : Nat.card (C 5) = 5 := Nat.card_zmod 5
  have c7 : Nat.card (C 7) = 7 := Nat.card_zmod 7
  have ps : Function.Surjective InAndOut.parity := by decide
  have p4 : Function.Surjective (parityOf 4 (by norm_num)) := by decide
  have p6 : Function.Surjective (parityOf 6 (by norm_num)) := by decide
  have pq : Function.Surjective besideI := by decide
  have i3 : ∀ N : Subgroup (C 3), N.index = 3 ∨ N.index = 1 := fun N =>
    ((Nat.dvd_prime Nat.prime_three).1 (N.index_dvd_card.trans c3.dvd)).symm
  have cop : ∀ (G H : Type _) [Group G] [Group H] [Finite G] [Finite H], CanBeGlued G H →
      ¬ (Nat.card G).Coprime (Nat.card H) := fun G H _ _ _ _ h c => by
    obtain ⟨k, ne, h1, h2⟩ := common_divisor h
    exact ne (Nat.eq_one_of_dvd_coprimes c h1 h2)
  have f7 : ¬ CanBeGlued (C 5) (C 7) := fun h => by
    obtain ⟨k, ne, h1, h2⟩ := common_divisor h
    rw [c5] at h1; rw [c7] at h2
    exact ne (Nat.eq_one_of_dvd_coprimes (by norm_num) h1 h2)
  refine ⟨glue_of_maps InAndOut.parity (MonoidHom.id _) ps Function.surjective_id, fun h => ?_,
    glue_of_maps _ _ p4 p6, f7, glue_of_maps _ _ pq ps, fun G H _ _ => glue_iff,
    fun N hN => ⟨s3_index N, fun e => ?_⟩, i3, ⟨ps, p4, p6, pq, by decide⟩,
    fun G H _ _ _ _ => cop G H, by rw [c6, c3]; norm_num, by rw [c5, c7]; norm_num⟩
  · obtain ⟨N, M, _, _, nt, ⟨e⟩⟩ := glue_iff.1 h
    have same : N.index = M.index := Nat.card_congr e.toEquiv
    have ne : N.index ≠ 1 := fun h =>
      QuotientGroup.nontrivial_iff.1 nt (Subgroup.index_eq_one.1 h)
    have := s3_index N
    have := i3 M
    omega
  · have := N.card_mul_index
    rw [e, c6] at this
    have := s3_index N
    omega

/-! ### Drill: between the diagonal and everything -/

section Diagonal

variable {G : Type*} [Group G]

/-- The pairs `(g, h)` with `g N = h N`, for a normal subgroup `N`. -/
def sameCoset (N : Subgroup G) (hN : N.Normal) : Subgroup (G × G) where
  carrier := {p | (p.1 : G ⧸ N) = p.2}
  one_mem' := rfl
  mul_mem' := fun {a b} (ha : (a.1 : G ⧸ N) = a.2) (hb : (b.1 : G ⧸ N) = b.2) => by
    change ((a.1 * b.1 : G) : G ⧸ N) = ((a.2 * b.2 : G) : G ⧸ N)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ha, hb]
  inv_mem' := fun {a} (ha : (a.1 : G ⧸ N) = a.2) => by
    change ((a.1⁻¹ : G) : G ⧸ N) = ((a.2⁻¹ : G) : G ⧸ N)
    rw [QuotientGroup.mk_inv, QuotientGroup.mk_inv, ha]

theorem mem_sameCoset {N : Subgroup G} {hN : N.Normal} {g h : G} :
    (g, h) ∈ sameCoset N hN ↔ (g : G ⧸ N) = h := Iff.rfl

/-- The normal subgroups of `G` correspond to the subgroups of `G × G` that contain all `(g, g)`. -/
def overDiagonal : {N : Subgroup G // N.Normal} ≃ {L : Subgroup (G × G) // ∀ g, (g, g) ∈ L} where
  toFun N := ⟨sameCoset N.1 N.2, fun _ => rfl⟩
  invFun L := ⟨secondAxis L.1, ⟨fun n hn g => by
    have := L.1.mul_mem (L.1.mul_mem (L.2 g) (mem_secondAxis.1 hn)) (L.1.inv_mem (L.2 g))
    simpa [mem_secondAxis] using this⟩⟩
  left_inv N := Subtype.ext (Subgroup.ext fun n => by
    change ((1 : G) : G ⧸ N.1) = (n : G ⧸ N.1) ↔ _
    rw [QuotientGroup.eq]; simp)
  right_inv L := Subtype.ext (Subgroup.ext fun p => by
    change ((p.1 : G) : G ⧸ secondAxis L.1) = (p.2 : G ⧸ secondAxis L.1) ↔ _
    rw [QuotientGroup.eq, mem_secondAxis]
    constructor
    · intro h; simpa using L.1.mul_mem (L.2 p.1) h
    · intro h
      have e : (p.1, p.1)⁻¹ * p = (1, p.1⁻¹ * p.2) := by ext <;> simp
      exact e ▸ L.1.mul_mem (L.1.inv_mem (L.2 p.1)) h)

end Diagonal

/-- `subgroups-over-the-diagonal`: `4`, `3` and `6` subgroups of `G × G` contain all pairs `(g, g)`,
for the residues modulo `6`, for `S₃` and for the quaternion group. For every group they correspond
to the normal subgroups: to `N` belong the pairs `(g, h)` with `g N = h N`, and `G` itself and `{e}`
give the whole group and the subgroup of the pairs `(g, g)`. The residues modulo `6` have four
subgroups, one each with `1`, `2`, `3` and `6` elements. In `S₃` exactly the identity, the even
permutations and the whole group are normal. The quaternion group has six subgroups and all are
normal: one with one element, `{1, -1}`, three with four elements and the whole group. -/
theorem subgroups_over_the_diagonal :
    Nat.card {L : Subgroup (C 6 × C 6) // ∀ g, (g, g) ∈ L} = 4 ∧
    Nat.card {L : Subgroup (S3 × S3) // ∀ g, (g, g) ∈ L} = 3 ∧
    Nat.card {L : Subgroup (Q8 × Q8) // ∀ g, (g, g) ∈ L} = 6 ∧
    (∀ (G : Type*) [Group G],
      (∀ L : Subgroup (G × G), (∀ g, (g, g) ∈ L) →
        ∃! N : Subgroup G, N.Normal ∧ ∀ g h, (g, h) ∈ L ↔ (g : G ⧸ N) = h) ∧
      (∀ N : Subgroup G, N.Normal → ∃ L : Subgroup (G × G),
        (∀ g, (g, g) ∈ L) ∧ ∀ g h, (g, h) ∈ L ↔ (g : G ⧸ N) = h) ∧
      (∀ g h : G, (g : G ⧸ (⊤ : Subgroup G)) = h) ∧
      ∀ g h : G, (g : G ⧸ (⊥ : Subgroup G)) = h ↔ g = h) ∧
    (Nat.card (Subgroup (C 6)) = 4 ∧
      ∀ m ∈ ({1, 2, 3, 6} : Finset ℕ), Nat.card {N : Subgroup (C 6) // Nat.card N = m} = 1) ∧
    (∀ N : Subgroup S3, N.Normal ↔ N = ⊥ ∨ N = Equiv.Perm.sign.ker ∨ N = ⊤) ∧
    (Nat.card (Subgroup Q8) = 6 ∧ (∀ N : Subgroup Q8, N.Normal) ∧
      Nat.card {N : Subgroup Q8 // Nat.card N = 1} = 1 ∧
      (∀ N : Subgroup Q8, Nat.card N = 2 ↔ ∀ x, x ∈ N ↔ x = 1 ∨ x = .a 2) ∧
      Nat.card {N : Subgroup Q8 // Nat.card N = 4} = 3 ∧
      Nat.card {N : Subgroup Q8 // Nat.card N = 8} = 1) := by
  have q : ∀ N : Subgroup Q8, N.Normal := fun N => by
    obtain ⟨i, rfl⟩ := catQ8.sub_bijective.2 N
    rw [catQ8.normal_iff]
    revert i; decide +kernel
  refine ⟨?_, ?_, ?_, fun G _ => ⟨fun L hL => ?_, fun N hN => ⟨sameCoset N hN, fun _ => rfl,
    fun _ _ => Iff.rfl⟩, fun g h => ?_, fun g h => ?_⟩, ⟨cat6.card_all, ?_⟩, fun N => ?_,
    ⟨catQ8.card_all, q, ?_, fun N => ?_, ?_, ?_⟩⟩
  · rw [← Nat.card_congr overDiagonal, cat6.count cat6.normal_iff]; decide +kernel
  · rw [← Nat.card_congr overDiagonal, catS3.count catS3.normal_iff]; decide +kernel
  · rw [← Nat.card_congr overDiagonal, catQ8.count catQ8.normal_iff]; decide +kernel
  · obtain ⟨⟨N, hN⟩, e⟩ := overDiagonal.surjective ⟨L, hL⟩
    have e : sameCoset N hN = L := congrArg Subtype.val e
    subst e
    refine ⟨N, ⟨hN, fun _ _ => Iff.rfl⟩, ?_⟩
    rintro M ⟨-, hM⟩
    ext n
    have := hM 1 n
    rw [mem_sameCoset, QuotientGroup.eq, QuotientGroup.eq] at this
    simpa using this.symm
  · rw [QuotientGroup.eq]; exact Subgroup.mem_top _
  · rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]
  · intro m hm
    rw [cat6.count (Q := fun i => (cat6.T i).card = m) fun i => by rw [cat6.card_sub]]
    revert m; decide +kernel
  · have h0 : (⊥ : Subgroup S3) = catS3.sub 0 := SetLike.ext fun x => by
      rw [Subgroup.mem_bot]; exact (Finset.mem_singleton (b := x) (a := (1 : S3))).symm
    have h4 : Equiv.Perm.sign.ker = catS3.sub 4 := SetLike.ext fun x => by
      rw [MonoidHom.mem_ker]
      exact (by simp : Equiv.Perm.sign x = 1 ↔
        x ∈ Finset.univ.filter fun σ : S3 => Equiv.Perm.sign σ = 1)
    have h5 : (⊤ : Subgroup S3) = catS3.sub 5 := SetLike.ext fun x =>
      iff_of_true (Subgroup.mem_top x) (Finset.mem_univ x)
    rw [h0, h4, h5]
    obtain ⟨i, rfl⟩ := catS3.sub_bijective.2 N
    rw [catS3.normal_iff, catS3.sub_bijective.1.eq_iff, catS3.sub_bijective.1.eq_iff,
      catS3.sub_bijective.1.eq_iff]
    revert i; decide +kernel
  · rw [catQ8.count (Q := fun i => (catQ8.T i).card = 1) fun i => by rw [catQ8.card_sub]]
    decide +kernel
  · obtain ⟨i, rfl⟩ := catQ8.sub_bijective.2 N
    rw [catQ8.card_sub]
    change _ ↔ ∀ x, x ∈ catQ8.T i ↔ _
    revert i; decide +kernel
  · rw [catQ8.count (Q := fun i => (catQ8.T i).card = 4) fun i => by rw [catQ8.card_sub]]
    decide +kernel
  · rw [catQ8.count (Q := fun i => (catQ8.T i).card = 8) fun i => by rw [catQ8.card_sub]]
    decide +kernel

/-! ### Drill: normal subgroups of a product -/

/-- The product of the two signs, a homomorphism from `S₃ × S₃`. -/
def signs : S3 × S3 →* ℤˣ :=
  Equiv.Perm.sign.comp (MonoidHom.fst S3 S3) * Equiv.Perm.sign.comp (MonoidHom.snd S3 S3)

/-- `normal-in-a-product`: no. In `S₃` only `e` commutes with all elements. The pairs in `S₃ × S₃`
in which both are even or both are odd are the kernel of the product of the two signs, so they form
a normal subgroup. It is not of the form `A × B`: `((0 1), (0 1))` is in it, but `((0 1), e)` is
not. From the hypothesis it follows for all groups that a normal subgroup without pairs `(g, e)` and
`(e, h)`, except the identity, is trivial. -/
theorem normal_in_a_product :
    (¬ ∀ (G H : Type) [Group G] [Group H], (∀ z : G, (∀ x, z * x = x * z) → z = 1) →
      (∀ z : H, (∀ x, z * x = x * z) → z = 1) → ∀ L : Subgroup (G × H), L.Normal →
      ∃ (A : Subgroup G) (B : Subgroup H), L = A.prod B) ∧
    (∀ z : S3, (∀ x, z * x = x * z) → z = 1) ∧
    signs.ker.Normal ∧
    (∀ p : S3 × S3, p ∈ signs.ker ↔ (Equiv.Perm.sign p.1 = 1 ∧ Equiv.Perm.sign p.2 = 1) ∨
      (Equiv.Perm.sign p.1 = -1 ∧ Equiv.Perm.sign p.2 = -1)) ∧
    ((Equiv.swap 0 1, Equiv.swap 0 1) ∈ signs.ker ∧ (Equiv.swap 0 1, 1) ∉ signs.ker) ∧
    (¬ ∃ A B : Subgroup S3, signs.ker = A.prod B) ∧
    (∀ (G H : Type*) [Group G] [Group H], (∀ z : G, (∀ x, z * x = x * z) → z = 1) →
      (∀ z : H, (∀ x, z * x = x * z) → z = 1) → ∀ L : Subgroup (G × H), L.Normal →
      (∀ g, (g, 1) ∈ L → g = 1) → (∀ h, (1, h) ∈ L → h = 1) → L = ⊥) := by
  have z : ∀ z : S3, (∀ x, z * x = x * z) → z = 1 := by decide
  have i : ((Equiv.swap 0 1, Equiv.swap 0 1) : S3 × S3) ∈ signs.ker := by
    rw [MonoidHom.mem_ker]; decide
  have o : ((Equiv.swap 0 1, 1) : S3 × S3) ∉ signs.ker := by
    rw [MonoidHom.mem_ker]; decide
  have n : ¬ ∃ A B : Subgroup S3, signs.ker = A.prod B := by
    rintro ⟨A, B, h⟩
    rw [h] at i o
    exact o ⟨i.1, B.one_mem⟩
  refine ⟨fun h => n (h S3 S3 z z signs.ker inferInstance), z, inferInstance, ?_, ⟨i, o⟩, n,
    fun G H _ _ hG hH L hL h1 h2 => ?_⟩
  · simp only [MonoidHom.mem_ker]; decide +kernel
  · rw [eq_bot_iff]
    rintro ⟨a, b⟩ m
    have ha : a = 1 := hG a fun g => by
      have c := L.mul_mem (hL.conj_mem _ m (g, 1)) (L.inv_mem m)
      have c : (g * a * g⁻¹ * a⁻¹, (1 : H)) ∈ L := by simpa using c
      have := h1 _ c
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    have hb : b = 1 := hH b fun g => by
      have c := L.mul_mem (hL.conj_mem _ m (1, g)) (L.inv_mem m)
      have c : ((1 : G), g * b * g⁻¹ * b⁻¹) ∈ L := by simpa using c
      have := h2 _ c
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    rw [Subgroup.mem_bot, ha, hb]; rfl

end Arche.Drills.Items.MatchingQuotients
