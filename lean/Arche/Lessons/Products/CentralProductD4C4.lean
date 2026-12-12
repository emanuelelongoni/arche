import Mathlib

namespace Arche.Lessons.Products.CentralProductD4C4

open DihedralGroup QuaternionGroup
local notation "D" => DihedralGroup 4
local notation "Q" => QuaternionGroup 2
local notation "C" => Multiplicative (ZMod 4)
local notation "c" => (Multiplicative.ofAdd (1 : ZMod 4))

variable {G H : Type} [Group G] [Group H]

/-- grp.products.d4-c4-is-q8-c4. The chosen central involution. -/
structure Mark (G : Type) [Group G] where
  z : G
  ne : z ≠ 1
  sq : z ^ 2 = 1
  comm : ∀ x, Commute x z

/-- grp.products.d4-c4-is-q8-c4. The subgroup {1,z}. -/
def Mark.sub (u : Mark G) : Subgroup G where
  carrier := {1, u.z}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · left; exact one_mul _
    · right; exact one_mul _
    · right; exact mul_one _
    · left; exact (pow_two u.z).symm.trans u.sq
  inv_mem' := by
    rintro x (rfl | rfl)
    · left; exact inv_one
    · right; exact inv_eq_of_mul_eq_one_right ((pow_two u.z).symm.trans u.sq)

/-- grp.products.d4-c4-is-q8-c4. Centrality gives normality. -/
instance (u : Mark G) : u.sub.Normal where
  conj_mem := by
    rintro x (rfl | rfl) g
    · left; rw [mul_one, mul_inv_cancel]
    · right; rw [(u.comm g).eq, mul_inv_cancel_right]; rfl

/-- grp.products.d4-c4-is-q8-c4. Each coset has two representatives. -/
theorem Mark.two (u : Mark G) : Nat.card u.sub = 2 := by
  change ({1, u.z} : Set G).ncard = 2
  exact Set.ncard_pair (Ne.symm u.ne)

/-- grp.products.d4-c4-is-q8-c4. The diagonal mark cuts out the stated kernel. -/
def diag (u : Mark G) (v : Mark H) : Mark (G × H) where
  z := (u.z, v.z)
  ne h := u.ne (congrArg Prod.fst h)
  sq := Prod.ext u.sq v.sq
  comm x := Prod.ext (u.comm x.1).eq (v.comm x.2).eq

/-- grp.products.d4-c4-is-q8-c4. Half turn. -/
def d : Mark D where
  z := r 2
  ne := by decide
  sq := by decide
  comm := by
    rintro (i | i)
    · exact congrArg r (add_comm i 2)
    · change sr (i + 2) = sr (i - 2)
      rw [sub_eq_add_neg, show -(2 : ZMod 4) = 2 by decide]

/-- grp.products.d4-c4-is-q8-c4. Minus one. -/
def j : Mark Q where
  z := a 2
  ne := by decide
  sq := by decide
  comm := by
    rintro (i | i)
    · exact congrArg a (add_comm i 2)
    · change xa (i + 2) = xa (i - 2)
      rw [sub_eq_add_neg, show -(2 : ZMod 4) = 2 by decide]

/-- grp.products.d4-c4-is-q8-c4. The order-two subgroup of the cyclic factor. -/
def half : Mark C where
  z := c ^ 2
  ne := by decide
  sq := by decide
  comm x := mul_comm x _

/-- grp.products.d4-c4-is-q8-c4. The external central product. -/
abbrev P (u : Mark G) (v : Mark H) := (G × H) ⧸ (diag u v).sub

/-- grp.products.d4-c4-is-q8-c4. Projection to the central product. -/
abbrev proj (u : Mark G) (v : Mark H) := QuotientGroup.mk' (diag u v).sub

/-- grp.products.d4-c4-is-q8-c4. Number satisfying a predicate. -/
noncomputable def num {X : Type} (p : X → Prop) := Nat.card {x // p x}

local notation "L" => P d half
local notation "R" => P j half
local notation "π" => proj d half
local notation "ρ" => proj j half

/-- grp.products.d4-c4-is-q8-c4. The two exact order counts. -/
def Counts (X : Type) [Group X] : Prop :=
  num (fun x : X => orderOf x = 2) = 7 ∧ num (fun x : X => orderOf x = 4) = 8

/-- grp.products.d4-c4-is-q8-c4. A and B are a 1 and xa 0 respectively. -/
def Conclusion : Prop :=
  Nat.card L = 16 ∧ Nat.card R = 16 ∧
  (∃ f : R ≃* L, f (ρ (a 1, 1)) = π (r 1, 1) ∧
    f (ρ (xa 0, 1)) = π (sr 0, c) ∧ f (ρ (1, c)) = π (1, c)) ∧
  Counts L ∧ Counts R

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Specialised presentation lift, adapted from the private
quaternionLift in CentralProductD4D4. Only the three relators are needed. -/
private theorem quaternionLift {G : Type} [Group G] (u v : G)
    (period : u ^ 4 = 1) (square : u ^ 2 = v ^ 2) (conj : v * u * v⁻¹ = u⁻¹) :
    ∃ f : Q →* G, f (a 1) = u ∧ f (xa 0) = v := by
  let w (i : ZMod 4) := u ^ i.val
  have add (i j : ZMod 4) : w (i+j) = w i * w j := by
    unfold w
    rw [ZMod.val_add, ← pow_eq_pow_mod _ period, pow_add]
  have zero : w 0 = 1 := pow_zero u
  have two : w 2 = v * v := by
    change u ^ 2 = _
    rw [square, pow_two]
  have neg (i : ZMod 4) : w (-i) = (w i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← add, neg_add_cancel, zero]
  have move (i j : ZMod 4) : w i * (v * w j) = v * w (j-i) := by
    have sc : SemiconjBy v u u⁻¹ := mul_inv_eq_iff_eq_mul.mp conj
    have h := (sc.pow_right i.val).eq
    rw [inv_pow] at h
    change v * w i = (w i)⁻¹ * v at h
    have slide : w i * v = v * (w i)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq).mpr
      rw [mul_assoc, h, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_assoc, slide, mul_assoc, sub_eq_neg_add, add, neg]
  let F : Q → G
    | a i => w i
    | xa i => v * w i
  have mult (x y : Q) : F (x*y) = F x * F y := by
    cases x with
    | a i =>
      cases y with
      | a j => exact add i j
      | xa j => exact (move i j).symm
    | xa i =>
      cases y with
      | a j =>
        change v * w (i+j) = v * w i * w j
        rw [add, mul_assoc]
      | xa j =>
        change w (2+j-i) = v * w i * (v * w j)
        rw [mul_assoc, move, ← mul_assoc, add_sub_assoc, add, two]
  refine ⟨⟨⟨F, zero⟩, mult⟩, ?_, ?_⟩
  · change u ^ 1 = u
    exact pow_one _
  · change v * w 0 = v
    rw [zero, mul_one]


/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. The two dihedral generators, as in CentralProductD4D4. -/
private theorem dihedralGenerators (H : Subgroup D) (hr : r 1 ∈ H) (hs : sr 0 ∈ H) :
    ∀ x : D, x ∈ H := by
  have rotations (i : ZMod 4) : r i ∈ H := by
    have mem := H.pow_mem hr i.val
    rw [r_one_pow, ZMod.natCast_zmod_val] at mem
    exact mem
  rintro (i | i)
  · exact rotations i
  · have mem := H.mul_mem hs (rotations i)
    rw [sr_mul_r, zero_add] at mem
    exact mem

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. A fourth root of unity determines a cyclic homomorphism. -/
private def cyclicLift (w : G) (hw : w ^ 4 = 1) : C →* G where
  toFun x := w ^ x.toAdd.val
  map_one' := pow_zero w
  map_mul' x y := by
    change w ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hw, pow_add]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Every cyclic coordinate is a power of c. -/
private theorem cyclicPower (x : C) : c ^ x.toAdd.val = x := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change x.toAdd.val • (1 : ZMod 4) = x.toAdd
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. The diagonal halves the cardinality of the product. -/
private theorem size16 (u : Mark G) (h : Nat.card G = 8) : Nat.card (P u half) = 16 := by
  have count := (diag u half).sub.card_eq_card_quotient_mul_card_subgroup
  have hc : Nat.card C = 4 := (Nat.card_eq_fintype_card (α := ZMod 4)).trans (ZMod.card 4)
  rw [Nat.card_prod, h, hc, Mark.two] at count
  unfold P
  omega

-- Counting helpers adapted from CentralProductInvolutions.
variable {X Y : Type}

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Transport a count along a bijection. -/
private theorem transport (e : X ≃ Y) (p : X → Prop) (q : Y → Prop)
    (h : ∀ x, p x ↔ q (e x)) : num p = num q :=
  Nat.card_congr (e.subtypeEquiv h)

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Restrict the coset decomposition to any property of a class. -/
private theorem twice (u : Mark G) (p : G ⧸ u.sub → Prop) :
    num (fun x : G => p (QuotientGroup.mk' u.sub x)) = num p * 2 := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := u.sub)
  refine (transport e _ (fun y => p y.1 ∧ True) (fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩)).trans ?_
  unfold num
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := p) (q := fun _ : u.sub => True)),
    Nat.card_prod, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), u.two]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Split a disjoint count. -/
private theorem splitCount [Finite X] (p q : X → Prop) (h : ∀ x, p x → ¬ q x) :
    num (fun x => p x ∨ q x) = num p + num q := by
  classical
  have hd : Disjoint p q := by
    intro f hp hq x hx
    exact h x (hp x hx) (hq x hx)
  exact (Nat.card_congr (subtypeOrEquiv p q hd)).trans Nat.card_sum

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Independent coordinate choices multiply. -/
private theorem rectangle (p : X → Prop) (q : Y → Prop) :
    num (fun x : X × Y => p x.1 ∧ q x.2) = num p * num q :=
  (Nat.card_congr Equiv.subtypeProdEquivProd).trans (Nat.card_prod _ _)

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. The two disjoint rectangles, also used on centre cosets. -/
private theorem matchCount [Finite X] [Finite Y] (p r : X → Prop) (q s : Y → Prop)
    (h : ∀ x, p x → ¬ r x) :
    num (fun x : X × Y => (p x.1 ∧ q x.2) ∨ (r x.1 ∧ s x.2)) =
      num p * num q + num r * num s := by
  rw [splitCount (fun x : X × Y => p x.1 ∧ q x.2) (fun x => r x.1 ∧ s x.2)
    (fun x a b => h x.1 a.1 b.1), rectangle, rectangle]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. count-by-order. -/
structure Table (u : Mark G) (n m : ℕ) : Prop where
  all : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = u.z
  trivialSq : num (fun x : G => x ^ 2 = 1) = n
  centralSq : num (fun x : G => x ^ 2 = u.z) = m

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. The two columns exhaust the factor. -/
private theorem total [Finite G] (u : Mark G) (h : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = u.z) :
    num (fun x : G => x ^ 2 = 1) + num (fun x : G => x ^ 2 = u.z) = Nat.card G := by
  rw [← splitCount _ _ (fun _ a b => u.ne (b.symm.trans a))]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv h)

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. count-by-order, only r and r³ square to the half turn. -/
private theorem dTable : Table d 6 2 := by
  have size : Nat.card D = 8 := DihedralGroup.nat_card
  have all : ∀ x : D, x ^ 2 = 1 ∨ x ^ 2 = d.z := by
    rintro (i | i)
    · fin_cases i <;> first | left; rfl | right; rfl
    · left
      rw [pow_two, sr_mul_self]
  have two : num (fun x : D => x ^ 2 = d.z) = 2 := by
    have e : {x : D | x ^ 2 = d.z} = {r 1, r 3} := by
      ext x
      cases x with
      | r i =>
        constructor
        · intro h
          fin_cases i
          · exact (d.ne (Eq.symm h)).elim
          · exact Or.inl rfl
          · exact (d.ne (Eq.symm h)).elim
          · exact Or.inr rfl
        · rintro (h | h) <;> rw [Set.mem_ofPred_eq, h] <;> rfl
      | sr i =>
        change ((sr i : D) ^ 2 = d.z) ↔ (sr i = r 1 ∨ sr i = r 3)
        rw [pow_two, sr_mul_self]
        exact iff_of_false (Ne.symm d.ne) (by rintro (h | h) <;> cases h)
    change {x : D | x ^ 2 = d.z}.ncard = 2
    rw [e]; exact Set.ncard_pair (by decide)
  have := total d all
  exact ⟨all, by omega, two⟩

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Exponents 0,2 have square one and 1,3 have square c². -/
private theorem cyclicTable : Table half 2 2 := by
  have all : ∀ x : C, x ^ 2 = 1 ∨ x ^ 2 = half.z := by
    intro x
    rw [← cyclicPower x]
    generalize x.toAdd = i
    fin_cases i <;> first | left; rfl | right; rfl
  have two : num (fun x : C => x ^ 2 = half.z) = 2 := by
    have e : {x : C | x ^ 2 = half.z} = {c, c ^ 3} := by
      ext x
      constructor
      · rw [← cyclicPower x]
        generalize x.toAdd = i
        intro h
        fin_cases i
        · exact (half.ne (Eq.symm h)).elim
        · exact Or.inl rfl
        · exact (half.ne (Eq.symm h)).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> rfl
    change {x : C | x ^ 2 = half.z}.ncard = 2
    rw [e]
    exact Set.ncard_pair (by decide)
  have := total half all
  have size : Nat.card C = 4 := (Nat.card_eq_fintype_card (α := ZMod 4)).trans (ZMod.card 4)
  exact ⟨all, by omega, two⟩

variable {u : Mark G} {v : Mark H} {n m k l : ℕ}

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. count-by-order, the pair criterion. -/
private theorem matching (u : Mark G) (v : Mark H) (x : G × H) :
    proj u v x ^ 2 = 1 ↔ (x.1 ^ 2 = 1 ∧ x.2 ^ 2 = 1) ∨
      (x.1 ^ 2 = u.z ∧ x.2 ^ 2 = v.z) := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := (diag u v).sub) (x ^ 2)).trans
    (or_congr Prod.ext_iff Prod.ext_iff)

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. count-by-order, remove the identity. -/
private theorem removeOne [Finite G] (h : num (fun x : G => x ^ 2 = 1) = n) :
    num (fun x : G => orderOf x = 2) = n - 1 := by
  have e : (fun x : G => x ^ 2 = 1) = (fun x => x = 1 ∨ orderOf x = 2) := by
    funext x
    apply propext
    constructor
    · intro hx
      exact or_iff_not_imp_left.mpr (orderOf_eq_prime hx)
    · rintro (rfl | hx)
      · exact one_pow _
      · rw [← hx]; exact pow_orderOf_eq_one _
  rw [e, splitCount _ _ (by rintro x rfl; rw [orderOf_one]; omega)] at h
  have one : num (fun x : G => x = 1) = 1 := Nat.card_unique
  omega

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. count-by-order, apply the criterion before dividing by two. -/
private theorem halve [Finite G] [Finite H] (t : Table u n m) (w : Table v k l) :
    num (fun x : P u v => x ^ 2 = 1) = (n*k + m*l)/2 := by
  have h := twice (diag u v) (fun x => x ^ 2 = 1)
  have e := funext (fun x => propext (matching u v x))
  change num (fun x => proj u v x ^ 2 = 1) = _ at h
  rw [e, matchCount (fun x => x ^ 2 = 1) (fun x => x ^ 2 = u.z)
    (fun y => y ^ 2 = 1) (fun y => y ^ 2 = v.z) (fun _ a b => u.ne (b.symm.trans a)),
    t.trivialSq, w.trivialSq, t.centralSq, w.centralSq] at h
  rw [h, Nat.mul_div_cancel _ (by omega)]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. count-by-order, square again in each factor. -/
private theorem fourth (t : Table u n m) (w : Table v k l) (x : P u v) : x ^ 4 = 1 := by
  have aux {A : Type} [Group A] (mark : Mark A) (y : A)
      (h : y ^ 2 = 1 ∨ y ^ 2 = mark.z) : y ^ 4 = 1 := by
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact h.elim (fun e => by rw [e, one_pow]) (fun e => by rw [e, mark.sq])
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diag u v).sub x
  have hy : y ^ 4 = 1 := Prod.ext (aux u _ (t.all y.1)) (aux v _ (w.all y.2))
  rw [← map_pow, hy, map_one]

/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. count-by-order, the complement consists precisely of order four. -/
private theorem remaining [Finite G] (size : Nat.card G = 16) (four : ∀ x : G, x ^ 4 = 1)
    (sq : num (fun x : G => x ^ 2 = 1) = n) : num (fun x : G => orderOf x = 4) = 16 - n := by
  classical
  have e : (fun x : G => orderOf x = 4) = (fun x => ¬ x ^ 2 = 1) := by
    funext x
    apply propext
    have div := orderOf_dvd_iff_pow_eq_one.mpr (four x)
    rw [← orderOf_dvd_iff_pow_eq_one]
    have pos := orderOf_pos x
    have le := Nat.le_of_dvd (by omega) div
    interval_cases h : orderOf x <;> omega
  have h := Nat.card_congr (Equiv.sumCompl (fun x : G => x ^ 2 = 1))
  rw [Nat.card_sum, size] at h
  rw [e]
  change num (fun x : G => x ^ 2 = 1) + num (fun x : G => ¬x ^ 2 = 1) = 16 at h
  rw [sq] at h
  omega

set_option maxHeartbeats 2000000 in
/-- grp.products.d4-c4-is-q8-c4.proof-replace-the-reflection. Multiply the reflection
by the cyclic generator before lifting the quaternion presentation. -/
theorem replaceTheReflection : Conclusion := by
  have hd : Nat.card L = 16 := size16 d DihedralGroup.nat_card
  have eight : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hq : Nat.card R = 16 := size16 j eight
  let z := π (r 2, 1)
  have glued : π (1, c ^ 2) = z := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    right
    rfl
  have zz : z * z = 1 := by
    unfold z
    rw [← map_mul, show ((r 2, 1) : D × C) * (r 2, 1) = 1 by rfl, map_one]
  let u := π (r 1, 1)
  let t := π (sr 0, c)
  let w := π (1, c)

  -- quaternion-relations
  have relations : u ^ 4 = 1 ∧ u ^ 2 = z ∧ t ^ 2 = z ∧ t * u * t⁻¹ = u⁻¹ ∧
      w ^ 4 = 1 ∧ ∀ x : L, Commute x w := by
    have hu : u ^ 2 = z := by unfold u z; rw [← map_pow]; rfl
    refine ⟨?_, hu, ?_, ?_, ?_, ?_⟩
    · change u ^ (2 + 2) = 1
      rw [pow_add, hu, zz]
    · unfold t
      rw [← map_pow]
      exact glued
    · unfold t u
      rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
      rfl
    · unfold w
      rw [← map_pow, show ((1, c) : D × C) ^ 4 = 1 by rfl, map_one]
    · intro x
      obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk'_surjective (diag d half).sub x
      have hh : Commute (g, h) ((1, c) : D × C) :=
        Prod.ext ((mul_one g).trans (one_mul g).symm) (mul_comm h c)
      exact hh.map (π)
  obtain ⟨period, usq, tsq, conj, wc, central⟩ := relations

  -- homomorphism-onto
  obtain ⟨α, ha, hb⟩ := quaternionLift u t period (usq.trans tsq.symm) conj
  let β := cyclicLift w wc
  have hc : β c = w := pow_one w
  have comm (x : Q) (y : C) : Commute (α x) (β y) :=
    (central (α x)).pow_right y.toAdd.val
  let Ψ := MonoidHom.noncommCoprod α β comm
  have va : Ψ (a 1, 1) = u := by
    change α (a 1) * β 1 = u
    rw [map_one, mul_one, ha]
  have vb : Ψ (xa 0, 1) = t := by
    change α (xa 0) * β 1 = t
    rw [map_one, mul_one, hb]
  have vc : Ψ (1, c) = w := by
    change α 1 * β c = w
    rw [map_one, one_mul, hc]
  have onto : Function.Surjective Ψ := by
    have hu : u ∈ Ψ.range := ⟨_, va⟩
    have ht : t ∈ Ψ.range := ⟨_, vb⟩
    have hw : w ∈ Ψ.range := ⟨_, vc⟩
    have hs : π (sr 0, 1) ∈ Ψ.range := by
      have eq : t * w⁻¹ = π (sr 0, 1) := by
        unfold t w
        rw [← map_inv, ← map_mul]
        rfl
      exact eq ▸ Ψ.range.mul_mem ht (Ψ.range.inv_mem hw)
    intro x
    obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk'_surjective (diag d half).sub x
    have left : π (g, 1) ∈ Ψ.range := dihedralGenerators
      (Ψ.range.comap ((π).comp (MonoidHom.inl D C))) hu hs g
    have right : π (1, h) ∈ Ψ.range := by
      let K := Ψ.range.comap ((π).comp (MonoidHom.inr D C))
      have mem := K.pow_mem (show c ∈ K from hw) h.toAdd.val
      rw [cyclicPower] at mem
      exact mem
    change π (g, h) ∈ Ψ.range
    have both := Ψ.range.mul_mem left right
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] at both
    exact both

  -- kernel
  let E := QuotientGroup.quotientKerEquivOfSurjective Ψ onto
  have size : Nat.card Ψ.ker = 2 := by
    have quotient : Nat.card ((Q × C) ⧸ Ψ.ker) = 16 :=
      (Nat.card_congr E.toEquiv).trans hd
    have count := Ψ.ker.card_eq_card_quotient_mul_card_subgroup
    have four : Nat.card C = 4 := (Nat.card_eq_fintype_card (α := ZMod 4)).trans (ZMod.card 4)
    rw [Nat.card_prod, eight, four, quotient] at count
    omega
  have minus : (a 2, c ^ 2) ∈ Ψ.ker := by
    have wsq : w ^ 2 = z := by unfold w; rw [← map_pow]; exact glued
    change α (a 2) * β (c ^ 2) = 1
    rw [show (a 2 : Q) = a 1 ^ 2 by rfl, map_pow, ha, usq, map_pow, hc, wsq, zz]
  have kerEq : (diag j half).sub = Ψ.ker := by
    have incl : (diag j half).sub ≤ Ψ.ker := by
      rintro x (rfl | rfl)
      · exact Ψ.ker.one_mem
      · exact minus
    apply Subgroup.eq_of_le_of_card_ge incl
    rw [size, Mark.two]
  let iso : R ≃* L := (QuotientGroup.quotientMulEquivOfEq kerEq).trans E
  have induced (p : Q × C) : iso (ρ p) = Ψ p := rfl

  -- count-by-order
  have counts : Counts L := by
    have sq : num (fun x : L => x ^ 2 = 1) = 8 := halve dTable cyclicTable
    exact ⟨removeOne sq, remaining hd (fourth dTable cyclicTable) sq⟩
  have transfer (n : ℕ) :
      num (fun x : R => orderOf x = n) = num (fun x : L => orderOf x = n) :=
    transport iso.toEquiv _ _ (fun x => by
      change orderOf x = n ↔ orderOf (iso x) = n
      rw [iso.orderOf_eq])
  exact ⟨hd, hq, ⟨iso, (induced _).trans va, (induced _).trans vb, (induced _).trans vc⟩,
    counts, (transfer 2).trans counts.1, (transfer 4).trans counts.2⟩

/-- grp.products.d4-c4-is-q8-c4. Both quotient sizes, the prescribed isomorphism
and the two distributions of element orders. -/
theorem centralProductIso : Conclusion := replaceTheReflection

end Arche.Lessons.Products.CentralProductD4C4
