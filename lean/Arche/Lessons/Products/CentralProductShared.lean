import Mathlib

/-! Counting in a product of two groups with central involutions identified. Shared by the
certificates of grp.products.d4-c4-is-q8-c4 and
grp.products.central-products-of-d4-and-q8-involutions. -/

namespace Arche.Lessons.Products.CentralProduct

open DihedralGroup QuaternionGroup
local notation "D" => DihedralGroup 4
local notation "Q" => QuaternionGroup 2

variable {G H : Type} [Group G] [Group H]

/-- The chosen central involution. -/
structure Mark (G : Type) [Group G] where
  z : G
  ne : z ≠ 1
  sq : z ^ 2 = 1
  comm : ∀ x, Commute x z

/-- The subgroup {1,z}. -/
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

/-- Centrality gives normality. -/
instance (u : Mark G) : u.sub.Normal where
  conj_mem := by
    rintro x (rfl | rfl) g
    · left; rw [mul_one, mul_inv_cancel]
    · right; rw [(u.comm g).eq, mul_inv_cancel_right]; rfl

/-- Each coset has two representatives. -/
theorem Mark.two (u : Mark G) : Nat.card u.sub = 2 := by
  change ({1, u.z} : Set G).ncard = 2
  exact Set.ncard_pair (Ne.symm u.ne)

/-- The diagonal mark cuts out the stated kernel. -/
def diag (u : Mark G) (v : Mark H) : Mark (G × H) where
  z := (u.z, v.z)
  ne h := u.ne (congrArg Prod.fst h)
  sq := Prod.ext u.sq v.sq
  comm x := Prod.ext (u.comm x.1).eq (v.comm x.2).eq

/-- Half turn. -/
def d : Mark D where
  z := r 2
  ne := by decide
  sq := by decide
  comm := by
    rintro (i | i)
    · exact congrArg r (add_comm i 2)
    · change sr (i + 2) = sr (i - 2)
      rw [sub_eq_add_neg, show -(2 : ZMod 4) = 2 by decide]

/-- Minus one. -/
def j : Mark Q where
  z := a 2
  ne := by decide
  sq := by decide
  comm := by
    rintro (i | i)
    · exact congrArg a (add_comm i 2)
    · change xa (i + 2) = xa (i - 2)
      rw [sub_eq_add_neg, show -(2 : ZMod 4) = 2 by decide]

/-- The external central product. -/
abbrev P (u : Mark G) (v : Mark H) := (G × H) ⧸ (diag u v).sub

/-- Projection to the central product. -/
abbrev proj (u : Mark G) (v : Mark H) := QuotientGroup.mk' (diag u v).sub

/-- Number satisfying a predicate. -/
noncomputable def num {X : Type} (p : X → Prop) := Nat.card {x // p x}

variable {X Y : Type}

/-- Transport a count along a bijection. -/
theorem transport (e : X ≃ Y) (p : X → Prop) (q : Y → Prop)
    (h : ∀ x, p x ↔ q (e x)) : num p = num q :=
  Nat.card_congr (e.subtypeEquiv h)

/-- Restrict the coset decomposition to any property of a class. -/
theorem twice (u : Mark G) (p : G ⧸ u.sub → Prop) :
    num (fun x : G => p (QuotientGroup.mk' u.sub x)) = num p * 2 := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := u.sub)
  refine (transport e _ (fun y => p y.1 ∧ True) (fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩)).trans ?_
  unfold num
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := p) (q := fun _ : u.sub => True)),
    Nat.card_prod, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), u.two]

/-- Split a disjoint count. -/
theorem splitCount [Finite X] (p q : X → Prop) (h : ∀ x, p x → ¬ q x) :
    num (fun x => p x ∨ q x) = num p + num q := by
  classical
  have hd : Disjoint p q := by
    intro f hp hq x hx
    exact h x (hp x hx) (hq x hx)
  exact (Nat.card_congr (subtypeOrEquiv p q hd)).trans Nat.card_sum

/-- Independent coordinate choices multiply. -/
theorem rectangle (p : X → Prop) (q : Y → Prop) :
    num (fun x : X × Y => p x.1 ∧ q x.2) = num p * num q :=
  (Nat.card_congr Equiv.subtypeProdEquivProd).trans (Nat.card_prod _ _)

/-- The two disjoint rectangles, also used on centre cosets. -/
theorem matchCount [Finite X] [Finite Y] (p r : X → Prop) (q s : Y → Prop)
    (h : ∀ x, p x → ¬ r x) :
    num (fun x : X × Y => (p x.1 ∧ q x.2) ∨ (r x.1 ∧ s x.2)) =
      num p * num q + num r * num s := by
  rw [splitCount (fun x : X × Y => p x.1 ∧ q x.2) (fun x => r x.1 ∧ s x.2)
    (fun x a b => h x.1 a.1 b.1), rectangle, rectangle]

/-- count-by-order. -/
structure Table (u : Mark G) (n m : ℕ) : Prop where
  all : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = u.z
  trivialSq : num (fun x : G => x ^ 2 = 1) = n
  centralSq : num (fun x : G => x ^ 2 = u.z) = m

/-- The two columns exhaust the factor. -/
theorem total [Finite G] (u : Mark G) (h : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = u.z) :
    num (fun x : G => x ^ 2 = 1) + num (fun x : G => x ^ 2 = u.z) = Nat.card G := by
  rw [← splitCount _ _ (fun _ a b => u.ne (b.symm.trans a))]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv h)

/-- count-by-order, only r and r³ square to the half turn. -/
theorem dTable : Table d 6 2 := by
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

variable {u : Mark G} {v : Mark H} {n m k l : ℕ}

/-- count-by-order, the pair criterion. -/
theorem matching (u : Mark G) (v : Mark H) (x : G × H) :
    proj u v x ^ 2 = 1 ↔ (x.1 ^ 2 = 1 ∧ x.2 ^ 2 = 1) ∨
      (x.1 ^ 2 = u.z ∧ x.2 ^ 2 = v.z) := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := (diag u v).sub) (x ^ 2)).trans
    (or_congr Prod.ext_iff Prod.ext_iff)

/-- count-by-order, remove the identity. -/
theorem removeOne [Finite G] (h : num (fun x : G => x ^ 2 = 1) = n) :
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

/-- count-by-order, apply the criterion before dividing by two. -/
theorem halve [Finite G] [Finite H] (t : Table u n m) (w : Table v k l) :
    num (fun x : P u v => x ^ 2 = 1) = (n*k + m*l)/2 := by
  have h := twice (diag u v) (fun x => x ^ 2 = 1)
  have e := funext (fun x => propext (matching u v x))
  change num (fun x => proj u v x ^ 2 = 1) = _ at h
  rw [e, matchCount (fun x => x ^ 2 = 1) (fun x => x ^ 2 = u.z)
    (fun y => y ^ 2 = 1) (fun y => y ^ 2 = v.z) (fun _ a b => u.ne (b.symm.trans a)),
    t.trivialSq, w.trivialSq, t.centralSq, w.centralSq] at h
  rw [h, Nat.mul_div_cancel _ (by omega)]

/-- count-by-order, square again in each factor. -/
theorem fourth (t : Table u n m) (w : Table v k l) (x : P u v) : x ^ 4 = 1 := by
  have aux {A : Type} [Group A] (mark : Mark A) (y : A)
      (h : y ^ 2 = 1 ∨ y ^ 2 = mark.z) : y ^ 4 = 1 := by
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact h.elim (fun e => by rw [e, one_pow]) (fun e => by rw [e, mark.sq])
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diag u v).sub x
  have hy : y ^ 4 = 1 := Prod.ext (aux u _ (t.all y.1)) (aux v _ (w.all y.2))
  rw [← map_pow, hy, map_one]

/-- count-by-order, the complement consists precisely of order four. -/
theorem remaining {N : ℕ} [Finite G] (size : Nat.card G = N) (four : ∀ x : G, x ^ 4 = 1)
    (sq : num (fun x : G => x ^ 2 = 1) = n) : num (fun x : G => orderOf x = 4) = N - n := by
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
  change num (fun x : G => x ^ 2 = 1) + num (fun x : G => ¬x ^ 2 = 1) = N at h
  rw [sq] at h
  omega

end Arche.Lessons.Products.CentralProduct
