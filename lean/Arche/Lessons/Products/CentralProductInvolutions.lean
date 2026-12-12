import Mathlib

namespace Arche.Lessons.Products.CentralProductInvolutions

open DihedralGroup QuaternionGroup
local notation "D" => DihedralGroup 4
local notation "Q" => QuaternionGroup 2
local notation "F" => ZMod 2

variable {G H : Type} [Group G] [Group H]

/-- grp.products.central-products-of-d4-and-q8-involutions. The chosen central involution. -/
structure Mark (G : Type) [Group G] where
  z : G
  ne : z ≠ 1
  sq : z ^ 2 = 1
  comm : ∀ x, Commute x z

/-- grp.products.central-products-of-d4-and-q8-involutions. The subgroup {1,z}. -/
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

/-- grp.products.central-products-of-d4-and-q8-involutions. Centrality gives normality. -/
instance (u : Mark G) : u.sub.Normal where
  conj_mem := by
    rintro x (rfl | rfl) g
    · left; rw [mul_one, mul_inv_cancel]
    · right; rw [(u.comm g).eq, mul_inv_cancel_right]; rfl

/-- grp.products.central-products-of-d4-and-q8-involutions. Each coset has two representatives. -/
theorem Mark.two (u : Mark G) : Nat.card u.sub = 2 := by
  change ({1, u.z} : Set G).ncard = 2
  exact Set.ncard_pair (Ne.symm u.ne)

/-- grp.products.central-products-of-d4-and-q8-involutions. The diagonal mark cuts out the stated kernel. -/
def diag (u : Mark G) (v : Mark H) : Mark (G × H) where
  z := (u.z, v.z)
  ne h := u.ne (congrArg Prod.fst h)
  sq := Prod.ext u.sq v.sq
  comm x := Prod.ext (u.comm x.1).eq (v.comm x.2).eq

/-- grp.products.central-products-of-d4-and-q8-involutions. Half turn. -/
def d : Mark D where
  z := r 2
  ne := by decide
  sq := by decide
  comm := by rintro (i | i) <;> fin_cases i <;> exact (show _ * _ = _ * _ from by decide)

/-- grp.products.central-products-of-d4-and-q8-involutions. Minus one. -/
def j : Mark Q where
  z := a 2
  ne := by decide
  sq := by decide
  comm := by rintro (i | i) <;> fin_cases i <;> exact (show _ * _ = _ * _ from by decide)

/-- grp.products.central-products-of-d4-and-q8-involutions. The external central product. -/
abbrev P (u : Mark G) (v : Mark H) := (G × H) ⧸ (diag u v).sub

/-- grp.products.central-products-of-d4-and-q8-involutions. Projection to the central product. -/
abbrev proj (u : Mark G) (v : Mark H) := QuotientGroup.mk' (diag u v).sub

/-- grp.products.central-products-of-d4-and-q8-involutions. Number satisfying a predicate. -/
noncomputable def num {X : Type} (p : X → Prop) := Nat.card {x // p x}

/-- grp.products.central-products-of-d4-and-q8-involutions. One row, including both exact orders. -/
def Row (X : Type) [Group X] (n m k : ℕ) : Prop :=
  Nat.card X = 32 ∧ (∀ x : X, x ^ 4 = 1) ∧ num (fun x : X => x ^ 2 = 1) = n ∧
  num (fun x : X => orderOf x = 2) = m ∧ num (fun x : X => orderOf x = 4) = k

/-- grp.products.central-products-of-d4-and-q8-involutions. All three diagonal quotients and both exclusions. -/
def Conclusion : Prop :=
  Row (P d d) 20 19 12 ∧ Row (P d j) 12 11 20 ∧ Row (P j j) 20 19 12 ∧
  IsEmpty (P d j ≃* P d d) ∧ IsEmpty (P d j ≃* P j j)

variable {X Y : Type}

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Transport a count along a bijection. -/
private theorem transport (e : X ≃ Y) (p : X → Prop) (q : Y → Prop)
    (h : ∀ x, p x ↔ q (e x)) : num p = num q :=
  Nat.card_congr (e.subtypeEquiv h)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Restrict the coset decomposition to any property of a class. -/
private theorem twice (u : Mark G) (p : G ⧸ u.sub → Prop) :
    num (fun x : G => p (QuotientGroup.mk' u.sub x)) = num p * 2 := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := u.sub)
  refine (transport e _ (fun y => p y.1 ∧ True) (fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩)).trans ?_
  unfold num
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := p) (q := fun _ : u.sub => True)),
    Nat.card_prod, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), u.two]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Split a disjoint count. -/
private theorem splitCount [Finite X] (p q : X → Prop) (h : ∀ x, p x → ¬ q x) :
    num (fun x => p x ∨ q x) = num p + num q := by
  classical
  have hd : Disjoint p q := by
    intro f hp hq x hx
    exact h x (hp x hx) (hq x hx)
  exact (Nat.card_congr (subtypeOrEquiv p q hd)).trans Nat.card_sum

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Independent coordinate choices multiply. -/
private theorem rectangle (p : X → Prop) (q : Y → Prop) :
    num (fun x : X × Y => p x.1 ∧ q x.2) = num p * num q :=
  (Nat.card_congr Equiv.subtypeProdEquivProd).trans (Nat.card_prod _ _)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. The two disjoint rectangles, also used on centre cosets. -/
private theorem matchCount [Finite X] [Finite Y] (p r : X → Prop) (q s : Y → Prop)
    (h : ∀ x, p x → ¬ r x) :
    num (fun x : X × Y => (p x.1 ∧ q x.2) ∨ (r x.1 ∧ s x.2)) =
      num p * num q + num r * num s := by
  rw [splitCount (fun x : X × Y => p x.1 ∧ q x.2) (fun x => r x.1 ∧ s x.2)
    (fun x a b => h x.1 a.1 b.1), rectangle, rectangle]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step squares-in-the-factors. -/
structure Table (u : Mark G) (n m : ℕ) : Prop where
  size : Nat.card G = 8
  all : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = u.z
  trivialSq : num (fun x : G => x ^ 2 = 1) = n
  centralSq : num (fun x : G => x ^ 2 = u.z) = m

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. The two columns exhaust the factor. -/
private theorem total [Finite G] (u : Mark G) (h : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = u.z) :
    num (fun x : G => x ^ 2 = 1) + num (fun x : G => x ^ 2 = u.z) = Nat.card G := by
  rw [← splitCount _ _ (fun _ a b => u.ne (b.symm.trans a))]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv h)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step squares-in-the-factors, only r and r³ square to the half turn. -/
private theorem dTable : Table d 6 2 := by
  have size : Nat.card D = 8 := DihedralGroup.nat_card
  have all : ∀ x : D, x ^ 2 = 1 ∨ x ^ 2 = d.z := by
    rintro (i | i) <;> fin_cases i <;> first | left; decide | right; decide
  have two : num (fun x : D => x ^ 2 = d.z) = 2 := by
    have e : {x : D | x ^ 2 = d.z} = {r 1, r 3} := by
      ext x
      cases x with
      | r i => fin_cases i <;> decide
      | sr i => fin_cases i <;> decide
    change {x : D | x ^ 2 = d.z}.ncard = 2
    rw [e]; exact Set.ncard_pair (by decide)
  have := total d all
  exact ⟨size, all, by omega, two⟩

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step squares-in-the-factors, only ±1 square to one. -/
private theorem jTable : Table j 2 6 := by
  have size : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have all : ∀ x : Q, x ^ 2 = 1 ∨ x ^ 2 = j.z := by
    rintro (i | i) <;> fin_cases i <;> first | left; decide | right; decide
  have two : num (fun x : Q => x ^ 2 = 1) = 2 := by
    have e : {x : Q | x ^ 2 = 1} = {1, a 2} := by
      ext x
      cases x with
      | a i => fin_cases i <;> decide
      | xa i => fin_cases i <;> decide
    change {x : Q | x ^ 2 = 1}.ncard = 2
    rw [e]; exact Set.ncard_pair (by decide)
  have := total j all
  exact ⟨size, all, two, by omega⟩

variable {u : Mark G} {v : Mark H} {n m k l : ℕ}

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step matching-squares-criterion. -/
private theorem matching (u : Mark G) (v : Mark H) (x : G × H) :
    proj u v x ^ 2 = 1 ↔ (x.1 ^ 2 = 1 ∧ x.2 ^ 2 = 1) ∨
      (x.1 ^ 2 = u.z ∧ x.2 ^ 2 = v.z) := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := (diag u v).sub) (x ^ 2)).trans
    (or_congr Prod.ext_iff Prod.ext_iff)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step count-and-halve, 64 representatives in classes of two. -/
private theorem sizeP (t : Table u n m) (w : Table v k l) : Nat.card (P u v) = 32 := by
  have h := (diag u v).sub.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_prod, t.size, w.size, Mark.two] at h
  unfold P
  omega

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step count-and-halve, remove the identity. -/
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

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step count-and-halve, apply the criterion before dividing by two. -/
private theorem halve [Finite G] [Finite H] (t : Table u n m) (w : Table v k l) :
    num (fun x : P u v => x ^ 2 = 1) = (n*k + m*l)/2 := by
  have h := twice (diag u v) (fun x => x ^ 2 = 1)
  have e := funext (fun x => propext (matching u v x))
  change num (fun x => proj u v x ^ 2 = 1) = _ at h
  rw [e, matchCount (fun x => x ^ 2 = 1) (fun x => x ^ 2 = u.z)
    (fun y => y ^ 2 = 1) (fun y => y ^ 2 = v.z) (fun _ a b => u.ne (b.symm.trans a)),
    t.trivialSq, w.trivialSq, t.centralSq, w.centralSq] at h
  rw [h, Nat.mul_div_cancel _ (by omega)]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step fourth-powers, square again in each factor. -/
private theorem fourth (t : Table u n m) (w : Table v k l) (x : P u v) : x ^ 4 = 1 := by
  have aux {A : Type} [Group A] (c : Mark A) (y : A)
      (h : y ^ 2 = 1 ∨ y ^ 2 = c.z) : y ^ 4 = 1 := by
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact h.elim (fun e => by rw [e, one_pow]) (fun e => by rw [e, c.sq])
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diag u v).sub x
  have hy : y ^ 4 = 1 := Prod.ext (aux u _ (t.all y.1)) (aux v _ (w.all y.2))
  rw [← map_pow, hy, map_one]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step fourth-powers, the complement consists precisely of order four. -/
private theorem remaining [Finite G] (size : Nat.card G = 32) (four : ∀ x : G, x ^ 4 = 1)
    (sq : num (fun x : G => x ^ 2 = 1) = n) : num (fun x : G => orderOf x = 4) = 32 - n := by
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
  change num (fun x : G => x ^ 2 = 1) + num (fun x : G => ¬x ^ 2 = 1) = 32 at h
  rw [sq] at h
  omega

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Steps count-and-halve and fourth-powers for an arbitrary row. -/
private theorem pairRow [Finite G] [Finite H] (t : Table u n m) (w : Table v k l) :
    Row (P u v) ((n*k+m*l)/2) ((n*k+m*l)/2-1) (32-(n*k+m*l)/2) := by
  have size := sizeP t w
  have sq := halve t w
  have invol := removeOne sq
  have four := fourth t w
  exact ⟨size, four, sq, invol, remaining size four sq⟩

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Step not-isomorphic, transport the order-two subtype. -/
private theorem separate {i o : ℕ} (a : Row G n 11 i) (b : Row H m 19 o) :
    IsEmpty (G ≃* H) := by
  constructor
  intro e
  have h := transport e.toEquiv (fun x => orderOf x = 2) (fun y => orderOf y = 2)
    (fun x => by change orderOf x = 2 ↔ orderOf (e x) = 2; rw [e.orderOf_eq])
  rw [a.2.2.2.1, b.2.2.2.1] at h
  omega

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-count-pairs-with-matching-squares. Count matching pairs, halve, then distinguish by order. -/
theorem countPairs : Conclusion := by
  have dd := pairRow dTable dTable
  have dq := pairRow dTable jTable
  have qq := pairRow jTable jTable
  exact ⟨dd, dq, qq, separate dq dd, separate dq qq⟩

-- factor-function
/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. A mark gives the full centre if centrality forces membership. -/
private theorem fullCentre (u : Mark G) (h : ∀ x ∈ Subgroup.center G, x ∈ u.sub) :
    u.sub = Subgroup.center G := by
  apply le_antisymm _ h
  rintro x (rfl | rfl)
  · exact (Subgroup.center G).one_mem
  · exact Subgroup.mem_center_iff.mpr (fun x => (u.comm x).eq)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. The other rotations fail to commute with s, the reflections with r. -/
theorem dCentre : d.sub = Subgroup.center D := by
  apply fullCentre
  rintro (i | i) hx
  · have h := Subgroup.mem_center_iff.mp hx (sr 0)
    fin_cases i <;> first | left; decide | right; decide | exact absurd h (by decide)
  · have h := Subgroup.mem_center_iff.mp hx (r 1)
    fin_cases i <;> exact absurd h (by decide)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Test commutation with B and A respectively. -/
theorem jCentre : j.sub = Subgroup.center Q := by
  apply fullCentre
  rintro (i | i) hx
  · have h := Subgroup.mem_center_iff.mp hx (xa 0)
    fin_cases i <;> first | left; decide | right; decide | exact absurd h (by decide)
  · have h := Subgroup.mem_center_iff.mp hx (a 1)
    fin_cases i <;> exact absurd h (by decide)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Representatives of one coset have identical squares. -/
private theorem sameSquare (u : Mark G) (x y : G) (h : x⁻¹ * y ∈ u.sub) :
    x ^ 2 = y ^ 2 := by
  rcases h with h | h
  · rw [inv_mul_eq_one.mp h]
  · have e : y = x * u.z := inv_mul_eq_iff_eq_mul.mp h
    rw [e, (u.comm x).mul_pow, u.sq, mul_one]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step factor-function. Record a square on the quotient itself. -/
noncomputable def q (u : Mark G) : G ⧸ u.sub → F := by
  classical
  exact Quotient.lift (fun x : G => if x ^ 2 = 1 then 0 else 1)
    (fun x y h => by rw [sameSquare u x y (QuotientGroup.leftRel_apply.mp h)])

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Read the value on any representative. -/
private theorem qZero (u : Mark G) (x : G) :
    q u (QuotientGroup.mk' u.sub x) = 0 ↔ x ^ 2 = 1 := by
  classical
  change (if x ^ 2 = 1 then (0 : F) else 1) = 0 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Read a nontrivial square as one. -/
private theorem qOne (u : Mark G) (x : G) (h : x ^ 2 = 1 ∨ x ^ 2 = u.z) :
    q u (QuotientGroup.mk' u.sub x) = 1 ↔ x ^ 2 = u.z := by
  classical
  change (if x ^ 2 = 1 then (0 : F) else 1) = 1 ↔ _
  split_ifs with e
  · exact iff_of_false zero_ne_one (fun a => u.ne (a.symm.trans e))
  · exact iff_of_true rfl (h.resolve_left e)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step factor-function.
The four representatives 1, r, s, rs give the values in the dihedral row. -/
theorem dValues :
    q d (QuotientGroup.mk' d.sub 1) = 0 ∧
    q d (QuotientGroup.mk' d.sub (r 1)) = 1 ∧
    q d (QuotientGroup.mk' d.sub (sr 0)) = 0 ∧
    q d (QuotientGroup.mk' d.sub (r 1 * sr 0)) = 0 :=
  ⟨(qZero d _).mpr (one_pow _), (qOne d _ (dTable.all _)).mpr (by decide),
   (qZero d _).mpr (by decide), (qZero d _).mpr (by decide)⟩

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step factor-function.
The four representatives 1, A, B, AB give the values in the quaternion row. -/
theorem jValues :
    q j (QuotientGroup.mk' j.sub 1) = 0 ∧
    q j (QuotientGroup.mk' j.sub (a 1)) = 1 ∧
    q j (QuotientGroup.mk' j.sub (xa 0)) = 1 ∧
    q j (QuotientGroup.mk' j.sub (a 1 * xa 0)) = 1 :=
  ⟨(qZero j _).mpr (one_pow _), (qOne j _ (jTable.all _)).mpr (by decide),
   (qOne j _ (jTable.all _)).mpr (by decide), (qOne j _ (jTable.all _)).mpr (by decide)⟩

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step factor-function. Group the square table into two-element cosets. -/
private theorem factorCounts (t : Table u n m) :
    num (fun x => q u x = 0) = n/2 ∧ num (fun x => q u x = 1) = m/2 := by
  have a := twice u (fun x => q u x = 0)
  have b := twice u (fun x => q u x = 1)
  rw [funext (fun x => propext (qZero u x)), t.trivialSq] at a
  rw [funext (fun x => propext (qOne u x (t.all x))), t.centralSq] at b
  constructor
  · rw [a, Nat.mul_div_cancel _ (by omega)]
  · rw [b, Nat.mul_div_cancel _ (by omega)]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. The two central involutions have the same image. -/
private theorem glue (u : Mark G) (v : Mark H) : proj u v (u.z, 1) = proj u v (1, v.z) := by
  have e : proj u v (u.z, v.z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
  have h : (u.z, 1) = (1, v.z) * (u.z, v.z) :=
    Prod.ext (one_mul _).symm (v.sq.symm.trans (pow_two v.z))
  rw [h, map_mul, e, mul_one]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. The common image is a central involution in P. -/
def shared (u : Mark G) (v : Mark H) : Mark (P u v) where
  z := proj u v (u.z, 1)
  ne h := by
    have mem : (u.z, (1 : H)) ∈ (diag u v).sub := (QuotientGroup.eq_one_iff _).mp h
    rcases mem with a | b
    · exact u.ne (congrArg Prod.fst a)
    · exact v.ne (congrArg Prod.snd (Eq.symm b))
  sq := by
    have e : (u.z, (1 : H)) ^ 2 = 1 := Prod.ext u.sq (one_pow _)
    rw [← map_pow, e, map_one]
  comm x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diag u v).sub x
    have h : Commute y (u.z, 1) := Prod.ext (u.comm y.1).eq (Commute.one_right _).eq
    exact h.map (proj u v)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Encode a square by a binary exponent. -/
private theorem encode (u : Mark G) (x : G) (h : x ^ 2 = 1 ∨ x ^ 2 = u.z) :
    x ^ 2 = u.z ^ (q u (QuotientGroup.mk' u.sub x)).val := by
  rcases h with e | e
  · rw [(qZero u x).mpr e, ZMod.val_zero, pow_zero, e]
  · rw [(qOne u x (.inr e)).mpr e, ZMod.val_one, pow_one, e]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Multiplication adds exponents modulo two. -/
private theorem bitAdd (u : Mark G) (a b : F) :
    u.z ^ a.val * u.z ^ b.val = u.z ^ (a+b).val := by
  rw [← pow_add, ZMod.val_add]
  have h := congrArg (fun i : ℕ => u.z ^ i) (Nat.mod_add_div (a.val+b.val) 2)
  rw [pow_add, pow_mul, u.sq, one_pow, mul_one] at h
  exact h.symm

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step squares-add. Split the two powers and identify their bases. -/
private theorem squaresAdd (t : Table u n m) (w : Table v k l) (x : G) (y : H) :
    proj u v (x,y) ^ 2 = (shared u v).z ^
      (q u (QuotientGroup.mk' u.sub x) + q v (QuotientGroup.mk' v.sub y)).val := by
  let a := (q u (QuotientGroup.mk' u.sub x)).val
  let b := (q v (QuotientGroup.mk' v.sub y)).val
  have split : (x,y) ^ 2 = (u.z, (1 : H)) ^ a * ((1 : G), v.z) ^ b := by
    apply Prod.ext
    · change x ^ 2 = u.z ^ a * 1 ^ b
      rw [one_pow, mul_one]
      exact encode u x (t.all x)
    · change y ^ 2 = 1 ^ a * v.z ^ b
      rw [one_pow, one_mul]
      exact encode v y (w.all y)
  rw [← map_pow, split, map_mul, map_pow, map_pow, ← glue, ← bitAdd]
  rfl

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. The exponent is determined by the square, independently of representatives. -/
private theorem decode (c : Mark G) (x : G) (a : F) (h : x ^ 2 = c.z ^ a.val) :
    (x ^ 2 = 1 ∨ x ^ 2 = c.z) ∧ q c (QuotientGroup.mk' c.sub x) = a := by
  have two : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact .inl rfl | exact .inr rfl
  rcases two with rfl | rfl
  · rw [ZMod.val_zero, pow_zero] at h
    exact ⟨.inl h, (qZero c x).mpr h⟩
  · rw [ZMod.val_one, pow_one] at h
    exact ⟨.inr h, (qOne c x (.inr h)).mpr h⟩

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step coordinates. Projection followed by passage to the common central quotient. -/
private def toV (u : Mark G) (v : Mark H) :=
  (QuotientGroup.mk' (shared u v).sub).comp (proj u v)

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Changing either representative by its central involution has no effect. -/
private theorem kill (u : Mark G) (v : Mark H) (x : G) (y : H)
    (hx : x ∈ u.sub) (hy : y ∈ v.sub) : toV u v (x,y) = 1 := by
  have a : toV u v (u.z, 1) = 1 :=
    (QuotientGroup.eq_one_iff (N := (shared u v).sub) (proj u v (u.z,1))).mpr (Or.inr rfl)
  have b : toV u v (1, v.z) = 1 := by
    change QuotientGroup.mk' (shared u v).sub (proj u v (1,v.z)) = 1
    rw [← glue]
    exact a
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact map_one (toV u v)
  · exact b
  · exact a
  · have e : (u.z, v.z) = (u.z, 1) * (1, v.z) :=
      Prod.ext (mul_one _).symm (one_mul _).symm
    rw [e, map_mul, a, b, mul_one]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step coordinates. Descend to the product of the two factor quotients. -/
def kappa (u : Mark G) (v : Mark H) :
    (G ⧸ u.sub) × (H ⧸ v.sub) → P u v ⧸ (shared u v).sub :=
  fun p => Quotient.lift₂ (fun x y => toV u v (x,y)) (by
    intro x y x' y' hx hy
    apply inv_mul_eq_one.mp
    rw [← map_inv, ← map_mul]
    exact kill u v _ _ (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy))
    p.1 p.2

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step coordinates. Surjectivity between two sets of sixteen elements. -/
private theorem coordinates [Finite G] [Finite H] (t : Table u n m) (w : Table v k l) :
    Function.Bijective (kappa u v) := by
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (shared u v).sub a
    obtain ⟨⟨g,h⟩, rfl⟩ := QuotientGroup.mk'_surjective (diag u v).sub x
    exact ⟨(QuotientGroup.mk' u.sub g, QuotientGroup.mk' v.sub h), rfl⟩
  · have a := u.sub.card_eq_card_quotient_mul_card_subgroup
    have b := v.sub.card_eq_card_quotient_mul_card_subgroup
    have c := (shared u v).sub.card_eq_card_quotient_mul_card_subgroup
    rw [t.size, u.two] at a
    rw [w.size, v.two] at b
    rw [sizeP t w, Mark.two] at c
    have h₁ : Nat.card (G ⧸ u.sub) = 4 := by omega
    have h₂ : Nat.card (H ⧸ v.sub) = 4 := by omega
    rw [Nat.card_prod, h₁, h₂]
    omega

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step coordinates. Read the descended square in these coordinates. -/
private theorem inCoordinates (t : Table u n m) (w : Table v k l)
    (p : (G ⧸ u.sub) × (H ⧸ v.sub)) :
    q (shared u v) (kappa u v p) = q u p.1 + q v p.2 := by
  rcases p with ⟨a,b⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective u.sub a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective v.sub b
  exact (decode (shared u v) _ _ (squaresAdd t w x y)).2

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Two binary contributions cancel precisely in the two matching cases. -/
private theorem cancelBits (a b : F) :
    a + b = 0 ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  have bit (x : F) : x = 0 ∨ x = 1 := by
    fin_cases x <;> first | exact .inl rfl | exact .inr rfl
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;> decide

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step count-zeros. Pull back along κ and count n₀m₀ + n₁m₁. -/
private theorem zeros [Finite G] [Finite H] (t : Table u n m) (w : Table v k l) :
    num (fun x => q (shared u v) x = 0) = (n/2)*(k/2) + (m/2)*(l/2) := by
  let e := Equiv.ofBijective (kappa u v) (coordinates t w)
  have h := transport e
    (fun p => (q u p.1 = 0 ∧ q v p.2 = 0) ∨ (q u p.1 = 1 ∧ q v p.2 = 1))
    (fun x => q (shared u v) x = 0) (by
      intro p
      change _ ↔ q (shared u v) (kappa u v p) = 0
      rw [inCoordinates t w, cancelBits])
  rw [← h, matchCount (fun x => q u x = 0) (fun x => q u x = 1)
    (fun y => q v y = 0) (fun y => q v y = 1) (fun _ a b => zero_ne_one (a.symm.trans b)),
    (factorCounts t).1, (factorCounts t).2, (factorCounts w).1, (factorCounts w).2]

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Step back-to-elements. Double the zeros and square the central values. -/
private theorem back [Finite G] [Finite H] (t : Table u n m) (w : Table v k l) {i : ℕ}
    (count : num (fun x => q (shared u v) x = 0) = i) :
    Row (P u v) (i*2) (i*2-1) (32-i*2) := by
  have size := sizeP t w
  have sq := twice (shared u v) (fun x => q (shared u v) x = 0)
  rw [funext (fun x => propext (qZero (shared u v) x)), count] at sq
  have invol := removeOne sq
  have four (x : P u v) : x ^ 4 = 1 := by
    obtain ⟨⟨g,h⟩, rfl⟩ := QuotientGroup.mk'_surjective (diag u v).sub x
    have e := (decode (shared u v) _ _ (squaresAdd t w g h)).1
    rw [show 4 = 2*2 by rfl, pow_mul]
    exact e.elim (fun a => by rw [a, one_pow]) (fun a => by rw [a, Mark.sq])
  exact ⟨size, four, sq, invol, remaining size four sq⟩

/-- grp.products.central-products-of-d4-and-q8-involutions.proof-squaring-as-a-quadratic-form. Count zeros on the central quotient before returning to elements. -/
theorem quadraticForm : Conclusion := by
  have dd₀ : num (fun x => q (shared d d) x = 0) = 10 := zeros dTable dTable
  have dq₀ : num (fun x => q (shared d j) x = 0) = 6 := zeros dTable jTable
  have qq₀ : num (fun x => q (shared j j) x = 0) = 10 := zeros jTable jTable
  have dd := back dTable dTable dd₀
  have dq := back dTable jTable dq₀
  have qq := back jTable jTable qq₀
  exact ⟨dd, dq, qq, separate dq dd, separate dq qq⟩

/-- grp.products.central-products-of-d4-and-q8-involutions. The three rows and the non-isomorphisms. -/
theorem involutions : Conclusion := countPairs

end Arche.Lessons.Products.CentralProductInvolutions
