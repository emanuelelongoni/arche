import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Sublattice
import Mathlib.Tactic

/-!
# Distributive lattices: the dual law, examples, complements and Boolean algebras
-/

namespace Arche.Lessons.GroupProofs.Order.DistributiveLattices

universe u

/-- The distributive law (D). -/
def Distributive (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

/-- The dual law (D'). -/
def DualLaw (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)

/-- The modular law (M). -/
def Modular (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z

section Laws

variable {L : Type u} [Lattice L]

/-- Statement 1, the computation: expand and absorb. -/
theorem dual_of_distributive (D : Distributive L) : DualLaw L := fun x y z => Eq.symm <|
  calc (x ⊔ y) ⊓ (x ⊔ z) = ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) := D (x ⊔ y) x z
    _ = x ⊔ ((x ⊔ y) ⊓ z) := by rw [inf_comm (x ⊔ y) x, inf_sup_self]
    _ = x ⊔ ((z ⊓ x) ⊔ (z ⊓ y)) := by rw [inf_comm (x ⊔ y) z, D z x y]
    _ = (x ⊔ (z ⊓ x)) ⊔ (z ⊓ y) := (sup_assoc _ _ _).symm
    _ = x ⊔ (y ⊓ z) := by rw [inf_comm z x, sup_inf_self, inf_comm z y]

/-- (D') for `L` is (D) for the dual lattice. -/
theorem dual_law_iff : DualLaw L ↔ Distributive Lᵒᵈ := Iff.rfl

/-- The same computation in the dual lattice. -/
theorem distributive_of_dual (D : DualLaw L) : Distributive L :=
  dual_of_distributive (L := Lᵒᵈ) (dual_law_iff.mp D)

/-- Statement 2. -/
theorem modular_of_distributive (D : Distributive L) : Modular L := fun x y z xz => Eq.symm <|
  calc (x ⊔ y) ⊓ z = z ⊓ (x ⊔ y) := inf_comm _ _
    _ = (z ⊓ x) ⊔ (z ⊓ y) := D z x y
    _ = x ⊔ (y ⊓ z) := by rw [inf_eq_right.mpr xz, inf_comm z y]

/-- Statement 3, total orders: suppose `y ≤ z`, since (D) is symmetric in `y` and `z`. -/
theorem total_distributive (total : ∀ x y : L, x ≤ y ∨ y ≤ x) : Distributive L := by
  have half : ∀ x y z : L, y ≤ z → x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := fun x y z yz => by
    rw [sup_eq_right.mpr yz, sup_eq_right.mpr (inf_le_inf_left x yz)]
  intro x y z
  rcases total y z with h | h
  · exact half x y z h
  · rw [sup_comm y z, half x z y h, sup_comm]

/-- A totally ordered set is a lattice, with the smaller element as meet and the larger as join. -/
theorem total_order_lattice {P : Type u} (o : PartialOrder P) (total : ∀ x y : P, x ≤ y ∨ y ≤ x) :
    ∃ l : Lattice P, l.toPartialOrder = o ∧ @Distributive P l := by
  classical
  let l : Lattice P :=
    { o with
      sup := fun x y => if x ≤ y then y else x
      inf := fun x y => if x ≤ y then x else y
      le_sup_left := fun x y => by
        split_ifs with h
        exacts [h, le_rfl]
      le_sup_right := fun x y => by
        split_ifs with h
        exacts [le_rfl, (total x y).resolve_left h]
      sup_le := fun x y z h1 h2 => by
        split_ifs
        exacts [h2, h1]
      inf_le_left := fun x y => by
        split_ifs with h
        exacts [le_rfl, (total x y).resolve_left h]
      inf_le_right := fun x y => by
        split_ifs with h
        exacts [h, le_rfl]
      le_inf := fun x y z h1 h2 => by
        split_ifs
        exacts [h1, h2] }
  exact ⟨l, rfl, @total_distributive P l total⟩

/-- `𝒫(X)`, one element at a time. -/
theorem sets_distributive (X : Type u) : Distributive (Set X) := fun A B C => by
  ext x
  constructor
  · rintro ⟨a, b | c⟩
    exacts [Or.inl ⟨a, b⟩, Or.inr ⟨a, c⟩]
  · rintro (⟨a, b⟩ | ⟨a, c⟩)
    exacts [⟨a, Or.inl b⟩, ⟨a, Or.inr c⟩]

/-- A sublattice has the meets and joins of the ambient lattice. -/
theorem sublattice_distributive (D : Distributive L) (S : Sublattice L) : Distributive S :=
  fun x y z => Subtype.ext (D x y z)

end Laws

section Divisibility

/-- The natural numbers ordered by divisibility. -/
def DivNat : Type := ℕ

/-- `(ℕ, ∣)` is a lattice, with `gcd` as meet and `lcm` as join. -/
instance : Lattice DivNat where
  le a b := Dvd.dvd (α := ℕ) a b
  le_refl a := Nat.dvd_refl a
  le_trans _ _ _ h k := Nat.dvd_trans h k
  le_antisymm _ _ h k := Nat.dvd_antisymm h k
  sup a b := Nat.lcm a b
  inf a b := Nat.gcd a b
  le_sup_left a b := Nat.dvd_lcm_left a b
  le_sup_right a b := Nat.dvd_lcm_right a b
  sup_le _ _ _ h k := Nat.lcm_dvd h k
  inf_le_left a b := Nat.gcd_dvd_left a b
  inf_le_right a b := Nat.gcd_dvd_right a b
  le_inf _ _ _ h k := Nat.dvd_gcd h k

/-- For positive numbers compare the exponents of each prime; the numbers `0` apart. -/
theorem gcd_lcm (a b c : ℕ) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.gcd_zero_left]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.lcm_zero_left, Nat.gcd_zero_right]
    exact (Nat.lcm_eq_left (Nat.gcd_dvd_left a c)).symm
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.lcm_zero_right, Nat.gcd_zero_right]
    exact (Nat.lcm_eq_right (Nat.gcd_dvd_left a b)).symm
  have hab := (Nat.gcd_pos_of_pos_left b ha).ne'
  have hac := (Nat.gcd_pos_of_pos_left c ha).ne'
  refine Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ ha).ne' (Nat.lcm_ne_zero hab hac)
    fun p => ?_
  rw [Nat.factorization_gcd ha.ne' (Nat.lcm_ne_zero hb.ne' hc.ne'),
    Nat.factorization_lcm hb.ne' hc.ne', Nat.factorization_lcm hab hac,
    Nat.factorization_gcd ha.ne' hb.ne', Nat.factorization_gcd ha.ne' hc.ne']
  -- the distributive law in the totally ordered set `ℕ`
  exact total_distributive (L := ℕ) le_total (a.factorization p) (b.factorization p)
    (c.factorization p)

theorem divNat_distributive : Distributive DivNat := fun a b c => gcd_lcm a b c

/-- `D(n)`, the divisors of `n`, as a sublattice of `(ℕ, ∣)`. -/
def divisorLattice (n : ℕ) : Sublattice DivNat where
  carrier := {d | Dvd.dvd (α := ℕ) d n}
  supClosed' _ ha _ hb := Nat.lcm_dvd ha hb
  infClosed' a ha b _ := Nat.dvd_trans (Nat.gcd_dvd_left a b) ha

end Divisibility

section Complements

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- `y` is a complement of `x`. -/
def Complement (x y : L) : Prop := x ⊓ y = ⊥ ∧ x ⊔ y = ⊤

theorem Complement.symm {x y : L} (h : Complement x y) : Complement y x :=
  ⟨inf_comm x y ▸ h.1, sup_comm x y ▸ h.2⟩

/-- Statement 4: expand `y ∧ 1`. -/
theorem complement_unique (D : Distributive L) {x y y' : L} (h : Complement x y)
    (h' : Complement x y') : y = y' := by
  have half : ∀ {y y' : L}, Complement x y → Complement x y' → y = y ⊓ y' := fun {y y'} h h' =>
    calc y = y ⊓ ⊤ := (inf_top_eq y).symm
      _ = y ⊓ (x ⊔ y') := by rw [h'.2]
      _ = (y ⊓ x) ⊔ (y ⊓ y') := D y x y'
      _ = y ⊓ y' := by rw [h.symm.1, bot_sup_eq]
  rw [half h h', inf_comm, ← half h' h]

/-- `x' ∨ y'` is a complement of `x ∧ y`. -/
theorem complement_inf (D : Distributive L) {x y x' y' : L} (hx : Complement x x')
    (hy : Complement y y') : Complement (x ⊓ y) (x' ⊔ y') := by
  constructor
  · rw [D (x ⊓ y) x' y', inf_right_comm, hx.1, bot_inf_eq, inf_assoc, hy.1, inf_bot_eq, sup_idem]
  · rw [sup_comm, dual_of_distributive D (x' ⊔ y') x y, sup_right_comm, sup_comm x' x, hx.2,
      top_sup_eq, sup_assoc, sup_comm y' y, hy.2, sup_top_eq, inf_idem]

/-- The same computation in the dual lattice. -/
theorem complement_sup (D : Distributive L) {x y x' y' : L} (hx : Complement x x')
    (hy : Complement y y') : Complement (x ⊔ y) (x' ⊓ y') := by
  have := complement_inf (L := Lᵒᵈ) (dual_law_iff.mp (dual_of_distributive D)) (x := x) (y := y) (x' := x') (y' := y')
    ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
  exact ⟨this.2, this.1⟩

/-- A Boolean algebra: distributive, with `0` and `1`, and every element has a complement. -/
def IsBoolean (L : Type u) [Lattice L] [BoundedOrder L] : Prop :=
  Distributive L ∧ ∀ x : L, ∃ y, Complement x y

/-- The complement is a function, and it satisfies the five laws. -/
theorem boolean_laws (B : IsBoolean L) :
    (∃! c : L → L, ∀ x, Complement x (c x)) ∧
    ∀ c : L → L, (∀ x, Complement x (c x)) →
      (∀ x, c (c x) = x) ∧ (∀ x y, c (x ⊓ y) = c x ⊔ c y) ∧ (∀ x y, c (x ⊔ y) = c x ⊓ c y) ∧
      c ⊥ = ⊤ ∧ c ⊤ = ⊥ := by
  obtain ⟨D, ex⟩ := B
  constructor
  · choose c hc using ex
    exact ⟨c, hc, fun c' hc' => funext fun x => complement_unique D (hc' x) (hc x)⟩
  · intro c hc
    have bt : Complement (⊥ : L) ⊤ := ⟨bot_inf_eq _, bot_sup_eq _⟩
    exact ⟨fun x => complement_unique D (hc (c x)) (hc x).symm,
      fun x y => complement_unique D (hc _) (complement_inf D (hc x) (hc y)),
      fun x y => complement_unique D (hc _) (complement_sup D (hc x) (hc y)),
      complement_unique D (hc _) bt, complement_unique D (hc _) bt.symm⟩

theorem set_complement {X : Type u} (A : Set X) : Complement A (Set.univ \ A) := by
  constructor
  · ext x
    exact ⟨fun h => h.2.2 h.1, fun h => h.elim⟩
  · ext x
    exact ⟨fun _ => trivial, fun _ => (em (x ∈ A)).imp id fun h => ⟨trivial, h⟩⟩

theorem sets_boolean (X : Type u) : IsBoolean (Set X) :=
  ⟨sets_distributive X, fun A => ⟨_, set_complement A⟩⟩

end Complements

section Diamond

/-- The diamond `0 < p, q, r < 1`. -/
inductive M3 | zero | p | q | r | one
  deriving DecidableEq, Fintype

namespace M3

def le' (x y : M3) : Bool := x = zero || y = one || x = y

def sup' (x y : M3) : M3 := if le' x y then y else if le' y x then x else one

def inf' (x y : M3) : M3 := if le' x y then x else if le' y x then y else zero

instance : Lattice M3 where
  le x y := le' x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := sup'
  inf := inf'
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : DecidableLE M3 := fun x y => inferInstanceAs (Decidable (le' x y = true))

theorem modular : Modular M3 := by unfold Modular; decide

theorem not_distributive : ¬ Distributive M3 := fun D => absurd (D p q r) (by decide)

/-- Klein's group. -/
abbrev V : Type := Multiplicative (ZMod 2 × ZMod 2)

def u : V := Multiplicative.ofAdd (1, 0)
def v : V := Multiplicative.ofAdd (0, 1)

/-- Which elements of `V` lie in the subgroup that belongs to a point of the diamond. -/
def inside : M3 → V → Bool
  | zero, g => g = 1
  | p, g => g = 1 || g = u
  | q, g => g = 1 || g = v
  | r, g => g = 1 || g = u * v
  | one, _ => true

def toSubgroup (m : M3) : Subgroup V where
  carrier := {g | inside m g = true}
  one_mem' := by revert m; decide
  mul_mem' := by
    have : ∀ (m : M3) (a b : V), inside m a = true → inside m b = true → inside m (a * b) = true := by
      decide
    exact fun {a b} => this m a b
  inv_mem' := by
    have : ∀ (m : M3) (a : V), inside m a = true → inside m a⁻¹ = true := by decide
    exact fun {a} => this m a

theorem toSubgroup_le (m n : M3) : toSubgroup m ≤ toSubgroup n ↔ m ≤ n := by
  have : ∀ m n : M3, (∀ g, inside m g = true → inside n g = true) ↔ m ≤ n := by decide
  exact this m n

theorem toSubgroup_surjective : Function.Surjective toSubgroup := by
  intro H
  have four : ∀ g : V, g = 1 ∨ g = u ∨ g = v ∨ g = u * v := by decide
  have make : ∀ m : M3, (u ∈ H ↔ inside m u = true) → (v ∈ H ↔ inside m v = true) →
      (u * v ∈ H ↔ inside m (u * v) = true) → toSubgroup m = H := by
    intro m h1 h2 h3
    ext g
    change inside m g = true ↔ g ∈ H
    rcases four g with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => H.one_mem, fun _ => (toSubgroup m).one_mem⟩
    exacts [h1.symm, h2.symm, h3.symm]
  by_cases h1 : u ∈ H <;> by_cases h2 : v ∈ H
  · exact ⟨one, make one (by simp [h1, inside]) (by simp [h2, inside])
      (by simp [H.mul_mem h1 h2, inside])⟩
  · have h3 : u * v ∉ H := fun h => h2 ((H.mul_mem_cancel_left h1).mp h)
    exact ⟨p, make p (iff_of_true h1 (by decide)) (iff_of_false h2 (by decide))
      (iff_of_false h3 (by decide))⟩
  · have h3 : u * v ∉ H := fun h => h1 ((H.mul_mem_cancel_right h2).mp h)
    exact ⟨q, make q (iff_of_false h1 (by decide)) (iff_of_true h2 (by decide))
      (iff_of_false h3 (by decide))⟩
  · by_cases h3 : u * v ∈ H
    · exact ⟨r, make r (iff_of_false h1 (by decide)) (iff_of_false h2 (by decide))
        (iff_of_true h3 (by decide))⟩
    · exact ⟨zero, make zero (iff_of_false h1 (by decide)) (iff_of_false h2 (by decide))
        (iff_of_false h3 (by decide))⟩

/-- `Sub(V₄)` is a copy of the diamond. -/
theorem subgroups_of_klein : Nonempty (M3 ≃o Subgroup V) := by
  have emb : ∀ m n : M3, toSubgroup m ≤ toSubgroup n ↔ m ≤ n := toSubgroup_le
  exact ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff toSubgroup emb) toSubgroup_surjective⟩

end M3

end Diamond

/-- `grp.order.distributive-lattice.proof-expand-and-absorb`. Statement 1 is one computation, made in
`L` and in its dual; statement 4 expands `y ∧ 1`; the laws of the complement follow from uniqueness.
The last line is the remark on the diamond, checked on its table. -/
theorem distributive_lattices :
    -- 1
    (∀ (L : Type u) [Lattice L], (Distributive L ↔ DualLaw L) ∧
      (Distributive L ↔ Distributive Lᵒᵈ)) ∧
    -- 2
    (∀ (L : Type u) [Lattice L], Distributive L → Modular L) ∧
    -- 3
    ((∀ (P : Type u) (o : PartialOrder P), (∀ x y : P, x ≤ y ∨ y ≤ x) →
        ∃ l : Lattice P, l.toPartialOrder = o ∧ @Distributive P l) ∧
      (∀ X : Type u, Distributive (Set X)) ∧ Distributive DivNat ∧
      (∀ n : ℕ, 1 ≤ n → Distributive (divisorLattice n)) ∧
      ∀ (L : Type u) [Lattice L], Distributive L → ∀ S : Sublattice L, Distributive S) ∧
    -- 4
    ((∀ (L : Type u) [Lattice L] [BoundedOrder L], Distributive L →
        ∀ x y y' : L, Complement x y → Complement x y' → y = y') ∧
      (∀ (L : Type u) [Lattice L] [BoundedOrder L], IsBoolean L →
        (∃! c : L → L, ∀ x, Complement x (c x)) ∧
        ∀ c : L → L, (∀ x, Complement x (c x)) →
          (∀ x, c (c x) = x) ∧ (∀ x y, c (x ⊓ y) = c x ⊔ c y) ∧
          (∀ x y, c (x ⊔ y) = c x ⊓ c y) ∧ c ⊥ = ⊤ ∧ c ⊤ = ⊥) ∧
      ∀ X : Type u, IsBoolean (Set X) ∧ ∀ A : Set X, Complement A (Set.univ \ A)) ∧
    -- the converse of 2 fails
    (Modular M3 ∧ ¬ Distributive M3 ∧ Nonempty (M3 ≃o Subgroup (Multiplicative (ZMod 2 × ZMod 2)))) :=
  ⟨fun _ _ => ⟨⟨dual_of_distributive, distributive_of_dual⟩,
      ⟨fun D => dual_law_iff.mp (dual_of_distributive D),
        fun D => distributive_of_dual (dual_law_iff.mpr D)⟩⟩,
    fun _ _ => modular_of_distributive,
    ⟨fun _ o => total_order_lattice o, sets_distributive, divNat_distributive,
      fun n _ => sublattice_distributive divNat_distributive (divisorLattice n),
      fun _ _ D S => sublattice_distributive D S⟩,
    ⟨fun _ _ _ D _ _ _ h h' => complement_unique D h h', fun _ _ _ B => boolean_laws B,
      fun X => ⟨sets_boolean X, set_complement⟩⟩,
    M3.modular, M3.not_distributive, M3.subgroups_of_klein⟩

end Arche.Lessons.GroupProofs.Order.DistributiveLattices
