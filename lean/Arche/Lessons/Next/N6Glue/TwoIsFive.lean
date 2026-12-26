import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic

/-!
Setting `2` and `5` equal in the natural numbers: among sets, partial orders and monoids, and in the
integers among groups. Monoids and groups are written with `+`; the test objects need not be commutative.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.TwoIsFive

universe u v w

/-! ### Step 1: sets -/

/-- The smallest equivalence relation with `2 ∼ 5`. -/
def setGlue : Setoid ℕ := Relation.EqvGen.setoid fun m n => m = 2 ∧ n = 5

/-- Its only class with more than one element is `{2, 5}`. -/
theorem setGlue_iff (m n : ℕ) :
    setGlue.r m n ↔ m = n ∨ (m = 2 ∨ m = 5) ∧ (n = 2 ∨ n = 5) := by
  constructor
  · intro h
    induction h with
    | rel x y h => omega
    | refl x => exact .inl rfl
    | symm x y _ ih => omega
    | trans x y z _ _ ih ih' => omega
  · have pair : setGlue.r 2 5 := .rel _ _ ⟨rfl, rfl⟩
    rintro (rfl | ⟨rfl | rfl, rfl | rfl⟩)
    exacts [setGlue.refl _, setGlue.refl _, pair, setGlue.symm pair, setGlue.refl _]

theorem sets {W : Type w} (k : ℕ → W) (hk : k 2 = k 5) :
    ∃! t : Quotient setGlue → W, ∀ n, t (Quotient.mk setGlue n) = k n := by
  have respects : ∀ m n, setGlue.r m n → k m = k n := by
    intro m n h
    induction h with
    | rel x y h => rw [h.1, h.2, hk]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  refine ⟨Quotient.lift k respects, fun _ => rfl, fun t ht => funext fun c => ?_⟩
  induction c using Quotient.inductionOn with
  | h n => exact ht n

/-! ### Step 2: partial orders -/

/-- The numbers `0, 1, 2, 6, 7, 8, …` with the order by size. -/
abbrev Q : Type := {n : ℕ // n ≤ 2 ∨ 6 ≤ n}

/-- `3, 4, 5` go to `2`, and the others are left alone. -/
def q : ℕ →o Q where
  toFun n := ⟨if n ≤ 2 then n else if n ≤ 5 then 2 else n, by split_ifs <;> omega⟩
  monotone' m n h := by
    change (if m ≤ 2 then m else if m ≤ 5 then 2 else m) ≤ if n ≤ 2 then n else if n ≤ 5 then 2 else n
    split_ifs <;> omega

theorem q_val (n : ℕ) : (q n).val = if n ≤ 2 then n else if n ≤ 5 then 2 else n := rfl

theorem q_fix (x : Q) : q x.val = x := by
  have := x.2
  apply Subtype.ext
  rw [q_val]
  split_ifs <;> omega

theorem q_iff (m n : ℕ) : q m = q n ↔ m = n ∨ (2 ≤ m ∧ m ≤ 5) ∧ (2 ≤ n ∧ n ≤ 5) := by
  rw [← Subtype.val_inj, q_val, q_val]
  split_ifs <;> omega

/-- All four values are equal. -/
theorem squeeze {W : Type w} [PartialOrder W] (k : ℕ →o W) (hk : k 2 = k 5) :
    k 3 = k 2 ∧ k 4 = k 2 ∧ k 5 = k 2 := by
  have h₁ : k 2 ≤ k 3 := k.monotone (by omega)
  have h₂ : k 3 ≤ k 4 := k.monotone (by omega)
  have h₃ : k 4 ≤ k 5 := k.monotone (by omega)
  have h₄ : k 4 ≤ k 2 := h₃.trans hk.ge
  exact ⟨le_antisymm (h₂.trans h₄) h₁, le_antisymm h₄ (h₁.trans h₂), hk.symm⟩

theorem orders {W : Type w} [PartialOrder W] (k : ℕ →o W) (hk : k 2 = k 5) :
    ∃! t : Q →o W, t.comp q = k := by
  obtain ⟨h₃, h₄, h₅⟩ := squeeze k hk
  -- The restriction of `k` to `Q`.
  refine ⟨⟨fun x => k x.val, fun x y h => k.monotone h⟩, ?_, fun t ht => ?_⟩
  · ext n
    change k (q n).val = k n
    rw [q_val]
    split_ifs with h h'
    · rfl
    · obtain rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 := by omega
      exacts [h₃.symm, h₄.symm, h₅.symm]
    · rfl
  · ext x
    change t x = k x.val
    rw [← ht]
    exact congrArg t (q_fix x).symm

/-! ### Step 3: monoids -/

/-- cat.cocomplete.monoids, used here: the quotient by the smallest congruence that contains the pairs of
`f` and `g` is their coequaliser. -/
theorem quotientUniversal {A : Type u} {B : Type v} [AddMonoid A] [AddMonoid B] (f g : A →+ B)
    (c : AddCon B) (hc : c = addConGen fun x y => ∃ a, f a = x ∧ g a = y) :
    c.mk'.comp f = c.mk'.comp g ∧
    ∀ {W : Type w} [AddMonoid W] (k : B →+ W), k.comp f = k.comp g →
      ∃! t : c.Quotient →+ W, t.comp c.mk' = k := by
  subst hc
  refine ⟨AddMonoidHom.ext fun a => (AddCon.eq _).mpr (AddCon.le_addConGen _ _ ⟨a, rfl, rfl⟩),
    fun k hk => ?_⟩
  have inside : addConGen (fun x y => ∃ a, f a = x ∧ g a = y) ≤ AddCon.ker k := by
    refine AddCon.addConGen_le.mpr ?_
    rintro _ _ ⟨a, rfl, rfl⟩
    exact DFunLike.congr_fun hk a
  exact ⟨AddCon.lift _ k inside, AddCon.lift_comp_mk' inside, fun t ht => AddCon.lift_unique inside t ht⟩

/-- Multiplication by `m`. -/
def times (m : ℕ) : ℕ →+ ℕ := AddMonoidHom.mulLeft m

/-- The smallest congruence with `2n ≈ 5n` for all `n`. -/
def five : AddCon ℕ := addConGen fun x y => ∃ n, times 2 n = x ∧ times 5 n = y

/-- `2 ≈ 5` is enough, by repeated addition. -/
theorem enough (c : AddCon ℕ) (h : c 2 5) (n : ℕ) : c (2 * n) (5 * n) := by
  induction n with
  | zero => exact c.refl _
  | succ n ih => exact c.add ih h

theorem five_eq : five = addConGen fun x y => x = 2 ∧ y = 5 := by
  apply le_antisymm
  · refine AddCon.addConGen_le.mpr ?_
    rintro _ _ ⟨n, rfl, rfl⟩
    exact enough _ (AddCon.le_addConGen _ _ ⟨rfl, rfl⟩) n
  · refine AddCon.addConGen_le.mpr ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact AddCon.le_addConGen _ _ ⟨1, rfl, rfl⟩

/-- Adding `c` gives `2 + c ≈ 5 + c`. -/
theorem shift (c : ℕ) : five (2 + c) (5 + c) :=
  five.add (AddCon.le_addConGen _ _ ⟨1, rfl, rfl⟩) (five.refl c)

/-- Numbers from `2` on that differ by a multiple of `3` are related. -/
theorem related (c n : ℕ) : five (2 + c) (2 + c + 3 * n) := by
  induction n with
  | zero => exact five.refl _
  | succ n ih =>
    have step := shift (c + 3 * n)
    rw [show 2 + (c + 3 * n) = 2 + c + 3 * n by omega,
      show 5 + (c + 3 * n) = 2 + c + 3 * (n + 1) by omega] at step
    exact five.trans ih step

/-- One of the numbers `0, 1, 2, 3, 4` in the class of `n`. -/
def rep (n : ℕ) : ℕ := if n < 2 then n else 2 + (n - 2) % 3

theorem rep_lt (n : ℕ) : rep n < 5 := by unfold rep; split_ifs <;> omega

/-- There are at most five classes. -/
theorem rep_rel (n : ℕ) : five (rep n) n := by
  unfold rep
  split_ifs with h
  · exact five.refl n
  · have := related ((n - 2) % 3) ((n - 2) / 3)
    rwa [show 2 + (n - 2) % 3 + 3 * ((n - 2) / 3) = n by omega] at this

/-- The numbers `0, …, a` with the sum `min (i + j) a`. -/
@[ext] structure Stop (a : ℕ) where
  val : ℕ
  le : val ≤ a

instance (a : ℕ) : Add (Stop a) := ⟨fun i j => ⟨min (i.val + j.val) a, min_le_right _ _⟩⟩

instance (a : ℕ) : Zero (Stop a) := ⟨⟨0, Nat.zero_le a⟩⟩

/-- This is an associative operation. -/
instance (a : ℕ) : AddMonoid (Stop a) where
  add_assoc i j k := Stop.ext (by
    change min (min (i.val + j.val) a + k.val) a = min (i.val + min (j.val + k.val) a) a
    omega)
  zero_add i := Stop.ext (by
    have := i.le
    change min (0 + i.val) a = i.val
    omega)
  add_zero i := Stop.ext (by
    have := i.le
    change min (i.val + 0) a = i.val
    omega)
  nsmul := nsmulRec

/-- `n` goes to the pair of `min n a` and the class of `n` modulo `d`. It is a homomorphism. -/
def pair (a d : ℕ) : ℕ →+ Stop a × ZMod d where
  toFun n := (⟨min n a, min_le_right _ _⟩, n)
  map_zero' := Prod.ext (Stop.ext (Nat.zero_min a)) Nat.cast_zero
  map_add' m n := Prod.ext (Stop.ext (by
    change min (m + n) a = min (min m a + min n a) a
    omega)) (Nat.cast_add m n)

theorem pair_iff (a d m n : ℕ) : pair a d m = pair a d n ↔ min m a = min n a ∧ m % d = n % d := by
  rw [Prod.ext_iff, Stop.ext_iff]
  exact and_congr Iff.rfl (ZMod.natCast_eq_natCast_iff' m n d)

/-- The same value at `2` and `5`, so related numbers have the same value. -/
theorem same_pair {m n : ℕ} (h : five m n) : min m 2 = min n 2 ∧ m % 3 = n % 3 := by
  have inside : five ≤ AddCon.ker (pair 2 3) := by
    rw [five_eq]
    refine AddCon.addConGen_le.mpr ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact (pair_iff 2 3 2 5).mpr (by decide)
  exact (pair_iff 2 3 m n).mp (inside h)

theorem five_iff (m n : ℕ) : five m n ↔ min m 2 = min n 2 ∧ m % 3 = n % 3 := by
  refine ⟨same_pair, fun h => ?_⟩
  have : rep m = rep n := by unfold rep; split_ifs <;> omega
  exact five.trans (five.symm (rep_rel m)) (this ▸ rep_rel n)

/-- The classes of `0, 1, 2, 3, 4` are different, and there are no others. -/
theorem five_bijective : Function.Bijective fun i : Fin 5 => five.mk' i.val := by
  constructor
  · intro i j h
    have := same_pair ((AddCon.eq _).mp h)
    exact Fin.ext (by omega)
  · intro c
    obtain ⟨n, rfl⟩ := AddCon.mk'_surjective c
    exact ⟨⟨rep n, rep_lt n⟩, (AddCon.eq _).mpr (rep_rel n)⟩

theorem five_classes (n : ℕ) :
    (five 0 n ↔ n = 0) ∧ (five 1 n ↔ n = 1) ∧ (five 2 n ↔ ∃ c, n = 2 + 3 * c) ∧
    (five 3 n ↔ ∃ c, n = 3 + 3 * c) ∧ (five 4 n ↔ ∃ c, n = 4 + 3 * c) := by
  simp only [five_iff]
  refine ⟨by omega, by omega, ⟨fun h => ⟨(n - 2) / 3, by omega⟩, ?_⟩,
    ⟨fun h => ⟨(n - 3) / 3, by omega⟩, ?_⟩, ⟨fun h => ⟨(n - 4) / 3, by omega⟩, ?_⟩⟩ <;>
  · rintro ⟨c, rfl⟩
    omega

/-- The remark. The remainders of the powers of `10` modulo `148` show the five classes. -/
theorem remainders (m n : ℕ) : 10 ^ m % 148 = 10 ^ n % 148 ↔ five m n := by
  have circle (c n : ℕ) : 10 ^ (2 + c + 3 * n) % 148 = 10 ^ (2 + c) % 148 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, show 2 + c + 3 * (n + 1) = 5 + (c + 3 * n) by omega,
        show 2 + c + 3 * n = 2 + (c + 3 * n) by omega, pow_add 10 5, pow_add 10 2,
        Nat.mul_mod, Nat.mul_mod (10 ^ 2),
        show 10 ^ 5 % 148 = 10 ^ 2 % 148 by decide]
  have byRep (n : ℕ) : 10 ^ n % 148 = 10 ^ rep n % 148 := by
    unfold rep
    split_ifs with h
    · rfl
    · have := circle ((n - 2) % 3) ((n - 2) / 3)
      rwa [show 2 + (n - 2) % 3 + 3 * ((n - 2) / 3) = n by omega] at this
  have table : ∀ i < 5, ∀ j < 5, 10 ^ i % 148 = 10 ^ j % 148 → i = j := by decide
  constructor
  · intro h
    rw [byRep m, byRep n] at h
    have := table _ (rep_lt m) _ (rep_lt n) h
    exact five.trans (five.symm (rep_rel m)) (this ▸ rep_rel n)
  · intro h
    have := same_pair h
    rw [byRep m, byRep n, show rep m = rep n by unfold rep; split_ifs <;> omega]

/-! ### Step 4: groups -/

/-- Multiplication by `m` on the integers. -/
def timesInt (m : ℤ) : ℤ →+ ℤ := AddMonoidHom.mulLeft m

/-- The set of all `2n - 5n = -3n`. -/
def differences : AddSubgroup ℤ := (timesInt 2 - timesInt 5).range

theorem mem_differences (m : ℤ) : m ∈ differences ↔ ∃ n, 2 * n - 5 * n = m := Iff.rfl

/-- `ℤ` modulo the differences is the coequaliser among all groups, commutative or not. -/
theorem groupUniversal :
    (QuotientAddGroup.mk' differences).comp (timesInt 2) =
      (QuotientAddGroup.mk' differences).comp (timesInt 5) ∧
    ∀ {W : Type w} [AddGroup W] (k : ℤ →+ W), k.comp (timesInt 2) = k.comp (timesInt 5) →
      ∃! t : ℤ ⧸ differences →+ W, t.comp (QuotientAddGroup.mk' differences) = k := by
  constructor
  · refine AddMonoidHom.ext fun n => QuotientAddGroup.eq.mpr ⟨-n, ?_⟩
    change 2 * -n - 5 * -n = -(2 * n) + 5 * n
    ring
  · intro W _ k hk
    have kills : differences ≤ k.ker := by
      rintro _ ⟨n, rfl⟩
      change k (2 * n - 5 * n) = 0
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hk n
    refine ⟨QuotientAddGroup.lift _ k kills, AddMonoidHom.ext fun _ => rfl, fun t ht => ?_⟩
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨n, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
    exact DFunLike.congr_fun ht n

/-- The multiples of `3` are the differences, so the quotient is `ℤ/3`. -/
theorem groupQuotient :
    ∃ e : ℤ ⧸ differences ≃+ ZMod 3, ∀ n : ℤ, e (QuotientAddGroup.mk' differences n) = n := by
  have same : differences = AddSubgroup.zmultiples ((3 : ℕ) : ℤ) := by
    ext m
    rw [mem_differences, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by push_cast; ring⟩
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by push_cast; ring⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq same).trans (Int.quotientZMultiplesNatEquivZMod 3),
    fun _ => rfl⟩

/-- Certifies `cat.glue.two-is-five.proof`: parts (a) to (d) and the remark. -/
theorem twoIsFive :
    -- (a) Sets.
    (∃ (P : Type) (p : ℕ → P),
      (p ∘ (fun _ : Unit => 2) = p ∘ fun _ : Unit => 5) ∧
      (∀ {W : Type w} (k : ℕ → W), (k ∘ (fun _ : Unit => 2) = k ∘ fun _ : Unit => 5) →
        ∃! t : P → W, t ∘ p = k) ∧
      ∀ m n, p m = p n ↔ m = n ∨ (m = 2 ∨ m = 5) ∧ (n = 2 ∨ n = 5)) ∧
    -- (b) Partial orders. A map from one point is monotone.
    (∃ (P : Type) (_ : PartialOrder P) (p : ℕ →o P),
      p.comp (OrderHom.const Unit 2) = p.comp (OrderHom.const Unit 5) ∧
      (∀ {W : Type w} [PartialOrder W] (k : ℕ →o W),
        k.comp (OrderHom.const Unit 2) = k.comp (OrderHom.const Unit 5) →
          ∃! t : P →o W, t.comp p = k) ∧
      ∀ m n, p m = p n ↔ m = n ∨ (2 ≤ m ∧ m ≤ 5) ∧ (2 ≤ n ∧ n ≤ 5)) ∧
    -- (c) Monoids.
    ((∀ n, times 2 n = 2 * n ∧ times 5 n = 5 * n) ∧
      five.mk'.comp (times 2) = five.mk'.comp (times 5) ∧
      (∀ {W : Type w} [AddMonoid W] (k : ℕ →+ W), k.comp (times 2) = k.comp (times 5) →
        ∃! t : five.Quotient →+ W, t.comp five.mk' = k) ∧
      Nat.card five.Quotient = 5 ∧
      (∀ c : five.Quotient, ∃ i : Fin 5, five.mk' i.val = c) ∧
      ∀ n, (five.mk' 0 = five.mk' n ↔ n = 0) ∧ (five.mk' 1 = five.mk' n ↔ n = 1) ∧
        (five.mk' 2 = five.mk' n ↔ ∃ c, n = 2 + 3 * c) ∧
        (five.mk' 3 = five.mk' n ↔ ∃ c, n = 3 + 3 * c) ∧
        (five.mk' 4 = five.mk' n ↔ ∃ c, n = 4 + 3 * c)) ∧
    -- (d) Groups.
    ((∀ n, timesInt 2 n = 2 * n ∧ timesInt 5 n = 5 * n) ∧
      (QuotientAddGroup.mk' differences).comp (timesInt 2) =
        (QuotientAddGroup.mk' differences).comp (timesInt 5) ∧
      (∀ {W : Type w} [AddGroup W] (k : ℤ →+ W), k.comp (timesInt 2) = k.comp (timesInt 5) →
        ∃! t : ℤ ⧸ differences →+ W, t.comp (QuotientAddGroup.mk' differences) = k) ∧
      ∃ e : ℤ ⧸ differences ≃+ ZMod 3, ∀ n : ℤ, e (QuotientAddGroup.mk' differences n) = n) ∧
    -- The remark.
    (five.mk' 0 ≠ five.mk' 3 ∧ (∀ m n, 10 ^ m % 148 = 10 ^ n % 148 ↔ five.mk' m = five.mk' n) ∧
      (List.range 8).map (fun n => 10 ^ n % 148) = [1, 10, 100, 112, 84, 100, 112, 84]) := by
  refine ⟨⟨Quotient setGlue, Quotient.mk setGlue, ?_, fun k hk => ?_, fun m n => ?_⟩,
    ⟨Q, inferInstance, q, ?_, fun k hk => ?_, q_iff⟩,
    ⟨fun _ => ⟨rfl, rfl⟩, (quotientUniversal.{0, 0, 0} _ _ five rfl).1,
      (quotientUniversal _ _ five rfl).2, ?_, five_bijective.2, fun n => ?_⟩,
    ⟨fun _ => ⟨rfl, rfl⟩, groupUniversal.{0}.1, groupUniversal.2, groupQuotient⟩,
    fun h => ?_, fun m n => (remainders m n).trans (AddCon.eq _).symm, by decide⟩
  · exact funext fun _ => Quotient.sound ((setGlue_iff 2 5).mpr (by omega))
  · obtain ⟨t, ht, only⟩ := sets k (congrFun hk ())
    exact ⟨t, funext ht, fun s hs => only s (congrFun hs)⟩
  · exact Quotient.eq.trans (setGlue_iff m n)
  · exact OrderHom.ext _ _ (funext fun _ => (q_iff 2 5).mpr (by omega))
  · exact orders k (DFunLike.congr_fun hk ())
  · rw [← Nat.card_congr (Equiv.ofBijective _ five_bijective), Nat.card_eq_fintype_card, Fintype.card_fin]
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := five_classes n
    exact ⟨(AddCon.eq _).trans h₀, (AddCon.eq _).trans h₁, (AddCon.eq _).trans h₂,
      (AddCon.eq _).trans h₃, (AddCon.eq _).trans h₄⟩
  · have := (five_classes 3).1.mp ((AddCon.eq _).mp h)
    omega

end Arche.Lessons.Next.N6Glue.TwoIsFive
