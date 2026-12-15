import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Archē M055. Compatible tuples in commutative rings, then readings and digits.
Index zero in the power system is the unique blank report modulo one. -/

namespace Arche.Residues

section Cone
variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {rel : ι → ι → Prop} (d : ∀ i j, rel i j → R j →+* R i)

/-- Keep precisely the tuples which agree along every indicated arrow. -/
def families : Subring (∀ i, R i) where
  carrier := {x | ∀ i j (e : rel i j), d i j e (x j) = x i}
  zero_mem' := fun i j e => map_zero (d i j e)
  one_mem' := fun i j e => map_one (d i j e)
  add_mem' := by
    intro x y hx hy i j e
    exact (map_add (d i j e) (x j) (y j)).trans (congrArg₂ (· + ·) (hx i j e) (hy i j e))
  mul_mem' := by
    intro x y hx hy i j e
    exact (map_mul (d i j e) (x j) (y j)).trans (congrArg₂ (· * ·) (hx i j e) (hy i j e))
  neg_mem' := by
    intro x hx i j e
    exact (map_neg (d i j e) (x j)).trans (congrArg Neg.neg (hx i j e))

def project (i : ι) : families d →+* R i where
  toFun x := x.val i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {B : Type*} [CommRing B] (f : ∀ i, B →+* R i)
    (h : ∀ i j (e : rel i j) b, d i j e (f j b) = f i b)

include h in
def pack : B →+* families d where
  toFun b := ⟨fun i => f i b, fun i j e => h i j e b⟩
  map_zero' := Subtype.ext (funext fun i => map_zero (f i))
  map_one' := Subtype.ext (funext fun i => map_one (f i))
  map_add' x y := Subtype.ext (funext fun i => map_add (f i) x y)
  map_mul' x y := Subtype.ext (funext fun i => map_mul (f i) x y)

include h in
theorem uniqueLift : ∃! F : B →+* families d, ∀ i b, (F b).val i = f i b := by
  refine ⟨pack d f h, fun _ _ => rfl, ?_⟩
  intro G hG
  exact RingHom.ext fun b => Subtype.ext (funext fun i => hG i b)

end Cone

section Ideal
variable {R : Type*} [CommRing R] (I : Ideal R)

def reduceIdeal (s r : ℕ) (h : s ≤ r) : R ⧸ I ^ r →+* R ⧸ I ^ s :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

theorem idealArrows (s r t : ℕ) (h : s ≤ r) (k : r ≤ t) :
    reduceIdeal I s s le_rfl = RingHom.id _ ∧
    (reduceIdeal I s r h).comp (reduceIdeal I r t k) = reduceIdeal I s t (h.trans k) :=
  ⟨Ideal.Quotient.factor_eq, Ideal.Quotient.factor_comp _ _⟩

def complete : R →+* families (reduceIdeal I) :=
  pack (reduceIdeal I) (fun r => Ideal.Quotient.mk (I ^ r))
    (fun _ _ _ _ => rfl)

theorem kernel (x : R) : complete I x = 0 ↔ ∀ r : ℕ, x ∈ I ^ r := by
  constructor
  · intro h r
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun y => y.val r) h)
  · intro h
    exact Subtype.ext (funext fun r => Ideal.Quotient.eq_zero_iff_mem.mpr (h r))

end Ideal

section Powers
variable {p : ℕ}

def reducePower (p s r : ℕ) (h : s ≤ r) : ZMod (p ^ r) →+* ZMod (p ^ s) :=
  ZMod.castHom (pow_dvd_pow p h) _

def Readings (p : ℕ) := {A : ℕ → ℕ //
  (∀ r, A r < p ^ r) ∧ ∀ s r, s ≤ r → A r % p ^ s = A s}

theorem blank (A : Readings p) : A.val 0 = 0 := by
  have h := A.property.1 0
  rw [pow_zero] at h
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

/-- The printed levels are indexed by r+1. Insert the forced report before them. -/
def withBlank (p : ℕ) :
    {A : ℕ → ℕ // (∀ r, A r < p ^ (r + 1)) ∧
      ∀ s r, s ≤ r → A r % p ^ (s + 1) = A s} ≃ Readings p where
  toFun A := ⟨fun r => Nat.casesOn r 0 A.val, by
    constructor
    · rintro (_|r)
      · simp
      · exact A.property.1 r
    · rintro (_|s) r h
      · rw [pow_zero, Nat.mod_one]
        rfl
      · cases r with
        | zero => exact absurd h (Nat.not_succ_le_zero _)
        | succ r => exact A.property.2 s r (Nat.le_of_succ_le_succ h)⟩
  invFun A := ⟨fun r => A.val (r+1), fun r => A.property.1 (r+1),
    fun s r h => A.property.2 _ _ (Nat.succ_le_succ h)⟩
  left_inv _ := rfl
  right_inv A := by
    apply Subtype.ext
    funext r
    cases r with
    | zero => exact (blank A).symm
    | succ r => rfl

variable (hp : 0 < p)
include hp in
def representatives : families (reducePower p) ≃ Readings p where
  toFun x := ⟨fun r => (x.val r).val, by
    have : NeZero p := ⟨hp.ne'⟩
    constructor
    · exact fun r => (x.val r).val_lt
    · intro s r h
      have e := x.property s r h
      rw [← ZMod.natCast_zmod_val (x.val r), map_natCast] at e
      exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val e)⟩
  invFun A := ⟨fun r => (A.val r : ZMod (p ^ r)), by
    intro s r h
    rw [map_natCast, ZMod.natCast_eq_natCast_iff', A.property.2 s r h,
        Nat.mod_eq_of_lt (A.property.1 s)]⟩
  left_inv x := by
    have : NeZero p := ⟨hp.ne'⟩
    exact Subtype.ext (funext fun r => ZMod.natCast_zmod_val (x.val r))
  right_inv A := Subtype.ext (funext fun r => ZMod.val_natCast_of_lt (A.property.1 r))

/-- The extra place is the quotient, the old reading the remainder. -/
def extract (hp : 0 < p) (A : Readings p) (r : ℕ) : Fin p :=
  ⟨A.val (r+1) / p^r, (Nat.div_lt_iff_lt_mul (pow_pos hp r)).mpr
    (by rw [← pow_succ']; exact A.property.1 (r+1))⟩

theorem splitReport (hp : 0 < p) (A : Readings p) (r : ℕ) :
    A.val r + p^r * (extract hp A r).val = A.val (r+1) := by
  have h := Nat.mod_add_div (A.val (r+1)) (p^r)
  rw [A.property.2 r (r+1) (Nat.le_succ r)] at h
  exact h

def prefixSum (a : ℕ → Fin p) (r : ℕ) := ∑ i ∈ Finset.range r, p^i * (a i).val

theorem append (a : ℕ → Fin p) (r : ℕ) :
    prefixSum a (r+1) = prefixSum a r + p^r * (a r).val :=
  Finset.sum_range_succ _ _

theorem bounded (a : ℕ → Fin p) (r : ℕ) : prefixSum a r < p^r := by
  induction r with
  | zero => simp [prefixSum]
  | succ r ih =>
    rw [append, pow_succ]
    calc
      _ < p^r + p^r * (a r).val := Nat.add_lt_add_right ih _
      _ = p^r * (1 + (a r).val) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ p^r * p := Nat.mul_le_mul_left _ (by rw [Nat.add_comm]; exact (a r).isLt)

theorem forget (a : ℕ → Fin p) (s r : ℕ) (h : s ≤ r) :
    prefixSum a r % p^s = prefixSum a s := by
  induction r, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (bounded a s)
  | succ r h ih =>
    obtain ⟨k, hk⟩ := pow_dvd_pow p h
    rw [append, hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, ih]

def buildReading (a : ℕ → Fin p) : Readings p :=
  ⟨prefixSum a, bounded a, forget a⟩

theorem recoverReadings (hp : 0 < p) (A : Readings p) :
    buildReading (extract hp A) = A := by
  apply Subtype.ext
  funext r
  change prefixSum _ _ = _
  induction r with
  | zero => simp [prefixSum, blank]
  | succ r ih => rw [append, ih, splitReport]

theorem recoverDigits (hp : 0 < p) (a : ℕ → Fin p) :
    extract hp (buildReading a) = a := by
  funext r
  apply Fin.ext
  change prefixSum a (r+1) / p^r = _
  rw [append, Nat.add_mul_div_left _ _ (pow_pos hp r),
      Nat.div_eq_of_lt (bounded a r), Nat.zero_add]

def digitsEquiv (hp : 0 < p) : (ℕ → Fin p) ≃ Readings p where
  toFun := buildReading
  invFun := extract hp
  left_inv := recoverDigits hp
  right_inv := recoverReadings hp

theorem uniqueDigits (hp : 0 < p) (A : Readings p) :
    ∃! a : ℕ → Fin p, ∀ r, A.val r = ∑ i ∈ Finset.range r, p^i * (a i).val := by
  refine ⟨extract hp A, fun r => congrArg (fun x : Readings p => x.val r)
    (recoverReadings hp A).symm, ?_⟩
  intro b hb
  have h : A = buildReading b := Subtype.ext (funext hb)
  rw [h, recoverDigits]

end Powers

section Moduli
abbrev Modulus := {n : ℕ // 0 < n}

def reduceAll (m n : Modulus) (h : m.val ∣ n.val) : ZMod n.val →+* ZMod m.val :=
  ZMod.castHom h _

theorem fullArrows (m n k : Modulus) (h : m.val ∣ n.val) (g : n.val ∣ k.val) :
    Function.Surjective (reduceAll m n h) ∧
    reduceAll m m dvd_rfl = RingHom.id _ ∧
    (reduceAll m n h).comp (reduceAll n k g) = reduceAll m k (dvd_trans h g) :=
  ⟨ZMod.castHom_surjective h, ZMod.castHom_self, ZMod.castHom_comp h g⟩

theorem common (m n : Modulus) :
    ∃ k : Modulus, m.val ∣ k.val ∧ n.val ∣ k.val :=
  ⟨⟨m.val * n.val, Nat.mul_pos m.property n.property⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

theorem allLimit {B : Type*} [CommRing B] (f : ∀ i : Modulus, B →+* ZMod i.val)
    (h : ∀ i j (e : i.val ∣ j.val) b, reduceAll i j e (f j b) = f i b) :
    ∃! F : B →+* families reduceAll, ∀ i b, (F b).val i = f i b :=
  uniqueLift reduceAll f h

variable {p : ℕ}

def restrict (hp : 0 < p) : families reduceAll →+* families (reducePower p) :=
  pack (reducePower p) (fun r => project reduceAll ⟨p ^ r, pow_pos hp r⟩)
    (fun s r h x => x.property ⟨_, pow_pos hp s⟩ ⟨_, pow_pos hp r⟩ (pow_dvd_pow p h))

theorem restrictAt (hp : 0 < p) (x : families reduceAll) (r : ℕ) :
    (restrict hp x).val r = x.val ⟨p^r, pow_pos hp r⟩ := rfl

theorem miss (hp : 0 < p) : 1 < p + 1 ∧ ∀ r : ℕ, ¬p + 1 ∣ p ^ r := by
  have ht : 1 < p + 1 := Nat.succ_lt_succ hp
  have h : Nat.Coprime (p+1) p := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)
  exact ⟨ht, fun r hd => ht.ne ((h.pow_right r).eq_one_of_dvd hd).symm⟩

end Moduli

section Instances

theorem padicExpansion {p : ℕ} (hp : p.Prime) (x : families (reducePower p)) :
    ∃! a : ℕ → Fin p, ∀ r, (x.val r).val = ∑ i ∈ Finset.range r, p^i * (a i).val :=
  uniqueDigits hp.pos (representatives hp.pos x)

theorem powerIdeal (p r : ℕ) :
    Ideal.span ({(p : ℤ)} : Set ℤ) ^ r = RingHom.ker (Int.castRingHom (ZMod (p^r))) := by
  rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Nat.cast_pow]

def integerCone (p : ℕ) : ℤ →+* families (reducePower p) :=
  pack (reducePower p) (fun r => Int.castRingHom (ZMod (p ^ r)))
    (fun _ _ _ z => map_intCast _ z)

theorem integerUnique (p : ℕ) :
    ∃! F : ℤ →+* families (reducePower p), ∀ r z, (F z).val r = (z : ZMod (p^r)) :=
  uniqueLift (reducePower p) (fun r => Int.castRingHom (ZMod (p ^ r)))
    (fun _ _ _ z => map_intCast _ z)

/-- The coin calculation also works for arbitrary divisible piles. -/
theorem regroup {m n : ℕ} (h : m ∣ n) (x : ℕ) : x % n % m = x % m :=
  Nat.mod_mod_of_dvd x h

theorem badSlip :
    2 < (3 : ℕ) ∧ 5 < (9 : ℕ) ∧ 14 < (27 : ℕ) ∧ 50 < (81 : ℕ) ∧
    5 % 3 = 2 ∧ 14 % 9 = 5 ∧ 14 % 3 = 2 ∧ 14 % 27 = 14 ∧
    50 % 27 = 23 ∧ 50 % 27 ≠ 14 := by decide

theorem noExtension : ¬∃ A : Readings 3, A.val 3 = 14 ∧ A.val 4 = 50 := by
  rintro ⟨A, h3, h4⟩
  have e := A.property.2 3 4 (by decide)
  rw [h4, h3] at e
  exact (by decide : 50 % 3^3 ≠ 14) e

theorem fixedSlip :
    let A := representatives (by decide : 0 < 3) (integerCone 3 50)
    let a := extract (by decide : 0 < 3) A
    [A.val 1, A.val 2, A.val 3, A.val 4] = [2, 5, 23, 50] ∧
    [a 0, a 1, a 2, a 3] = [2, 1, 2, 1] ∧ 23 % 9 = 5 := by
  decide +kernel

theorem binarySlip :
    [1, 1 + 2 * 0, 1 + 4 * 1, 5 + 8 * 1] = [1, 1, 5, 13] ∧
    [1 / 1, 1 / 2, 5 / 4, 13 / 8] = [1, 0, 1, 1] ∧
    [1 % 1, 1 % 2, 5 % 4, 13 % 8] = [0, 1, 1, 5] ∧ ¬(5 : ℕ) < 4 := by decide

theorem restoreColumn : ∀ A : Readings 2, A.val 3 = 5 → A.val 2 = 1 := by
  intro A h
  have e := A.property.2 2 3 (by decide)
  rw [h] at e
  exact e.symm

end Instances

section Translation

def stage (p r : ℕ) :
    ℤ ⧸ (Ideal.span {(p : ℤ)}) ^ r ≃+* ZMod (p^r) :=
  (Ideal.quotEquivOfEq (powerIdeal p r)).trans <|
    RingHom.quotientKerEquivOfRightInverse <|
      show Function.RightInverse ZMod.cast (Int.castRingHom (ZMod (p^r))) from
        ZMod.intCast_zmod_cast

theorem stageReduction (p s r : ℕ) (h : s ≤ r) (z : ℤ) :
    reducePower p s r h (stage p r (Ideal.Quotient.mk _ z)) =
      stage p s (reduceIdeal (Ideal.span {(p : ℤ)}) s r h (Ideal.Quotient.mk _ z)) :=
  map_intCast (reducePower p s r h) z

def reducePositive (p s r : ℕ) (h : s ≤ r) :
    ZMod (p ^ (r+1)) →+* ZMod (p ^ (s+1)) :=
  reducePower p (s+1) (r+1) (Nat.succ_le_succ h)

/-- Insert or remove the unique residue modulo one. -/
def classBlank (p : ℕ) : families (reducePositive p) ≃ families (reducePower p) where
  toFun x := ⟨fun r => Nat.casesOn (motive := fun i => ZMod (p^i)) r 0 x.val, by
    rintro (_|s) r h
    · have : Subsingleton (ZMod (p^0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
      exact Subsingleton.elim _ _
    · cases r with
      | zero => exact absurd h (Nat.not_succ_le_zero _)
      | succ r => exact x.property s r (Nat.le_of_succ_le_succ h)⟩
  invFun x := ⟨fun r => x.val (r+1), fun _ _ h => x.property _ _ (Nat.succ_le_succ h)⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext r
    cases r with
    | zero =>
      have : Subsingleton (ZMod (p^0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
      exact Subsingleton.elim _ _
    | succ r => rfl

end Translation

end Arche.Residues
