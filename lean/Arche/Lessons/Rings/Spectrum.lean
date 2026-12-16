import Arche.Lessons.Rings.Splitting
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Field.ZMod

/-! M077. A prime detects a split and can miss the error in a proposed lift. -/

namespace Arche.RingSpectrum

open PrimeSpectrum

variable {R : Type*} [CommRing R]

def D (a : R) : Set (PrimeSpectrum R) := basicOpen a

/-- Two slips adding to one cannot both be on a proper list. -/
theorem apart (P : PrimeSpectrum R) {a b : R} (sum : a + b = 1)
    (ha : a ∈ P.asIdeal) (hb : b ∈ P.asIdeal) : False := by
  have one : (1 : R) ∈ P.asIdeal := sum ▸ P.asIdeal.add_mem ha hb
  apply P.isPrime.ne_top'
  exact top_unique fun r _ => by simpa using P.asIdeal.mul_mem_left r one

theorem bells (a b : R) (sum : a + b = 1)
    (silent : ∀ P : PrimeSpectrum R, a * b ∈ P.asIdeal) :
    D b = (D a)ᶜ ∧ IsClopen (D a) ∧ IsClopen (D b) := by
  have opposite : D b = (D a)ᶜ := by
    ext P
    change b ∉ P.asIdeal ↔ ¬a ∉ P.asIdeal
    rw [not_not]
    exact ⟨fun hb => (P.isPrime.mem_or_mem (silent P)).resolve_right hb,
      fun ha => apart P sum ha⟩
  have closed : IsClosed (D a) := isOpen_compl_iff.mp
    (opposite ▸ (show IsOpen (D b) from isOpen_basicOpen))
  exact ⟨opposite, ⟨closed, isOpen_basicOpen⟩, by
    rw [opposite]
    exact (show IsClopen (D a) from ⟨closed, isOpen_basicOpen⟩).compl⟩

theorem partition (e : R) (he : e * e = e) :
    D (1-e) = (D e)ᶜ ∧ IsClopen (D e) ∧ IsClopen (D (1-e)) := by
  have pair := RingSplitting.complement he
  exact bells e (1-e) pair.sum fun P => pair.ef.symm ▸ P.asIdeal.zero_mem

def mod3 : ZMod 15 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 15) _
def mod5 : ZMod 15 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 15) _

def glue (z : ZMod 3 × ZMod 5) : ZMod 15 := 10 * z.1.val + 6 * z.2.val

theorem selectors : RingSplitting.Pair (10 : ZMod 15) 6 := by
  rw [show (6 : ZMod 15) = 1 - 10 by decide]
  exact RingSplitting.complement (by decide)

/-- Read each projection on the fifteen representatives. -/
theorem sheets : ∀ x : ZMod 15,
    10 * (mod3 x).val = x * 10 ∧ 6 * (mod5 x).val = x * 6 := by
  decide +kernel

theorem back (x : ZMod 15) : glue (mod3 x, mod5 x) = x := by
  unfold glue
  dsimp only
  rw [(sheets x).1, (sheets x).2]
  exact RingSplitting.rejoin selectors x

theorem digits : mod3 10 = 1 ∧ mod3 6 = 0 ∧ mod5 10 = 0 ∧ mod5 6 = 1 := by decide

theorem forward (z : ZMod 3 × ZMod 5) : (mod3 (glue z), mod5 (glue z)) = z := by
  obtain ⟨a,b,c,d⟩ := digits
  rcases z with ⟨u,v⟩
  apply Prod.ext
  · change mod3 (10 * u.val + 6 * v.val) = u
    rw [map_add, map_mul, map_mul, a, b, one_mul, zero_mul, add_zero,
      map_natCast, ZMod.natCast_zmod_val]
  · change mod5 (10 * u.val + 6 * v.val) = v
    rw [map_add, map_mul, map_mul, c, d, zero_mul, one_mul, zero_add,
      map_natCast, ZMod.natCast_zmod_val]

def coordinates : ZMod 15 ≃+* ZMod 3 × ZMod 5 where
  toFun := mod3.prod mod5
  invFun := glue
  left_inv := back
  right_inv := forward
  map_mul' := map_mul (mod3.prod mod5)
  map_add' := map_add (mod3.prod mod5)

theorem ten : coordinates 10 = (1,0) := Prod.ext digits.1 digits.2.2.1
theorem six : coordinates 6 = (0,1) := Prod.ext digits.2.1 digits.2.2.2

theorem axes (x : ZMod 15) :
    coordinates (x * 10) = (mod3 x, 0) ∧ coordinates (x * 6) = (0, mod5 x) := by
  rw [map_mul, map_mul, ten, six]
  change (mod3 x, mod5 x) * ((1 : ZMod 3),(0 : ZMod 5)) = _ ∧
    (mod3 x, mod5 x) * ((0 : ZMod 3),(1 : ZMod 5)) = _
  simp [Prod.mk_mul_mk]

theorem factors : ∃ c : ZMod 15 ≃+* ZMod 3 × ZMod 5,
    (∀ x, c x = (mod3 x, mod5 x)) ∧
    (∀ (u : ZMod 3) (v : ZMod 5), c.symm (u,v) = 10 * u.val + 6 * v.val) ∧
    c 10 = (1,0) ∧ c 6 = (0,1) ∧
    (∀ x, c (x * 10) = (mod3 x, 0) ∧ c (x * 6) = (0, mod5 x)) :=
  ⟨coordinates, fun _ => rfl, fun _ _ => rfl, ten, six, axes⟩

theorem ranges :
    coordinates '' (RingSplitting.part (10 : ZMod 15) : Set (ZMod 15)) = {z | z.2 = 0} ∧
    coordinates '' (RingSplitting.part (6 : ZMod 15) : Set (ZMod 15)) = {z | z.1 = 0} := by
  constructor
  · ext z
    constructor
    · rintro ⟨_, ⟨r,rfl⟩, rfl⟩
      rw [(axes r).1]
      exact rfl
    · intro hz
      obtain ⟨r,rfl⟩ := coordinates.surjective z
      refine ⟨r * 10, ⟨r,rfl⟩, ?_⟩
      rw [(axes r).1]
      exact Prod.ext rfl (Eq.symm hz)
  · ext z
    constructor
    · rintro ⟨_, ⟨r,rfl⟩, rfl⟩
      rw [(axes r).2]
      exact rfl
    · intro hz
      obtain ⟨r,rfl⟩ := coordinates.surjective z
      refine ⟨r * 6, ⟨r,rfl⟩, ?_⟩
      rw [(axes r).2]
      exact Prod.ext (Eq.symm hz) rfl

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def atThree : PrimeSpectrum (ZMod 15) := ⟨RingHom.ker mod3, RingHom.ker_isPrime mod3⟩
def atFive : PrimeSpectrum (ZMod 15) := ⟨RingHom.ker mod5, RingHom.ker_isPrime mod5⟩

/-- At a prime which sees e, a zero reading forces membership.
A nonzero reading lets us recover e by multiplying, excluding membership. -/
theorem identify {K : Type*} [Field K] (π : R →+* K) (e : R) (unit : π e = 1)
    (kill : ∀ x, π x = 0 → x * e = 0)
    (recover : ∀ x, π x ≠ 0 → ∃ y, x * y = e) :
    D e = {⟨RingHom.ker π, RingHom.ker_isPrime π⟩} := by
  ext P
  rw [Set.mem_singleton_iff]
  change e ∉ P.asIdeal ↔ _
  constructor
  · intro he
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro x
    change x ∈ P.asIdeal ↔ π x = 0
    constructor
    · intro hx
      by_contra hn
      obtain ⟨y, eq⟩ := recover x hn
      exact he (eq ▸ P.asIdeal.mul_mem_right y hx)
    · intro hz
      exact (P.isPrime.mem_or_mem_of_mul_eq_zero (kill x hz)).resolve_right he
  · rintro rfl
    exact show π e ≠ 0 by rw [unit]; exact one_ne_zero

theorem seeTen : D (10 : ZMod 15) = {atThree} := by
  apply identify mod3 10 (by decide)
  · intro x hx
    apply coordinates.injective
    rw [(axes x).1, hx, map_zero]
    rfl
  · intro x hx
    refine ⟨coordinates.symm ((mod3 x)⁻¹,0), coordinates.injective ?_⟩
    rw [map_mul, coordinates.apply_symm_apply, ten]
    exact Prod.ext (mul_inv_cancel₀ hx) (mul_zero (mod5 x))

theorem seeSix : D (6 : ZMod 15) = {atFive} := by
  apply identify mod5 6 (by decide)
  · intro x hx
    apply coordinates.injective
    rw [(axes x).2, hx, map_zero]
    rfl
  · intro x hx
    refine ⟨coordinates.symm (0,(mod5 x)⁻¹), coordinates.injective ?_⟩
    rw [map_mul, coordinates.apply_symm_apply, six]
    exact Prod.ext (mul_zero (mod3 x)) (mul_inv_cancel₀ hx)

theorem readers : D (10 : ZMod 15) = {atThree} ∧ D (6 : ZMod 15) = {atFive} ∧
    atThree ≠ atFive ∧ (∀ P : PrimeSpectrum (ZMod 15), P = atThree ∨ P = atFive) ∧
    IsClopen (D (10 : ZMod 15)) ∧ IsClopen (D (6 : ZMod 15)) := by
  have pair := partition 10 selectors.ee
  rw [show (1 : ZMod 15) - 10 = 6 by decide] at pair
  refine ⟨seeTen, seeSix, ?_, ?_, pair.2⟩
  · intro eq
    have sound : atThree ∈ D (10 : ZMod 15) := by rw [seeTen]; exact rfl
    have other : atThree ∈ D (6 : ZMod 15) := by rw [seeSix, eq]; exact rfl
    exact (pair.1 ▸ other : atThree ∈ (D (10 : ZMod 15))ᶜ) sound
  · intro P
    by_cases h : P ∈ D (10 : ZMod 15)
    · exact .inl (show P ∈ ({atThree} : Set _) from seeTen ▸ h)
    · have h' : P ∈ D (6 : ZMod 15) := by rw [pair.1]; exact h
      exact .inr (show P ∈ ({atFive} : Set _) from seeSix ▸ h')

def thin : ZMod 12 →+* ZMod 6 := ZMod.castHom (by decide : 6 ∣ 12) _

theorem thickening : Function.Surjective thin ∧
    (∀ x, thin x = 0 ↔ x = 0 ∨ x = 6) ∧ (∀ x y, thin x = 0 → thin y = 0 → x * y = 0) := by
  have kernel : ∀ x, thin x = 0 ↔ x = 0 ∨ x = 6 := by decide +kernel
  refine ⟨ZMod.castHom_surjective (by decide : 6 ∣ 12), kernel, ?_⟩
  intro x y hx hy
  rcases (kernel x).mp hx with rfl | rfl <;> rcases (kernel y).mp hy with rfl | rfl <;> decide

theorem powerTest (P : PrimeSpectrum R) (a : R) (n : ℕ) (h : a ^ n ∈ P.asIdeal) :
    a ∈ P.asIdeal := by
  induction n with
  | zero => rw [pow_zero] at h; exact (P.isPrime.one_notMem h).elim
  | succ n ih =>
    rw [pow_succ] at h
    exact (P.isPrime.mem_or_mem h).elim ih id

theorem invisible (P : PrimeSpectrum R) (a : R) (h : IsNilpotent a) : a ∈ P.asIdeal := by
  obtain ⟨n, hn⟩ := h
  exact powerTest P a n (hn.symm ▸ P.asIdeal.zero_mem)

theorem sameSignal (a : R) : D (a * a) = D a := by
  ext P
  change a * a ∉ P.asIdeal ↔ a ∉ P.asIdeal
  exact not_congr ⟨fun h => (P.isPrime.mem_or_mem h).elim id id, P.asIdeal.mul_mem_left a⟩

theorem falseLift :
    thin 3 = 3 ∧ (3 : ZMod 6) * 3 = 3 ∧ (3 : ZMod 12) * (1-3) = 6 ∧
    (6 : ZMod 12) ≠ 0 ∧ (6 : ZMod 12) * 6 = 0 ∧
    (3 : ZMod 12) * 3 ≠ 3 ∧ D (1-3 : ZMod 12) = (D (3 : ZMod 12))ᶜ ∧
    IsClopen (D (3 : ZMod 12)) ∧ IsClopen (D (1-3 : ZMod 12)) := by
  have err : (3 : ZMod 12) * (1-3) = 6 := by decide
  have sq : (6 : ZMod 12) * 6 = 0 := by decide
  refine ⟨by decide, by decide, err, by decide, sq, by decide,
    bells _ _ (by decide) ?_⟩
  intro P
  rw [err]
  exact invisible P 6 ⟨2, by rw [pow_two, sq]⟩

theorem repair : Function.Surjective thin ∧
    (∀ x, thin x = 0 ↔ x = 0 ∨ x = 6) ∧ (∀ x y, thin x = 0 → thin y = 0 → x * y = 0) ∧
    thin 3 = 3 ∧ (3 : ZMod 6) * 3 = 3 ∧ (3 : ZMod 12) * (1-3) = 6 ∧
    (6 : ZMod 12) ≠ 0 ∧ (6 : ZMod 12) * 6 = 0 ∧
    (3 : ZMod 12) * 3 ≠ 3 ∧ D (1-3 : ZMod 12) = (D (3 : ZMod 12))ᶜ ∧
    IsClopen (D (3 : ZMod 12)) ∧ IsClopen (D (1-3 : ZMod 12)) ∧
    (3 : ZMod 12) * 3 = 9 ∧ (9 : ZMod 12) * 9 = 9 ∧ thin 9 = 3 ∧
    D (9 : ZMod 12) = D (3 : ZMod 12) := by
  have sq : (3 : ZMod 12) * 3 = 9 := by decide
  obtain ⟨onto, ker, square⟩ := thickening
  obtain ⟨image, good, err, ne, nil, bad, opp, cl, cl'⟩ := falseLift
  exact ⟨onto, ker, square, image, good, err, ne, nil, bad, opp, cl, cl', sq, by decide,
    by decide, sq ▸ sameSignal (3 : ZMod 12)⟩

/-- Start with closed descriptors for both sides. A prime containing
the sum would have to live on both sides. -/
theorem slips (U : Set (PrimeSpectrum R)) (h : IsClopen U) :
    ∃ a b : R, a + b = 1 ∧
      (∀ P : PrimeSpectrum R, P ∉ U → a ∈ P.asIdeal) ∧
      (∀ P : PrimeSpectrum R, P ∈ U → b ∈ P.asIdeal) := by
  obtain ⟨A, hA⟩ := (isClosed_iff_zeroLocus_ideal Uᶜ).mp h.2.isClosed_compl
  obtain ⟨B, hB⟩ := (isClosed_iff_zeroLocus_ideal U).mp h.1
  have full : A ⊔ B = ⊤ := by
    rw [← zeroLocus_empty_iff_eq_top, zeroLocus_sup, ← hA, ← hB]
    exact Set.compl_inter_self U
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at full
  obtain ⟨a, ha, b, hb, sum⟩ := full
  refine ⟨a,b,sum,?_,?_⟩
  · intro P hp
    exact (mem_zeroLocus P _).mp (hA ▸ (show P ∈ Uᶜ from hp)) ha
  · intro P hp
    exact (mem_zeroLocus P _).mp (hB ▸ hp) hb

theorem errorPower (U : Set (PrimeSpectrum R)) {a b : R}
    (left : ∀ P : PrimeSpectrum R, P ∉ U → a ∈ P.asIdeal)
    (right : ∀ P : PrimeSpectrum R, P ∈ U → b ∈ P.asIdeal) :
    ∃ n : ℕ, 0 < n ∧ (a * b)^n = 0 := by
  have nil : IsNilpotent (a * b) := by
    apply nilpotent_iff_mem_prime.mpr
    intro I hI
    let P : PrimeSpectrum R := ⟨I,hI⟩
    by_cases h : P ∈ U
    · exact I.mul_mem_left a (right P h)
    · exact I.mul_mem_right b (left P h)
  obtain ⟨k, hk⟩ := nil
  exact ⟨k+1, Nat.succ_pos _, by rw [pow_succ, hk, zero_mul]⟩

theorem powered {a b : R} (sum : a + b = 1) (n : ℕ) (zero : (a * b)^n = 0) :
    ∃ u v : R, u * a^n + v * b^n = 1 ∧ (u * a^n) * (v * b^n) = 0 := by
  have cop : IsCoprime a b := ⟨1,1,by rw [one_mul, one_mul, sum]⟩
  obtain ⟨u,v,eq⟩ := (show IsCoprime (a^n) (b^n) from cop.pow)
  exact ⟨u,v,eq,by rw [mul_mul_mul_comm, ← mul_pow, zero, mul_zero]⟩

theorem realise (U : Set (PrimeSpectrum R)) (h : IsClopen U) :
    ∃ e : R, e * e = e ∧ D e = U ∧ D (1-e) = Uᶜ := by
  obtain ⟨a,b,sum,left,right⟩ := slips U h
  obtain ⟨n,pos,zero⟩ := errorPower U left right
  obtain ⟨u,v,add,mul⟩ := powered sum n zero
  let e := u * a^n
  have sq : e * e = e := by
    have eq := congrArg (e * ·) add
    change e * (e + v * b^n) = e * 1 at eq
    rw [mul_add, show e * (v * b^n) = 0 from mul, add_zero, mul_one] at eq
    exact eq
  have side : D e = U := by
    ext P
    change e ∉ P.asIdeal ↔ P ∈ U
    constructor
    · intro he
      by_contra hp
      exact he (P.asIdeal.mul_mem_left u (P.asIdeal.pow_mem_of_mem (left P hp) n pos))
    · intro hp he
      exact apart P add he (P.asIdeal.mul_mem_left v (P.asIdeal.pow_mem_of_mem (right P hp) n pos))
  exact ⟨e, sq, side, (partition e sq).1.trans (congrArg (·ᶜ) side)⟩

theorem common (a : R) (opp : D (1-a) = (D a)ᶜ) (P : PrimeSpectrum R) :
    a * (1-a) ∈ P.asIdeal := by
  by_cases ha : a ∈ P.asIdeal
  · exact P.asIdeal.mul_mem_right _ ha
  · apply P.asIdeal.mul_mem_left
    by_contra hb
    exact (show P ∈ (D a)ᶜ from opp ▸ (show P ∈ D (1-a) from hb)) ha

theorem palette : (List.range 3).map (fun i => (10 : ZMod 15) * i) = [0,10,5] ∧
    (List.range 5).map (fun i => (6 : ZMod 15) * i) = [0,6,12,3,9] := by decide

theorem internalUnits :
    RingSplitting.Identity (RingSplitting.part (10 : ZMod 15)) 10 ∧
    RingSplitting.Identity (RingSplitting.part (6 : ZMod 15)) 6 := by
  obtain ⟨_,_,_,_,a,b,_⟩ := RingSplitting.ringProduct selectors.ee (mul_comm 10)
  exact ⟨a,b⟩

end Arche.RingSpectrum
