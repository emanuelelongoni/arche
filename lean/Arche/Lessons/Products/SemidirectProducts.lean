import Mathlib
import Arche.Lessons.Homomorphisms.AutOfCyclic
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.ProductHomomorphisms

namespace Arche.Lessons.Products.SemidirectProducts

section

open SemidirectProduct

section CoordinateAxioms

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

/-- Proof A. Expand the two bracketings and use both homomorphism laws. -/
theorem semidirectAssociativeByCoordinates (a b c : N ⋊[φ] H) :
    (a*b)*c = a*(b*c) := by
  apply SemidirectProduct.ext
  · change (a.left * φ a.right b.left) * φ (a.right*b.right) c.left =
      a.left * φ a.right (b.left * φ b.right c.left)
    rw [map_mul, map_mul, MulAut.mul_apply, mul_assoc]
  · exact mul_assoc a.right b.right c.right

theorem semidirectIdentityByCoordinates (a : N ⋊[φ] H) : 1*a = a ∧ a*1 = a := by
  constructor <;> apply SemidirectProduct.ext
  · change 1 * φ 1 a.left = a.left
    rw [map_one, MulAut.one_apply,one_mul]
  · exact one_mul a.right
  · change a.left * φ a.right 1 = a.left
    rw [map_one,mul_one]
  · exact mul_one a.right

theorem semidirectSolveRightInverse (a b : N ⋊[φ] H) :
    a*b = 1 ↔ b = ⟨φ a.right⁻¹ a.left⁻¹,a.right⁻¹⟩ := by
  constructor
  · intro eq
    have right : a.right*b.right = 1 := congrArg SemidirectProduct.right eq
    have left : a.left * φ a.right b.left = 1 := congrArg SemidirectProduct.left eq
    refine SemidirectProduct.ext ?_ (eq_inv_of_mul_eq_one_right right)
    apply (φ a.right).injective
    have left' : φ a.right b.left = a.left⁻¹ := eq_inv_of_mul_eq_one_right left
    rw [left', ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,map_one, MulAut.one_apply]
  · rintro rfl
    apply SemidirectProduct.ext
    · change a.left * φ a.right (φ a.right⁻¹ a.left⁻¹) = 1
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel,map_one, MulAut.one_apply,mul_inv_cancel]
    · exact mul_inv_cancel a.right

theorem semidirectLeftInverseByCoordinates (a : N ⋊[φ] H) :
    (⟨φ a.right⁻¹ a.left⁻¹,a.right⁻¹⟩ : N ⋊[φ] H)*a = 1 := by
  apply SemidirectProduct.ext
  · change φ a.right⁻¹ a.left⁻¹ * φ a.right⁻¹ a.left = 1
    rw [← map_mul,inv_mul_cancel,map_one]
  · exact inv_mul_cancel a.right

theorem semidirectProductPairCardinality :
    Nat.card (N ⋊[φ] H) = Nat.card N * Nat.card H :=
  (Nat.card_congr SemidirectProduct.equivProd).trans (Nat.card_prod _ _)

end CoordinateAxioms

section LabelledPermutationProof

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

def semidirectAffinePermutation (n : N) (h : H) : Equiv.Perm N :=
  (φ h).toEquiv.trans (Equiv.mulLeft n)

def semidirectLabelledPermutation (a : N ⋊[φ] H) : Equiv.Perm N × H :=
  (semidirectAffinePermutation φ a.left a.right,a.right)

theorem semidirectLabelledPermutation_injective :
    Function.Injective (semidirectLabelledPermutation φ) := by
  intro a b eq
  have right := congrArg Prod.snd eq
  have fromIdentity := congrArg (fun p : Equiv.Perm N × H => p.1 1) eq
  refine SemidirectProduct.ext ?_ right
  change a.left * φ a.right 1 = b.left * φ b.right 1 at fromIdentity
  simpa only [map_one,mul_one] using fromIdentity

theorem semidirectLabelledPermutationOne : semidirectLabelledPermutation φ (1 : N ⋊[φ] H) = 1 := by
  apply Prod.ext
  · apply Equiv.ext
    intro x
    change 1 * φ 1 x = x
    rw [map_one, MulAut.one_apply,one_mul]
  · rfl

theorem semidirectLabelledPermutationMul (a b : N ⋊[φ] H) :
    semidirectLabelledPermutation φ (a*b) =
      semidirectLabelledPermutation φ a * semidirectLabelledPermutation φ b := by
  apply Prod.ext
  · apply Equiv.ext
    intro x
    change (a.left * φ a.right b.left) * φ (a.right*b.right) x =
      a.left * φ a.right (b.left * φ b.right x)
    rw [map_mul,map_mul,MulAut.mul_apply,mul_assoc]
  · rfl

theorem semidirectLabelledPermutationInverse (a : N ⋊[φ] H) :
    semidirectLabelledPermutation φ (⟨φ a.right⁻¹ a.left⁻¹,a.right⁻¹⟩ : N ⋊[φ] H) =
      (semidirectLabelledPermutation φ a)⁻¹ := by
  apply Prod.ext
  · apply Equiv.ext
    intro x
    change φ a.right⁻¹ a.left⁻¹ * φ a.right⁻¹ x = (φ a.right).symm (a.left⁻¹ * x)
    rw [← map_mul,map_inv]
    rfl
  · rfl

def semidirectLabelledImage : Subgroup (Equiv.Perm N × H) where
  carrier := Set.range (semidirectLabelledPermutation φ)
  one_mem' := ⟨1,semidirectLabelledPermutationOne φ⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,semidirectLabelledPermutationMul φ a b⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨φ a.right⁻¹ a.left⁻¹,a.right⁻¹⟩,semidirectLabelledPermutationInverse φ a⟩

noncomputable def semidirectGroupByLabelledPermutation :
    (N ⋊[φ] H) ≃* semidirectLabelledImage φ := by
  let f : (N ⋊[φ] H) →* Equiv.Perm N × H :=
    { toFun := semidirectLabelledPermutation φ
      map_one' := semidirectLabelledPermutationOne φ
      map_mul' := semidirectLabelledPermutationMul φ }
  exact MonoidHom.ofInjective (f := f) (semidirectLabelledPermutation_injective φ)

theorem semidirectGroupLawsByPermutationTransport (a b c : N ⋊[φ] H) :
    (a*b)*c = a*(b*c) ∧ (1*a=a ∧ a*1=a) ∧ (a*a⁻¹=1 ∧ a⁻¹*a=1) := by
  let e := semidirectGroupByLabelledPermutation φ
  exact ⟨e.injective (by rw [map_mul,map_mul,map_mul,map_mul,mul_assoc]),
    ⟨e.injective (by rw [map_mul,map_one,one_mul]),e.injective (by rw [map_mul,map_one,mul_one])⟩,
    ⟨e.injective (by rw [map_mul,map_inv,map_one,mul_inv_cancel]),
      e.injective (by rw [map_mul,map_inv,map_one,inv_mul_cancel])⟩⟩

theorem faithfulActionNeedsNoPermutationLabel (faithful : Function.Injective φ) :
    Function.Injective (fun a : N ⋊[φ] H => semidirectAffinePermutation φ a.left a.right) := by
  intro a b eq
  have atIdentity := congrArg (fun e : Equiv.Perm N => e 1) eq
  change a.left * φ a.right 1 = b.left * φ b.right 1 at atIdentity
  rw [map_one,map_one,mul_one,mul_one] at atIdentity
  refine SemidirectProduct.ext atIdentity (faithful (MulEquiv.ext (fun x => ?_)))
  have atX := congrArg (fun e : Equiv.Perm N => e x) eq
  change a.left * φ a.right x = b.left * φ b.right x at atX
  rw [atIdentity] at atX
  exact mul_left_cancel atX

end LabelledPermutationProof

end

section

section Structure

open SemidirectProduct

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

local notation "S" => N ⋊[φ] H
local notation "ιN" => (inl : N →* S)
local notation "ιH" => (inr : H →* S)
local notation "π" => (rightHom : S →* H)

theorem semidirectInclusionsProjection (n m : N) (h k : H) (x y : S) :
    ιN n * ιN m = ιN (n * m) ∧
    ιH h * ιH k = ιH (h * k) ∧ π (x * y) = π x * π y := by
  refine ⟨?_, ?_, rfl⟩
  · ext <;> simp
  · ext <;> simp

theorem semidirectInclusionsInjective :
    Function.Injective ιN ∧ Function.Injective ιH := by
  exact ⟨fun _ _ h => congrArg left h, fun _ _ h => congrArg right h⟩

theorem semidirectProjectionOnto : Function.Surjective π :=
  fun h => ⟨ιH h, rfl⟩

theorem semidirectMemBase (x : S) : x ∈ (ιN).range ↔ x.right = 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    rfl
  · intro hx
    refine ⟨x.left, ?_⟩
    exact SemidirectProduct.ext rfl hx.symm

theorem semidirectMemComplement (x : S) : x ∈ (ιH).range ↔ x.left = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro hx
    refine ⟨x.right, ?_⟩
    exact SemidirectProduct.ext hx.symm rfl

theorem semidirectProjectionKernel : (π).ker = (ιN).range := by
  ext x
  exact (semidirectMemBase φ x).symm

theorem semidirectBaseNormal : (ιN).range.Normal := by
  rw [← semidirectProjectionKernel]
  infer_instance

noncomputable def semidirectQuotientByBase :
    letI : (ιN).range.Normal := semidirectBaseNormal φ
    S ⧸ (ιN).range ≃* H := by
  letI : (ιN).range.Normal := semidirectBaseNormal φ
  exact (QuotientGroup.quotientMulEquivOfEq (semidirectProjectionKernel φ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π (semidirectProjectionOnto φ))

theorem semidirectInclusionsMeet : (ιN).range ⊓ (ιH).range = ⊥ := by
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr
    (SemidirectProduct.ext ((semidirectMemComplement φ x).mp hx.2)
      ((semidirectMemBase φ x).mp hx.1))

theorem semidirectFactorCoordinates (n : N) (h : H) :
    ιN n * ιH h = (⟨n, h⟩ : S) := by
  ext <;> simp

theorem semidirectUniqueFactors (x : S) :
    ∃! p : N × H, ιN p.1 * ιH p.2 = x := by
  refine ⟨(x.left, x.right), semidirectFactorCoordinates φ _ _, ?_⟩
  intro ⟨n, h⟩ eq
  rw [semidirectFactorCoordinates] at eq
  exact Prod.ext (congrArg left eq) (congrArg right eq)

theorem semidirectConjugationByComplement (h : H) (n : N) :
    ιH h * ιN n * (ιH h)⁻¹ = ιN (φ h n) := by
  rw [← map_inv]
  ext <;> simp [mul_left, mul_right]

/-- The order on the list matters, because the factors in the base may fail to commute. -/
def semidirectTwistedWord (n : N) (h : H) (k : ℕ) : N :=
  ((List.range k).map (fun i => φ (h ^ i) n)).prod

theorem semidirectTwistedWordSucc (n : N) (h : H) (k : ℕ) :
    semidirectTwistedWord φ n h (k+1) =
      semidirectTwistedWord φ n h k * φ (h^k) n := by
  simp [semidirectTwistedWord, List.range_succ, List.prod_append]

theorem semidirectPowerByAppending (n : N) (h : H) (k : ℕ) :
    (⟨n, h⟩ : S)^k = ⟨semidirectTwistedWord φ n h k, h^k⟩ := by
  induction k with
  | zero => ext <;> simp [semidirectTwistedWord]
  | succ k ih =>
    rw [pow_succ, ih, semidirectTwistedWordSucc, pow_succ]
    rfl

theorem semidirectCoordinateInverseIffFixed (n : N) (h : H) :
    (⟨n,h⟩ : S)⁻¹ = ⟨n⁻¹,h⁻¹⟩ ↔ φ h n = n := by
  have comp (x : N) : φ h (φ h⁻¹ x) = x := by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  constructor
  · intro he
    have eq := congrArg (φ h) (congrArg left he)
    change φ h (φ h⁻¹ n⁻¹) = φ h n⁻¹ at eq
    rw [comp, map_inv, inv_inj] at eq
    exact eq.symm
  · intro fix
    ext
    · change φ h⁻¹ n⁻¹ = n⁻¹
      apply (φ h).injective
      rw [comp, map_inv, fix]
    · rfl

end Structure

end

section

section MovePowers

variable {G : Type*} [Group G] {a b : G} {t : ℤ}

private theorem semiConjugatePower (g x : G) (s : ℤ) :
    g * x^s * g⁻¹ = (g*x*g⁻¹)^s := map_zpow (MulAut.conj g) x s

/-- Proof A, first with a single a, then with an arbitrary integer power. -/
theorem semidirectConjugateRepeatedly (rule : b*a*b⁻¹ = a^t) (j : ℕ) (k : ℤ) :
    b^j * a^k * (b^j)⁻¹ = a^(k*t^j) := by
  have single (j : ℕ) : b^j * a * (b^j)⁻¹ = a^(t^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        b^(j+1) * a * (b^(j+1))⁻¹ = b * (b^j * a * (b^j)⁻¹) * b⁻¹ := by
          rw [pow_succ', mul_inv_rev]
          simp only [mul_assoc]
        _ = b * a^(t^j) * b⁻¹ := by rw [ih]
        _ = (b*a*b⁻¹)^(t^j) := semiConjugatePower b a _
        _ = a^(t^(j+1)) := by rw [rule, ← zpow_mul, pow_succ']
  rw [semiConjugatePower, single, ← zpow_mul, mul_comm (t^j) k]

/-- Proof B restricts conjugation to the generated cyclic subgroup and composes power maps. -/
theorem semidirectComposePowerMaps (rule : b*a*b⁻¹ = a^t) (j : ℕ) (k : ℤ) :
    b^j * a^k * (b^j)⁻¹ = a^(k*t^j) := by
  let γ := MulAut.conj b
  let A := Subgroup.zpowers a
  have onA (x : G) (hx : x ∈ A) : γ x = x^t := by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    calc
      γ (a^i) = (γ a)^i := map_zpow γ _ _
      _ = (a^t)^i := congrArg (fun y : G => y^i) rule
      _ = (a^i)^t := by rw [← zpow_mul, ← zpow_mul, mul_comm t i]
  have iterates (r : ℕ) (x : G) (hx : x ∈ A) : (γ^r) x = x^(t^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        (γ^(r+1)) x = γ ((γ^r) x) := by rw [pow_succ', MulAut.mul_apply]
        _ = γ (x^(t^r)) := by rw [ih]
        _ = (x^(t^r))^t := onA _ (A.zpow_mem hx _)
        _ = x^(t^(r+1)) := by rw [← zpow_mul, pow_succ]
  calc
    b^j * a^k * (b^j)⁻¹ = MulAut.conj (b^j) (a^k) := rfl
    _ = (γ^j) (a^k) := by rw [map_pow]
    _ = (a^k)^(t^j) := iterates j _ ⟨k, rfl⟩
    _ = a^(k*t^j) := (zpow_mul a k (t^j)).symm

theorem semidirectMovePowerToRight (rule : b*a*b⁻¹ = a^t) (j : ℕ) (k : ℤ) :
    b^j * a^k = a^(k*t^j) * b^j := by
  have eq := congrArg (fun x : G => x*b^j) (semidirectConjugateRepeatedly rule j k)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using eq

theorem semidirectProductByMovingMiddle (rule : b*a*b⁻¹ = a^t) (i k l : ℤ) (j : ℕ) :
    (a^i * b^j) * (a^k * b^l) = a^(i+k*t^j) * b^((j : ℤ)+l) := by
  calc
    (a^i * b^j) * (a^k * b^l) = a^i * (b^j * a^k) * b^l := by
      simp only [mul_assoc]
    _ = a^i * (a^(k*t^j) * b^j) * b^l := by
      rw [semidirectMovePowerToRight rule]
    _ = (a^i * a^(k*t^j)) * (b^j * b^l) := by simp only [mul_assoc]
    _ = _ := by rw [zpow_add, zpow_add, zpow_natCast]

end MovePowers

end

section

section Centre

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

def semidirectCentreConditions (x : N ⋊[φ] H) : Prop :=
  x.right ∈ Subgroup.center H ∧ (∀ k : H, φ k x.left = x.left) ∧
    ∀ m : N, φ x.right m = x.left⁻¹ * m * x.left

/-- Test the two kinds of generators, then commute past their two-factor products. -/
theorem semidirectCentreByTestingFactors (x : N ⋊[φ] H) :
    x ∈ Subgroup.center (N ⋊[φ] H) ↔ semidirectCentreConditions φ x := by
  constructor
  · intro central
    have commute := Subgroup.mem_center_iff.mp central
    have testH (k : H) := commute (SemidirectProduct.inr (φ := φ) k)
    have testN (m : N) := commute (SemidirectProduct.inl (φ := φ) m)
    refine ⟨Subgroup.mem_center_iff.mpr (fun k => congrArg SemidirectProduct.right (testH k)), ?_, ?_⟩
    · intro k
      have eq := congrArg SemidirectProduct.left (testH k)
      change 1 * φ k x.left = x.left * φ x.right 1 at eq
      simpa only [one_mul,map_one,mul_one] using eq
    · intro m
      have eq := congrArg SemidirectProduct.left (testN m)
      change m * φ 1 x.left = x.left * φ x.right m at eq
      rw [map_one] at eq
      change m * x.left = x.left * φ x.right m at eq
      have eq' := congrArg (x.left⁻¹ * ·) eq
      simpa only [← mul_assoc, inv_mul_cancel, one_mul] using eq'.symm
  · rintro ⟨centerH, fixed, inner⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    have withN : Commute (SemidirectProduct.inl (φ := φ) y.left) x := by
      apply SemidirectProduct.ext
      · change y.left * φ 1 x.left = x.left * φ x.right y.left
        rw [map_one,inner]
        change y.left * x.left = x.left * (x.left⁻¹ * y.left * x.left)
        group
      · change 1 * x.right = x.right * 1
        rw [one_mul,mul_one]
    have withH : Commute (SemidirectProduct.inr (φ := φ) y.right) x := by
      apply SemidirectProduct.ext
      · change 1 * φ y.right x.left = x.left * φ x.right 1
        rw [fixed, map_one, one_mul, mul_one]
      · exact (Subgroup.mem_center_iff.mp centerH) y.right
    have pair : SemidirectProduct.inl (φ := φ) y.left * SemidirectProduct.inr (φ := φ) y.right = y := by
      apply SemidirectProduct.ext <;> simp
    exact pair ▸ withN.mul_left withH

theorem semidirectCentreWhenBaseAbelian [IsMulCommutative N] (x : N ⋊[φ] H) :
    x ∈ Subgroup.center (N ⋊[φ] H) ↔
      x.right ∈ Subgroup.center H ∧ (∀ k : H, φ k x.left = x.left) ∧ φ x.right = 1 := by
  rw [semidirectCentreByTestingFactors]
  unfold semidirectCentreConditions
  have trivial (m : N) : x.left⁻¹ * m * x.left = m := by
    rw [(inferInstance : IsMulCommutative N).is_comm.comm x.left⁻¹ m,
      mul_assoc, inv_mul_cancel, mul_one]
  simp only [trivial]
  exact ⟨fun h => ⟨h.1,h.2.1,MulEquiv.ext h.2.2⟩,
    fun h => ⟨h.1,h.2.1,fun m => congrArg (fun e : MulAut N => e m) h.2.2⟩⟩

end Centre

end

section

section TrivialAction

open SemidirectProduct

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

local notation "S" => N ⋊[φ] H
local notation "ιN" => (inl : N →* S)
local notation "ιH" => (inr : H →* S)

def semidirectTrivialAction : Prop := ∀ h n, φ h n = n

def semidirectCommuteFactors : Prop := ∀ h n, Commute (ιH h) (ιN n)

theorem semidirectDirectRuleIffTrivial :
    (∀ x y : S, x*y = ⟨x.left*y.left,x.right*y.right⟩) ↔ semidirectTrivialAction φ := by
  constructor
  · intro rule h n
    have eq := congrArg left (rule (ιH h) (ιN n))
    change 1 * φ h n = 1 * n at eq
    simpa only [one_mul] using eq
  · intro trivial x y
    ext
    · change x.left * φ x.right y.left = x.left*y.left
      rw [trivial]
    · rfl

def semidirectAsDirectProduct (trivial : semidirectTrivialAction φ) : S ≃* N × H where
  toFun x := (x.left,x.right)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    have eq := (semidirectDirectRuleIffTrivial φ).mpr trivial x y
    exact Prod.ext (congrArg left eq) (congrArg right eq)

theorem semidirectTrivialCommutes (trivial : semidirectTrivialAction φ) :
    semidirectCommuteFactors φ := by
  intro h n
  show ιH h * ιN n = ιN n * ιH h
  rw [semidirectFactorCoordinates]
  ext
  · change 1 * φ h n = n
    rw [one_mul, trivial]
  · change h*1=h
    exact mul_one h

theorem semidirectCommutingComplementNormal (commutes : semidirectCommuteFactors φ) :
    (ιH).range.Normal := by
  constructor
  intro x hx g
  obtain ⟨k, rfl⟩ := hx
  have factors : ιN g.left * ιH g.right = g := semidirectFactorCoordinates φ _ _
  rw [← factors, mul_inv_rev]
  let r := g.right * k * g.right⁻¹
  have middle : ιH g.right * ιH k * (ιH g.right)⁻¹ = ιH r := by
    simp only [r, ← map_inv, ← map_mul]
  have commute := (commutes r g.left).symm.eq
  refine ⟨r, ?_⟩
  symm
  calc
    (ιN g.left * ιH g.right) * ιH k * ((ιH g.right)⁻¹ * (ιN g.left)⁻¹) =
        ιN g.left * (ιH g.right * ιH k * (ιH g.right)⁻¹) * (ιN g.left)⁻¹ := by
      simp only [mul_assoc]
    _ = ιN g.left * ιH r * (ιN g.left)⁻¹ := by rw [middle]
    _ = ιH r := by rw [commute, mul_assoc, mul_inv_cancel, mul_one]

theorem semidirectNormalComplementCommutes (normal : (ιH).range.Normal) :
    semidirectCommuteFactors φ := by
  let : (ιN).range.Normal := semidirectBaseNormal φ
  let : (ιH).range.Normal := normal
  have commutes := InternalDirectProduct.normalFactorsCommuteByCommutator
    (ιN).range (ιH).range (semidirectInclusionsMeet φ)
  intro h n
  exact (commutes _ ⟨n,rfl⟩ _ ⟨h,rfl⟩).symm

theorem semidirectCommutesImpliesTrivial (commutes : semidirectCommuteFactors φ) :
    semidirectTrivialAction φ := by
  intro h n
  have eq := semidirectConjugationByComplement φ h n
  rw [(commutes h n).eq, mul_assoc, mul_inv_cancel, mul_one] at eq
  exact (congrArg left eq).symm

theorem semidirectNormalImpliesTrivialByCommute (normal : (ιH).range.Normal) :
    semidirectTrivialAction φ :=
  semidirectCommutesImpliesTrivial φ (semidirectNormalComplementCommutes φ normal)

/-- Proof B uses the first coordinate of the conjugate of (1,h). -/
theorem semidirectConjugateComplementIffFixed (n : N) (h : H) :
    (ιN n * ιH h * (ιN n)⁻¹) ∈ (ιH).range ↔ φ h n = n := by
  rw [semidirectMemComplement, semidirectFactorCoordinates, ← map_inv]
  change n * φ h n⁻¹ = 1 ↔ φ h n = n
  rw [map_inv, mul_inv_eq_one]
  exact eq_comm

theorem semidirectNormalImpliesTrivialByConjugation (normal : (ιH).range.Normal) :
    semidirectTrivialAction φ :=
  fun h n => (semidirectConjugateComplementIffFixed φ n h).mp
    (normal.conj_mem _ ⟨h,rfl⟩ (ιN n))

def semidirectPairwiseCommutes (A : Type*) [Group A] : Prop := ∀ x y : A, x*y=y*x

theorem semidirectAbelianByDirectProduct :
    semidirectPairwiseCommutes S ↔ semidirectPairwiseCommutes N ∧ semidirectPairwiseCommutes H ∧
      semidirectTrivialAction φ := by
  constructor
  · intro commute
    refine ⟨?_, ?_, semidirectCommutesImpliesTrivial φ (fun h n => commute _ _ )⟩
    · intro n m
      apply (semidirectInclusionsInjective φ).1
      rw [map_mul, map_mul, commute]
    · intro h k
      apply (semidirectInclusionsInjective φ).2
      rw [map_mul, map_mul, commute]
  · rintro ⟨hn,hh,trivial⟩ x y
    let direct := semidirectAsDirectProduct φ trivial
    apply direct.injective
    rw [map_mul, map_mul]
    exact Prod.ext (hn _ _) (hh _ _)

theorem semidirectAbelianByCentre :
    semidirectPairwiseCommutes S ↔ semidirectPairwiseCommutes N ∧ semidirectPairwiseCommutes H ∧
      semidirectTrivialAction φ := by
  constructor
  · intro commute
    have each (x : S) := (semidirectCentreByTestingFactors φ x).mp
      (Subgroup.mem_center_iff.mpr (fun y => commute y x))
    have trivial : semidirectTrivialAction φ := fun h n => (each (ιN n)).2.1 h
    refine ⟨?_, ?_, trivial⟩
    · intro n m
      have conj := (each (ιN n)).2.2 m
      change φ 1 m = n⁻¹*m*n at conj
      have eq := congrArg (fun x : N => n*x) ((trivial 1 m).symm.trans conj)
      simpa only [mul_assoc, mul_inv_cancel_left] using eq
    · intro h k
      exact Subgroup.mem_center_iff.mp (each (ιH k)).1 h
  · rintro ⟨hn,hh,trivial⟩ x y
    have yc : y ∈ Subgroup.center S := (semidirectCentreByTestingFactors φ y).mpr
      ⟨Subgroup.mem_center_iff.mpr (fun k => hh k y.right), fun k => trivial k y.left, ?_⟩
    · exact Subgroup.mem_center_iff.mp yc x
    · intro m
      rw [trivial, hn y.left⁻¹ m, mul_assoc, inv_mul_cancel, mul_one]

end TrivialAction

end

section

section Universal

open SemidirectProduct

variable {N H K : Type*} [Group N] [Group H] [Group K] (φ : H →* MulAut N)

local notation "S" => N ⋊[φ] H
local notation "ιN" => (inl : N →* S)
local notation "ιH" => (inr : H →* S)

def semidirectCompatible (α : N →* K) (β : H →* K) : Prop :=
  ∀ h n, α (φ h n) = β h * α n * (β h)⁻¹

theorem semidirectRestrictionsCompatible (θ : S →* K) :
    semidirectCompatible φ (θ.comp ιN) (θ.comp ιH) := by
  intro h n
  have eq := congrArg θ (semidirectConjugationByComplement φ h n)
  simpa only [MonoidHom.comp_apply, map_mul, map_inv] using eq.symm

def semidirectMapFromFactors (α : N →* K) (β : H →* K)
    (compatible : semidirectCompatible φ α β) : S →* K where
  toFun x := α x.left * β x.right
  map_one' := by change α 1 * β 1 = 1; simp
  map_mul' x y := by
    change α (x.left * φ x.right y.left) * β (x.right * y.right) =
      (α x.left * β x.right) * (α y.left * β y.right)
    rw [map_mul, map_mul, compatible x.right y.left]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem semidirectRestrictionsRecover (α : N →* K) (β : H →* K)
    (compatible : semidirectCompatible φ α β) :
    (semidirectMapFromFactors φ α β compatible).comp ιN = α ∧
    (semidirectMapFromFactors φ α β compatible).comp ιH = β := by
  constructor
  · ext n
    change α n * β 1 = α n
    rw [map_one, mul_one]
  · ext h
    change α 1 * β h = β h
    rw [map_one, one_mul]

theorem semidirectMapDeterminedByFactors (θ η : S →* K)
    (base : θ.comp ιN = η.comp ιN) (complement : θ.comp ιH = η.comp ιH) :
    θ = η := by
  ext x
  have baseAt : θ (ιN x.left) = η (ιN x.left) := DFunLike.congr_fun base x.left
  have complementAt : θ (ιH x.right) = η (ιH x.right) := DFunLike.congr_fun complement x.right
  have factors : ιN x.left * ιH x.right = x := semidirectFactorCoordinates φ _ _
  rw [← factors, map_mul, map_mul, baseAt, complementAt]

theorem semidirectMapExistenceUniqueness (α : N →* K) (β : H →* K)
    (compatible : semidirectCompatible φ α β) :
    ∃! θ : S →* K, θ.comp ιN = α ∧ θ.comp ιH = β := by
  obtain ⟨eqN, eqH⟩ := semidirectRestrictionsRecover φ α β compatible
  exact ⟨semidirectMapFromFactors φ α β compatible, ⟨eqN, eqH⟩,
    fun θ eq => semidirectMapDeterminedByFactors φ θ _ (eq.1.trans eqN.symm) (eq.2.trans eqH.symm)⟩

end Universal

end

section

section NamedActions

abbrev SemiNamedC (n : ℕ) := Multiplicative (ZMod n)

def semiNamedGen (n : ℕ) : SemiNamedC n := Multiplicative.ofAdd 1

def semiNamedCyclicPowers {G : Type*} [Group G] (m : ℕ) [NeZero m]
    (u : G) (period : u^m = 1) : SemiNamedC m →* G where
  toFun x := u^x.toAdd.val
  map_one' := by change u^(0 : ZMod m).val = 1; rw [ZMod.val_zero,pow_zero]
  map_mul' x y := by
    change u^(x.toAdd+y.toAdd).val = u^x.toAdd.val * u^y.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (x.toAdd.val+y.toAdd.val) m,
      pow_add, pow_mul, period, one_pow, mul_one]

@[simp] theorem semiNamedCyclicPowers_apply {G : Type*} [Group G] (m : ℕ) [NeZero m]
    (u : G) (period : u^m = 1) (x : SemiNamedC m) :
    semiNamedCyclicPowers m u period x = u^x.toAdd.val := rfl

private def semiNamedUnitAut (R : Type*) [Ring R] (u : Rˣ) : MulAut (Multiplicative R) :=
  ({ toFun := fun x => (u : R) * x
     invFun := fun x => (↑u⁻¹ : R) * x
     left_inv := fun x => by
       change (↑u⁻¹ : R) * ((u : R) * x) = x
       rw [← mul_assoc,Units.inv_mul,one_mul]
     right_inv := fun x => by
       change (u : R) * ((↑u⁻¹ : R) * x) = x
       rw [← mul_assoc,Units.mul_inv,one_mul]
     map_add' := fun x y => mul_add (u : R) x y } : R ≃+ R).toMultiplicative

def semiNamedScalarAction (R : Type*) [Ring R] : Rˣ →* MulAut (Multiplicative R) where
  toFun := semiNamedUnitAut R
  map_one' := MulEquiv.ext fun x => Multiplicative.toAdd.injective (one_mul x.toAdd)
  map_mul' u v := MulEquiv.ext fun x => Multiplicative.toAdd.injective (mul_assoc (u : R) (v : R) x.toAdd)

@[simp] theorem semiNamedScalarAction_apply (R : Type*) [Ring R] (u : Rˣ)
    (x : Multiplicative R) : (semiNamedScalarAction R u x).toAdd = (u : R) * x.toAdd := rfl

def semiNamedNegation (R : Type*) [Ring R] (m : ℕ) [NeZero m] (even : (-1 : Rˣ)^m = 1) :
    SemiNamedC m →* MulAut (Multiplicative R) :=
  (semiNamedScalarAction R).comp (semiNamedCyclicPowers m (-1 : Rˣ) even)

def semiNamedReflection (R : Type*) [Ring R] : SemiNamedC 2 →* MulAut (Multiplicative R) :=
  semiNamedNegation R 2 (by simp)

theorem semiNamedNegation_apply (R : Type*) [Ring R] (m : ℕ) [NeZero m]
    (even : (-1 : Rˣ)^m = 1) (j : SemiNamedC m) (x : Multiplicative R) :
    (semiNamedNegation R m even j x).toAdd = (-1 : R)^j.toAdd.val * x.toAdd := by
  change (semiNamedScalarAction R ((-1 : Rˣ)^j.toAdd.val) x).toAdd = _
  rw [semiNamedScalarAction_apply,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]

abbrev SemiNamedDihedral (R : Type*) [Ring R] :=
  Multiplicative R ⋊[semiNamedReflection R] SemiNamedC 2

def semiNamedDihedralPair (R : Type*) [Ring R] (x : R) (j : ZMod 2) : SemiNamedDihedral R :=
  ⟨Multiplicative.ofAdd x,Multiplicative.ofAdd j⟩

@[simp] theorem semiNamedDihedralMul (R : Type*) [Ring R] (x y : R) (j k : ZMod 2) :
    semiNamedDihedralPair R x j * semiNamedDihedralPair R y k =
      semiNamedDihedralPair R (x + (-1 : R)^j.val*y) (j+k) := by
  refine SemidirectProduct.ext ?_ rfl
  exact Multiplicative.toAdd.injective (congrArg (x+·) (semiNamedNegation_apply R 2 _ _ _))

private def semiNamedTwoUnitSeven : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
private def semiNamedTwoUnitFive : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)

def semiNamedOrderTwentyOneAction : SemiNamedC 3 →* MulAut (SemiNamedC 7) :=
  (semiNamedScalarAction (ZMod 7)).comp (semiNamedCyclicPowers 3 semiNamedTwoUnitSeven (by decide))

def semiNamedOrderTwentyUnitPowers : SemiNamedC 4 →* (ZMod 5)ˣ :=
  semiNamedCyclicPowers 4 semiNamedTwoUnitFive (by decide)

def semiNamedOrderTwentyAction : SemiNamedC 4 →* MulAut (SemiNamedC 5) :=
  (semiNamedScalarAction (ZMod 5)).comp semiNamedOrderTwentyUnitPowers

end NamedActions

end

section

section NamedAffine

abbrev SemiNamedAffine (R : Type*) [Ring R] :=
  Multiplicative R ⋊[semiNamedScalarAction R] Rˣ

def semiNamedAffinePair (R : Type*) [Ring R] (b : R) (a : Rˣ) : SemiNamedAffine R :=
  ⟨Multiplicative.ofAdd b,a⟩

def semiNamedAffinePerm (R : Type*) [Ring R] (b : R) (a : Rˣ) : Equiv.Perm R where
  toFun x := (a : R)*x+b
  invFun x := (↑a⁻¹ : R)*(x-b)
  left_inv x := by
    change (↑a⁻¹ : R)*((a : R)*x+b-b)=x
    rw [add_sub_cancel_right,← mul_assoc,Units.inv_mul,one_mul]
  right_inv x := by
    change (a : R)*((↑a⁻¹ : R)*(x-b))+b=x
    rw [← mul_assoc,Units.mul_inv,one_mul,sub_add_cancel]

@[simp] theorem semiNamedAffinePerm_apply (R : Type*) [Ring R] (b : R) (a : Rˣ) (x : R) :
    semiNamedAffinePerm R b a x = (a : R)*x+b := rfl

@[simp] theorem semiNamedAffinePair_mul (R : Type*) [Ring R] (b d : R) (a c : Rˣ) :
    semiNamedAffinePair R b a * semiNamedAffinePair R d c =
      semiNamedAffinePair R (b+(a : R)*d) (a*c) := rfl

def semiNamedToAffinePerm (R : Type*) [Ring R] : SemiNamedAffine R →* Equiv.Perm R where
  toFun p := semiNamedAffinePerm R p.left.toAdd p.right
  map_one' := by ext x; change (1 : R)*x+0=x; rw [one_mul,add_zero]
  map_mul' p q := by
    ext x
    change ((p.right : R)*(q.right : R))*x + (p.left.toAdd+(p.right : R)*q.left.toAdd) =
      (p.right : R)*((q.right : R)*x+q.left.toAdd)+p.left.toAdd
    simp only [mul_add,mul_assoc]
    abel

theorem semiNamedToAffinePerm_injective (R : Type*) [Ring R] :
    Function.Injective (semiNamedToAffinePerm R) := by
  intro p q eq
  have offset := congrArg (fun f : Equiv.Perm R => f 0) eq
  change (p.right : R)*0+p.left.toAdd = (q.right : R)*0+q.left.toAdd at offset
  simp only [mul_zero,zero_add] at offset
  have slope := congrArg (fun f : Equiv.Perm R => f 1) eq
  change (p.right : R)*1+p.left.toAdd = (q.right : R)*1+q.left.toAdd at slope
  simp only [mul_one,offset] at slope
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective offset)
    (Units.ext (add_right_cancel slope))

abbrev SemiNamedAffineMaps (R : Type*) [Ring R] := (semiNamedToAffinePerm R).range

noncomputable def semiNamedAffineGroupByComposition (R : Type*) [Ring R] :
    SemiNamedAffine R ≃* SemiNamedAffineMaps R :=
  MonoidHom.ofInjective (semiNamedToAffinePerm_injective R)

theorem semiNamedFiveAffineCard : Nat.card (SemiNamedAffineMaps (ZMod 5))=20 := by
  rw [← Nat.card_congr (semiNamedAffineGroupByComposition (ZMod 5)).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  decide

private def semiNamedThreeUnitFive : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by decide)

theorem semiNamedFiveAffineSampleProducts :
    semiNamedAffinePair (ZMod 5) 1 semiNamedTwoUnitFive *
      semiNamedAffinePair (ZMod 5) 4 semiNamedThreeUnitFive = semiNamedAffinePair (ZMod 5) 4 1 ∧
    semiNamedAffinePair (ZMod 5) 4 semiNamedThreeUnitFive *
      semiNamedAffinePair (ZMod 5) 1 semiNamedTwoUnitFive = semiNamedAffinePair (ZMod 5) 2 1 := by
  simp only [semiNamedAffinePair_mul]
  exact ⟨SemidirectProduct.ext (by decide) (by decide),SemidirectProduct.ext (by decide) (by decide)⟩

theorem semiNamedFourUnitPowers :
    (↑((semiNamedTwoUnitFive)^0) : ZMod 5)=1 ∧
    (↑((semiNamedTwoUnitFive)^1) : ZMod 5)=2 ∧
    (↑((semiNamedTwoUnitFive)^2) : ZMod 5)=4 ∧
    (↑((semiNamedTwoUnitFive)^3) : ZMod 5)=3 ∧
    Function.Bijective semiNamedOrderTwentyUnitPowers := by
  have latter : Function.Bijective semiNamedOrderTwentyUnitPowers :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide,by decide⟩
  exact ⟨by decide,by decide,by decide,by decide,latter⟩

noncomputable def semiNamedTwentyAffineIso :
    (SemiNamedC 5 ⋊[semiNamedOrderTwentyAction] SemiNamedC 4) ≃* SemiNamedAffineMaps (ZMod 5) := by
  let e := MulEquiv.ofBijective semiNamedOrderTwentyUnitPowers semiNamedFourUnitPowers.2.2.2.2
  exact (SemidirectProduct.congr (MulEquiv.refl _) e (fun _ => rfl)).trans
    (semiNamedAffineGroupByComposition (ZMod 5))

theorem semiNamedTwentyAffineIso_apply
    (p : SemiNamedC 5 ⋊[semiNamedOrderTwentyAction] SemiNamedC 4) (x : ZMod 5) :
    (↑(semiNamedTwentyAffineIso p) : Equiv.Perm (ZMod 5)) x =
      (2 : ZMod 5)^p.right.toAdd.val*x+p.left.toAdd := by
  change (↑(semiNamedTwoUnitFive^p.right.toAdd.val) : ZMod 5)*x+p.left.toAdd = _
  rw [Units.val_pow_eq_pow_val]
  rfl

end NamedAffine

end

section

section NamedDihedral

open Arche.Lessons.Homomorphisms.Automorphisms

def semiNamedTriangleR : AutomorphismsS3 := automorphismsS3cycle

def semiNamedTriangleS : AutomorphismsS3 := automorphismsS3t23

private def semiNamedTriangleRotationWord : SemiNamedC 3 →* AutomorphismsS3 :=
  semiNamedCyclicPowers 3 semiNamedTriangleR (by decide)

private def semiNamedTriangleReflectionWord : SemiNamedC 2 →* AutomorphismsS3 :=
  semiNamedCyclicPowers 2 semiNamedTriangleS (by decide)

theorem semiNamedTriangleConjugation :
    semiNamedTriangleS * semiNamedTriangleR * semiNamedTriangleS⁻¹ = semiNamedTriangleR⁻¹ := by
  decide

private theorem semiNamedTriangleMovePowers (k : ℕ) :
    semiNamedTriangleS * semiNamedTriangleR^k * semiNamedTriangleS⁻¹ =
      (semiNamedTriangleR⁻¹)^k := by
  calc
    _ = (semiNamedTriangleS * semiNamedTriangleR * semiNamedTriangleS⁻¹)^k := by
      simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj semiNamedTriangleS) semiNamedTriangleR k)
    _ = _ := by rw [semiNamedTriangleConjugation]

private theorem semiNamedTriangleCompatibility (j : SemiNamedC 2) :
    semiNamedTriangleRotationWord.comp (semiNamedReflection (ZMod 3) j).toMonoidHom =
      (MulAut.conj (semiNamedTriangleReflectionWord j)).toMonoidHom.comp semiNamedTriangleRotationWord := by
  apply MonoidHom.ext
  intro k
  have jCases : j.toAdd=0 ∨ j.toAdd=1 :=
    (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) j.toAdd
  rcases jCases with zero|one
  · have jOne : j=1 := Multiplicative.toAdd.injective zero
    subst j
    simp
  · have jOne : j=semiNamedGen 2 := Multiplicative.toAdd.injective one
    subst j
    have jEval : semiNamedTriangleReflectionWord (semiNamedGen 2)=semiNamedTriangleS := by decide
    rw [jEval]
    change semiNamedTriangleR^((semiNamedReflection (ZMod 3) (semiNamedGen 2) k).toAdd.val) =
      semiNamedTriangleS * semiNamedTriangleR^k.toAdd.val * semiNamedTriangleS⁻¹
    rw [semiNamedTriangleMovePowers]
    rw [(by decide : ∀ t : SemiNamedC 3,
      (semiNamedReflection (ZMod 3) (semiNamedGen 2) t).toAdd = -t.toAdd) k]
    exact (by decide : ∀ t : ZMod 3, semiNamedTriangleR^((-t).val) = (semiNamedTriangleR⁻¹)^t.val) k.toAdd

def semiNamedTriangleWordHom : SemiNamedDihedral (ZMod 3) →* AutomorphismsS3 :=
  SemidirectProduct.lift semiNamedTriangleRotationWord semiNamedTriangleReflectionWord
    semiNamedTriangleCompatibility

theorem semiNamedTriangleNormalForm (i : ZMod 3) (j : ZMod 2) :
    semiNamedTriangleWordHom (semiNamedDihedralPair (ZMod 3) i j) =
      semiNamedTriangleR^i.val * semiNamedTriangleS^j.val := rfl

private instance semiNamedSemidirectFintype (N H : Type*) [Group N] [Group H]
    [Fintype N] [Fintype H] (φ : H →* MulAut N) : Fintype (N ⋊[φ] H) :=
  Fintype.ofEquiv (N × H) SemidirectProduct.equivProd.symm

private instance semiNamedSemidirectDecEq (N H : Type*) [Group N] [Group H]
    [DecidableEq N] [DecidableEq H] (φ : H →* MulAut N) : DecidableEq (N ⋊[φ] H) :=
  SemidirectProduct.equivProd.injective.decidableEq

private theorem semiNamedTriangleWord_injective : Function.Injective semiNamedTriangleWordHom := by
  have injective : Function.Injective (fun ij : ZMod 3 × ZMod 2 =>
      semiNamedTriangleR^ij.1.val * semiNamedTriangleS^ij.2.val) := by decide
  intro p q eq
  apply SemidirectProduct.equivProd.injective
  exact injective eq

noncomputable def semiNamedTriangleIso : SemiNamedDihedral (ZMod 3) ≃* AutomorphismsS3 :=
  MulEquiv.ofBijective semiNamedTriangleWordHom ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨semiNamedTriangleWord_injective,by decide⟩)

theorem semiNamedTriangleProducts :
    semiNamedDihedralPair (ZMod 3) 1 1 * semiNamedDihedralPair (ZMod 3) 2 1 =
        semiNamedDihedralPair (ZMod 3) 2 0 ∧
    semiNamedDihedralPair (ZMod 3) 1 0 * semiNamedDihedralPair (ZMod 3) 0 1 =
        semiNamedDihedralPair (ZMod 3) 1 1 ∧
    semiNamedDihedralPair (ZMod 3) 0 1 * semiNamedDihedralPair (ZMod 3) 1 0 =
        semiNamedDihedralPair (ZMod 3) 2 1 := by
  simp only [semiNamedDihedralMul]
  exact ⟨by decide,by decide,by decide⟩

private def semiNamedSign (R : Type*) [Ring R] : SemiNamedC 2 →* Rˣ :=
  semiNamedCyclicPowers 2 (-1 : Rˣ) (by simp)

def semiNamedSignedToAffine (R : Type*) [Ring R] : SemiNamedDihedral R →* SemiNamedAffine R :=
  SemidirectProduct.map (MonoidHom.id _) (semiNamedSign R) (by intro j; rfl)

def semiNamedSignedToPerm (R : Type*) [Ring R] : SemiNamedDihedral R →* Equiv.Perm R :=
  (semiNamedToAffinePerm R).comp (semiNamedSignedToAffine R)

@[simp] theorem semiNamedSignedToPerm_apply (R : Type*) [Ring R] (i : R) (j : ZMod 2) (x : R) :
    semiNamedSignedToPerm R (semiNamedDihedralPair R i j) x = (-1 : R)^j.val*x+i := by
  change (↑((-1 : Rˣ)^j.val) : R)*x+i = _
  rw [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]

def semiNamedPolygonRotation (R : Type*) [Ring R] : Equiv.Perm R := semiNamedAffinePerm R 1 1

def semiNamedPolygonReflection (R : Type*) [Ring R] : Equiv.Perm R := semiNamedAffinePerm R 0 (-1)

theorem semiNamedPolygonConjugation (R : Type*) [Ring R] :
    semiNamedPolygonReflection R * semiNamedPolygonRotation R * (semiNamedPolygonReflection R)⁻¹ =
      (semiNamedPolygonRotation R)⁻¹ := by
  ext x
  change (-1 : R)*(1*((-1 : R)*(x-0))+1)+0 = (1 : R)*(x-1)
  simp only [sub_zero,add_zero,one_mul,neg_mul]
  abel

theorem semiNamedSignedToPerm_injective (R : Type*) [Ring R] (distinct : (1 : R) ≠ -1) :
    Function.Injective (semiNamedSignedToPerm R) := by
  intro p q eq
  have offset := congrArg (fun f : Equiv.Perm R => f 0) eq
  have slope := congrArg (fun f : Equiv.Perm R => f 1) eq
  obtain ⟨p,j⟩ := p
  obtain ⟨q,k⟩ := q
  change semiNamedSignedToPerm R (semiNamedDihedralPair R p.toAdd j.toAdd) 0 =
    semiNamedSignedToPerm R (semiNamedDihedralPair R q.toAdd k.toAdd) 0 at offset
  change semiNamedSignedToPerm R (semiNamedDihedralPair R p.toAdd j.toAdd) 1 =
    semiNamedSignedToPerm R (semiNamedDihedralPair R q.toAdd k.toAdd) 1 at slope
  simp only [semiNamedSignedToPerm_apply,mul_zero,zero_add] at offset
  simp only [semiNamedSignedToPerm_apply,mul_one,offset] at slope
  have signEq := add_right_cancel slope
  have sign_injective : Function.Injective (fun b : ZMod 2 => (-1:R)^b.val) := by
    intro a b same
    have options (v : ZMod 2) : v=0 ∨ v=1 := (by decide : ∀ v : ZMod 2, v=0 ∨ v=1) v
    have valOne : (1 : ZMod 2).val=1 := by decide
    rcases options a with rfl|rfl <;> rcases options b with rfl|rfl
    · rfl
    · exact (distinct (by simpa [valOne] using same)).elim
    · exact (distinct (by simpa [valOne] using same.symm)).elim
    · rfl
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective offset)
    (Multiplicative.toAdd.injective (sign_injective signEq))

abbrev SemiNamedSignedAffineMaps (R : Type*) [Ring R] := (semiNamedSignedToPerm R).range

noncomputable def semiNamedDihedralIsoSignedAffine (R : Type*) [Ring R] (distinct : (1 : R) ≠ -1) :
    SemiNamedDihedral R ≃* SemiNamedSignedAffineMaps R :=
  MonoidHom.ofInjective (semiNamedSignedToPerm_injective R distinct)

noncomputable def semiNamedInfiniteDihedralIso : SemiNamedDihedral ℤ ≃* SemiNamedSignedAffineMaps ℤ :=
  semiNamedDihedralIsoSignedAffine ℤ (by decide)

private theorem semiNamedPolygonSignsDistinct {n : ℕ} (size : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro eq
  have h : (2 : ZMod n)=0 := by
    calc (2 : ZMod n) = 1+1 := by ring
    _ = 1+(-1) := congrArg (1+·) eq
    _ = 0 := add_neg_cancel 1
  have div : n∣2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
  have := Nat.le_of_dvd (by decide : 0<2) div
  omega

noncomputable def semiNamedPolygonIso (n : ℕ) (size : 3 ≤ n) :
    SemiNamedDihedral (ZMod n) ≃* SemiNamedSignedAffineMaps (ZMod n) :=
  semiNamedDihedralIsoSignedAffine _ (semiNamedPolygonSignsDistinct size)

theorem semiNamedPolygonCard (n : ℕ) (size : 3 ≤ n) :
    Nat.card (SemiNamedSignedAffineMaps (ZMod n))=2*n := by
  let : NeZero n := ⟨by omega⟩
  rw [← Nat.card_congr (semiNamedPolygonIso n size).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_multiplicative,Fintype.card_multiplicative,ZMod.card,ZMod.card,mul_comm]

private theorem semiNamedReflectionOne : semiNamedReflection (ZMod 1)=1 := by
  ext g x
  exact Subsingleton.elim _ _

private theorem semiNamedReflectionTwo : semiNamedReflection (ZMod 2)=1 := by
  ext g x
  exact (by decide : ∀ j : SemiNamedC 2, ∀ y : SemiNamedC 2, semiNamedReflection (ZMod 2) j y=y) g x

def semiNamedDihedralOne : SemiNamedDihedral (ZMod 1) ≃* SemiNamedC 1 × SemiNamedC 2 := by
  change (SemiNamedC 1 ⋊[semiNamedReflection (ZMod 1)] SemiNamedC 2) ≃* _
  rw [semiNamedReflectionOne]
  exact SemidirectProduct.mulEquivProd

def semiNamedDihedralTwo : SemiNamedDihedral (ZMod 2) ≃* SemiNamedC 2 × SemiNamedC 2 := by
  change (SemiNamedC 2 ⋊[semiNamedReflection (ZMod 2)] SemiNamedC 2) ≃* _
  rw [semiNamedReflectionTwo]
  exact SemidirectProduct.mulEquivProd

private def semiNamedNormalWordByParity (n : ℕ) (i : ZMod n) (j : ZMod 2) : DihedralGroup n :=
  if j=0 then DihedralGroup.r i else DihedralGroup.sr (-i)

/-- The two normal forms are indexed by the rotation exponent and reflection parity. -/
def semiNamedMathlibDihedralIso (n : ℕ) : SemiNamedDihedral (ZMod n) ≃* DihedralGroup n where
  toFun p := semiNamedNormalWordByParity n p.left.toAdd p.right.toAdd
  invFun
    | .r i => semiNamedDihedralPair (ZMod n) i 0
    | .sr i => semiNamedDihedralPair (ZMod n) (-i) 1
  left_inv p := by
    obtain ⟨i,j⟩ := p
    have choices : j.toAdd=0 ∨ j.toAdd=1 := (by decide : ∀ k : ZMod 2, k=0 ∨ k=1) j.toAdd
    change (match semiNamedNormalWordByParity n i.toAdd j.toAdd with
      | .r k => semiNamedDihedralPair (ZMod n) k 0
      | .sr k => semiNamedDihedralPair (ZMod n) (-k) 1) = ⟨i,j⟩
    rcases choices with eq|eq
    · simp only [eq,semiNamedNormalWordByParity]
      exact SemidirectProduct.ext rfl (Multiplicative.toAdd.injective eq.symm)
    · have h : (1 : ZMod 2) ≠ 0 := by decide
      simp only [eq,semiNamedNormalWordByParity,ite_eq_right h,neg_neg]
      exact SemidirectProduct.ext rfl (Multiplicative.toAdd.injective eq.symm)
  right_inv q := by
    rcases q with i|i
    · simp [semiNamedNormalWordByParity,semiNamedDihedralPair]
    · have h : (1 : ZMod 2) ≠ 0 := by decide
      simp [h,semiNamedNormalWordByParity,semiNamedDihedralPair]
  map_mul' p q := by
    obtain ⟨i,j⟩ := p
    obtain ⟨k,l⟩ := q
    have choices (a : ZMod 2) : a=0 ∨ a=1 := (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a
    change semiNamedNormalWordByParity n
      (semiNamedDihedralPair (ZMod n) i.toAdd j.toAdd *
        semiNamedDihedralPair (ZMod n) k.toAdd l.toAdd).left.toAdd
      (semiNamedDihedralPair (ZMod n) i.toAdd j.toAdd *
        semiNamedDihedralPair (ZMod n) k.toAdd l.toAdd).right.toAdd =
      semiNamedNormalWordByParity n i.toAdd j.toAdd * semiNamedNormalWordByParity n k.toAdd l.toAdd
    rw [semiNamedDihedralMul]
    change semiNamedNormalWordByParity n (i.toAdd + (-1 : ZMod n)^j.toAdd.val*k.toAdd)
      (j.toAdd+l.toAdd) = semiNamedNormalWordByParity n i.toAdd j.toAdd *
        semiNamedNormalWordByParity n k.toAdd l.toAdd
    have h : (1 : ZMod 2) ≠ 0 := by decide
    have valOne : (1 : ZMod 2).val=1 := by decide
    have plus : (1 : ZMod 2)+1=0 := by decide
    rcases choices j.toAdd with hj|hj <;> rcases choices l.toAdd with hl|hl <;>
      simp [hj,hl,semiNamedNormalWordByParity,h,valOne,plus]
    all_goals ring

/-- Identify the concrete regular-polygon permutation group with the usual `Dₙ`. -/
noncomputable def semiNamedStandardDihedralAsPolygon (n : ℕ) (size : 3≤n) :
    DihedralGroup n ≃* SemiNamedSignedAffineMaps (ZMod n) :=
  (semiNamedMathlibDihedralIso n).symm.trans (semiNamedPolygonIso n size)

end NamedDihedral

end

section

section NamedFiniteExamples

abbrev SemiNamedTwentyOne := SemiNamedC 7 ⋊[semiNamedOrderTwentyOneAction] SemiNamedC 3

def semiNamedTwentyOnePair (x : ZMod 7) (j : ZMod 3) : SemiNamedTwentyOne :=
  ⟨Multiplicative.ofAdd x,Multiplicative.ofAdd j⟩

@[simp] theorem semiNamedTwentyOnePair_mul (x y : ZMod 7) (j k : ZMod 3) :
    semiNamedTwentyOnePair x j * semiNamedTwentyOnePair y k =
      semiNamedTwentyOnePair (x+2^j.val*y) (j+k) := by
  refine SemidirectProduct.ext ?_ rfl
  apply Multiplicative.toAdd.injective
  change x + (↑(semiNamedTwoUnitSeven^j.val) : ZMod 7)*y = _
  rw [Units.val_pow_eq_pow_val]
  rfl

theorem semiNamedTwentyOneMultiplierOrder : orderOf semiNamedTwoUnitSeven=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem semiNamedTwentyOneCard : Nat.card SemiNamedTwentyOne=21 :=
  Nat.card_eq_fintype_card.trans (by decide)

theorem semiNamedTwentyOneSamples :
    semiNamedTwentyOnePair 1 1 * semiNamedTwentyOnePair 1 0 = semiNamedTwentyOnePair 3 1 ∧
    semiNamedTwentyOnePair 1 0 * semiNamedTwentyOnePair 1 1 = semiNamedTwentyOnePair 2 1 ∧
    semiNamedTwentyOnePair 4 2 * semiNamedTwentyOnePair 3 2 = semiNamedTwentyOnePair 2 1 := by
  simp only [semiNamedTwentyOnePair_mul]
  exact ⟨by decide,by decide,by decide⟩

theorem semiNamedTwentyOneOrders :
    orderOf (semiNamedTwentyOnePair 1 1)=3 ∧ orderOf (semiNamedTwentyOnePair 1 0)=7 := by
  have cube : (semiNamedTwentyOnePair 1 1)^3=semiNamedTwentyOnePair (1 + 2 + 4) (1+1+1) := by
    rw [pow_succ,pow_two,semiNamedTwentyOnePair_mul,semiNamedTwentyOnePair_mul]
    decide
  have first : orderOf (semiNamedTwentyOnePair 1 1)=3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (cube.trans (by decide)) (by decide)
  have second : orderOf (semiNamedTwentyOnePair 1 0)=7 := by
    have onAxis : semiNamedTwentyOnePair 1 0=SemidirectProduct.inl (semiNamedGen 7) := rfl
    rw [onAxis,orderOf_injective _ SemidirectProduct.inl_injective]
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  exact ⟨first,second⟩

abbrev SemiNamedA4 := alternatingGroup (Fin 4)

private def semiNamedA4U : SemiNamedA4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def semiNamedA4V : SemiNamedA4 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def semiNamedA4W : SemiNamedA4 :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def semiNamedA4C : SemiNamedA4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def semiNamedA4KleinFinset : Finset SemiNamedA4 := {1,semiNamedA4U,semiNamedA4V,semiNamedA4W}

def semiNamedA4Klein : Subgroup SemiNamedA4 where
  carrier := ↑semiNamedA4KleinFinset
  one_mem' := by decide
  mul_mem' {a b} := (by decide : ∀ a b : SemiNamedA4,
    a ∈ semiNamedA4KleinFinset → b ∈ semiNamedA4KleinFinset → a*b ∈ semiNamedA4KleinFinset) a b
  inv_mem' {a} := (by decide : ∀ a : SemiNamedA4,
    a ∈ semiNamedA4KleinFinset → a⁻¹ ∈ semiNamedA4KleinFinset) a

private instance semiNamedA4KleinDecPred : DecidablePred (· ∈ semiNamedA4Klein) :=
  fun a => inferInstanceAs (Decidable (a ∈ semiNamedA4KleinFinset))

private theorem semiNamedA4KleinCard : Fintype.card semiNamedA4Klein=4 := by decide

theorem semiNamedA4DoubleTranspositionCycle :
    semiNamedA4C * semiNamedA4U * semiNamedA4C⁻¹ = semiNamedA4W ∧
    semiNamedA4C * semiNamedA4W * semiNamedA4C⁻¹ = semiNamedA4V ∧
    semiNamedA4C * semiNamedA4V * semiNamedA4C⁻¹ = semiNamedA4U := by decide

private theorem semiNamedA4CMapsKlein (x : SemiNamedA4) (hx : x ∈ semiNamedA4KleinFinset) :
    semiNamedA4C*x*semiNamedA4C⁻¹ ∈ semiNamedA4KleinFinset := by
  simp only [semiNamedA4KleinFinset,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
  rcases hx with rfl|rfl|rfl|rfl
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr (Or.inr semiNamedA4DoubleTranspositionCycle.1))
  · exact Or.inr (Or.inl semiNamedA4DoubleTranspositionCycle.2.2)
  · exact Or.inr (Or.inr (Or.inl semiNamedA4DoubleTranspositionCycle.2.1))

private theorem semiNamedA4CMapsKleinIff (x : SemiNamedA4) :
    x ∈ semiNamedA4KleinFinset ↔ semiNamedA4C*x*semiNamedA4C⁻¹ ∈ semiNamedA4KleinFinset := by
  refine ⟨semiNamedA4CMapsKlein x,fun h => ?_⟩
  have twice := semiNamedA4CMapsKlein _ (semiNamedA4CMapsKlein _ h)
  have three : semiNamedA4C*(semiNamedA4C*(semiNamedA4C*x*semiNamedA4C⁻¹)*semiNamedA4C⁻¹)*semiNamedA4C⁻¹=x := by
    calc
      _ = semiNamedA4C^3*x*(semiNamedA4C^3)⁻¹ := by
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = x := by rw [show semiNamedA4C^3=1 from by decide,inv_one,one_mul,mul_one]
  rwa [three] at twice

def semiNamedA4CycleWord : SemiNamedC 3 →* SemiNamedA4 :=
  semiNamedCyclicPowers 3 semiNamedA4C (by decide)

private theorem semiNamedA4CycleNormalizes :
    semiNamedA4CycleWord.range ≤ Subgroup.normalizer semiNamedA4Klein := by
  rintro _ ⟨j,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  have cases : semiNamedA4CycleWord j = 1 ∨ semiNamedA4CycleWord j=semiNamedA4C ∨
      semiNamedA4CycleWord j=semiNamedA4C^2 :=
    (by decide : ∀ j : SemiNamedC 3, semiNamedA4CycleWord j=1 ∨
      semiNamedA4CycleWord j=semiNamedA4C ∨ semiNamedA4CycleWord j=semiNamedA4C^2) j
  change x ∈ semiNamedA4KleinFinset ↔
    semiNamedA4CycleWord j*x*(semiNamedA4CycleWord j)⁻¹ ∈ semiNamedA4KleinFinset
  rcases cases with eq|eq|eq <;> rw [eq]
  · simp
  · exact semiNamedA4CMapsKleinIff x
  · have twice (x : SemiNamedA4) :
        semiNamedA4C^2*x*(semiNamedA4C^2)⁻¹ =
          semiNamedA4C*(semiNamedA4C*x*semiNamedA4C⁻¹)*semiNamedA4C⁻¹ := by
      rw [pow_two]
      group
    rw [twice]
    exact (semiNamedA4CMapsKleinIff x).trans (semiNamedA4CMapsKleinIff _)

def semiNamedA4Twist : SemiNamedC 3 →* MulAut semiNamedA4Klein :=
  semiNamedA4Klein.normalizerMonoidHom.comp
    ((Subgroup.inclusion semiNamedA4CycleNormalizes).comp semiNamedA4CycleWord.rangeRestrict)

abbrev SemiNamedKleinByC3 := semiNamedA4Klein ⋊[semiNamedA4Twist] SemiNamedC 3

def semiNamedA4WordHom : SemiNamedKleinByC3 →* SemiNamedA4 :=
  SemidirectProduct.lift semiNamedA4Klein.subtype semiNamedA4CycleWord (fun _ => by ext; rfl)

theorem semiNamedA4WordHom_apply (x : semiNamedA4Klein) (j : SemiNamedC 3) :
    semiNamedA4WordHom ⟨x,j⟩ = (x : SemiNamedA4)*semiNamedA4C^j.toAdd.val := rfl

private theorem semiNamedA4Word_injective : Function.Injective semiNamedA4WordHom := by
  apply (injective_iff_map_eq_one semiNamedA4WordHom).mpr
  rintro ⟨x,j⟩ h
  have inV : semiNamedA4CycleWord j ∈ semiNamedA4Klein := by
    have eq : (x : SemiNamedA4) * semiNamedA4CycleWord j=1 := h
    rw [(mul_eq_one_iff_inv_eq.mp eq).symm]
    exact semiNamedA4Klein.inv_mem x.property
  have jOne : j=1 := (by decide : ∀ t : SemiNamedC 3,
      semiNamedA4CycleWord t ∈ semiNamedA4Klein → t=1) j inV
  subst j
  have eq : (x : SemiNamedA4)*semiNamedA4CycleWord (1 : SemiNamedC 3)=1 := h
  rw [map_one,mul_one] at eq
  exact SemidirectProduct.ext (Subtype.ext eq) rfl

noncomputable def semiNamedA4Iso : SemiNamedKleinByC3 ≃* SemiNamedA4 :=
  MulEquiv.ofBijective semiNamedA4WordHom ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨semiNamedA4Word_injective,by decide⟩)

end NamedFiniteExamples

end

section

section NamedActionCounts

open Arche.Lessons.Homomorphisms.AutOfCyclic

theorem semiNamedCoprimeImageTrivial {H K : Type*} [Group H] [Group K] [Finite H] [Finite K]
    (coprime : (Nat.card H).Coprime (Nat.card K)) (f : H →* K) : f=1 := by
  have hd : Nat.card f.range ∣ Nat.card H := Subgroup.card_range_dvd f
  have kd : Nat.card f.range ∣ Nat.card K := f.range.card_subgroup_dvd_card
  have image : Nat.card f.range=1 := Nat.dvd_one.mp (coprime.gcd_eq_one ▸ Nat.dvd_gcd hd kd)
  have : Subsingleton f.range := (Nat.card_eq_one_iff_unique.mp image).1
  exact MonoidHom.ext fun x => congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 1)

private theorem semiNamedAutomorphismCount {n k : ℕ} (size : Nat.card (ZMod n)ˣ=k) :
    Nat.card (MulAut (SemiNamedC n))=k :=
  (Nat.card_congr (openingAutOfCyclicByMultipliers n).symm.toEquiv).trans size

private theorem semiNamedAutoC3 : Nat.card (MulAut (SemiNamedC 3))=2 :=
  semiNamedAutomorphismCount (Nat.card_eq_fintype_card.trans (by decide))
private theorem semiNamedAutoC5 : Nat.card (MulAut (SemiNamedC 5))=4 :=
  semiNamedAutomorphismCount (Nat.card_eq_fintype_card.trans (by decide))
private theorem semiNamedAutoC7 : Nat.card (MulAut (SemiNamedC 7))=6 :=
  semiNamedAutomorphismCount (Nat.card_eq_fintype_card.trans (by decide))

private instance semiNamedFiniteAut (n : ℕ) [NeZero n] : Finite (MulAut (SemiNamedC n)) :=
  Finite.of_equiv _ (openingAutOfCyclicByMultipliers n).toEquiv

theorem semiNamedThreeCoprimeActions :
    (∀ f : SemiNamedC 3 →* MulAut (SemiNamedC 5), f=1) ∧
    (∀ f : SemiNamedC 5 →* MulAut (SemiNamedC 3), f=1) ∧
    (∀ f : SemiNamedC 5 →* MulAut (SemiNamedC 7), f=1) := by
  refine ⟨semiNamedCoprimeImageTrivial ?_,semiNamedCoprimeImageTrivial ?_,semiNamedCoprimeImageTrivial ?_⟩
  · rw [semiNamedAutoC5,Nat.card_eq_fintype_card]; decide
  · rw [semiNamedAutoC3,Nat.card_eq_fintype_card]; decide
  · rw [semiNamedAutoC7,Nat.card_eq_fintype_card]; decide

theorem semiNamedC2Automorphism (f : MulAut (SemiNamedC 2)) : f=1 := by
  apply MulEquiv.ext
  intro x
  have options : x=1 ∨ x=semiNamedGen 2 :=
    (by decide : ∀ x : SemiNamedC 2, x=1 ∨ x=semiNamedGen 2) x
  rcases options with rfl|rfl
  · exact map_one f
  · have image : f (semiNamedGen 2)=1 ∨ f (semiNamedGen 2)=semiNamedGen 2 :=
      (by decide : ∀ x : SemiNamedC 2, x=1 ∨ x=semiNamedGen 2) _
    rcases image with h|h
    · have eq : f (semiNamedGen 2)=f 1 := h.trans (map_one f).symm
      exact (by decide : semiNamedGen 2 ≠ 1) (f.injective eq) |>.elim
    · exact h

theorem semiNamedAllActionsOnC2Trivial {H : Type*} [Group H] (f : H →* MulAut (SemiNamedC 2)) :
    f=1 := MonoidHom.ext fun h => semiNamedC2Automorphism (f h)

noncomputable def semiNamedAllC2ProductsDirect {H : Type*} [Group H] (f : H →* MulAut (SemiNamedC 2)) :
    (SemiNamedC 2 ⋊[f] H) ≃* SemiNamedC 2 × H := by
  rw [semiNamedAllActionsOnC2Trivial f]
  exact SemidirectProduct.mulEquivProd

theorem semiNamedA5TrivialActionDespiteCommonDivisor :
    Nat.card (alternatingGroup (Fin 5))=60 ∧ Nat.card (MulAut (SemiNamedC 7))=6 ∧
    (∀ f : alternatingGroup (Fin 5) →* MulAut (SemiNamedC 7), f=1) := by
  have ka : Nat.card (alternatingGroup (Fin 5))=60 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
  refine ⟨ka,semiNamedAutoC7,fun f => ?_⟩
  let : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with h|h
  · have le := Nat.card_le_card_of_injective f (f.ker_eq_bot_iff.mp h)
    rw [ka,semiNamedAutoC7] at le
    omega
  · exact MonoidHom.ext fun x => MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top x)

abbrev SemiNamedC4ByC4 := SemiNamedC 4 ⋊[semiNamedNegation (ZMod 4) 4 (by decide)] SemiNamedC 4

def semiNamedFourPair (x j : ZMod 4) : SemiNamedC4ByC4 := ⟨Multiplicative.ofAdd x,Multiplicative.ofAdd j⟩

@[simp] theorem semiNamedFourMul (x y j k : ZMod 4) :
    semiNamedFourPair x j * semiNamedFourPair y k = semiNamedFourPair (x+(-1)^j.val*y) (j+k) := by
  refine SemidirectProduct.ext ?_ rfl
  exact Multiplicative.toAdd.injective (congrArg (x+·) (semiNamedNegation_apply (ZMod 4) 4 _ _ _))

theorem semiNamedFourSquareByParity (x j : ZMod 4) :
    (semiNamedFourPair x j)^2 = if j.val%2=0 then semiNamedFourPair (2*x) (2*j)
      else semiNamedFourPair 0 2 := by
  rw [pow_two,semiNamedFourMul]
  exact (by decide : ∀ x j : ZMod 4,
    semiNamedFourPair (x+(-1)^j.val*x) (j+j) = if j.val%2=0 then semiNamedFourPair (2*x) (2*j)
      else semiNamedFourPair 0 2) x j

theorem semiNamedFourNoncommutes :
    semiNamedFourPair 0 1 * semiNamedFourPair 1 0 = semiNamedFourPair 3 1 ∧
    semiNamedFourPair 1 0 * semiNamedFourPair 0 1 = semiNamedFourPair 1 1 ∧
    semiNamedFourPair 3 1 ≠ semiNamedFourPair 1 1 := by
  simp only [semiNamedFourMul]
  exact ⟨by decide,by decide,by decide⟩

private theorem semiNamedFourSquareTable (p : SemiNamedC4ByC4) :
    p^2=1 ↔ p.left.toAdd.val%2=0 ∧ p.right.toAdd.val%2=0 := by
  obtain ⟨x,j⟩ := p
  change (semiNamedFourPair x.toAdd j.toAdd)^2=1 ↔ _
  rw [semiNamedFourSquareByParity]
  exact (by decide : ∀ x j : ZMod 4,
    (if j.val%2=0 then semiNamedFourPair (2*x) (2*j) else semiNamedFourPair 0 2)=1 ↔
    x.val%2=0 ∧ j.val%2=0) x.toAdd j.toAdd

/-- The four parity-even pairs used in the order classification are a subgroup. -/
def semiNamedFourEvenPairs : Subgroup SemiNamedC4ByC4 where
  carrier := {p | p.left.toAdd.val%2=0 ∧ p.right.toAdd.val%2=0}
  one_mem' := by decide
  mul_mem' {p q} := (by decide : ∀ p q : SemiNamedC4ByC4,
    (p.left.toAdd.val%2=0 ∧ p.right.toAdd.val%2=0) → (q.left.toAdd.val%2=0 ∧ q.right.toAdd.val%2=0) →
      (p*q).left.toAdd.val%2=0 ∧ (p*q).right.toAdd.val%2=0) p q
  inv_mem' {p} := (by decide : ∀ p : SemiNamedC4ByC4,
    (p.left.toAdd.val%2=0 ∧ p.right.toAdd.val%2=0) →
      (p⁻¹).left.toAdd.val%2=0 ∧ (p⁻¹).right.toAdd.val%2=0) p

theorem semiNamedFourEvenPairsBySquares (p : SemiNamedC4ByC4) :
    p ∈ semiNamedFourEvenPairs ↔ p^2=1 := (semiNamedFourSquareTable p).symm

private theorem semiNamedFourFourthPower (p : SemiNamedC4ByC4) : p^4=1 := by
  obtain ⟨x,j⟩ := p
  change (semiNamedFourPair x.toAdd j.toAdd)^4=1
  change ((semiNamedFourPair x.toAdd j.toAdd)^(2*2 : ℕ))=1
  rw [pow_mul,semiNamedFourSquareByParity]
  exact (by decide : ∀ x j : ZMod 4,
    (if j.val%2=0 then semiNamedFourPair (2*x) (2*j) else semiNamedFourPair 0 2)^2=1) x.toAdd j.toAdd

theorem semiNamedFourExactOrders (p : SemiNamedC4ByC4) :
    orderOf p = if p=1 then 1 else if p.left.toAdd.val%2=0 ∧ p.right.toAdd.val%2=0 then 2 else 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  split_ifs with id even
  · rw [id,orderOf_one]
  · exact orderOf_eq_prime ((semiNamedFourSquareTable p).mpr even) id
  · exact orderOf_eq_prime_pow (n:=1) (p:=2)
      (fun h => even ((semiNamedFourSquareTable p).mp h)) (semiNamedFourFourthPower p)

theorem semiNamedFourInvolutions (p : SemiNamedC4ByC4) :
    orderOf p=2 ↔ p=semiNamedFourPair 2 0 ∨ p=semiNamedFourPair 0 2 ∨ p=semiNamedFourPair 2 2 := by
  rw [semiNamedFourExactOrders]
  exact (by decide : ∀ p : SemiNamedC4ByC4,
    (if p=1 then 1 else if p.left.toAdd.val%2=0 ∧ p.right.toAdd.val%2=0 then 2 else 4)=2 ↔
      p=semiNamedFourPair 2 0 ∨ p=semiNamedFourPair 0 2 ∨ p=semiNamedFourPair 2 2) p

theorem semiNamedFourOrderSpectrum :
    Nat.card SemiNamedC4ByC4=16 ∧
    (Finset.univ.filter fun p : SemiNamedC4ByC4 => orderOf p=1).card=1 ∧
    (Finset.univ.filter fun p : SemiNamedC4ByC4 => orderOf p=2).card=3 ∧
    (Finset.univ.filter fun p : SemiNamedC4ByC4 => orderOf p=4).card=12 := by
  simp only [semiNamedFourExactOrders,Nat.card_eq_fintype_card]
  decide

end NamedActionCounts

end

section

section NamedFalseNeighbours

open Arche.Lessons.Homomorphisms.Automorphisms

theorem semiNamedTriangleNoncommutative : ¬ IsMulCommutative (SemiNamedDihedral (ZMod 3)) := by
  intro h
  have eq := h.is_comm.comm (semiNamedDihedralPair (ZMod 3) 1 0) (semiNamedDihedralPair (ZMod 3) 0 1)
  rw [semiNamedTriangleProducts.2.1,semiNamedTriangleProducts.2.2] at eq
  exact (by decide : semiNamedDihedralPair (ZMod 3) 1 1 ≠ semiNamedDihedralPair (ZMod 3) 2 1) eq

theorem semiNamedTriangleSmallestNoncommutative :
    Nat.card (SemiNamedDihedral (ZMod 3))=6 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G<6 → IsMulCommutative G) :=
  ⟨Nat.card_eq_fintype_card.trans (by decide),fun _ _ _ small =>
    Arche.Lessons.Cosets.NormalSubgroups.groupsOfOrderLessThanSixCommutative small⟩

variable {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}

theorem semiNamedCommutingCoordinateFactors (n : N) (h : H) :
    Commute (SemidirectProduct.inl n : N ⋊[φ] H) (SemidirectProduct.inr h) ↔ φ h n=n := by
  constructor
  · intro eq
    simpa using (congrArg SemidirectProduct.left eq.eq).symm
  · intro fixed
    apply SemidirectProduct.ext <;> simp [fixed]

theorem semiNamedCoordinatesPowerWhenFixed (n : N) (h : H) (fixed : φ h n=n) (k : ℕ) :
    (⟨n,h⟩ : N ⋊[φ] H)^k=⟨n^k,h^k⟩ := by
  rw [SemidirectProduct.mk_eq_inl_mul_inr, ((semiNamedCommutingCoordinateFactors n h).mpr fixed).mul_pow,
    ← map_pow, ← map_pow,← SemidirectProduct.mk_eq_inl_mul_inr]

theorem semiNamedCoordinatesLcmWhenFixed (n : N) (h : H) (fixed : φ h n=n) :
    orderOf (⟨n,h⟩ : N ⋊[φ] H) = Nat.lcm (orderOf n) (orderOf h) := by
  rw [← Prod.orderOf_mk]
  apply orderOf_eq_orderOf_iff.mpr
  intro k
  rw [semiNamedCoordinatesPowerWhenFixed n h fixed]
  constructor
  · intro eq
    exact Prod.ext (congrArg SemidirectProduct.left eq) (congrArg SemidirectProduct.right eq)
  · intro eq
    exact SemidirectProduct.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem semiNamedTriangleOrderNotCoordinateLcm :
    orderOf (semiNamedGen 3)=3 ∧ orderOf (semiNamedGen 2)=2 ∧
    orderOf (semiNamedDihedralPair (ZMod 3) 1 1)=2 := by
  have three : orderOf (semiNamedGen 3)=3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨three,orderOf_eq_prime (by decide) (by decide),orderOf_eq_prime
    (by rw [pow_two,semiNamedDihedralMul]; decide) (by decide)⟩

noncomputable def semiNamedReversedTriangleAlwaysCyclic (f : SemiNamedC 3 →* MulAut (SemiNamedC 2)) :
    (SemiNamedC 2 ⋊[f] SemiNamedC 3) ≃* SemiNamedC 6 :=
  (semiNamedAllC2ProductsDirect f).trans <|
    ((((ZMod.chineseRemainder (m:=2) (n:=3) (by decide)).toAddEquiv.toMultiplicative).trans
      (MulEquiv.prodMultiplicative _ _))).symm

theorem semiNamedReversedTriangleGeneratorOrder :
    orderOf (semiNamedGen 2,semiNamedGen 3)=6 := by
  rw [Prod.orderOf_mk,semiNamedTriangleOrderNotCoordinateLcm.1,semiNamedTriangleOrderNotCoordinateLcm.2.1]
  decide

theorem semiNamedTriangleTrivialCentre : Subgroup.center (SemiNamedDihedral (ZMod 3)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro p h
  obtain ⟨x,j⟩ := p
  have cond := (semidirectCentreWhenBaseAbelian (semiNamedReflection (ZMod 3)) ⟨x,j⟩).mp h
  have atOne := congrArg (fun f : MulAut (SemiNamedC 3) => f (semiNamedGen 3)) cond.2.2
  have jZero : j.toAdd=0 := (by decide : ∀ k : SemiNamedC 2,
    semiNamedReflection (ZMod 3) k (semiNamedGen 3)=semiNamedGen 3 → k.toAdd=0) j atOne
  have xZero : x.toAdd=0 := (by decide : ∀ i : SemiNamedC 3,
    semiNamedReflection (ZMod 3) (semiNamedGen 2) i=i → i.toAdd=0) x
    (cond.2.1 (semiNamedGen 2))
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext
    (Multiplicative.toAdd.injective xZero) (Multiplicative.toAdd.injective jZero))

private def semiNamedInnerTriangleAction : SemiNamedC 2 →* MulAut AutomorphismsS3 :=
  MulAut.conj.comp (semiNamedCyclicPowers 2 automorphismsS3t12 (by decide))

abbrev SemiNamedInnerTriangle := AutomorphismsS3 ⋊[semiNamedInnerTriangleAction] SemiNamedC 2

theorem semiNamedInnerTriangleCentreWitness :
    (⟨automorphismsS3t12,semiNamedGen 2⟩ : SemiNamedInnerTriangle) ∈ Subgroup.center SemiNamedInnerTriangle ∧
      automorphismsS3t12 ∉ Subgroup.center AutomorphismsS3 := by
  refine ⟨(semidirectCentreByTestingFactors semiNamedInnerTriangleAction _).mpr ?_,?_⟩
  · refine ⟨Subgroup.mem_center_iff.mpr (fun k => mul_comm k _),?_,?_⟩
    · exact (by decide : ∀ i : SemiNamedC 2,
        semiNamedInnerTriangleAction i automorphismsS3t12=automorphismsS3t12)
    · intro m
      change automorphismsS3t12*m*automorphismsS3t12⁻¹ = automorphismsS3t12⁻¹*m*automorphismsS3t12
      rw [show automorphismsS3t12⁻¹=automorphismsS3t12 from by decide]
  · intro central
    exact (by decide : automorphismsS3cycle*automorphismsS3t12 ≠
      automorphismsS3t12*automorphismsS3cycle) (Subgroup.mem_center_iff.mp central automorphismsS3cycle)

private def semiNamedBrokenAction (j : ZMod 3) : MulAut (SemiNamedC 3) :=
  if j=1 then semiNamedScalarAction (ZMod 3) (-1) else 1

private def semiNamedBrokenProduct (a b : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (a.1+(semiNamedBrokenAction a.2 (Multiplicative.ofAdd b.1)).toAdd,a.2+b.2)

theorem semiNamedMapAssociativityFailure :
    let x : ZMod 3 × ZMod 3 := (0,1)
    let y : ZMod 3 × ZMod 3 := (0,2)
    let z : ZMod 3 × ZMod 3 := (1,0)
    semiNamedBrokenProduct x y=(0,0) ∧ semiNamedBrokenProduct y z=(1,2) ∧
    semiNamedBrokenProduct (semiNamedBrokenProduct x y) z=(1,0) ∧
    semiNamedBrokenProduct x (semiNamedBrokenProduct y z)=(2,0) ∧
    semiNamedBrokenAction (1+2) (semiNamedGen 3) ≠
      semiNamedBrokenAction 1 (semiNamedBrokenAction 2 (semiNamedGen 3)) := by decide

private def semiNamedSwapZeroOne : Equiv.Perm (ZMod 3) := Equiv.swap 0 1

private def semiNamedSwapAction : SemiNamedC 2 →* Equiv.Perm (ZMod 3) :=
  semiNamedCyclicPowers 2 semiNamedSwapZeroOne (by decide)

private def semiNamedBijectionTwistedProduct (a b : ZMod 3 × ZMod 2) : ZMod 3 × ZMod 2 :=
  (a.1+semiNamedSwapAction (Multiplicative.ofAdd a.2) b.1,a.2+b.2)

theorem semiNamedSwapTwistHasNoIdentity :
    semiNamedBijectionTwistedProduct (0,1) (0,0)=(1,1) ∧
    ¬ ∃ e : ZMod 3 × ZMod 2, ∀ x, semiNamedBijectionTwistedProduct e x=x ∧
      semiNamedBijectionTwistedProduct x e=x := by
  refine ⟨by decide,?_⟩
  rintro ⟨e,he⟩
  have eq : e=(0,0) := by
    simpa using (show semiNamedBijectionTwistedProduct e (0,0)=(0,0) from (he (0,0)).1) |> fun h => by
      have second : e.2=0 := by
        simpa [semiNamedBijectionTwistedProduct] using congrArg Prod.snd h
      have first : e.1=0 := by
        have f := congrArg Prod.fst h
        simp [semiNamedBijectionTwistedProduct,second] at f
        exact f
      exact Prod.ext first second
  have failed := (he (0,1)).2
  rw [eq] at failed
  exact (by decide : semiNamedBijectionTwistedProduct (0,1) (0,0) ≠ (0,1)) failed

end NamedFalseNeighbours

end

section

section CyclicTwistModel
variable {R : Type*} [CommRing R]

def semidirectScaling : Rˣ →* MulAut (Multiplicative R) :=
  semiNamedScalarAction R

theorem semidirectScaling_apply (u : Rˣ) (x : Multiplicative R) :
    ((semidirectScaling u) x).toAdd=u.val*x.toAdd := rfl

def cyclicTwistUnitPower (m : ℕ) [NeZero m] (u : Rˣ) (period : u^m=1) :
    Multiplicative (ZMod m) →* Rˣ :=
  semiNamedCyclicPowers m u period

def cyclicTwistAction (m : ℕ) [NeZero m] (u : Rˣ) (period : u^m=1) :
    Multiplicative (ZMod m) →* MulAut (Multiplicative R) :=
  semidirectScaling.comp (cyclicTwistUnitPower m u period)

abbrev CyclicTwistProduct (m : ℕ) [NeZero m] (u : Rˣ) (period : u^m=1) :=
  Multiplicative R ⋊[cyclicTwistAction m u period] Multiplicative (ZMod m)

def twistPair (m : ℕ) [NeZero m] (u : Rˣ) (period : u^m=1) (x : R) (j : ZMod m) :
    CyclicTwistProduct m u period := ⟨Multiplicative.ofAdd x,Multiplicative.ofAdd j⟩

theorem twistPairMul (m : ℕ) [NeZero m] (u : Rˣ) (period : u^m=1) (x y : R) (j k : ZMod m) :
    twistPair m u period x j * twistPair m u period y k =
      twistPair m u period (x+(u.val)^j.val*y) (j+k) := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (x+(↑(u^j.val) : R)*y)=_
    exact congrArg Multiplicative.ofAdd (congrArg (fun z : R => x+z*y) (map_pow (Units.coeHom R) u j.val))
  · rfl

theorem twistPairInjective {m : ℕ} [NeZero m] {u : Rˣ} {period : u^m=1}
    {x y : R} {j k : ZMod m}
    (h : twistPair m u period x j=twistPair m u period y k) : x=y ∧ j=k :=
  ⟨congrArg (fun z : CyclicTwistProduct m u period => z.left.toAdd) h,
    congrArg (fun z : CyclicTwistProduct m u period => z.right.toAdd) h⟩

def cyclicTwistPairEquiv (m : ℕ) [NeZero m] (u : Rˣ) (period : u^m=1) :
    CyclicTwistProduct m u period ≃ R × ZMod m where
  toFun x := (x.left.toAdd,x.right.toAdd)
  invFun p := twistPair m u period p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl


def twistUnitOfPeriod (m : ℕ) [NeZero m] (t : R) (h : t^m=1) : Rˣ :=
  Units.ofPowEqOne t m h (NeZero.ne m)

theorem twistUnitOfPeriodVal (m : ℕ) [NeZero m] (t : R) (h : t^m=1) :
    (twistUnitOfPeriod m t h).val=t := rfl

theorem twistUnitOfPeriodPow (m : ℕ) [NeZero m] (t : R) (h : t^m=1) :
    (twistUnitOfPeriod m t h)^m=1 := by
  apply Units.ext
  exact (map_pow (Units.coeHom R) (twistUnitOfPeriod m t h) m).trans h

abbrev ResidueTwistProduct (m : ℕ) [NeZero m] (t : R) (h : t^m=1) :=
  CyclicTwistProduct m (twistUnitOfPeriod m t h) (twistUnitOfPeriodPow m t h)

abbrev residueTwistPair (m : ℕ) [NeZero m] (t : R) (h : t^m=1) (x : R) (j : ZMod m) :
    ResidueTwistProduct m t h :=
  twistPair m _ _ x j

theorem residueTwistPairMul (m : ℕ) [NeZero m] (t : R) (h : t^m=1) (x y : R) (j k : ZMod m) :
    residueTwistPair m t h x j * residueTwistPair m t h y k =
      residueTwistPair m t h (x+t^j.val*y) (j+k) :=
  twistPairMul m _ _ x y j k

end CyclicTwistModel

end

section

section SemidirectArithmeticExercises

private def sdEx7Unit : (ZMod 7)ˣ := ⟨2,4,by decide,by decide⟩
private theorem sdEx7Period : sdEx7Unit^3=1 := by apply Units.ext; decide
private def sdEx7 (x : ZMod 7) (j : ZMod 3) := twistPair 3 sdEx7Unit sdEx7Period x j

private def sdExD4 (x : ZMod 4) (j : ZMod 2) :=
  twistPair 2 (-1 : (ZMod 4)ˣ) (by simp) x j

private def sdExD3 (x : ZMod 3) (j : ZMod 2) :=
  twistPair 2 (-1 : (ZMod 3)ˣ) (by simp) x j

theorem semidirectEx01SevenThreeProducts :
    sdEx7 3 1 * sdEx7 5 2 = sdEx7 6 0 ∧ sdEx7 5 2 * sdEx7 3 1 = sdEx7 3 0 := by
  unfold sdEx7
  rw [twistPairMul,twistPairMul]
  constructor <;> rfl

theorem semidirectEx01SevenThreeInverse :
    (sdEx7 3 1)⁻¹ = sdEx7 2 2 ∧ sdEx7 3 1 * sdEx7 2 2 = 1 := by
  have check : sdEx7 3 1 * sdEx7 2 2 = 1 := by
    unfold sdEx7
    rw [twistPairMul]
    rfl
  exact ⟨eq_inv_of_mul_eq_one_right check |>.symm,check⟩

theorem semidirectEx01SevenThreeOrders :
    orderOf (sdEx7 3 1) = 3 ∧ orderOf (sdEx7 3 0) = 7 := by
  constructor
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · have h2 : sdEx7 3 1 * sdEx7 3 1 = sdEx7 2 2 := by
        unfold sdEx7
        rw [twistPairMul]
        congr 1; decide
      calc
        (sdEx7 3 1)^3 = (sdEx7 3 1 * sdEx7 3 1) * sdEx7 3 1 := by rw [← pow_two]; rfl
        _ = sdEx7 2 2 * sdEx7 3 1 := by rw [h2]
        _ = 1 := by
          unfold sdEx7
          rw [twistPairMul]
          change _ = twistPair 3 sdEx7Unit sdEx7Period 0 0
          congr 1; decide
    · intro same
      exact (by decide : (1 : ZMod 3) ≠ 0) (twistPairInjective same).2
  · let inN : Multiplicative (ZMod 7) →* CyclicTwistProduct 3 sdEx7Unit sdEx7Period :=
      SemidirectProduct.inl
    change orderOf (inN (Multiplicative.ofAdd (3 : ZMod 7))) = 7
    rw [orderOf_injective inN SemidirectProduct.inl_injective]
    change addOrderOf (3 : ZMod 7) = 7
    exact ZMod.addOrderOf_coe 3 (by decide)

theorem semidirectEx01FourTwoProducts :
    sdExD4 1 1 * sdExD4 1 0 = sdExD4 0 1 ∧ sdExD4 1 0 * sdExD4 1 1 = sdExD4 2 1 := by
  unfold sdExD4
  rw [twistPairMul,twistPairMul]
  constructor <;> rfl

theorem semidirectEx01FourTwoSquare (x : ZMod 4) : (sdExD4 x 1)^2 = 1 := by
  rw [pow_two (sdExD4 x 1)]
  unfold sdExD4
  rw [twistPairMul]
  change twistPair 2 (-1 : (ZMod 4)ˣ) _ (x + (-1) * x) 0 = _
  rw [neg_one_mul,add_neg_cancel]
  rfl

theorem semidirectEx01FourTwoInverses :
    (sdExD4 1 0)⁻¹ = sdExD4 3 0 ∧ (sdExD4 1 1)⁻¹ = sdExD4 1 1 := by
  constructor
  · symm
    apply eq_inv_of_mul_eq_one_right
    unfold sdExD4
    rw [twistPairMul]
    rfl
  · symm
    apply eq_inv_of_mul_eq_one_right
    exact (pow_two (sdExD4 1 1)).symm.trans (semidirectEx01FourTwoSquare 1)

variable {G : Type*} [Group G]

theorem semidirectEx02MovePastPowers (a b : G) (k u : ℤ)
    (h : a*b*a⁻¹=b^k) (v : ℕ) : a^v*b^u = b^(u*k^v)*a^v := by
  have conjugated (z : ℤ) : a*b^z*a⁻¹=b^(z*k) := by
    have mapped := map_zpow (MulAut.conj a) b z
    change a*b^z*a⁻¹=(a*b*a⁻¹)^z at mapped
    rw [mapped,h,← zpow_mul]
    congr 1
    ring
  have commute (z : ℤ) : a*b^z=b^(z*k)*a := by
    calc
      _ = (a*b^z*a⁻¹)*a := by rw [mul_assoc (a*b^z),inv_mul_cancel,mul_one]
      _ = _ := by rw [conjugated]
  induction v with
  | zero => simp
  | succ v ih =>
    calc
      _ = a*(a^v*b^u) := by rw [pow_succ',mul_assoc]
      _ = (a*b^(u*k^v))*a^v := by rw [ih,mul_assoc]
      _ = b^(u*k^v*k)*(a*a^v) := by rw [commute,mul_assoc]
      _ = _ := by rw [pow_succ' a,pow_succ k,mul_assoc]

theorem semidirectEx02NormalForm (a b : G) (k : ℤ)
    (h : a*b*a⁻¹=b^k) (i u j : ℤ) (v : ℕ) :
    (b^i*a^v)*(b^u*a^j) = b^(i+u*k^v)*a^((v : ℤ)+j) := by
  calc
    _ = b^i*(a^v*b^u)*a^j := by simp only [mul_assoc]
    _ = b^i*(b^(u*k^v)*a^v)*a^j := by rw [semidirectEx02MovePastPowers a b k u h v]
    _ = _ := by rw [zpow_add,zpow_add,zpow_natCast]; simp only [mul_assoc]

theorem semidirectEx02SpecificReduction (a b : G) (h : a*b*a⁻¹=b^(2:ℤ))
    (hb : b^7=1) (ha : a^3=1) :
    (b^(3:ℤ)*a^2)*(b^(5:ℤ)*a^(2:ℤ))=b^2*a ∧ (b^(3:ℤ)*a^2)⁻¹=b*a := by
  have hb' : b^(7:ℤ)=1 := (zpow_natCast b 7).trans hb
  have ha' : a^(3:ℤ)=1 := (zpow_natCast a 3).trans ha
  constructor
  · rw [semidirectEx02NormalForm a b 2 h 3 5 2 2]
    change b^(23:ℤ)*a^(4:ℤ)=_
    rw [show (23:ℤ)=7*3+2 by norm_num,zpow_add,zpow_mul,hb',one_zpow,one_mul,
      show (4:ℤ)=3+1 by norm_num,zpow_add,ha',one_mul,zpow_one]
    exact congrArg (fun z => z*a) (zpow_natCast b 2)
  · have aNegative : a^(-2:ℤ)=a := by
      rw [show (-2:ℤ)= -3+1 by norm_num,zpow_add,zpow_neg,ha',inv_one,one_mul,zpow_one]
    have bNegative : b^(-6:ℤ)=b := by
      rw [show (-6:ℤ)= -7+1 by norm_num,zpow_add,zpow_neg,hb',inv_one,one_mul,zpow_one]
    have move := semidirectEx02MovePastPowers a b 2 (-3) h 1
    rw [pow_one] at move
    change a*b^(-3:ℤ)=b^(-6:ℤ)*a at move
    calc
      _ = a^(-2:ℤ)*b^(-3:ℤ) := by rw [mul_inv_rev,← zpow_natCast a 2,← zpow_neg,← zpow_neg]; rfl
      _ = _ := by rw [aNegative,move,bNegative]

theorem semidirectEx02Realization :
    sdEx7 0 1 * sdEx7 1 0 * (sdEx7 0 1)⁻¹ = (sdEx7 1 0)^2 ∧
      (sdEx7 1 0)^7=1 ∧ (sdEx7 0 1)^3=1 := by
  have inv : (sdEx7 0 1)⁻¹ = sdEx7 0 2 := by
    symm
    apply eq_inv_of_mul_eq_one_right
    unfold sdEx7
    rw [twistPairMul]
    rfl
  constructor
  · rw [inv,pow_two]
    unfold sdEx7
    rw [twistPairMul,twistPairMul,twistPairMul]
    rfl
  · constructor
    · have ord : 7=orderOf (sdEx7 1 0) := by
        change 7 = orderOf ((SemidirectProduct.inl :
          Multiplicative (ZMod 7) →* CyclicTwistProduct 3 sdEx7Unit sdEx7Period) (Multiplicative.ofAdd 1))
        rw [orderOf_injective _ SemidirectProduct.inl_injective]
        exact (ZMod.addOrderOf_one 7).symm
      exact (congrArg (fun k : ℕ => (sdEx7 1 0)^k) ord).trans (pow_orderOf_eq_one _)
    · change ((SemidirectProduct.inr :
        Multiplicative (ZMod 3) →* CyclicTwistProduct 3 sdEx7Unit sdEx7Period) (Multiplicative.ofAdd 1))^3 = 1
      rw [← map_pow]
      exact map_one _

theorem semidirectEx03D3Noncommuting :
    sdExD3 1 0 * sdExD3 0 1 = sdExD3 1 1 ∧ sdExD3 0 1 * sdExD3 1 0 = sdExD3 2 1 ∧
      sdExD3 1 0 * sdExD3 0 1 ≠ sdExD3 0 1 * sdExD3 1 0 := by
  have first : sdExD3 1 0 * sdExD3 0 1 = sdExD3 1 1 := by unfold sdExD3; rw [twistPairMul]; rfl
  have second : sdExD3 0 1 * sdExD3 1 0 = sdExD3 2 1 := by unfold sdExD3; rw [twistPairMul]; rfl
  refine ⟨first,second,?_⟩
  rw [first,second]
  intro eq
  exact (by decide : (1 : ZMod 3) ≠ 2) (twistPairInjective eq).1

theorem semidirectEx03D3NonNormalWitness :
    sdExD3 1 0 * sdExD3 0 1 * (sdExD3 1 0)⁻¹=sdExD3 2 1 ∧
      ∀ j : ZMod 2, sdExD3 2 1 ≠ sdExD3 0 j := by
  have inv : (sdExD3 1 0)⁻¹=sdExD3 2 0 := by
    symm
    apply eq_inv_of_mul_eq_one_right
    unfold sdExD3
    rw [twistPairMul]
    rfl
  refine ⟨?_,fun j eq => (by decide : (2 : ZMod 3) ≠ 0) (twistPairInjective eq).1⟩
  rw [inv,semidirectEx03D3Noncommuting.1]
  unfold sdExD3
  rw [twistPairMul]
  rfl

theorem semidirectEx04CoordinatePowerFails :
    (sdExD3 1 1)^2=1 ∧ (sdExD3 1 1)^2≠sdExD3 2 0 ∧ orderOf (sdExD3 1 1)=2 := by
  have sq : (sdExD3 1 1)^2=1 := by
    rw [pow_two (sdExD3 1 1)]
    unfold sdExD3
    rw [twistPairMul]
    rfl
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨sq,?_,orderOf_eq_prime sq ?_⟩
  · rw [sq]
    intro eq
    exact (by decide : (0 : ZMod 3) ≠ 2) (twistPairInjective eq).1
  · intro eq
    exact (by decide : (1 : ZMod 2) ≠ 0) (twistPairInjective eq).2

end SemidirectArithmeticExercises

end

section

section SemidirectArithmeticDetails

theorem semidirectEx01SevenThreeInverseFromAction :
    (sdEx7 3 1)⁻¹=sdEx7 ((4 : ZMod 7) * (-3)) 2 ∧
      sdEx7 ((4 : ZMod 7) * (-3)) 2=sdEx7 2 2 := by
  constructor
  · apply SemidirectProduct.ext <;> rfl
  · rfl

theorem semidirectEx04CoordinatePowerAssumptionForcesSix
    (x : CyclicTwistProduct 2 (-1 : (ZMod 3)ˣ) (by simp))
    (falseRule : ∀ k : ℕ, x^k=sdExD3 (k : ZMod 3) (k : ZMod 2)) :
    orderOf x=6 := by
  apply (orderOf_eq_iff (by decide : 0 < 6)).mpr
  constructor
  · rw [falseRule]
    rfl
  · intro j hj positive killed
    rw [falseRule] at killed
    have checks := twistPairInjective killed
    have impossible : ∀ j : ℕ, j<6 → 0<j → ((j : ZMod 3)=0 ∧ (j : ZMod 2)=0) → False := by
      intro k range pos
      interval_cases k <;> decide
    exact impossible j hj positive checks

theorem semidirectEx04AllPossibleOrders (x : CyclicTwistProduct 2 (-1 : (ZMod 3)ˣ) (by simp)) :
    orderOf x=1 ∨ orderOf x=2 ∨ orderOf x=3 := by
  obtain ⟨a,j⟩ := x
  change orderOf (sdExD3 a.toAdd j.toAdd)=1 ∨
    orderOf (sdExD3 a.toAdd j.toAdd)=2 ∨ orderOf (sdExD3 a.toAdd j.toAdd)=3
  have lane : ∀ j : ZMod 2, j=0 ∨ j=1 := by decide
  rcases lane j.toAdd with zero|one
  · rw [zero]
    have order : orderOf (sdExD3 a.toAdd 0)=addOrderOf a.toAdd := by
      change orderOf ((SemidirectProduct.inl : Multiplicative (ZMod 3) →*
        CyclicTwistProduct 2 (-1 : (ZMod 3)ˣ) (by simp)) a) = _
      exact orderOf_injective _ SemidirectProduct.inl_injective a
    rw [order]
    have possibilities : ∀ a : ZMod 3, addOrderOf a=1 ∨ addOrderOf a=3 := by
      intro a
      rw [← ZMod.natCast_zmod_val a, ZMod.addOrderOf_coe _ (by decide)]
      have check : ∀ a : ZMod 3, 3 / Nat.gcd 3 a.val=1 ∨ 3 / Nat.gcd 3 a.val=3 := by decide
      exact check a
    exact (possibilities a.toAdd).imp_right Or.inr
  · rw [one]
    right
    left
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime
    · rw [pow_two (sdExD3 a.toAdd 1)]
      unfold sdExD3
      rw [twistPairMul]
      have v : (1 : ZMod 2).val=1 := by decide
      rw [v,pow_one]
      change twistPair 2 (-1 : (ZMod 3)ˣ) _ (a.toAdd+(-1)*a.toAdd) 0 = _
      rw [neg_one_mul,add_neg_cancel]
      rfl
    · intro eq
      exact (by decide : (1 : ZMod 2)≠0) (twistPairInjective eq).2

end SemidirectArithmeticDetails

end

section

section SemidirectExerciseStructure

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

theorem semidirectEx03UniqueInlInr (x : N ⋊[φ] H) :
    ∃! p : N × H, SemidirectProduct.inl p.1 * SemidirectProduct.inr p.2 = x := by
  refine ⟨(x.left,x.right),SemidirectProduct.inl_left_mul_inr_right x,?_⟩
  intro p hp
  have product : (⟨p.1,p.2⟩ : N ⋊[φ] H) = x :=
    (SemidirectProduct.mk_eq_inl_mul_inr p.2 p.1).trans hp
  exact Prod.ext (congrArg SemidirectProduct.left product) (congrArg SemidirectProduct.right product)

theorem semidirectEx03UniqueInrInl (x : N ⋊[φ] H) :
    ∃! p : H × N, SemidirectProduct.inr p.1 * SemidirectProduct.inl p.2 = x := by
  have product (h : H) (n : N) : (SemidirectProduct.inr h * SemidirectProduct.inl n : N ⋊[φ] H) =
      ⟨φ h n,h⟩ := by ext <;> simp
  have actionInverse (h : H) (n : N) : φ h (φ h⁻¹ n) = n := by simp
  refine ⟨(x.right,φ x.right⁻¹ x.left),?_,?_⟩
  · change SemidirectProduct.inr x.right * SemidirectProduct.inl (φ x.right⁻¹ x.left) = x
    rw [product]
    exact SemidirectProduct.ext (actionInverse _ _) rfl
  · rintro ⟨h,n⟩ eq
    rw [product] at eq
    have hh := congrArg SemidirectProduct.right eq
    change h=x.right at hh
    subst h
    refine Prod.ext ?_ ?_
    · rfl
    apply (φ x.right).injective
    exact (congrArg SemidirectProduct.left eq).trans (actionInverse _ _).symm

theorem semidirectEx09DirectConjugation (m n : N) (k : H) :
    (⟨m,k⟩ : N ⋊[φ] H) * ⟨n,1⟩ * (⟨m,k⟩ : N ⋊[φ] H)⁻¹ =
      ⟨m * φ k n * m⁻¹,1⟩ := by
  let g : N ⋊[φ] H := ⟨m,k⟩
  let x : N ⋊[φ] H := ⟨n,1⟩
  have product : g*x=⟨m*φ k n,k⟩ := by
    exact SemidirectProduct.ext rfl (mul_one k)
  have inverse : g⁻¹=⟨φ k⁻¹ m⁻¹,k⁻¹⟩ := rfl
  have compose : φ k (φ k⁻¹ m⁻¹)=m⁻¹ := by simp
  calc
    _ = g*x*g⁻¹ := rfl
    _ = ⟨m*φ k n*φ k (φ k⁻¹ m⁻¹),k*k⁻¹⟩ := by rw [product,inverse]; rfl
    _ = _ := by rw [compose,mul_inv_cancel]

theorem semidirectEx09NormalByConjugation :
    (SemidirectProduct.inl : N →* N ⋊[φ] H).range.Normal := by
  constructor
  intro x hx g
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,k⟩ := g
  refine ⟨m * φ k n * m⁻¹,?_⟩
  exact (semidirectEx09DirectConjugation φ m n k).symm

theorem semidirectEx09RejectedSteps :
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    τ * σ * τ⁻¹ ≠ σ ∧
      (MulAut.conj τ) ((MulAut.conj τ⁻¹) σ⁻¹) ≠
        (MulAut.conj τ) σ⁻¹ * (MulAut.conj τ⁻¹) σ⁻¹ := by
  dsimp only
  constructor <;> decide

theorem semidirectEx10SameProducts (x y : N × H) :
    (⟨(x*y).1,(x*y).2⟩ : N ⋊[φ] H) =
      (⟨x.1,x.2⟩ : N ⋊[φ] H) * ⟨y.1,y.2⟩ ↔ φ x.2 y.1 = y.1 := by
  constructor
  · intro equality
    have left := congrArg SemidirectProduct.left equality
    change x.1*y.1 = x.1*φ x.2 y.1 at left
    exact (mul_left_cancel left).symm
  · intro fixed
    apply SemidirectProduct.ext
    · change x.1*y.1=x.1*φ x.2 y.1
      rw [fixed]
    · rfl

theorem semidirectEx10IdentityIsoIffTrivial :
    (∃ e : (N × H) ≃* N ⋊[φ] H, ∀ x, e x = ⟨x.1,x.2⟩) ↔
      ∀ h n, φ h n=n := by
  constructor
  · rintro ⟨e,he⟩ h n
    apply (semidirectEx10SameProducts φ (1,h) (n,1)).mp
    simpa only [he] using e.map_mul (1,h) (n,1)
  · intro trivial
    let e : (N × H) ≃* N ⋊[φ] H :=
      { toFun := fun x => ⟨x.1,x.2⟩
        invFun := fun x => (x.left,x.right)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun x y => (semidirectEx10SameProducts φ x y).mpr (trivial x.2 y.1) }
    exact ⟨e,fun _ => rfl⟩

end SemidirectExerciseStructure

end

section

section SemidirectExerciseRealAffine

def semidirectEx05RawProduct (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1*q.1,p.1*q.2+p.2)

private def sdExAffineMap (p : ℝ × ℝ) (x : ℝ) := p.1*x+p.2

private theorem sdExAffineMap_injective : Function.Injective sdExAffineMap := by
  intro p q eq
  have translations := congrFun eq 0
  have slopes := congrFun eq 1
  simp only [sdExAffineMap,mul_zero,zero_add] at translations
  simp only [sdExAffineMap,mul_one] at slopes
  rw [translations] at slopes
  exact Prod.ext (add_right_cancel slopes) translations

theorem semidirectEx05AffineComposition (p q : ℝ × ℝ) :
    sdExAffineMap (semidirectEx05RawProduct p q) = sdExAffineMap p ∘ sdExAffineMap q := by
  funext x
  dsimp [sdExAffineMap,semidirectEx05RawProduct]
  ring

theorem semidirectEx05RawAssociativity (p q r : ℝ × ℝ) :
    semidirectEx05RawProduct (semidirectEx05RawProduct p q) r =
      semidirectEx05RawProduct p (semidirectEx05RawProduct q r) := by
  apply sdExAffineMap_injective
  simp only [semidirectEx05AffineComposition]
  rfl

theorem semidirectEx05RawIdentity (p : ℝ × ℝ) :
    semidirectEx05RawProduct (1,0) p=p ∧ semidirectEx05RawProduct p (1,0)=p := by
  simp [semidirectEx05RawProduct]

theorem semidirectEx05RawUnits (p : ℝ × ℝ) :
    (∃ q, semidirectEx05RawProduct p q=(1,0) ∧ semidirectEx05RawProduct q p=(1,0)) ↔ p.1≠0 := by
  constructor
  · rintro ⟨q,hq,_⟩ zero
    have left := congrArg Prod.fst hq
    change p.1*q.1=1 at left
    rw [zero,zero_mul] at left
    exact zero_ne_one left
  · intro nonzero
    refine ⟨(p.1⁻¹,-p.1⁻¹*p.2),?_,?_⟩
    · apply Prod.ext
      · exact mul_inv_cancel₀ nonzero
      · change p.1*(-p.1⁻¹*p.2)+p.2=0
        rw [← mul_assoc,mul_neg,mul_inv_cancel₀ nonzero,neg_one_mul,neg_add_cancel]
    · apply Prod.ext
      · exact inv_mul_cancel₀ nonzero
      · change p.1⁻¹*p.2 + -p.1⁻¹*p.2=0
        ring

structure SemidirectEx05Affine where
  slope : ℝˣ
  translation : ℝ

private def sdExAffineCoordinates (p : SemidirectEx05Affine) : ℝ × ℝ :=
  (p.slope.val,p.translation)

private theorem sdExAffineCoordinates_injective : Function.Injective sdExAffineCoordinates := by
  intro ⟨a,b⟩ ⟨c,d⟩ eq
  have slopes : a=c := Units.ext (congrArg Prod.fst eq)
  have translations : b=d := congrArg Prod.snd eq
  subst c d
  rfl

noncomputable instance : Mul SemidirectEx05Affine :=
  ⟨fun p q => ⟨p.slope*q.slope,p.slope.val*q.translation+p.translation⟩⟩

noncomputable instance : One SemidirectEx05Affine := ⟨⟨1,0⟩⟩

noncomputable instance : Inv SemidirectEx05Affine :=
  ⟨fun p => ⟨p.slope⁻¹,-(p.slope⁻¹).val*p.translation⟩⟩

noncomputable instance : Group SemidirectEx05Affine :=
  Group.ofLeftAxioms
    (fun p q r => sdExAffineCoordinates_injective (semidirectEx05RawAssociativity
      (sdExAffineCoordinates p) (sdExAffineCoordinates q) (sdExAffineCoordinates r)))
    (fun p => sdExAffineCoordinates_injective (semidirectEx05RawIdentity (sdExAffineCoordinates p)).1)
    (fun p => by
      apply sdExAffineCoordinates_injective
      apply Prod.ext
      · exact Units.inv_mul p.slope
      · change (p.slope⁻¹).val*p.translation + -(p.slope⁻¹).val*p.translation=0
        ring)

private noncomputable def sdExAffineTwo : ℝˣ := Units.mk0 2 (by norm_num)

theorem semidirectEx05AffineNoncommuting :
    (⟨sdExAffineTwo,0⟩ : SemidirectEx05Affine) * ⟨1,1⟩=⟨sdExAffineTwo,2⟩ ∧
      (⟨1,1⟩ : SemidirectEx05Affine) * ⟨sdExAffineTwo,0⟩=⟨sdExAffineTwo,1⟩ := by
  constructor <;> apply sdExAffineCoordinates_injective <;> apply Prod.ext
  · change (2 : ℝ)*1=2
    norm_num
  · change (2 : ℝ)*1+0=2
    norm_num
  · change (1 : ℝ)*2=2
    norm_num
  · change (1 : ℝ)*0+1=1
    norm_num

theorem semidirectEx05AffineNotDirect :
    ¬ Nonempty (SemidirectEx05Affine ≃* (ℝˣ × Multiplicative ℝ)) := by
  rintro ⟨e⟩
  have commute (p q : SemidirectEx05Affine) : p*q=q*p :=
    e.injective (by rw [map_mul,map_mul,mul_comm])
  have same := commute ⟨sdExAffineTwo,0⟩ ⟨1,1⟩
  rw [semidirectEx05AffineNoncommuting.1,semidirectEx05AffineNoncommuting.2] at same
  have equality : (2 : ℝ)=1 := congrArg SemidirectEx05Affine.translation same
  norm_num at equality

noncomputable def semidirectEx05AffineReversedCoordinates :
    (Multiplicative ℝ ⋊[semidirectScaling] ℝˣ) ≃* SemidirectEx05Affine where
  toFun p := ⟨p.right,p.left.toAdd⟩
  invFun p := ⟨Multiplicative.ofAdd p.translation,p.slope⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' p q := by
    apply sdExAffineCoordinates_injective
    refine Prod.ext rfl ?_
    change p.left.toAdd+p.right.val*q.left.toAdd = p.right.val*q.left.toAdd+p.left.toAdd
    exact add_comm _ _

theorem semidirectEx05AffineFactorImages :
    (∀ x : ℝ, semidirectEx05AffineReversedCoordinates
      (SemidirectProduct.inl (Multiplicative.ofAdd x)) = ⟨1,x⟩) ∧
    (∀ a : ℝˣ, semidirectEx05AffineReversedCoordinates
      (SemidirectProduct.inr a) = ⟨a,0⟩) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem semidirectEx05AffineConjugateTranslation (p : SemidirectEx05Affine) (x : ℝ) :
    p * ⟨1,x⟩ * p⁻¹ = ⟨1,p.slope.val*x⟩ := by
  apply sdExAffineCoordinates_injective
  apply Prod.ext
  · change (p.slope.val * 1) * (p.slope⁻¹).val = (1 : ℝ)
    rw [mul_one,Units.mul_inv]
  · change p.slope.val*1*(-(p.slope⁻¹).val*p.translation)+(p.slope.val*x+p.translation) =
      p.slope.val*x
    rw [mul_one,← mul_assoc,mul_neg,Units.mul_inv,neg_one_mul]
    ring

theorem semidirectEx05AffineConjugateScaling (a : ℝˣ) :
    (⟨1,1⟩ : SemidirectEx05Affine) * ⟨a,0⟩ * (⟨1,1⟩ : SemidirectEx05Affine)⁻¹ =
      ⟨a,1-a.val⟩ := by
  apply sdExAffineCoordinates_injective
  apply Prod.ext
  · change ((1:ℝ)*a.val)*((1 : ℝˣ)⁻¹).val=a.val
    simp
  · change ((1:ℝ)*a.val)*(-((1 : ℝˣ)⁻¹).val*1)+((1:ℝ)*0+1)=1-a.val
    simp [sub_eq_add_neg,add_comm]

theorem semidirectEx05ScalingsNotNormal :
    ¬ (SemidirectProduct.inr :
      ℝˣ →* (Multiplicative ℝ ⋊[semidirectScaling] ℝˣ)).range.Normal := by
  intro normal
  let e := semidirectEx05AffineReversedCoordinates
  have h := normal.conj_mem _ (by exact ⟨sdExAffineTwo,rfl⟩)
    (SemidirectProduct.inl (Multiplicative.ofAdd 1))
  obtain ⟨a,ha⟩ := h
  have mapped := congrArg e ha
  simp only [e,map_mul,map_inv,semidirectEx05AffineFactorImages.1,
    semidirectEx05AffineFactorImages.2,semidirectEx05AffineConjugateScaling] at mapped
  have translations : (0 : ℝ)=1-2 := congrArg SemidirectEx05Affine.translation mapped
  norm_num at translations

end SemidirectExerciseRealAffine

end

section

section SemidirectExerciseOrders

open scoped BigOperators

private def sdEx20Unit : (ZMod 5)ˣ := ⟨2,3,by decide,by decide⟩
private theorem sdEx20Period : sdEx20Unit^4=1 := by apply Units.ext; decide
private def sdEx20 (x : ZMod 5) (j : ZMod 4) := twistPair 4 sdEx20Unit sdEx20Period x j
private def sdEx27Unit : (ZMod 9)ˣ := ⟨4,7,by decide,by decide⟩
private theorem sdEx27Period : sdEx27Unit^3=1 := by apply Units.ext; decide
private def sdEx27 (x : ZMod 9) (j : ZMod 3) := twistPair 3 sdEx27Unit sdEx27Period x j

private theorem sdExRotationOrder {n m : ℕ} [NeZero m] (u : (ZMod n)ˣ) (period : u^m=1)
    (x : ZMod n) : orderOf (twistPair m u period x 0)=addOrderOf x := by
  change orderOf ((SemidirectProduct.inl : Multiplicative (ZMod n) →* CyclicTwistProduct m u period)
    (Multiplicative.ofAdd x)) = _
  rw [orderOf_injective _ SemidirectProduct.inl_injective]
  rfl

private theorem sdExProjectionDivides {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (u : Rˣ) (period : u^m=1) (x : R) (j : ZMod m) :
    addOrderOf j ∣ orderOf (twistPair m u period x j) := by
  let f : CyclicTwistProduct m u period →* Multiplicative (ZMod m) := SemidirectProduct.rightHom
  change orderOf (f (twistPair m u period x j)) ∣ _
  exact orderOf_map_dvd f _

private theorem sdExZmodOrder {n : ℕ} [NeZero n] (x : ZMod n) :
    addOrderOf x = n / n.gcd x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.addOrderOf_coe x.val (NeZero.ne _)

theorem semidirectEx07OrderTwentyTwoStep (x : ZMod 5) :
    (sdEx20 x 2)^2=1 := by
  rw [pow_two (sdEx20 x 2)]
  unfold sdEx20
  rw [twistPairMul]
  change twistPair 4 sdEx20Unit sdEx20Period (x+(-1)*x) 0 = _
  rw [neg_one_mul,add_neg_cancel]
  rfl

private theorem sdEx20FirstPower (x : ZMod 5) (j : ZMod 4) (h : j=1 ∨ j=3) :
    (sdEx20 x j)^4=1 := by
  have two (j : ZMod 4) : (sdEx20 x j)^2 = sdEx20 ((1+(2 : ZMod 5)^j.val)*x) (j+j) := by
    rw [pow_two (sdEx20 x j)]
    unfold sdEx20
    rw [twistPairMul]
    change twistPair 4 sdEx20Unit sdEx20Period (x+(2 : ZMod 5)^j.val*x) (j+j) = _
    rw [add_mul,one_mul]
  have twoOdd : j+j=2 := by rcases h with rfl|rfl <;> decide
  calc
    _ = ((sdEx20 x j)^2)^2 := (pow_mul _ 2 2)
    _ = (sdEx20 ((1+(2 : ZMod 5)^j.val)*x) 2)^2 := by rw [two,twoOdd]
    _ = 1 := semidirectEx07OrderTwentyTwoStep _

theorem semidirectEx07OrderTwentyByCoordinates (x : ZMod 5) (j : ZMod 4) :
    orderOf (sdEx20 x j)=
      if j=0 then (if x=0 then 1 else 5) else if j=2 then 2 else 4 := by
  fin_cases j
  · change orderOf (sdEx20 x 0)=if x=0 then 1 else 5
    unfold sdEx20
    rw [sdExRotationOrder,sdExZmodOrder]
    revert x
    decide
  · change orderOf (sdEx20 x 1)=4
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one (sdEx20FirstPower x 1 (Or.inl rfl))
    · have div := sdExProjectionDivides sdEx20Unit sdEx20Period x 1
      rw [ZMod.addOrderOf_one] at div
      exact div
  · change orderOf (sdEx20 x 2)=2
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one (semidirectEx07OrderTwentyTwoStep x)
    · have h : addOrderOf (2 : ZMod 4)=2 := ZMod.addOrderOf_coe 2 (by decide)
      have div := sdExProjectionDivides sdEx20Unit sdEx20Period x 2
      rw [h] at div
      exact div
  · change orderOf (sdEx20 x 3)=4
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one (sdEx20FirstPower x 3 (Or.inr rfl))
    · have h : addOrderOf (3 : ZMod 4)=4 := ZMod.addOrderOf_coe 3 (by decide)
      have div := sdExProjectionDivides sdEx20Unit sdEx20Period x 3
      rw [h] at div
      exact div

theorem semidirectEx07OrderTwentySevenCube (x : ZMod 9) (j : ZMod 3) (nonzero : j≠0) :
    (sdEx27 x j)^3=sdEx27 (3*x) 0 := by
  have h : (sdEx27 x j)^3=(sdEx27 x j*sdEx27 x j)*sdEx27 x j := by
    rw [← pow_two]; rfl
  rw [h]
  unfold sdEx27
  rw [twistPairMul,twistPairMul]
  have scalar (j : ZMod 3) (nonzero : j≠0) :
      1+(4 : ZMod 9)^j.val+(4 : ZMod 9)^(j+j).val=3 ∧ j+j+j=0 := by
    revert j
    decide
  obtain ⟨coef,jzero⟩ := scalar j nonzero
  rw [jzero]
  change twistPair 3 sdEx27Unit sdEx27Period
    (x+(4 : ZMod 9)^j.val*x+(4 : ZMod 9)^(j+j).val*x) 0 = _
  nth_rewrite 1 [← one_mul x]
  rw [← add_mul,← add_mul,coef]

theorem semidirectEx07OrderTwentySevenByCoordinates (x : ZMod 9) (j : ZMod 3) :
    orderOf (sdEx27 x j)=
      if j=0 ∧ x=0 then 1 else if 3∣x.val then 3 else 9 := by
  by_cases hj : j=0
  · subst j
    rw [sdEx27,sdExRotationOrder,sdExZmodOrder]
    revert x
    decide
  · simp only [hj,false_and,ite_false]
    have hCube := semidirectEx07OrderTwentySevenCube x j hj
    have mulZero (x : ZMod 9) : 3*x=0 ↔ 3∣x.val := by revert x; decide
    have projOrder : addOrderOf j=3 := by
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have zero : ∀ j : ZMod 3, (3 : ℕ) • j = 0 := by decide
      exact addOrderOf_eq_prime (zero j) hj
    have projection := sdExProjectionDivides sdEx27Unit sdEx27Period x j
    rw [projOrder] at projection
    split
    · rename_i h
      apply Nat.dvd_antisymm _ projection
      apply orderOf_dvd_of_pow_eq_one
      change (sdEx27 x j)^3=1
      rw [hCube,(mulZero x).mpr h]
      rfl
    · rename_i h
      have cubeOrder : orderOf (sdEx27 (3*x) 0)=3 := by
        rw [sdEx27,sdExRotationOrder,sdExZmodOrder]
        exact (by decide : ∀ x : ZMod 9, ¬ 3∣x.val → 9 / Nat.gcd 9 (3*x).val=3) x h
      have nine : (sdEx27 x j)^9=1 := by
        calc
          _ = ((sdEx27 x j)^3)^3 := pow_mul _ 3 3
          _ = (sdEx27 (3*x) 0)^3 := by rw [hCube]
          _ = 1 := (congrArg (fun k : ℕ => (sdEx27 (3*x) 0)^k) cubeOrder.symm).trans
            (pow_orderOf_eq_one _)
      have notThree : (sdEx27 x j)^3 ≠ 1 := by
        rw [hCube]
        intro eq
        exact (mulZero x).not.mpr h (twistPairInjective eq).1
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime_pow (p:=3) (n:=1) notThree nine

private def sdEx20Class (p : ZMod 5 × ZMod 4) : ℕ :=
  if p.2=0 then (if p.1=0 then 1 else 5) else if p.2=2 then 2 else 4

private def sdEx27Class (p : ZMod 9 × ZMod 3) : ℕ :=
  if p.2=0 ∧ p.1=0 then 1 else if 3∣p.1.val then 3 else 9

theorem semidirectEx07OrderTwentyCount :
    ∀ k : ℕ, Nat.card {x : CyclicTwistProduct 4 sdEx20Unit sdEx20Period // orderOf x=k} =
      if k=1 then 1 else if k=2 then 5 else if k=4 then 10 else if k=5 then 4 else 0 := by
  intro k
  let pair := cyclicTwistPairEquiv 4 sdEx20Unit sdEx20Period
  rw [Nat.card_congr (Equiv.subtypeEquiv (q:=fun p => sdEx20Class p=k) pair (fun x => by
    obtain ⟨a,j⟩ := x
    change orderOf (sdEx20 a.toAdd j.toAdd)=k ↔ sdEx20Class (a.toAdd,j.toAdd)=k
    rw [semidirectEx07OrderTwentyByCoordinates]; rfl))]
  have supported : ∀ p : ZMod 5 × ZMod 4, sdEx20Class p∈({1,2,4,5} : Finset ℕ) := by decide
  by_cases hk : k ∈ ({1,2,4,5} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> rw [Nat.card_eq_fintype_card] <;> decide
  · have no : IsEmpty {p : ZMod 5 × ZMod 4 // sdEx20Class p=k} := ⟨fun p => hk (p.property ▸ supported p.val)⟩
    let := no
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [hk.1,hk.2.1,hk.2.2.1,hk.2.2.2]

theorem semidirectEx07OrderTwentySevenCount :
    ∀ k : ℕ, Nat.card {x : CyclicTwistProduct 3 sdEx27Unit sdEx27Period // orderOf x=k} =
      if k=1 then 1 else if k=3 then 8 else if k=9 then 18 else 0 := by
  intro k
  let pair := cyclicTwistPairEquiv 3 sdEx27Unit sdEx27Period
  rw [Nat.card_congr (Equiv.subtypeEquiv (q:=fun p => sdEx27Class p=k) pair (fun x => by
    obtain ⟨a,j⟩ := x
    change orderOf (sdEx27 a.toAdd j.toAdd)=k ↔ sdEx27Class (a.toAdd,j.toAdd)=k
    rw [semidirectEx07OrderTwentySevenByCoordinates]; rfl))]
  have supported : ∀ p : ZMod 9 × ZMod 3, sdEx27Class p∈({1,3,9} : Finset ℕ) := by decide
  by_cases hk : k ∈ ({1,3,9} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> rw [Nat.card_eq_fintype_card] <;> decide
  · have no : IsEmpty {p : ZMod 9 × ZMod 3 // sdEx27Class p=k} := ⟨fun p => hk (p.property ▸ supported p.val)⟩
    let := no
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [hk.1,hk.2.1,hk.2.2]

end SemidirectExerciseOrders

end

section

section SemidirectExerciseCentres

private theorem sdExCyclicCentre {R : Type*} [CommRing R] {m : ℕ} [NeZero m] (hm : 1 < m)
    (u : Rˣ) (period : u^m=1) (x : R) (j : ZMod m) :
    twistPair m u period x j ∈ Subgroup.center (CyclicTwistProduct m u period) ↔
      u.val*x=x ∧ u.val^j.val=1 := by
  let φ := cyclicTwistAction m u period
  have act (k : ZMod m) (y : R) :
      ((φ (Multiplicative.ofAdd k)) (Multiplicative.ofAdd y)).toAdd=u.val^k.val*y :=
    congrArg (fun z : R => z*y) (map_pow (Units.coeHom R) u k.val)
  have gen : (1 : ZMod m).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]
  rw [semidirectCentreWhenBaseAbelian φ]
  constructor
  · rintro ⟨_,fixed,trivial⟩
    have fixes := congrArg Multiplicative.toAdd (fixed (Multiplicative.ofAdd (1 : ZMod m)))
    have identity := congrArg (fun f : MulAut (Multiplicative R) =>
      (f (Multiplicative.ofAdd 1)).toAdd) trivial
    change (φ (Multiplicative.ofAdd j) (Multiplicative.ofAdd 1)).toAdd = 1 at identity
    change (φ (Multiplicative.ofAdd (1 : ZMod m)) (Multiplicative.ofAdd x)).toAdd=x at fixes
    rw [act,gen,pow_one] at fixes
    rw [act,mul_one] at identity
    exact ⟨fixes,identity⟩
  · rintro ⟨fixed,trivial⟩
    refine ⟨Subgroup.mem_center_iff.mpr (fun k => mul_comm _ _),?_,?_⟩
    · intro k
      apply Multiplicative.toAdd.injective
      change ((φ (Multiplicative.ofAdd k.toAdd)) (Multiplicative.ofAdd x)).toAdd=x
      rw [act]
      induction k.toAdd.val with
      | zero => rw [pow_zero,one_mul]
      | succ n ih => rw [pow_succ',mul_assoc,ih,fixed]
    · apply MulEquiv.ext
      intro y
      apply Multiplicative.toAdd.injective
      change ((φ (Multiplicative.ofAdd j)) (Multiplicative.ofAdd y.toAdd)).toAdd=y.toAdd
      rw [act,trivial,one_mul]

private theorem sdExDihedralPeriod (n : ℕ) : (-1 : (ZMod n)ˣ)^2=1 := by simp

private def sdExDihedral (n : ℕ) (x : ZMod n) (j : ZMod 2) :=
  twistPair 2 (-1 : (ZMod n)ˣ) (sdExDihedralPeriod n) x j

private theorem sdExTwoTorsion {n : ℕ} [NeZero n] (x : ZMod n) :
    (2 : ZMod n)*x=0 ↔ x=0 ∨ (Even n ∧ x=(↑(n/2) : ZMod n)) := by
  have cast : ((2*x.val : ℕ) : ZMod n) = (2 : ZMod n)*x := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    rfl
  rw [← cast,ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    have low := ZMod.val_lt x
    have lim : k≤1 := by
      by_contra h
      have impossible : n*2≤n*k := Nat.mul_le_mul_left n (by omega)
      omega
    by_cases zero : k=0
    · left
      have : x.val=0 := by
        rw [zero,Nat.mul_zero] at hk
        omega
      exact (ZMod.natCast_zmod_val x).symm.trans (this ▸ Nat.cast_zero)
    · right
      have : n=2*x.val := by simpa [show k=1 by omega] using hk.symm
      have half : n/2 = x.val := by omega
      exact ⟨⟨x.val,by omega⟩,(ZMod.natCast_zmod_val x).symm.trans
        (congrArg (fun a : ℕ => (a : ZMod n)) half.symm)⟩
  · rintro (rfl|⟨⟨a,ha⟩,rfl⟩)
    · simp
    · have hpos : 0<n := Nat.pos_of_ne_zero (NeZero.ne _)
      have half : n/2<n := by omega
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt half,show 2*(n/2)=n by omega]

theorem semidirectEx08DihedralSmall (n : ℕ) (h : 1≤n ∧ n≤2) (x : ZMod n) (j : ZMod 2) :
    sdExDihedral n x j ∈ Subgroup.center (CyclicTwistProduct 2 (-1 : (ZMod n)ˣ) (sdExDihedralPeriod n)) := by
  have cases : n=1 ∨ n=2 := by omega
  rcases cases with rfl|rfl
  · exact (sdExCyclicCentre (by decide) _ _ _ _).mpr ((by decide : ∀ (x : ZMod 1) (j : ZMod 2),
      (-1 : ZMod 1)*x=x ∧ (-1 : ZMod 1)^j.val=1) x j)
  · exact (sdExCyclicCentre (by decide) _ _ _ _).mpr ((by decide : ∀ (x : ZMod 2) (j : ZMod 2),
      (-1 : ZMod 2)*x=x ∧ (-1 : ZMod 2)^j.val=1) x j)

theorem semidirectEx08DihedralCentre (n : ℕ) (h : 3≤n) (x : ZMod n) (j : ZMod 2) :
    sdExDihedral n x j ∈ Subgroup.center (CyclicTwistProduct 2 (-1 : (ZMod n)ˣ) (sdExDihedralPeriod n)) ↔
      (x=0 ∨ (Even n ∧ x=(↑(n/2) : ZMod n))) ∧ j=0 := by
  let : NeZero n := ⟨by omega⟩
  have oneNeNegOne : (-1 : ZMod n) ≠ 1 := by
    intro impossible
    have two : (2 : ZMod n)=0 := by
      calc
        _ = (1:ZMod n)+1 := by norm_num
        _ = 1+(-1) := by exact congrArg ((1 : ZMod n) + ·) impossible.symm
        _ = 0 := add_neg_cancel _
    have divides := (ZMod.natCast_eq_zero_iff 2 n).mp two
    exact (by omega : ¬ n≤2) (Nat.le_of_dvd (by decide) divides)
  have second : (-1 : ZMod n)^j.val=1 ↔ j=0 := by
    fin_cases j
    · change (-1 : ZMod n)^(0 : ℕ)=1 ↔ (0 : ZMod 2)=0
      simp
    · change (-1 : ZMod n)^1=1 ↔ (1 : ZMod 2)=0
      rw [pow_one]
      exact iff_of_false oneNeNegOne (by decide)
  have first : (-1 : ZMod n)*x=x ↔ (2 : ZMod n)*x=0 := by
    rw [neg_one_mul,two_mul]
    exact ⟨fun h => add_eq_zero_iff_eq_neg.mpr h.symm,
      fun h => (add_eq_zero_iff_eq_neg.mp h).symm⟩
  unfold sdExDihedral
  rw [sdExCyclicCentre (by decide)]
  change ((-1 : ZMod n)*x=x ∧ (-1 : ZMod n)^j.val=1) ↔ _
  rw [first,sdExTwoTorsion,second]

theorem semidirectEx08SevenThreeCentre (x : ZMod 7) (j : ZMod 3) :
    sdEx7 x j ∈ Subgroup.center (CyclicTwistProduct 3 sdEx7Unit sdEx7Period) ↔ x=0 ∧ j=0 := by
  unfold sdEx7
  rw [sdExCyclicCentre (by decide)]
  change ((2 : ZMod 7)*x=x ∧ (2 : ZMod 7)^j.val=1) ↔ _
  have xzero : (2 : ZMod 7)*x=x ↔ x=0 := by
    rw [two_mul]
    exact ⟨fun e => add_left_cancel (e.trans (add_zero _).symm),
      fun e => by rw [e,add_zero]⟩
  have jzero : ∀ j : ZMod 3, (2 : ZMod 7)^j.val=1 ↔ j=0 := by decide
  rw [xzero,jzero]

private theorem sdExFourFourPeriod : (-1 : (ZMod 4)ˣ)^4=1 := by decide

private def sdExFourFour (x : ZMod 4) (j : ZMod 4) :=
  twistPair 4 (-1 : (ZMod 4)ˣ) sdExFourFourPeriod x j

theorem semidirectEx08FourFourCentre (x j : ZMod 4) :
    sdExFourFour x j ∈ Subgroup.center (CyclicTwistProduct 4 (-1 : (ZMod 4)ˣ) sdExFourFourPeriod) ↔
      (x=0 ∨ x=2) ∧ (j=0 ∨ j=2) := by
  unfold sdExFourFour
  rw [sdExCyclicCentre (by decide)]
  exact and_congr
    ((by decide : ∀ x : ZMod 4, (-1 : ZMod 4)*x=x ↔ x=0 ∨ x=2) x)
    ((by decide : ∀ j : ZMod 4, (-1 : ZMod 4)^j.val=1 ↔ j=0 ∨ j=2) j)

end SemidirectExerciseCentres

end

section

section SemidirectExerciseActions

open Arche.Lessons.Homomorphisms.MapsFromCyclic
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev SemidirectExerciseCyclic (m : ℕ) := Multiplicative (ZMod m)

private def sdExCyclicGen (m : ℕ) : SemidirectExerciseCyclic m := Multiplicative.ofAdd 1

private theorem sdExCyclicGen_spans (m : ℕ) [NeZero m] :
    Subgroup.zpowers (sdExCyclicGen m)=⊤ := by
  apply eq_top_iff.mpr
  intro x _
  refine ⟨(x.toAdd.val : ℤ),?_⟩
  apply Multiplicative.toAdd.injective
  change ((sdExCyclicGen m)^((x.toAdd.val : ℕ) : ℤ)).toAdd = x.toAdd
  rw [zpow_natCast]
  change x.toAdd.val • (1 : ZMod m)=x.toAdd
  rw [Nat.smul_one_eq_cast,ZMod.natCast_zmod_val]

private noncomputable def sdExGeneratorImage {G : Type*} [Group G] (m : ℕ) [NeZero m] :
    (SemidirectExerciseCyclic m →* G) ≃ {x : G // x^m=1} :=
  (generatorImageEquiv (sdExCyclicGen m) (sdExCyclicGen_spans m)).trans
    (Equiv.subtypeEquivRight (fun _ => by
      change _ ^ addOrderOf (1 : ZMod m)=1 ↔ _
      rw [ZMod.addOrderOf_one]))

private theorem sdExGeneratorImage_apply {G : Type*} [Group G] (m : ℕ) [NeZero m]
    (f : SemidirectExerciseCyclic m →* G) : (sdExGeneratorImage m f).val=f (sdExCyclicGen m) := rfl

private def sdExTransportRoots {G H : Type*} [Group G] [Group H] (m : ℕ) (e : G ≃* H) :
    {x : G // x^m=1} ≃ {x : H // x^m=1} :=
  Equiv.subtypeEquiv e.toEquiv (fun x => by
    change x^m=1 ↔ (e x)^m=1
    rw [← map_pow, ← e.map_one, e.injective.eq_iff])

private noncomputable def sdExAutomorphismUnits (n : ℕ) [NeZero n] :
    MulAut (SemidirectExerciseCyclic n) ≃* (ZMod n)ˣ := by
  have pos : 0 < orderOf (sdExCyclicGen n) := by
    change 0<addOrderOf (1 : ZMod n)
    rw [ZMod.addOrderOf_one]
    exact Nat.pos_of_ne_zero (NeZero.ne _)
  have ord : orderOf (sdExCyclicGen n)=n := ZMod.addOrderOf_one _
  let units : (ZMod (orderOf (sdExCyclicGen n)))ˣ ≃* (ZMod n)ˣ := by rw [ord]
  exact (Arche.Lessons.Homomorphisms.AutOfCyclic.cyclicAutomorphismUnitsIso
    (sdExCyclicGen n) (sdExCyclicGen_spans n) pos).symm.trans units

private theorem sdExUnitsEightRoots (x : ZMod 8) :
    x^2=1 ↔ x=1 ∨ x=3 ∨ x=5 ∨ x=7 := by revert x; decide

private theorem sdExUnitsSevenRoots (x : ZMod 7) :
    x^3=1 ↔ x=1 ∨ x=2 ∨ x=4 := by revert x; decide

private noncomputable def sdExUnitRootsToRing {R : Type*} [CommMonoid R] (m : ℕ) (hm : 0 < m) :
    {u : Rˣ // u^m=1} ≃ {x : R // x^m=1} := by
  apply Equiv.ofBijective (fun u => ⟨u.val.val,(map_pow (Units.coeHom R) u.val m).symm.trans
    ((congrArg Units.val u.property).trans rfl)⟩)
  constructor
  · intro u v eq
    exact Subtype.ext (Units.ext (congrArg Subtype.val eq))
  · intro x
    have inverse : x.val*x.val^(m-1)=1 := by rw [← pow_succ',Nat.sub_add_cancel hm]; exact x.property
    let u : Rˣ := ⟨x.val,x.val^(m-1),inverse,by rw [mul_comm]; exact inverse⟩
    exact ⟨⟨u,Units.ext ((map_pow (Units.coeHom R) u m).trans x.property)⟩,Subtype.ext rfl⟩

theorem semidirectEx06FirstThreeCounts :
    Nat.card (SemidirectExerciseCyclic 2 →* MulAut (SemidirectExerciseCyclic 8))=4 ∧
    Nat.card (SemidirectExerciseCyclic 3 →* MulAut (SemidirectExerciseCyclic 7))=3 ∧
    Nat.card (SemidirectExerciseCyclic 4 →* MulAut (SemidirectExerciseCyclic 5))=4 := by
  have counts (n m : ℕ) [NeZero n] [NeZero m] :
      Nat.card (SemidirectExerciseCyclic m →* MulAut (SemidirectExerciseCyclic n)) =
      Nat.card {u : (ZMod n)ˣ // u^m=1} :=
    Nat.card_congr ((sdExGeneratorImage m).trans (sdExTransportRoots m (sdExAutomorphismUnits n)))
  rw [counts,counts,counts]
  refine ⟨?_,?_,?_⟩
  · rw [Nat.card_congr (sdExUnitRootsToRing 2 (by decide)),Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight sdExUnitsEightRoots)).trans (by decide)
  · rw [Nat.card_congr (sdExUnitRootsToRing 3 (by decide)),Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight sdExUnitsSevenRoots)).trans (by decide)
  · have card : Nat.card (ZMod 5)ˣ = 4 := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide
    have every (u : (ZMod 5)ˣ) : u^4=1 := by
      exact (congrArg (fun k : ℕ => u^k) card).symm.trans (pow_card_eq_one' (x:=u))
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv every)).trans card

private theorem sdExS3CubeRoots (x : AutomorphismsS3) :
    x^3=1 ↔ x=1 ∨ x=automorphismsS3cycle ∨ x=automorphismsS3cycle⁻¹ := by revert x; decide

theorem semidirectEx06KleinCount :
    Nat.card (SemidirectExerciseCyclic 3 →* MulAut AutomorphismsV4)=3 := by
  rw [Nat.card_congr ((sdExGeneratorImage 3).trans
    (sdExTransportRoots 3 automorphismsV4ByTable)),Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight sdExS3CubeRoots)).trans (by decide)

private def sdExTau : AutomorphismsS3 := automorphismsS3t12

private def sdExPsi : SemidirectExerciseCyclic 2 →* AutomorphismsS3 where
  toFun j := sdExTau^j.toAdd.val
  map_one' := by decide
  map_mul' := by
    change ∀ j k : ZMod 2, sdExTau^(j+k).val=sdExTau^j.val*sdExTau^k.val
    decide

private def sdExS3Action : SemidirectExerciseCyclic 2 →* MulAut AutomorphismsS3 :=
  MulAut.conj.comp sdExPsi

abbrev SemidirectEx10S3ByC2 := AutomorphismsS3 ⋊[sdExS3Action] SemidirectExerciseCyclic 2

theorem semidirectEx10InnerActionNontrivial :
    sdExS3Action (sdExCyclicGen 2) automorphismsS3cycle=automorphismsS3cycle⁻¹ ∧
      sdExS3Action (sdExCyclicGen 2) automorphismsS3cycle≠automorphismsS3cycle := by
  change sdExTau * automorphismsS3cycle * sdExTau⁻¹ = automorphismsS3cycle⁻¹ ∧
    sdExTau * automorphismsS3cycle * sdExTau⁻¹ ≠ automorphismsS3cycle
  constructor <;> decide

private def sdExInnerLeft : AutomorphismsS3 →* (AutomorphismsS3 × SemidirectExerciseCyclic 2) :=
  (MonoidHom.id _).prod (1 : AutomorphismsS3 →* SemidirectExerciseCyclic 2)

private def sdExInnerRight : SemidirectExerciseCyclic 2 →* (AutomorphismsS3 × SemidirectExerciseCyclic 2) :=
  sdExPsi.prod (MonoidHom.id _)

private theorem sdExInnerCompatibility (j : SemidirectExerciseCyclic 2) :
    sdExInnerLeft.comp (sdExS3Action j).toMonoidHom =
      (MulAut.conj (sdExInnerRight j)).toMonoidHom.comp sdExInnerLeft := by
  ext n
  · rfl
  · change (1 : SemidirectExerciseCyclic 2)=j*1*j⁻¹
    rw [mul_one,mul_inv_cancel]

private def sdExInnerTheta :
    SemidirectEx10S3ByC2 →* (AutomorphismsS3 × SemidirectExerciseCyclic 2) :=
  SemidirectProduct.lift sdExInnerLeft sdExInnerRight sdExInnerCompatibility

theorem semidirectEx10InnerThetaFormula (n : AutomorphismsS3) (j : SemidirectExerciseCyclic 2) :
    sdExInnerTheta ⟨n,j⟩=(n*sdExPsi j,j) := by
  change (n*sdExPsi j,1*j)=(n*sdExPsi j,j)
  rw [one_mul]

def semidirectEx10InnerActionDirectProduct :
    SemidirectEx10S3ByC2 ≃* (AutomorphismsS3 × SemidirectExerciseCyclic 2) where
  toFun := sdExInnerTheta
  invFun x := ⟨x.1*(sdExPsi x.2)⁻¹,x.2⟩
  left_inv x := by
    obtain ⟨n,j⟩ := x
    rw [semidirectEx10InnerThetaFormula]
    exact SemidirectProduct.ext (mul_inv_cancel_right _ _) rfl
  right_inv x := by
    rw [semidirectEx10InnerThetaFormula]
    exact Prod.ext (inv_mul_cancel_right _ _) rfl
  map_mul' := sdExInnerTheta.map_mul

theorem semidirectEx10InnerActionNoIdentityIso :
    ¬ ∃ e : (AutomorphismsS3 × SemidirectExerciseCyclic 2) ≃* SemidirectEx10S3ByC2,
      ∀ x, e x=⟨x.1,x.2⟩ := by
  intro e
  exact semidirectEx10InnerActionNontrivial.2
    ((semidirectEx10IdentityIsoIffTrivial sdExS3Action).mp e _ _)

theorem semidirectEx10InnerActionNewComplement (x : SemidirectEx10S3ByC2) :
    (semidirectEx10InnerActionDirectProduct x).1 = 1 ↔
      x=1 ∨ x=⟨sdExTau,sdExCyclicGen 2⟩ := by
  obtain ⟨n,j⟩ := x
  change (sdExInnerTheta ⟨n,j⟩).1 = 1 ↔ _
  rw [semidirectEx10InnerThetaFormula]
  have cases : j=1 ∨ j=sdExCyclicGen 2 := by revert j; decide
  rcases cases with rfl|rfl
  · have neq : (⟨n,1⟩ : SemidirectEx10S3ByC2) ≠ ⟨sdExTau,sdExCyclicGen 2⟩ := by
      intro eq
      exact (by decide : (1 : SemidirectExerciseCyclic 2) ≠ sdExCyclicGen 2)
        (congrArg SemidirectProduct.right eq)
    simp only [map_one,mul_one,neq,or_false]
    exact ⟨fun h => SemidirectProduct.ext h rfl,congrArg SemidirectProduct.left⟩
  · have neq : (⟨n,sdExCyclicGen 2⟩ : SemidirectEx10S3ByC2) ≠ 1 := by
      intro eq
      exact (by decide : sdExCyclicGen 2 ≠ (1 : SemidirectExerciseCyclic 2))
        (congrArg SemidirectProduct.right eq)
    simp only [neq,false_or]
    change n * sdExTau=1 ↔ _
    have inv : sdExTau⁻¹=sdExTau := by decide
    rw [mul_eq_one_iff_eq_inv,inv]
    exact ⟨fun h => SemidirectProduct.ext h rfl,congrArg SemidirectProduct.left⟩

theorem semidirectEx10InnerActionComplementCommutes (n : AutomorphismsS3) :
    Commute (⟨sdExTau,sdExCyclicGen 2⟩ : SemidirectEx10S3ByC2) ⟨n,1⟩ := by
  have square : sdExTau*sdExTau=1 := by decide
  have inv : sdExTau⁻¹=sdExTau := by decide
  unfold Commute SemiconjBy
  apply SemidirectProduct.ext
  · change sdExTau*(sdExTau*n*sdExTau⁻¹) = n*sdExS3Action 1 sdExTau
    rw [inv,map_one,MulAut.one_apply,← mul_assoc,← mul_assoc,square,one_mul]
  · change sdExCyclicGen 2*1 = 1*sdExCyclicGen 2
    rw [mul_one,one_mul]

end SemidirectExerciseActions

end

section

section SemidirectExerciseEigenspaces

open Arche.Lessons.Products.ProductHomomorphisms

private abbrev SdExF3 := ZMod 3
private abbrev SdExPlane := SdExF3 × SdExF3
private abbrev SdExLin := SdExPlane ≃ₗ[SdExF3] SdExPlane
private abbrev SdExEigenLabels := {p : Fin 4 × Fin 4 // p.1≠p.2}

private def sdExRepresentative (i : Fin 4) : SdExPlane :=
  ![(1,0),(0,1),(1,1),(1,2)] i

private theorem sdExRepresentativeNonzero : ∀ i, sdExRepresentative i≠0 := by decide

private def sdExBasisMap (i j : Fin 4) : SdExPlane →ₗ[SdExF3] SdExPlane where
  toFun p := p.1 • sdExRepresentative i + p.2 • sdExRepresentative j
  map_add' x y := by
    change (x.1+y.1) • sdExRepresentative i + (x.2+y.2) • sdExRepresentative j = _
    simp only [add_smul]
    abel
  map_smul' a p := by
    change (a*p.1) • sdExRepresentative i + (a*p.2) • sdExRepresentative j =
      a • (p.1 • sdExRepresentative i+p.2 • sdExRepresentative j)
    rw [smul_add,mul_smul,mul_smul]

private theorem sdExBasisMapBijective (i j : Fin 4) (ne : i≠j) :
    Function.Bijective (sdExBasisMap i j) := by
  constructor
  · exact (by decide : ∀ i j : Fin 4, i≠j → ∀ x y : SdExPlane,
      x.1 • sdExRepresentative i + x.2 • sdExRepresentative j =
      y.1 • sdExRepresentative i + y.2 • sdExRepresentative j → x=y) i j ne
  · exact (by decide : ∀ i j : Fin 4, i≠j → ∀ v : SdExPlane, ∃ p : SdExPlane,
      p.1 • sdExRepresentative i + p.2 • sdExRepresentative j = v) i j ne

private noncomputable def sdExEigenBasis (i j : Fin 4) (ne : i≠j) : SdExLin :=
  LinearEquiv.ofBijective (sdExBasisMap i j) (sdExBasisMapBijective i j ne)

private theorem sdExEigenBasisFirst (i j : Fin 4) (ne : i≠j) :
    sdExEigenBasis i j ne (1,0)=sdExRepresentative i := by
  change (1 : SdExF3) • sdExRepresentative i+(0 : SdExF3) • sdExRepresentative j=_
  rw [one_smul,zero_smul,add_zero]

private theorem sdExEigenBasisSecond (i j : Fin 4) (ne : i≠j) :
    sdExEigenBasis i j ne (0,1)=sdExRepresentative j := by
  change (0 : SdExF3) • sdExRepresentative i+(1 : SdExF3) • sdExRepresentative j=_
  rw [zero_smul,one_smul,zero_add]

private def sdExDiagonalSigns : SdExLin where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv _p := Prod.ext rfl (neg_neg _)
  right_inv _p := Prod.ext rfl (neg_neg _)
  map_add' _x _y := Prod.ext rfl (neg_add _ _)
  map_smul' c p := Prod.ext rfl (smul_neg c p.2).symm

private def sdExScalarNeg : SdExLin where
  toFun p := -p
  invFun p := -p
  left_inv _ := neg_neg _
  right_inv _ := neg_neg _
  map_add' _ _ := neg_add _ _
  map_smul' c p := (smul_neg c p).symm

private noncomputable def sdExEigenAction (p : SdExEigenLabels) : SdExLin :=
  let b := sdExEigenBasis p.val.1 p.val.2 p.property
  b.symm.trans (sdExDiagonalSigns.trans b)

private theorem sdExEigenActionFirst (p : SdExEigenLabels) :
    sdExEigenAction p (sdExRepresentative p.val.1) = sdExRepresentative p.val.1 := by
  unfold sdExEigenAction
  simp only [LinearEquiv.trans_apply]
  rw [← sdExEigenBasisFirst p.val.1 p.val.2 p.property,LinearEquiv.symm_apply_apply]
  rfl

private theorem sdExEigenActionSecond (p : SdExEigenLabels) :
    sdExEigenAction p (sdExRepresentative p.val.2) = -sdExRepresentative p.val.2 := by
  unfold sdExEigenAction
  simp only [LinearEquiv.trans_apply]
  rw [← sdExEigenBasisSecond p.val.1 p.val.2 p.property,LinearEquiv.symm_apply_apply]
  exact (sdExEigenBasis p.val.1 p.val.2 p.property).map_neg (0,1)

private theorem sdExNoNegatedNonzero (v : SdExPlane) (ne : v≠0) : v ≠ -v :=
  (by decide : ∀ v : SdExPlane, v≠0 → v≠ -v) v ne

private theorem sdExLinearByTwoLines (i j : Fin 4) (ne : i≠j) (f g : SdExLin)
    (hi : f (sdExRepresentative i)=g (sdExRepresentative i))
    (hj : f (sdExRepresentative j)=g (sdExRepresentative j)) : f=g := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨p,hp⟩ := (sdExBasisMapBijective i j ne).2 v
  rw [← hp]
  change f (p.1 • sdExRepresentative i+p.2 • sdExRepresentative j) =
    g (p.1 • sdExRepresentative i+p.2 • sdExRepresentative j)
  simp only [map_add,map_smul,hi,hj]

private theorem sdExEigenActionNotScalar (p : SdExEigenLabels) :
    sdExEigenAction p ≠ 1 ∧ sdExEigenAction p ≠ sdExScalarNeg := by
  constructor
  · intro eq
    have h := sdExEigenActionSecond p
    rw [eq] at h
    exact sdExNoNegatedNonzero _ (sdExRepresentativeNonzero _) h
  · intro eq
    have h := sdExEigenActionFirst p
    rw [eq] at h
    change -sdExRepresentative p.val.1 = sdExRepresentative p.val.1 at h
    exact sdExNoNegatedNonzero _ (sdExRepresentativeNonzero _) h.symm

private theorem sdExEigenActionSquare (p : SdExEigenLabels) : (sdExEigenAction p)^2=1 := by
  apply sdExLinearByTwoLines p.val.1 p.val.2 p.property _ _
  · rw [pow_two]
    change sdExEigenAction p (sdExEigenAction p (sdExRepresentative p.val.1))=sdExRepresentative p.val.1
    rw [sdExEigenActionFirst,sdExEigenActionFirst]
  · rw [pow_two]
    change sdExEigenAction p (sdExEigenAction p (sdExRepresentative p.val.2))=sdExRepresentative p.val.2
    rw [sdExEigenActionSecond,map_neg,sdExEigenActionSecond,neg_neg]

private theorem sdExEigenRepresentative (f : SdExLin) (sign : SdExF3) (v : SdExPlane)
    (nonzero : v≠0) (eigen : f v=sign • v) :
    ∃ i : Fin 4, f (sdExRepresentative i)=sign • sdExRepresentative i := by
  have reps : ∀ v : SdExPlane, v≠0 → ∃ i : Fin 4, ∃ a : SdExF3,
      a≠0 ∧ v=a • sdExRepresentative i := by decide
  obtain ⟨i,a,ha,rfl⟩ := reps v nonzero
  refine ⟨i,?_⟩
  rw [map_smul,← mul_smul,mul_comm sign a,mul_smul] at eigen
  have choice : ∀ a : SdExF3, a≠0 → ∀ x y : SdExPlane, a • x = a • y → x=y := by decide
  exact choice a ha _ _ eigen

private theorem sdExEigenLabelsExist (f : SdExLin) (hs : f^2=1) (pos : f≠1) (neg : f≠sdExScalarNeg) :
    ∃ p : SdExEigenLabels, f=sdExEigenAction p := by
  have sq (v : SdExPlane) : f (f v)=v :=
    congrArg (fun g : SdExLin => g v) ((pow_two f).symm.trans hs)
  have wplus : ∃ v, v+f v≠0 := by
    by_contra no
    apply neg
    apply LinearEquiv.ext
    intro v
    change f v=-v
    have zero := not_exists.mp no v
    exact (add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm,not_not] using zero))
  have wminus : ∃ v, v-f v≠0 := by
    by_contra no
    apply pos
    apply LinearEquiv.ext
    intro v
    change f v=v
    exact (sub_eq_zero.mp (not_not.mp (not_exists.mp no v))).symm
  obtain ⟨v,hv⟩ := wplus
  obtain ⟨w,hw⟩ := wminus
  have hplus : f (v+f v) = (1 : SdExF3) • (v+f v) := by
    rw [map_add,sq,one_smul,add_comm]
  have hminus : f (w-f w) = (-1 : SdExF3) • (w-f w) := by
    rw [map_sub,sq,neg_one_smul,neg_sub]
  obtain ⟨i,hi⟩ := sdExEigenRepresentative f 1 (v+f v) hv hplus
  obtain ⟨j,hj⟩ := sdExEigenRepresentative f (-1) (w-f w) hw hminus
  rw [one_smul] at hi
  rw [neg_one_smul] at hj
  have ne : i≠j := by
    rintro rfl
    exact sdExNoNegatedNonzero _ (sdExRepresentativeNonzero _) (hi.symm.trans hj)
  let p : SdExEigenLabels := ⟨(i,j),ne⟩
  exact ⟨p,sdExLinearByTwoLines i j ne _ _
    (hi.trans (sdExEigenActionFirst p).symm) (hj.trans (sdExEigenActionSecond p).symm)⟩

private theorem sdExEigenActionInjective : Function.Injective sdExEigenAction := by
  intro p q eq
  have hpos : sdExEigenAction p (sdExRepresentative q.val.1)=sdExRepresentative q.val.1 := by
    rw [eq,sdExEigenActionFirst]
  have hneg : sdExEigenAction p (sdExRepresentative q.val.2)=-sdExRepresentative q.val.2 := by
    rw [eq,sdExEigenActionSecond]
  apply Subtype.ext
  apply Prod.ext
  · by_contra ne
    apply (sdExEigenActionNotScalar p).1
    exact sdExLinearByTwoLines p.val.1 q.val.1 ne _ _ (sdExEigenActionFirst p) hpos
  · by_contra ne
    apply (sdExEigenActionNotScalar p).2
    exact sdExLinearByTwoLines p.val.2 q.val.2 ne _ _ (sdExEigenActionSecond p) hneg

private noncomputable def sdExEigenCasesToInvolutions :
    Bool ⊕ SdExEigenLabels → {f : SdExLin // f^2=1}
  | Sum.inl false => ⟨1,one_pow _⟩
  | Sum.inl true => ⟨sdExScalarNeg,by
      rw [pow_two]
      exact LinearEquiv.ext fun v => neg_neg v⟩
  | Sum.inr p => ⟨sdExEigenAction p,sdExEigenActionSquare p⟩

private theorem sdExScalarNegNeOne : sdExScalarNeg ≠ 1 := by
  intro eq
  have h := congrArg (fun f : SdExLin => f (sdExRepresentative 0)) eq
  change -sdExRepresentative 0 = sdExRepresentative 0 at h
  exact sdExNoNegatedNonzero _ (sdExRepresentativeNonzero 0) h.symm

theorem semidirectEx06PlaneInvolutionsByEigenlines :
    Nat.card {f : SdExLin // f^2=1}=14 := by
  have inj : Function.Injective sdExEigenCasesToInvolutions := by
    intro x y he
    have e := congrArg Subtype.val he
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        cases a <;> cases b
        · rfl
        · exact False.elim (sdExScalarNegNeOne e.symm)
        · exact False.elim (sdExScalarNegNeOne e)
        · rfl
      | inr q =>
        cases a
        · exact False.elim ((sdExEigenActionNotScalar q).1 e.symm)
        · exact False.elim ((sdExEigenActionNotScalar q).2 e.symm)
    | inr p =>
      cases y with
      | inl b =>
        cases b
        · exact False.elim ((sdExEigenActionNotScalar p).1 e)
        · exact False.elim ((sdExEigenActionNotScalar p).2 e)
      | inr q => exact congrArg Sum.inr (sdExEigenActionInjective e)
  have surj : Function.Surjective sdExEigenCasesToInvolutions := by
    intro f
    by_cases h : f.val=1
    · exact ⟨Sum.inl false,Subtype.ext h.symm⟩
    by_cases h' : f.val=sdExScalarNeg
    · exact ⟨Sum.inl true,Subtype.ext h'.symm⟩
    obtain ⟨p,hp⟩ := sdExEigenLabelsExist f.val f.property h h'
    exact ⟨Sum.inr p,Subtype.ext hp.symm⟩
  let e := Equiv.ofBijective sdExEigenCasesToInvolutions ⟨inj,surj⟩
  exact (Nat.card_congr e.symm).trans (Nat.card_eq_fintype_card.trans (by decide))

private def sdExPlaneLinearization : MulAut (Multiplicative SdExPlane) ≃* SdExLin where
  toFun f :=
    let a : SdExPlane ≃+ SdExPlane := f.toAdditive
    { a with map_smul' := ZMod.map_smul a.toAddMonoidHom }
  invFun f := f.toAddEquiv.toMultiplicative
  left_inv _ := MulEquiv.ext fun _ => rfl
  right_inv _ := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem semidirectEx06TernaryPlaneCount :
    Nat.card (SemidirectExerciseCyclic 2 →* MulAut (Multiplicative SdExPlane))=14 := by
  rw [Nat.card_congr ((sdExGeneratorImage 2).trans (sdExTransportRoots 2 sdExPlaneLinearization))]
  exact semidirectEx06PlaneInvolutionsByEigenlines

end SemidirectExerciseEigenspaces

end

section

section PrimeOrderTwists

private theorem sd11Noncomm {R : Type*} [CommRing R] (m : ℕ) [NeZero m] (large : 1 < m)
    (t : R) (per : t^m=1) (nt : t≠1) :
    ∃ x y : ResidueTwistProduct m t per, x*y≠y*x := by
  let : Fact (1 < m) := ⟨large⟩
  refine ⟨residueTwistPair m t per 0 1,residueTwistPair m t per 1 0,?_⟩
  rw [residueTwistPairMul,residueTwistPairMul]
  simp only [ZMod.val_one,ZMod.val_zero,pow_one,pow_zero,mul_one,mul_zero,zero_add,add_zero]
  intro eq
  exact nt (twistPairInjective eq).1

theorem exercise11PrimeUnitTwistExistsExactlyWhenDivides (p q : ℕ) (pp : p.Prime) (qp : q.Prime) :
    (∃ u : (ZMod p)ˣ, orderOf u=q) ↔ q∣p-1 := by
  let : NeZero p := ⟨pp.ne_zero⟩
  have card : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime pp]
  constructor
  · rintro ⟨u,hu⟩
    have d := orderOf_dvd_natCard u
    rwa [hu,card] at d
  · intro d
    obtain ⟨u,hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime pp)
    rw [card] at hu
    have dp : 0 < (p-1) := by have := pp.two_le; omega
    let r := (p-1)/q
    have rp : 0 < r := Nat.div_pos (Nat.le_of_dvd dp d) qp.pos
    have fac : r*q=p-1 := Nat.div_mul_cancel d
    have dr : r ∣ orderOf u := hu ▸ ⟨q,fac.symm⟩
    refine ⟨u^r,?_⟩
    rw [orderOf_pow_of_dvd rp.ne' dr,hu,← fac,Nat.mul_comm r q,Nat.mul_div_cancel _ rp]

theorem exercise11TwistOrder55 :
    let T := ResidueTwistProduct 5 (3 : ZMod 11) (by decide)
    Nat.card T=55 ∧ ∃ x y : T, x*y≠y*x := by
  intro T
  have card : Nat.card T = 55 := by
    rw [Nat.card_congr (cyclicTwistPairEquiv 5
      (twistUnitOfPeriod 5 (3 : ZMod 11) (by decide)) (twistUnitOfPeriodPow 5 _ _)),
      Nat.card_prod,Nat.card_zmod,Nat.card_zmod]
  exact ⟨card,sd11Noncomm 5 (by decide) 3 (by decide) (by decide)⟩

theorem exercise11TwistOrder39 :
    let T := ResidueTwistProduct 3 (3 : ZMod 13) (by decide)
    Nat.card T=39 ∧ ∃ x y : T, x*y≠y*x := by
  intro T
  have card : Nat.card T = 39 := by
    rw [Nat.card_congr (cyclicTwistPairEquiv 3
      (twistUnitOfPeriod 3 (3 : ZMod 13) (by decide)) (twistUnitOfPeriodPow 3 _ _)),
      Nat.card_prod,Nat.card_zmod,Nat.card_zmod]
  exact ⟨card,sd11Noncomm 3 (by decide) 3 (by decide) (by decide)⟩

theorem exercise11TwistOrder57 :
    let T := ResidueTwistProduct 3 (7 : ZMod 19) (by decide)
    Nat.card T=57 ∧ ∃ x y : T, x*y≠y*x := by
  intro T
  have card : Nat.card T = 57 := by
    rw [Nat.card_congr (cyclicTwistPairEquiv 3
      (twistUnitOfPeriod 3 (7 : ZMod 19) (by decide)) (twistUnitOfPeriodPow 3 _ _)),
      Nat.card_prod,Nat.card_zmod,Nat.card_zmod]
  exact ⟨card,sd11Noncomm 3 (by decide) 7 (by decide) (by decide)⟩

theorem exercise11AllAdmissibleNontrivialTwists :
    (Finset.univ.filter fun t : ZMod 11 => t^5=1 ∧ t≠1)={3,4,5,9} ∧
    (Finset.univ.filter fun t : ZMod 13 => t^3=1 ∧ t≠1)={3,9} ∧
    (Finset.univ.filter fun t : ZMod 19 => t^3=1 ∧ t≠1)={7,11} := by decide

private theorem sd11FactorFifteen (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (h : a*b=15) :
    (a=3 ∧ b=5) ∨ (a=5 ∧ b=3) := by
  have aa : a < 16 := Nat.lt_succ_iff.mpr (Nat.le_of_dvd (by decide) ⟨b,h.symm⟩)
  have bb : b < 16 := Nat.lt_succ_iff.mpr (Nat.le_of_dvd (by decide) ⟨a,(h.symm.trans (Nat.mul_comm a b))⟩)
  exact (by decide : ∀ a b : Fin 16, 1 < a.val → 1 < b.val → a.val*b.val=15 →
    (a.val=3 ∧ b.val=5) ∨ (a.val=5 ∧ b.val=3)) ⟨a,aa⟩ ⟨b,bb⟩ ha hb h

private theorem sd11TrivialOfCoprime {N H : Type*} [Group N] [Finite N] [Group H] [Finite H]
    (φ : H →* MulAut N) (co : (Nat.card H).Coprime (Nat.card (MulAut N))) : φ=1 := by
  apply MonoidHom.ext
  intro h
  have a : orderOf (φ h) ∣ Nat.card H := (orderOf_map_dvd φ h).trans (orderOf_dvd_natCard h)
  have b : orderOf (φ h) ∣ Nat.card (MulAut N) := orderOf_dvd_natCard (φ h)
  have d := Nat.dvd_gcd a b
  rw [co.gcd_eq_one] at d
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)

theorem exercise11OrderFifteenOnlyTrivialAction {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) (nN : 1 < Nat.card N) (nH : 1 < Nat.card H)
    (size : Nat.card (N ⋊[φ] H)=15) : φ=1 ∧ IsCyclic (N ⋊[φ] H) := by
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod] at size
  have factor := sd11FactorFifteen _ _ nN nH size
  have pn : (Nat.card N).Prime := by rcases factor with h|h <;> rw [h.1] <;> decide
  have ph : (Nat.card H).Prime := by rcases factor with h|h <;> rw [h.2] <;> decide
  let pn' : Fact (Nat.Prime (Nat.card N)) := ⟨pn⟩
  let ph' : Fact (Nat.Prime (Nat.card H)) := ⟨ph⟩
  let ncyc : IsCyclic N := isCyclic_of_prime_card rfl
  let hcyc : IsCyclic H := isCyclic_of_prime_card rfl
  have trivial : φ=1 := by
    apply sd11TrivialOfCoprime
    rw [IsCyclic.card_mulAut,Nat.totient_prime pn]
    rcases factor with h|h <;> rw [h.1,h.2] <;> decide
  refine ⟨trivial,?_⟩
  subst φ
  have coprime : (Nat.card N).Coprime (Nat.card H) := by
    rcases factor with h|h <;> rw [h.1,h.2] <;> decide
  let : IsCyclic (N × H) := (Group.isCyclic_prod_iff).mpr ⟨ncyc,hcyc,coprime⟩
  exact isCyclic_of_surjective (SemidirectProduct.mulEquivProd (N := N) (G := H)).symm
    (SemidirectProduct.mulEquivProd (N := N) (G := H)).symm.surjective

end PrimeOrderTwists

end

section

section MapsFromOrderTwentyOne
open Subgroup

theorem semidirectPeriodTwentyOne : (2 : ZMod 7)^3=1 := by decide
abbrev SemidirectOrderTwentyOne := ResidueTwistProduct 3 (2 : ZMod 7) semidirectPeriodTwentyOne

abbrev semidirectPairTwentyOne (x : ZMod 7) (j : ZMod 3) : SemidirectOrderTwentyOne :=
  residueTwistPair 3 2 semidirectPeriodTwentyOne x j

def exercise12Projection : SemidirectOrderTwentyOne →* Multiplicative (ZMod 3) :=
  SemidirectProduct.rightHom

theorem exercise12ProjectionFormula (x : ZMod 7) (j : ZMod 3) :
    exercise12Projection (semidirectPairTwentyOne x j)=Multiplicative.ofAdd j := rfl

theorem exercise12ProjectionSurjective : Function.Surjective exercise12Projection :=
  SemidirectProduct.rightHom_surjective

theorem exercise12HomIntoOrderSevenTrivial
    (θ : SemidirectOrderTwentyOne →* Multiplicative (ZMod 7)) : θ=1 := by
  let α := θ.comp (SemidirectProduct.inl : Multiplicative (ZMod 7) →* SemidirectOrderTwentyOne)
  let β := θ.comp (SemidirectProduct.inr : Multiplicative (ZMod 3) →* SemidirectOrderTwentyOne)
  let j : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let φ := cyclicTwistAction 3 (twistUnitOfPeriod 3 (2 : ZMod 7) semidirectPeriodTwentyOne)
    (twistUnitOfPeriodPow 3 _ _)
  have compat (x : Multiplicative (ZMod 7)) : α (φ j x)=α x := by
    have e := congrArg θ (SemidirectProduct.inl_aut (φ := φ) j x)
    change α (φ j x)=θ ((SemidirectProduct.inr j * SemidirectProduct.inl x) * SemidirectProduct.inr j⁻¹) at e
    rw [map_mul,map_mul,map_inv,mul_comm (θ (SemidirectProduct.inr j)) (θ (SemidirectProduct.inl x)),
      mul_assoc] at e
    change α (φ j x)=θ (SemidirectProduct.inl x)
    simpa using e
  have trivialA (x : Multiplicative (ZMod 7)) : α x=1 := by
    have act : φ j x=x*x := by
      apply Multiplicative.toAdd.injective
      change ((2 : ZMod 7)^(1 : ZMod 3).val) * x.toAdd=x.toAdd+x.toAdd
      rw [show (1 : ZMod 3).val=1 by decide,pow_one,two_mul]
    have e := compat x
    rw [act,map_mul] at e
    exact mul_eq_left.mp e
  have divide3 : Nat.card β.range ∣ 3 := (Subgroup.card_range_dvd β).trans (dvd_of_eq (Nat.card_zmod 3))
  have divide7 : Nat.card β.range ∣ 7 := β.range.card_subgroup_dvd_card.trans (dvd_of_eq (Nat.card_zmod 7))
  have card : Nat.card β.range=1 := Nat.dvd_one.mp ((Nat.dvd_gcd divide3 divide7).trans
    (dvd_of_eq (by decide : Nat.gcd 3 7=1)))
  have trivialB : β.range=⊥ := Subgroup.card_eq_one.mp card
  apply MonoidHom.ext
  intro x
  have xb : β x.right ∈ β.range := ⟨x.right,rfl⟩
  rw [trivialB,mem_bot] at xb
  calc
    θ x = θ (SemidirectProduct.inl x.left * SemidirectProduct.inr x.right) :=
      congrArg θ (SemidirectProduct.inl_left_mul_inr_right x).symm
    _ = α x.left * β x.right := map_mul θ _ _
    _ = (1 : SemidirectOrderTwentyOne →* Multiplicative (ZMod 7)) x := by rw [trivialA,xb,one_mul]; rfl

theorem exercise12NoSurjectionOntoOrderSeven
    (θ : SemidirectOrderTwentyOne →* Multiplicative (ZMod 7)) : ¬ Function.Surjective θ := by
  intro onto
  obtain ⟨x,h⟩ := onto (Multiplicative.ofAdd 1)
  rw [exercise12HomIntoOrderSevenTrivial θ] at h
  exact (by decide : (1 : ZMod 7)≠0) ((congrArg Multiplicative.toAdd h).symm)

end MapsFromOrderTwentyOne

end

section

section ConjugacyInCyclicTwists

variable {R : Type*} [CommRing R] (m : ℕ) [NeZero m] (t : R) (per : t^m=1)

theorem exercise13CyclicTwistConjugation (z x : R) (k j : ZMod m) :
    residueTwistPair m t per z k * residueTwistPair m t per x j *
      (residueTwistPair m t per z k)⁻¹ =
    residueTwistPair m t per (t^k.val*x+(1-t^j.val)*z) j := by
  rw [mul_inv_eq_iff_eq_mul,residueTwistPairMul,residueTwistPairMul]
  congr 1
  · ring
  · exact add_comm _ _

theorem exercise13CyclicTwistConjInside (x y : R) :
    IsConj (residueTwistPair m t per x 0) (residueTwistPair m t per y 0) ↔
      ∃ k : ZMod m, t^k.val*x=y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨b,k⟩,rfl⟩ :=
      (cyclicTwistPairEquiv m (twistUnitOfPeriod m t per) (twistUnitOfPeriodPow m t per)).symm.surjective z
    have e : residueTwistPair m t per b k * residueTwistPair m t per x 0 *
        (residueTwistPair m t per b k)⁻¹=residueTwistPair m t per y 0 := h
    rw [exercise13CyclicTwistConjugation] at e
    have er := (twistPairInjective e).1
    rw [ZMod.val_zero,pow_zero,sub_self,zero_mul,add_zero] at er
    exact ⟨k,er⟩
  · rintro ⟨k,h⟩
    refine ⟨residueTwistPair m t per 0 k,?_⟩
    rw [exercise13CyclicTwistConjugation,mul_zero,add_zero,h]

theorem exercise13CyclicTwistConjOutside {F : Type*} [Field F] (u : F) (per : u^m=1)
    (x y : F) (j k : ZMod m) (nontrivial : u^j.val≠1) :
    IsConj (residueTwistPair m u per x j) (residueTwistPair m u per y k) ↔ j=k := by
  rw [isConj_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨b,l⟩,rfl⟩ :=
      (cyclicTwistPairEquiv m (twistUnitOfPeriod m u per) (twistUnitOfPeriodPow m u per)).symm.surjective z
    have e : residueTwistPair m u per b l * residueTwistPair m u per x j *
        (residueTwistPair m u per b l)⁻¹=residueTwistPair m u per y k := h
    rw [exercise13CyclicTwistConjugation] at e
    exact (twistPairInjective e).2
  · intro h
    subst k
    refine ⟨residueTwistPair m u per ((y-x)/(1-u^j.val)) 0,?_⟩
    rw [exercise13CyclicTwistConjugation,ZMod.val_zero,pow_zero,one_mul]
    have nz : 1-u^j.val≠0 := sub_ne_zero.mpr (Ne.symm nontrivial)
    rw [mul_comm (1-u^j.val),div_mul_cancel₀ _ nz,show x+(y-x)=y by ring]

theorem exercise13CyclicTwistProjectionSeparates (x y : R) (j k : ZMod m)
    (conj : IsConj (residueTwistPair m t per x j) (residueTwistPair m t per y k)) : j=k := by
  have e := (SemidirectProduct.rightHom :
    ResidueTwistProduct m t per →* Multiplicative (ZMod m)).map_isConj conj
  exact Multiplicative.ofAdd.injective (isConj_iff_eq.mp e)

end ConjugacyInCyclicTwists

section ConcreteConjugacyTables
private theorem sd13Period7 : (2 : ZMod 7)^3=1 := by decide
theorem semidirectPeriodTwenty : (2 : ZMod 5)^4=1 := by decide
abbrev SemidirectOrderTwenty := ResidueTwistProduct 4 (2 : ZMod 5) semidirectPeriodTwenty

private abbrev sd13Pair7 (p : ZMod 7 × ZMod 3) : ResidueTwistProduct 3 (2 : ZMod 7) sd13Period7 :=
  residueTwistPair 3 2 sd13Period7 p.1 p.2
private abbrev sd13Pair5 (p : ZMod 5 × ZMod 4) : SemidirectOrderTwenty :=
  residueTwistPair 4 2 semidirectPeriodTwenty p.1 p.2

private def sd13Class7 (p : ZMod 7 × ZMod 3) : Finset (ZMod 7 × ZMod 3) :=
  if p.2=0 then (Finset.univ.image fun k : ZMod 3 => ((2 : ZMod 7)^k.val*p.1,0))
  else Finset.univ.product {p.2}

private def sd13Class5 (p : ZMod 5 × ZMod 4) : Finset (ZMod 5 × ZMod 4) :=
  if p.2=0 then (Finset.univ.image fun k : ZMod 4 => ((2 : ZMod 5)^k.val*p.1,0))
  else Finset.univ.product {p.2}

theorem exercise13TwentyOneConjClass (p q : ZMod 7 × ZMod 3) :
    IsConj (sd13Pair7 p) (sd13Pair7 q) ↔ q∈sd13Class7 p := by
  rcases p with ⟨x,j⟩
  rcases q with ⟨y,k⟩
  by_cases zero : j=0
  · subst j
    rw [sd13Class7,ite_eq_left rfl,Finset.mem_image]
    by_cases qz : k=0
    · subst k
      simp only [Finset.mem_univ,true_and,Prod.mk.injEq,and_true]
      exact exercise13CyclicTwistConjInside 3 (2 : ZMod 7) sd13Period7 x y
    · constructor
      · intro h
        exact (qz (exercise13CyclicTwistProjectionSeparates 3 (2 : ZMod 7) sd13Period7 x y 0 k h).symm).elim
      · rintro ⟨l,_,hl⟩
        exact (qz (congrArg Prod.snd hl).symm).elim
  · have nz : (2 : ZMod 7)^j.val≠1 := (by decide : ∀ j : ZMod 3, j≠0 → (2 : ZMod 7)^j.val≠1) j zero
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    rw [sd13Class7,ite_eq_right zero]
    simpa [eq_comm] using exercise13CyclicTwistConjOutside 3 (2 : ZMod 7) sd13Period7 x y j k nz

theorem exercise13TwentyConjClass (p q : ZMod 5 × ZMod 4) :
    IsConj (sd13Pair5 p) (sd13Pair5 q) ↔ q∈sd13Class5 p := by
  rcases p with ⟨x,j⟩
  rcases q with ⟨y,k⟩
  by_cases zero : j=0
  · subst j
    rw [sd13Class5,ite_eq_left rfl,Finset.mem_image]
    by_cases qz : k=0
    · subst k
      simp only [Finset.mem_univ,true_and,Prod.mk.injEq,and_true]
      exact exercise13CyclicTwistConjInside 4 (2 : ZMod 5) semidirectPeriodTwenty x y
    · constructor
      · intro h
        exact (qz (exercise13CyclicTwistProjectionSeparates 4 (2 : ZMod 5) semidirectPeriodTwenty x y 0 k h).symm).elim
      · rintro ⟨l,_,hl⟩
        exact (qz (congrArg Prod.snd hl).symm).elim
  · have nz : (2 : ZMod 5)^j.val≠1 := (by decide : ∀ j : ZMod 4, j≠0 → (2 : ZMod 5)^j.val≠1) j zero
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [sd13Class5,ite_eq_right zero]
    simpa [eq_comm] using exercise13CyclicTwistConjOutside 4 (2 : ZMod 5) semidirectPeriodTwenty x y j k nz

theorem exercise13TwentyOneClassEquation :
    (Finset.univ.image sd13Class7) =
      {{(0,0)},{(1,0),(2,0),(4,0)},{(3,0),(5,0),(6,0)},
        Finset.univ.product {1},Finset.univ.product {2}} ∧
    (∑ A ∈ Finset.univ.image sd13Class7, A.card)=21 ∧ 21=1+3+3+7+7 := by decide

theorem exercise13TwentyClassEquation :
    (Finset.univ.image sd13Class5) =
      {{(0,0)},{(1,0),(2,0),(3,0),(4,0)},
        Finset.univ.product {1},Finset.univ.product {2},Finset.univ.product {3}} ∧
    (∑ A ∈ Finset.univ.image sd13Class5, A.card)=20 ∧ 20=1+4+5+5+5 := by decide

end ConcreteConjugacyTables

end

section

section CentralizingTheNormalFactor
open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev sd14Left {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    Subgroup (N ⋊[φ] H) := SemidirectProduct.inl.range

theorem exercise14FaithfulAbelianFactorSelfCentralizing {N H : Type*} [CommGroup N] [Group H]
    (φ : H →* MulAut N) (faithful : Function.Injective φ) :
    centralizer (sd14Left φ : Set (N ⋊[φ] H))=sd14Left φ := by
  apply le_antisymm
  · intro x hx
    have acts (m : N) : φ x.right m = m := by
      have eq := congrArg SemidirectProduct.left
        ((mem_centralizer_iff.mp hx) (SemidirectProduct.inl m) ⟨m,rfl⟩)
      change m*φ 1 x.left=x.left*φ x.right m at eq
      rw [map_one,MulAut.one_apply,mul_comm m x.left] at eq
      exact (mul_left_cancel eq).symm
    have f : φ x.right=φ 1 := by
      rw [map_one]
      exact MulEquiv.ext acts
    change x ∈ SemidirectProduct.inl.range
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact faithful f
  · rintro x ⟨n,rfl⟩
    rw [mem_centralizer_iff]
    rintro y ⟨m,rfl⟩
    rw [← map_mul,← map_mul,mul_comm]

private abbrev Sq14S3 := Equiv.Perm (Fin 3)
private abbrev sd14TrivialS3 : PUnit →* MulAut Sq14S3 := 1

theorem exercise14NonabelianCounterexample :
    Function.Injective sd14TrivialS3 ∧
    sd14Left sd14TrivialS3=⊤ ∧
    centralizer (sd14Left sd14TrivialS3 : Set (Sq14S3 ⋊[sd14TrivialS3] PUnit))=⊥ := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_,?_⟩
  · apply top_unique
    intro x _
    exact ⟨x.left,SemidirectProduct.ext rfl (Subsingleton.elim _ _)⟩
  · apply bot_unique
    intro x hx
    have c : x.left ∈ center Sq14S3 := by
      apply mem_center_iff.mpr
      intro m
      have eq := congrArg SemidirectProduct.left
        ((mem_centralizer_iff.mp hx) (SemidirectProduct.inl m) ⟨m,rfl⟩)
      exact eq
    rw [automorphismsS3CentreTrivial,mem_bot] at c
    exact mem_bot.mpr (SemidirectProduct.ext c (Subsingleton.elim _ _))

private abbrev Sd14C (n : ℕ) := Multiplicative (ZMod n)
private abbrev sd14TrivialC3 : Sd14C 2 →* MulAut (Sd14C 3) := 1

theorem exercise14NonfaithfulCounterexample :
    ¬ Function.Injective sd14TrivialC3 ∧
    centralizer (sd14Left sd14TrivialC3 : Set (Sd14C 3 ⋊[sd14TrivialC3] Sd14C 2))=⊤ ∧
    sd14Left sd14TrivialC3≠⊤ := by
  let b : Sd14C 2 := Multiplicative.ofAdd 1
  have bn : b≠1 := by decide
  refine ⟨fun inject => bn (inject rfl),?_,?_⟩
  · apply top_unique
    intro x _
    apply mem_centralizer_iff.mpr
    intro y _
    apply SemidirectProduct.ext
    · change y.left*x.left=x.left*y.left
      exact mul_comm _ _
    · change y.right*x.right=x.right*y.right
      exact mul_comm _ _
  · intro top
    have m : (SemidirectProduct.inr b : Sd14C 3 ⋊[sd14TrivialC3] Sd14C 2) ∈ sd14Left sd14TrivialC3 :=
      top.symm ▸ mem_top _
    obtain ⟨a,eq⟩ := m
    exact bn (congrArg SemidirectProduct.right eq).symm

end CentralizingTheNormalFactor

end

section

section InvolutiveTwists

open Subgroup

def semidirectSquareUnit {R : Type*} [CommRing R] (t : R) (sq : t^2=1) : Rˣ :=
  Units.ofPowEqOne t 2 sq (by decide)

theorem semidirectSquareUnit_val {R : Type*} [CommRing R] (t : R) (sq : t^2=1) :
    (semidirectSquareUnit t sq).val=t := rfl

theorem semidirectSquareUnit_period {R : Type*} [CommRing R] (t : R) (sq : t^2=1) :
    (semidirectSquareUnit t sq)^2=1 := by
  apply Units.ext
  exact (map_pow (Units.coeHom R) (semidirectSquareUnit t sq) 2).trans sq

abbrev InvolutiveTwist {R : Type*} [CommRing R] (t : R) (sq : t^2=1) :=
  CyclicTwistProduct 2 (semidirectSquareUnit t sq) (semidirectSquareUnit_period t sq)

def involutiveTwistPair {R : Type*} [CommRing R] (t : R) (sq : t^2=1) (x : R) (j : ZMod 2) :
    InvolutiveTwist t sq :=
  twistPair 2 _ _ x j

private theorem sd18Binary (j : ZMod 2) : j=0 ∨ j=1 :=
  (by decide : ∀ j : ZMod 2, j=0 ∨ j=1) j
private theorem sd18OneVal : (1 : ZMod 2).val=1 := by decide
private theorem sd18OneAdd : (1 : ZMod 2)+1=0 := by decide

theorem involutiveTwistPairMul0 {R : Type*} [CommRing R] (t : R) (sq : t^2=1) (x y : R) (k : ZMod 2) :
    involutiveTwistPair t sq x 0 * involutiveTwistPair t sq y k=involutiveTwistPair t sq (x+y) k := by
  unfold involutiveTwistPair
  rw [twistPairMul]
  simp [ZMod.val_zero]

theorem involutiveTwistPairMul1 {R : Type*} [CommRing R] (t : R) (sq : t^2=1) (x y : R) (k : ZMod 2) :
    involutiveTwistPair t sq x 1 * involutiveTwistPair t sq y k=involutiveTwistPair t sq (x+t*y) (1+k) := by
  unfold involutiveTwistPair
  rw [twistPairMul]
  simp [sd18OneVal,semidirectSquareUnit_val]

private theorem sd18PairZero {R : Type*} [CommRing R] (t : R) (sq : t^2=1) :
    (1 : InvolutiveTwist t sq)=involutiveTwistPair t sq 0 0 := rfl

private abbrev sd18PairsEquiv {R : Type*} [CommRing R] (t : R) (sq : t^2=1) :
    InvolutiveTwist t sq ≃ R × ZMod 2 :=
  cyclicTwistPairEquiv 2 _ _

private instance sd18Fintype {R : Type*} [CommRing R] [Fintype R] (t : R) (sq : t^2=1) :
    Fintype (InvolutiveTwist t sq) := Fintype.ofEquiv _ (sd18PairsEquiv t sq).symm

private def sd18Rotations {R : Type*} [CommRing R] (t : R) (sq : t^2=1) : Subgroup (InvolutiveTwist t sq) :=
  SemidirectProduct.inl.range

private theorem sd18RotationMem {R : Type*} [CommRing R] {t : R} {sq : t^2=1} (g : InvolutiveTwist t sq) :
    g ∈ sd18Rotations t sq ↔ g.right.toAdd=0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨g.left,SemidirectProduct.ext rfl (Multiplicative.toAdd.injective h.symm)⟩

private theorem sd18RotationCard (n : ℕ) (t : ZMod n) (sq : t^2=1) :
    Nat.card (sd18Rotations t sq)=n :=
  (Nat.card_congr (MonoidHom.ofInjective
    (f := (SemidirectProduct.inl : Multiplicative (ZMod n) →* InvolutiveTwist t sq))
    SemidirectProduct.inl_injective).symm.toEquiv).trans (Nat.card_zmod n)

private theorem sd18FirstGenOrder (n : ℕ) (t : ZMod n) (sq : t^2=1) :
    orderOf (involutiveTwistPair t sq 1 0)=n := by
  change orderOf (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod n)) : InvolutiveTwist t sq)=n
  rw [orderOf_injective _ SemidirectProduct.inl_injective]
  exact ZMod.addOrderOf_one n

private theorem sd18FirstGenPowers (n : ℕ) (t : ZMod n) (sq : t^2=1) (k : ℤ) :
    (involutiveTwistPair t sq 1 0)^k=involutiveTwistPair t sq (k : ZMod n) 0 := by
  change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod n)) : InvolutiveTwist t sq)^k=
    SemidirectProduct.inl (Multiplicative.ofAdd (k : ZMod n))
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  change k • (1 : ZMod n)=(k : ZMod n)
  simp

private theorem sd18NegSq (n : ℕ) : (-1 : ZMod n)^2=1 := by simp

private theorem sd18DihedralReflection (n : ℕ) (x : ZMod n) :
    (involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) x 1)^2=1 := by
  calc
    _ = involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) x 1 *
        involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) x 1 := pow_two _
    _ = _ := by
      rw [involutiveTwistPairMul1,sd18OneAdd]
      simp [← sd18PairZero]

theorem exercise18TwistNonabelian {n : ℕ} (t : ZMod n) (sq : t^2=1) (nontrivial : t≠1) :
    ∃ x y : InvolutiveTwist t sq, x*y≠y*x := by
  refine ⟨involutiveTwistPair t sq 0 1,involutiveTwistPair t sq 1 0,?_⟩
  rw [involutiveTwistPairMul1,involutiveTwistPairMul0]
  simp only [mul_one,zero_add,add_zero]
  intro eq
  exact nontrivial (twistPairInjective eq).1

theorem exercise18TwistNotDihedral {n : ℕ} (hn : 3 ≤ n) (t : ZMod n) (sq : t^2=1)
    (notNeg : t≠-1) :
    ¬ Nonempty (InvolutiveTwist t sq ≃* InvolutiveTwist (-1 : ZMod n) (sd18NegSq n)) := by
  let : NeZero n := ⟨by omega⟩
  rintro ⟨e⟩
  let D := InvolutiveTwist (-1 : ZMod n) (sd18NegSq n)
  let A := sd18Rotations t sq
  let B := sd18Rotations (-1 : ZMod n) (sd18NegSq n)
  let r := involutiveTwistPair t sq 1 0
  have rOrder : orderOf (e r)=n :=
    (orderOf_injective e.toMonoidHom e.injective r).trans (sd18FirstGenOrder n t sq)
  have rIn : e r ∈ B := by
    obtain ⟨⟨x,j⟩,eq⟩ := (sd18PairsEquiv (-1 : ZMod n) (sd18NegSq n)).symm.surjective (e r)
    have pair : involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) x j=e r := eq
    by_cases h : j=0
    · exact (sd18RotationMem (e r)).mpr (by rw [← pair]; exact h)
    · have hOne := (sd18Binary j).resolve_left h
      rw [hOne] at pair
      have pow : (e r)^2=1 := pair ▸ sd18DihedralReflection n x
      have dvd : n ∣ 2 := rOrder ▸ orderOf_dvd_iff_pow_eq_one.mpr pow
      exact ((by omega : ¬n ≤ 2) (Nat.le_of_dvd (by decide) dvd)).elim
  have le : A.map e.toMonoidHom ≤ B := by
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective z.toAdd
    have eq : r^k=(SemidirectProduct.inl z : InvolutiveTwist t sq) := by
      rw [show r^k=involutiveTwistPair t sq (k : ZMod n) 0 from sd18FirstGenPowers n t sq k,hk]
      rfl
    change e (SemidirectProduct.inl z) ∈ B
    rw [← eq,map_zpow]
    exact B.zpow_mem rIn _
  have full : A.map e.toMonoidHom=B := by
    apply Subgroup.eq_of_le_of_card_ge le
    rw [← Nat.card_congr (A.equivMapOfInjective e.toMonoidHom e.injective).toEquiv]
    exact le_of_eq ((sd18RotationCard n _ _).trans (sd18RotationCard n _ _).symm)
  let special := involutiveTwistPair t sq 1 1
  obtain ⟨⟨y,k⟩,he⟩ := (sd18PairsEquiv (-1 : ZMod n) (sd18NegSq n)).symm.surjective (e special)
  have p : involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) y k=e special := he
  have k1 : k=1 := by
    apply (sd18Binary k).resolve_left
    intro k0
    have mem : e special ∈ B := (sd18RotationMem _).mpr (by rw [← p]; exact k0)
    rw [← full] at mem
    obtain ⟨x,hx,xe⟩ := mem
    have xs : x=special := e.injective xe
    have wrong := (sd18RotationMem special).mp (xs ▸ hx)
    exact one_ne_zero wrong
  rw [k1] at p
  have po : (e special)^2=1 := p ▸ sd18DihedralReflection n y
  have sp : special^2=1 := e.injective (by rw [map_pow,po,map_one])
  rw [pow_two,involutiveTwistPairMul1,sd18OneAdd,mul_one,sd18PairZero] at sp
  have z : 1+t=0 := (twistPairInjective sp).1
  exact notNeg (by linear_combination z)


private def sd18CRTDecompose {p q : ℕ} (co : p.Coprime q)
    (t : ZMod (p*q)) (sq : t^2=1) (u : ZMod p) (usq : u^2=1)
    (left : (ZMod.chineseRemainder co t).1=u) (right : (ZMod.chineseRemainder co t).2=1) :
    InvolutiveTwist t sq ≃* InvolutiveTwist u usq × Multiplicative (ZMod q) := by
  let e := ZMod.chineseRemainder co
  let f : ZMod (p*q) →+* ZMod p := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (p*q) →+* ZMod q := (RingHom.snd _ _).comp e.toRingHom
  refine
    { toFun := fun x => (involutiveTwistPair u usq (f x.left.toAdd) x.right.toAdd,
        Multiplicative.ofAdd (g x.left.toAdd))
      invFun := fun x => involutiveTwistPair t sq (e.symm (x.1.left.toAdd,x.2.toAdd)) x.1.right.toAdd
      left_inv := fun x => SemidirectProduct.ext (congrArg Multiplicative.ofAdd (e.symm_apply_apply _)) rfl
      right_inv := ?_
      map_mul' := ?_ }
  · rintro ⟨x,y⟩
    have eq := e.apply_symm_apply (x.left.toAdd,y.toAdd)
    exact Prod.ext (SemidirectProduct.ext (congrArg Multiplicative.ofAdd (congrArg Prod.fst eq)) rfl)
      (congrArg Multiplicative.ofAdd (congrArg Prod.snd eq))
  · intro x y
    obtain ⟨⟨a,j⟩,rfl⟩ := (sd18PairsEquiv t sq).symm.surjective x
    obtain ⟨⟨b,k⟩,rfl⟩ := (sd18PairsEquiv t sq).symm.surjective y
    have fl : f t=u := left
    have gr : g t=1 := right
    change (involutiveTwistPair u usq (f (involutiveTwistPair t sq a j * involutiveTwistPair t sq b k).left.toAdd)
        (involutiveTwistPair t sq a j * involutiveTwistPair t sq b k).right.toAdd,
        Multiplicative.ofAdd (g (involutiveTwistPair t sq a j * involutiveTwistPair t sq b k).left.toAdd)) =
      (involutiveTwistPair u usq (f a) j * involutiveTwistPair u usq (f b) k,
        Multiplicative.ofAdd (g a + g b))
    rcases sd18Binary j with rfl|rfl
    · rw [involutiveTwistPairMul0,involutiveTwistPairMul0]
      exact Prod.ext (congrArg (fun x => involutiveTwistPair u usq x k) (f.map_add a b))
        (congrArg Multiplicative.ofAdd (g.map_add a b))
    · rw [involutiveTwistPairMul1,involutiveTwistPairMul1]
      have fEq : f (a+t*b)= f a+u*f b := by rw [map_add,map_mul,fl]
      have gEq : g (a+t*b)= g a+g b := by rw [map_add,map_mul,gr,one_mul]
      exact Prod.ext (congrArg (fun x => involutiveTwistPair u usq x (1+k)) fEq)
        (congrArg Multiplicative.ofAdd gEq)

theorem exercise18SquareRootsSmall :
    (Finset.univ.filter fun t : ZMod 8 => t^2=1) = {1,3,5,7} ∧
    (Finset.univ.filter fun t : ZMod 12 => t^2=1) = {1,5,7,11} ∧
    (Finset.univ.filter fun t : ZMod 15 => t^2=1) = {1,4,11,14} := by decide

def exercise18TwistTwelveFive :
    InvolutiveTwist (5 : ZMod 12) (by decide) ≃*
      InvolutiveTwist (-1 : ZMod 3) (by decide) × Multiplicative (ZMod 4) :=
  sd18CRTDecompose (p := 3) (q := 4) (by decide) 5 (by decide) (-1) (by decide) (by decide) (by decide)

def exercise18TwistTwelveSeven :
    InvolutiveTwist (7 : ZMod 12) (by decide) ≃*
      Multiplicative (ZMod 3) × InvolutiveTwist (-1 : ZMod 4) (by decide) :=
  (sd18CRTDecompose (p := 4) (q := 3) (by decide) 7 (by decide) (-1) (by decide) (by decide) (by decide)).trans
    MulEquiv.prodComm

def exercise18TwistFifteenFour :
    InvolutiveTwist (4 : ZMod 15) (by decide) ≃*
      Multiplicative (ZMod 3) × InvolutiveTwist (-1 : ZMod 5) (by decide) :=
  (sd18CRTDecompose (p := 5) (q := 3) (by decide) 4 (by decide) (-1) (by decide) (by decide) (by decide)).trans
    MulEquiv.prodComm

def exercise18TwistFifteenEleven :
    InvolutiveTwist (11 : ZMod 15) (by decide) ≃*
      InvolutiveTwist (-1 : ZMod 3) (by decide) × Multiplicative (ZMod 5) :=
  sd18CRTDecompose (p := 3) (q := 5) (by decide) 11 (by decide) (-1) (by decide) (by decide) (by decide)

private noncomputable def sd18CountInvolutions {G : Type*} [Group G] := Nat.card {x : G // orderOf x=2}

private theorem sd18CountInvolutionsBySquare {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    sd18CountInvolutions (G := G) = (Finset.univ.filter fun x : G => x^2=1 ∧ x≠1).card := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : {x : G // orderOf x=2} ≃ {x : G // x^2=1 ∧ x≠1} :=
    (Equiv.refl G).subtypeEquiv (fun _ => orderOf_eq_prime_iff)
  rw [sd18CountInvolutions,Nat.card_congr e]
  let E : {x : G // x^2=1 ∧ x≠1} ≃ (Finset.univ.filter fun x : G => x^2=1 ∧ x≠1) :=
    Equiv.subtypeEquivProp (funext fun x => propext (by simp))
  exact (Nat.card_congr E).trans (Nat.card_eq_finsetCard _)

theorem exercise18TwistEightInvolutionCounts :
    sd18CountInvolutions (G := InvolutiveTwist (3 : ZMod 8) (by decide))=5 ∧
    sd18CountInvolutions (G := InvolutiveTwist (5 : ZMod 8) (by decide))=3 ∧
    sd18CountInvolutions (G := InvolutiveTwist (7 : ZMod 8) (by decide))=9 := by
  simp only [sd18CountInvolutionsBySquare]
  decide

private theorem sd18CenterCardByCommutation {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (center G) = (Finset.univ.filter fun x : G => ∀ y : G, y*x=x*y).card := by
  let e : center G ≃ {x : G // ∀ y : G, y*x=x*y} :=
    (Equiv.refl G).subtypeEquiv (fun _ => mem_center_iff)
  rw [Nat.card_congr e]
  let E : {x : G // ∀ y : G, y*x=x*y} ≃ (Finset.univ.filter fun x : G => ∀ y : G, y*x=x*y) :=
    Equiv.subtypeEquivProp (funext fun x => propext (by simp))
  exact (Nat.card_congr E).trans (Nat.card_eq_finsetCard _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem exercise18TwistTwelveCenters :
    Nat.card (center (InvolutiveTwist (1 : ZMod 12) (by decide)))=24 ∧
    Nat.card (center (InvolutiveTwist (5 : ZMod 12) (by decide)))=4 ∧
    Nat.card (center (InvolutiveTwist (7 : ZMod 12) (by decide)))=6 ∧
    Nat.card (center (InvolutiveTwist (11 : ZMod 12) (by decide)))=2 := by
  simp only [sd18CenterCardByCommutation]
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem exercise18TwistFifteenCenters :
    Nat.card (center (InvolutiveTwist (1 : ZMod 15) (by decide)))=30 ∧
    Nat.card (center (InvolutiveTwist (4 : ZMod 15) (by decide)))=3 ∧
    Nat.card (center (InvolutiveTwist (11 : ZMod 15) (by decide)))=5 ∧
    Nat.card (center (InvolutiveTwist (14 : ZMod 15) (by decide)))=1 := by
  simp only [sd18CenterCardByCommutation]
  decide


private def sd18DihedralMap (n : ℕ) : DihedralGroup n →* InvolutiveTwist (-1 : ZMod n) (sd18NegSq n) where
  toFun := fun
    | DihedralGroup.r x => involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) x 0
    | DihedralGroup.sr x => involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (-x) 1
  map_one' := rfl
  map_mul' := by
    rintro (a|a) (b|b)
    · exact (involutiveTwistPairMul0 _ _ _ _ _).symm
    · change involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (-(b-a)) 1 =
        involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) a 0 *
        involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (-b) 1
      rw [involutiveTwistPairMul0,neg_sub,sub_eq_add_neg]
    · change involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (-(a+b)) 1 =
        involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (-a) 1 *
        involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) b 0
      rw [involutiveTwistPairMul1,add_zero,neg_one_mul,neg_add]
    · change involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (b-a) 0 =
        involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (-a) 1 *
        involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) (-b) 1
      rw [involutiveTwistPairMul1,sd18OneAdd,neg_one_mul,neg_neg,add_comm,← sub_eq_add_neg]

noncomputable def exercise18DihedralIsNegativeTwist (n : ℕ) :
    DihedralGroup n ≃* InvolutiveTwist (-1 : ZMod n) (sd18NegSq n) := by
  apply MulEquiv.ofBijective (sd18DihedralMap n)
  constructor
  · rintro (a|a) (b|b) eq
    · exact congrArg DihedralGroup.r (twistPairInjective eq).1
    · exact (zero_ne_one (twistPairInjective eq).2).elim
    · exact (one_ne_zero (twistPairInjective eq).2).elim
    · exact congrArg DihedralGroup.sr (neg_injective (twistPairInjective eq).1)
  · intro x
    obtain ⟨⟨a,j⟩,rfl⟩ := (sd18PairsEquiv (-1 : ZMod n) (sd18NegSq n)).symm.surjective x
    rcases sd18Binary j with rfl|rfl
    · exact ⟨DihedralGroup.r a,rfl⟩
    · exact ⟨DihedralGroup.sr (-a),congrArg (fun y => involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) y 1)
        (neg_neg a)⟩

theorem exercise18TwistNotDihedralGroup {n : ℕ} (hn : 3 ≤ n) (t : ZMod n) (sq : t^2=1)
    (notNeg : t≠-1) : ¬ Nonempty (InvolutiveTwist t sq ≃* DihedralGroup n) := by
  rintro ⟨e⟩
  exact exercise18TwistNotDihedral hn t sq notNeg ⟨e.trans (exercise18DihedralIsNegativeTwist n)⟩

private theorem sd18InvolutionsInvariant {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    sd18CountInvolutions (G := G)=sd18CountInvolutions (G := H) :=
  Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => (orderOf_injective e.toMonoidHom e.injective x).symm ▸ Iff.rfl))

theorem exercise18TwistEightDistinguished (t u : ZMod 8) (ts : t^2=1) (us : u^2=1)
    (ht : t∈({3,5,7} : Finset (ZMod 8))) (hu : u∈({3,5,7} : Finset (ZMod 8))) (diff : t≠u) :
    ¬ Nonempty (InvolutiveTwist t ts ≃* InvolutiveTwist u us) := by
  rintro ⟨e⟩
  have invariant := sd18InvolutionsInvariant e
  have ⟨c3,c5,c7⟩ := exercise18TwistEightInvolutionCounts
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
  rcases ht with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl
  all_goals first | exact diff rfl | omega

private theorem sd18TwistsByCenter {R : Type*} [CommRing R] {t u : R} {ts : t^2=1} {us : u^2=1}
    (different : Nat.card (center (InvolutiveTwist t ts))≠Nat.card (center (InvolutiveTwist u us))) :
    ¬ Nonempty (InvolutiveTwist t ts ≃* InvolutiveTwist u us) := by
  rintro ⟨e⟩
  have eq := Nat.card_congr ((center (InvolutiveTwist t ts)).equivMapOfInjective e.toMonoidHom e.injective).toEquiv
  rw [show (center (InvolutiveTwist t ts)).map e.toMonoidHom=center (InvolutiveTwist u us) from map_center_eq e] at eq
  exact different eq

theorem exercise18TwistTwelveDistinguished (t u : ZMod 12) (ts : t^2=1) (us : u^2=1) (diff : t≠u) :
    ¬ Nonempty (InvolutiveTwist t ts ≃* InvolutiveTwist u us) := by
  apply sd18TwistsByCenter
  have ⟨_,tab,_⟩ := exercise18SquareRootsSmall
  have ht : t∈({1,5,7,11} : Finset (ZMod 12)) := tab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,ts⟩
  have hu : u∈({1,5,7,11} : Finset (ZMod 12)) := tab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,us⟩
  have ⟨c1,c5,c7,c11⟩ := exercise18TwistTwelveCenters
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
  rcases ht with rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl
  all_goals first | exact (diff rfl).elim | omega

theorem exercise18TwistFifteenDistinguished (t u : ZMod 15) (ts : t^2=1) (us : u^2=1) (diff : t≠u) :
    ¬ Nonempty (InvolutiveTwist t ts ≃* InvolutiveTwist u us) := by
  apply sd18TwistsByCenter
  have ⟨_,_,tab⟩ := exercise18SquareRootsSmall
  have ht : t∈({1,4,11,14} : Finset (ZMod 15)) := tab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,ts⟩
  have hu : u∈({1,4,11,14} : Finset (ZMod 15)) := tab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,us⟩
  have ⟨c1,c4,c11,c14⟩ := exercise18TwistFifteenCenters
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
  rcases ht with rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl
  all_goals first | exact (diff rfl).elim | omega

end InvolutiveTwists

end

section

section DerivedSubgroupsOfTwists
open Subgroup
open scoped commutatorElement

theorem exercise15DerivedProjectsIntoDerived {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    _root_.commutator (N ⋊[φ] H) ≤
      (_root_.commutator H).comap SemidirectProduct.rightHom := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change SemidirectProduct.rightHom ⁅x,y⁆ ∈ _root_.commutator H
  rw [map_commutatorElement]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

theorem exercise15AbelianComplementBoundsDerived {N H : Type*} [Group N] [CommGroup H] (φ : H →* MulAut N) :
    _root_.commutator (N ⋊[φ] H) ≤ SemidirectProduct.inl.range := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  have h := exercise15DerivedProjectsIntoDerived φ
  rw [show _root_.commutator H=⊥ from commutator_eq_bot H] at h
  exact h

private abbrev Sd15D (n : ℕ) := InvolutiveTwist (-1 : ZMod n) (sd18NegSq n)
private abbrev sd15DPair (n : ℕ) (x : ZMod n) (j : ZMod 2) : Sd15D n :=
  involutiveTwistPair (-1 : ZMod n) (sd18NegSq n) x j

private theorem sd15DInvRotation (n : ℕ) (x : ZMod n) : (sd15DPair n x 0)⁻¹=sd15DPair n (-x) 0 :=
  inv_eq_of_mul_eq_one_right (by rw [involutiveTwistPairMul0,add_neg_cancel]; rfl)

private theorem sd15DInvReflection (n : ℕ) : (sd15DPair n 0 1)⁻¹=sd15DPair n 0 1 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact sd18DihedralReflection n 0)

theorem exercise15DihedralCommutatorCalculation (n : ℕ) (x : ZMod n) :
    ⁅sd15DPair n x 0,sd15DPair n 0 1⁆ = sd15DPair n (2*x) 0 := by
  rw [commutatorElement_def,sd15DInvRotation,sd15DInvReflection,involutiveTwistPairMul0,add_zero,
    involutiveTwistPairMul1,add_zero,neg_one_mul,neg_neg,involutiveTwistPairMul1,mul_zero,add_zero,sd18OneAdd,two_mul]

private abbrev sd15Doubles (n : ℕ) : Subgroup (Sd15D n) := zpowers (sd15DPair n 2 0)

private theorem sd15RotationZpow (n : ℕ) (x : ZMod n) (k : ℤ) :
    (sd15DPair n x 0)^k=sd15DPair n ((k : ZMod n)*x) 0 := by
  change (SemidirectProduct.inl (Multiplicative.ofAdd x) : Sd15D n)^k =
    SemidirectProduct.inl (Multiplicative.ofAdd ((k : ZMod n)*x))
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  change k • x=(k : ZMod n)*x
  exact zsmul_eq_mul _ _

private theorem sd15DoublesMembership (n : ℕ) (g : Sd15D n) :
    g ∈ sd15Doubles n ↔ ∃ x : ZMod n, sd15DPair n (2*x) 0=g := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp h
    exact ⟨k,by rw [sd15RotationZpow,mul_comm (k : ZMod n)]⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
    exact mem_zpowers_iff.mpr ⟨k,by rw [sd15RotationZpow,mul_comm (k : ZMod n)]⟩

private instance sd15DoublesNormal (n : ℕ) : (sd15Doubles n).Normal where
  conj_mem f hf g := by
    obtain ⟨x,rfl⟩ := (sd15DoublesMembership n f).mp hf
    obtain ⟨⟨z,k⟩,rfl⟩ := (sd18PairsEquiv (-1 : ZMod n) (sd18NegSq n)).symm.surjective g
    change residueTwistPair 2 (-1 : ZMod n) (sd18NegSq n) z k *
      residueTwistPair 2 (-1 : ZMod n) (sd18NegSq n) (2*x) 0 *
        (residueTwistPair 2 (-1 : ZMod n) (sd18NegSq n) z k)⁻¹ ∈ sd15Doubles n
    rw [exercise13CyclicTwistConjugation,ZMod.val_zero,pow_zero,sub_self,zero_mul,add_zero]
    exact (sd15DoublesMembership n _).mpr ⟨(-1 : ZMod n)^k.val*x,
      congrArg (fun y => sd15DPair n y 0) (by ring)⟩

theorem exercise15DihedralDerivedOrder (n : ℕ) [NeZero n] : Nat.card (sd15Doubles n)=n/n.gcd 2 := by
  rw [sd15Doubles,Nat.card_zpowers]
  change orderOf (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod n)) : Sd15D n)=_
  rw [orderOf_injective _ SemidirectProduct.inl_injective]
  exact ZMod.addOrderOf_coe 2 (NeZero.ne n)

private theorem sd15DihedralQuotientCard (n : ℕ) [NeZero n] :
    Nat.card (Sd15D n ⧸ sd15Doubles n)=2*n.gcd 2 := by
  have n0 := NeZero.pos n
  have prod := (sd15Doubles n).card_mul_index
  change Nat.card (sd15Doubles n) * Nat.card (Sd15D n ⧸ sd15Doubles n)=Nat.card (Sd15D n) at prod
  rw [exercise15DihedralDerivedOrder,Nat.card_congr (sd18PairsEquiv (-1 : ZMod n) (sd18NegSq n)),
    Nat.card_prod,Nat.card_zmod,Nat.card_zmod] at prod
  have div : n.gcd 2 ∣ n := Nat.gcd_dvd_left _ _
  have canc : (n/n.gcd 2) * (n.gcd 2)=n := Nat.div_mul_cancel div
  have positive : 0 < n/n.gcd 2 := Nat.div_pos (Nat.le_of_dvd n0 div) (Nat.gcd_pos_of_pos_left 2 n0)
  apply (Nat.mul_left_cancel_iff positive).mp
  calc
    _ = n*2 := prod
    _ = (n/n.gcd 2) * (2*n.gcd 2) := by
      conv_rhs => rw [mul_comm 2 (n.gcd 2),← mul_assoc,canc]

theorem exercise15DihedralDerived (n : ℕ) [NeZero n] :
    _root_.commutator (Sd15D n)=sd15Doubles n := by
  apply le_antisymm
  · have c := sd15DihedralQuotientCard n
    have d := Nat.gcd_dvd_right n 2
    have choices := (Nat.dvd_prime Nat.prime_two).mp d
    have comm : IsMulCommutative (Sd15D n ⧸ sd15Doubles n) := by
      rcases choices with one|two
      · rw [one,mul_one] at c
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        let : IsCyclic (Sd15D n ⧸ sd15Doubles n) := isCyclic_of_prime_card c
        infer_instance
      · rw [two] at c
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa only [pow_two] using c)
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (sd15Doubles n) ⁅x,y⁆=1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact comm.is_comm.comm _ _
  · intro g hg
    obtain ⟨x,rfl⟩ := (sd15DoublesMembership n g).mp hg
    rw [← exercise15DihedralCommutatorCalculation]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

private abbrev sd15P20 (x : ZMod 5) (k : ZMod 4) : SemidirectOrderTwenty :=
  residueTwistPair 4 2 semidirectPeriodTwenty x k

theorem exercise15OrderTwentyCommutatorCalculation (x : ZMod 5) :
    ⁅sd15P20 x 0,sd15P20 0 1⁆=sd15P20 (-x) 0 := by
  have invx : (sd15P20 x 0)⁻¹=sd15P20 (-x) 0 :=
    inv_eq_of_mul_eq_one_right (by rw [residueTwistPairMul]; simp; rfl)
  have inv1 : (sd15P20 0 1)⁻¹=sd15P20 0 3 := by decide
  rw [commutatorElement_def,invx,inv1]
  rw [residueTwistPairMul,residueTwistPairMul,residueTwistPairMul]
  congr 1
  · simp [show (1 : ZMod 4).val=1 by decide]; ring

theorem exercise15OrderTwentyDerived :
    _root_.commutator SemidirectOrderTwenty = (SemidirectProduct.inl :
      Multiplicative (ZMod 5) →* SemidirectOrderTwenty).range := by
  apply le_antisymm
  · exact exercise15AbelianComplementBoundsDerived _
  · rintro g ⟨x,rfl⟩
    change sd15P20 x.toAdd 0 ∈ _
    rw [← neg_neg x.toAdd,← exercise15OrderTwentyCommutatorCalculation]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

end DerivedSubgroupsOfTwists

end

section

section PrimePairOrders
open scoped BigOperators

theorem exercise16CyclicTwistPower {R : Type*} [CommRing R] (q : ℕ) [NeZero q]
    (t : R) (per : t^q=1) (x : R) (j : ZMod q) (k : ℕ) :
    (residueTwistPair q t per x j)^k =
      residueTwistPair q t per (x*(∑ i ∈ Finset.range k, (t^j.val)^i)) (k • j) := by
  let u := twistUnitOfPeriod q t per
  let hp := twistUnitOfPeriodPow q t per
  have action (l : ℕ) : t^(l • j).val=(t^j.val)^l := by
    have e := map_pow (cyclicTwistUnitPower q u hp) (Multiplicative.ofAdd j) l
    have ec := congrArg (Units.coeHom R) e
    change (↑(u^(l • j).val) : R)=↑((u^j.val)^l) at ec
    change (Units.coeHom R) (u^(l • j).val)=(Units.coeHom R) ((u^j.val)^l) at ec
    have vv : (Units.coeHom R) u=t := rfl
    simpa only [map_pow,vv] using ec
  induction k with
  | zero => rw [pow_zero,Finset.sum_range_zero,mul_zero,zero_nsmul]; rfl
  | succ k ih =>
    rw [pow_succ,ih,residueTwistPairMul,action,Finset.sum_range_succ,mul_add,succ_nsmul]
    congr 1
    rw [mul_comm (x : R) ((t^j.val)^k)]

private theorem sd16RotationNonzeroOrder (p q : ℕ) [Fact p.Prime] [NeZero q]
    (t : ZMod p) (per : t^q=1) (x : ZMod p) (nz : x≠0) :
    orderOf (residueTwistPair q t per x 0)=p := by
  change orderOf (SemidirectProduct.inl (Multiplicative.ofAdd x) : ResidueTwistProduct q t per)=p
  rw [orderOf_injective _ SemidirectProduct.inl_injective]
  change addOrderOf x=p
  apply addOrderOf_eq_prime
  · rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  · exact nz

theorem exercise16NonzeroTwistCoordinateOrder (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (t : ZMod p) (per : t^q=1) (exactOrder : orderOf (twistUnitOfPeriod q t per)=q)
    (x : ZMod p) (j : ZMod q) (jn : j≠0) :
    orderOf (residueTwistPair q t per x j)=q := by
  let u := t^j.val
  have un : u≠1 := by
    intro eq
    have e : (twistUnitOfPeriod q t per)^j.val=1 := by
      apply Units.ext
      exact (map_pow (Units.coeHom (ZMod p)) (twistUnitOfPeriod q t per) j.val).trans eq
    have d := orderOf_dvd_iff_pow_eq_one.mpr e
    rw [exactOrder] at d
    have zero := Nat.eq_zero_of_dvd_of_lt d j.val_lt
    apply jn
    exact ZMod.val_injective q (zero.trans ZMod.val_zero.symm)
  have uq : u^q=1 := by unfold u; rw [← pow_mul,Nat.mul_comm, pow_mul,per,one_pow]
  have geom : (∑ i ∈ Finset.range q, u^i)=0 := by
    have e := geom_sum_mul u q
    rw [uq,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr un)
  apply orderOf_eq_prime
  · rw [exercise16CyclicTwistPower]
    change residueTwistPair q t per (x*(∑ i ∈ Finset.range q, u^i)) (q • j)=_
    rw [geom,mul_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rfl
  · intro eq
    exact jn (congrArg (fun z : ResidueTwistProduct q t per => z.right.toAdd) eq)

private theorem sd16CardNonzero (m : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // x≠0} = m-1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· = (0 : ZMod m)),ZMod.card]
  let e : {x : ZMod m // x=0} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨0,rfl⟩,fun x => Subtype.ext x.property.symm,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_unit]

theorem exercise16PrimePairOrderDistribution (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (divides : q ∣ p-1) (t : ZMod p) (per : t^q=1)
    (exactOrder : orderOf (twistUnitOfPeriod q t per)=q) :
    Nat.card {g : ResidueTwistProduct q t per // orderOf g=1}=1 ∧
    Nat.card {g : ResidueTwistProduct q t per // orderOf g=p}=p-1 ∧
    Nat.card {g : ResidueTwistProduct q t per // orderOf g=q}=p*(q-1) ∧
    (∀ g : ResidueTwistProduct q t per, orderOf g=1 ∨ orderOf g=p ∨ orderOf g=q) := by
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have neq : q≠p := by
    intro e
    have hpos : 0 < p-1 := by have := hp.two_le; omega
    have le : q ≤ p-1 := Nat.le_of_dvd hpos divides
    omega
  let E := cyclicTwistPairEquiv q (twistUnitOfPeriod q t per) (twistUnitOfPeriodPow q t per)
  have profile (x : ZMod p) (j : ZMod q) :
      orderOf (residueTwistPair q t per x j) = if j≠0 then q else if x≠0 then p else 1 := by
    by_cases hj : j=0
    · subst j
      rw [ite_eq_right (not_not_intro rfl)]
      by_cases hx : x=0
      · subst x
        rw [ite_eq_right (not_not_intro rfl)]
        exact orderOf_one
      · rw [ite_eq_left hx]
        exact sd16RotationNonzeroOrder p q t per x hx
    · rw [ite_eq_left hj]
      exact exercise16NonzeroTwistCoordinateOrder p q t per exactOrder x j hj
  let Q : {g : ResidueTwistProduct q t per // orderOf g=q} ≃ ZMod p × {j : ZMod q // j≠0} :=
    { toFun := fun g => ⟨g.val.left.toAdd,⟨g.val.right.toAdd,by
        have h : orderOf (residueTwistPair q t per g.val.left.toAdd g.val.right.toAdd)=q := g.property
        rw [profile] at h
        by_contra hn
        rw [ite_eq_right (not_not_intro hn)] at h
        split at h
        · exact neq h.symm
        · exact hq.ne_one h.symm⟩⟩
      invFun := fun a => ⟨residueTwistPair q t per a.1 a.2.val,by rw [profile,ite_eq_left a.2.property]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let P : {g : ResidueTwistProduct q t per // orderOf g=p} ≃ {x : ZMod p // x≠0} := by
    have cond (g : ResidueTwistProduct q t per) (h : orderOf g=p) :
        g.left.toAdd≠0 ∧ g.right.toAdd=0 := by
      change orderOf (residueTwistPair q t per g.left.toAdd g.right.toAdd)=p at h
      rw [profile] at h
      split at h <;> rename_i hh
      · exact (neq h).elim
      · split at h <;> rename_i nz
        · exact ⟨nz,not_ne_iff.mp hh⟩
        · exact (hp.ne_one h.symm).elim
    exact
      { toFun := fun g => ⟨g.val.left.toAdd,(cond g.val g.property).1⟩
        invFun := fun x => ⟨residueTwistPair q t per x.val 0,sd16RotationNonzeroOrder p q t per _ x.property⟩
        left_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl
          (Multiplicative.toAdd.injective (cond g.val g.property).2.symm))
        right_inv := fun _ => rfl }
  let O : {g : ResidueTwistProduct q t per // orderOf g=1} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨1,orderOf_one⟩,
      fun x => Subtype.ext ((orderOf_eq_one_iff.mp x.property).symm),fun _ => rfl⟩
  refine ⟨(Nat.card_congr O).trans (by simp),(Nat.card_congr P).trans (sd16CardNonzero p),?_,?_⟩
  · rw [Nat.card_congr Q,Nat.card_prod,Nat.card_zmod,sd16CardNonzero]
  · intro g
    obtain ⟨⟨x,j⟩,rfl⟩ := E.symm.surjective g
    change orderOf (residueTwistPair q t per x j)=1 ∨
      orderOf (residueTwistPair q t per x j)=p ∨ orderOf (residueTwistPair q t per x j)=q
    rw [profile]
    split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

end PrimePairOrders

end

section

section AffineEmbeddings
open Subgroup

variable {R : Type*} [CommRing R]

private def sd17Translate : Multiplicative R →* Equiv.Perm R where
  toFun b :=
    { toFun := fun x => x+b.toAdd
      invFun := fun x => x-b.toAdd
      left_inv := fun _ => add_sub_cancel_right _ _
      right_inv := fun _ => sub_add_cancel _ _ }
  map_one' := Equiv.ext (by intro x; change x+0=x; rw [add_zero])
  map_mul' b d := Equiv.ext (by
    intro x
    change x+(b.toAdd+d.toAdd)=(x+d.toAdd)+b.toAdd
    ac_rfl)

private def sd17Tag : Multiplicative R ≃ R := ⟨Multiplicative.toAdd,Multiplicative.ofAdd,fun _ => rfl,fun _ => rfl⟩

private def sd17Dilate : Rˣ →* Equiv.Perm R :=
  sd17Tag.permCongrHom.toMonoidHom.comp ((MulAut.toPerm (Multiplicative R)).comp semidirectScaling)

private theorem sd17DilateApply (u : Rˣ) (x : R) : sd17Dilate u x=u.val*x := rfl
private theorem sd17DilateInvApply (u : Rˣ) (x : R) : (sd17Dilate u)⁻¹ x=(↑u⁻¹ : R)*x := by
  rw [← map_inv,sd17DilateApply]

private theorem sd17Compatibility (m : ℕ) [NeZero m] (u : Rˣ) (h : u^m=1)
    (j : Multiplicative (ZMod m)) :
    sd17Translate.comp (cyclicTwistAction m u h j).toMonoidHom =
      (MulAut.conj ((sd17Dilate.comp (cyclicTwistUnitPower m u h)) j)).toMonoidHom.comp sd17Translate := by
  apply MonoidHom.ext
  intro b
  apply Equiv.ext
  intro x
  let v := cyclicTwistUnitPower m u h j
  change x+v.val*b.toAdd=sd17Dilate v ((sd17Dilate v)⁻¹ x+b.toAdd)
  rw [sd17DilateInvApply,sd17DilateApply,mul_add,← mul_assoc,Units.mul_inv,one_mul]

def exercise17AffineEmbedding (m : ℕ) [NeZero m] (u : Rˣ) (per : u^m=1) :
    CyclicTwistProduct m u per →* Equiv.Perm R :=
  SemidirectProduct.lift sd17Translate (sd17Dilate.comp (cyclicTwistUnitPower m u per))
    (sd17Compatibility m u per)

theorem exercise17AffineEmbeddingApply (m : ℕ) [NeZero m] (u : Rˣ) (per : u^m=1) (b : R)
    (j : ZMod m) (x : R) :
    exercise17AffineEmbedding m u per (twistPair m u per b j) x=(u.val)^j.val*x+b := by
  change (↑(u^j.val) : R)*x+b=_
  rw [Units.val_pow_eq_pow_val]

theorem exercise17AffineEmbeddingInjective (m : ℕ) [NeZero m] (u : Rˣ) (per : u^m=1)
    (exact : orderOf u=m) : Function.Injective (exercise17AffineEmbedding m u per) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g kg
  obtain ⟨⟨b,j⟩,rfl⟩ := (cyclicTwistPairEquiv m u per).symm.surjective g
  have eq : exercise17AffineEmbedding m u per (twistPair m u per b j)=1 := kg
  have e0 := congrArg (fun σ : Equiv.Perm R => σ 0) eq
  have e1 := congrArg (fun σ : Equiv.Perm R => σ 1) eq
  rw [exercise17AffineEmbeddingApply,mul_zero,zero_add] at e0
  change b=0 at e0
  rw [exercise17AffineEmbeddingApply,mul_one,e0,add_zero] at e1
  change (u.val)^j.val=1 at e1
  have u1 : u^j.val=1 := Units.ext (by rwa [Units.val_pow_eq_pow_val])
  have d := orderOf_dvd_iff_pow_eq_one.mpr u1
  rw [exact] at d
  have jz : j=0 := ZMod.val_injective m ((Nat.eq_zero_of_dvd_of_lt d j.val_lt).trans ZMod.val_zero.symm)
  exact mem_bot.mpr (by rw [e0,jz]; rfl)

private theorem sd17PeriodSigns (n : ℕ) : (-1 : (ZMod n)ˣ)^2=1 := by simp

theorem exercise17DihedralEmbedding (n : ℕ) (large : 3 ≤ n) :
    let ψ := exercise17AffineEmbedding 2 (-1 : (ZMod n)ˣ) (sd17PeriodSigns n)
    Function.Injective ψ ∧
      ∀ (i : ZMod n) (j : ZMod 2) (x : ZMod n),
        ψ (twistPair 2 (-1 : (ZMod n)ˣ) (sd17PeriodSigns n) i j) x=(-1 : ZMod n)^j.val*x+i := by
  intro ψ
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ne : (-1 : (ZMod n)ˣ) ≠ 1 := by
    intro eq
    have e : (-1 : ZMod n)=1 := congrArg (fun u : (ZMod n)ˣ => u.val) eq
    rcases ZMod.neg_one_eq_one_iff.mp e with h|h <;> omega
  have ord := orderOf_eq_prime (sd17PeriodSigns n) ne
  exact ⟨exercise17AffineEmbeddingInjective 2 (-1 : (ZMod n)ˣ) (sd17PeriodSigns n) ord,
    exercise17AffineEmbeddingApply 2 (-1 : (ZMod n)ˣ) (sd17PeriodSigns n)⟩

private theorem sd17PowerSurjective (m : ℕ) [NeZero m] (u : Rˣ) (per : u^m=1)
    (order : orderOf u=m) (gen : zpowers u=⊤) :
    Function.Surjective (cyclicTwistUnitPower m u per) := by
  intro a
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp (gen.symm ▸ (mem_top a) : a∈zpowers u)
  refine ⟨Multiplicative.ofAdd (k : ZMod m),?_⟩
  change u^(k : ZMod m).val=a
  have e : ((k : ZMod m).val : ℤ)=k % (m : ℤ) := ZMod.val_intCast k
  rw [← zpow_natCast,e]
  rw [← order,zpow_mod_orderOf,hk]

private theorem sd17UnitOrderPrime (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ)
    (gen : zpowers u=⊤) : orderOf u=p-1 := by
  have prime := (Fact.out : p.Prime)
  rw [orderOf_eq_card_of_zpowers_eq_top gen,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime prime]

theorem exercise17PrimeAffineEmbedding (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ)
    (gen : zpowers u=⊤) :
    let m := p-1
    let pos : NeZero m := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
    let per : u^m=1 := by change u^(p-1)=1; rw [← sd17UnitOrderPrime p u gen,pow_orderOf_eq_one]
    let ψ := exercise17AffineEmbedding m u per
    Function.Injective ψ ∧
      (∀ b j x, ψ (twistPair m u per b j) x=(u.val)^j.val*x+b) ∧
      (∀ (a : (ZMod p)ˣ) (b : ZMod p), ∃ g, ∀ x, ψ g x=a.val*x+b) := by
  intro m pos per ψ
  have ord : orderOf u=m := sd17UnitOrderPrime p u gen
  refine ⟨exercise17AffineEmbeddingInjective m u per ord,exercise17AffineEmbeddingApply m u per,?_⟩
  intro a b
  obtain ⟨j,hj⟩ := sd17PowerSurjective m u per ord gen a
  refine ⟨twistPair m u per b j.toAdd,fun x => ?_⟩
  rw [exercise17AffineEmbeddingApply]
  have e := congrArg (Units.coeHom (ZMod p)) hj
  change (↑(u^j.toAdd.val) : ZMod p)=a.val at e
  rw [Units.val_pow_eq_pow_val] at e
  rw [e]

end AffineEmbeddings

end

section

section ExistenceOfOtherInvolutions
open Arche.Lessons.Homomorphisms.AutOfCyclic

private abbrev sd18ThirdRoot (n : ℕ) := ∃ t : ZMod n, t^2=1 ∧ t≠1 ∧ t≠-1

theorem exercise18RootCountByPrimePowers (a m : ℕ) (odd : Odd m) :
    Nat.card {t : ZMod (2^a*m) // t^2=1} =
      2^m.primeFactors.card*(if a≤1 then 1 else if a=2 then 2 else 4) :=
  acExercise18Formula a m odd

private theorem sd18ThirdRootIffCount (n : ℕ) (large : 3≤n) :
    sd18ThirdRoot n ↔ 2 < acExercise18Roots n 2 := by
  let : NeZero n := ⟨by omega⟩
  let roots := Finset.univ.filter fun t : ZMod n => t^2=1
  let e : {t : ZMod n // t^2=1} ≃ roots :=
    Equiv.subtypeEquivProp (funext fun x => propext (by simp [roots]))
  have ca : acExercise18Roots n 2 = roots.card :=
    (Nat.card_congr e).trans (Nat.card_eq_finsetCard _)
  have different : (1 : ZMod n) ≠ -1 := by
    intro h
    rcases ZMod.neg_one_eq_one_iff.mp h.symm with j|j <;> omega
  rw [ca]
  constructor
  · rintro ⟨t,t2,nt,nn⟩
    have le : ({t,1,-1} : Finset (ZMod n)) ⊆ roots := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [roots,t2]
    have lower := Finset.card_le_card le
    simp [Finset.card_insert_of_notMem,nt,nn,different] at lower
    omega
  · intro big
    by_contra! h
    have le : roots ⊆ ({1,-1} : Finset (ZMod n)) := by
      intro x hx
      have square : x^2=1 := (Finset.mem_filter.mp hx).2
      by_cases one : x=1
      · simp [one]
      · simp [h x square one]
    have upper := Finset.card_le_card le
    simp [Finset.card_insert_of_notMem,different] at upper
    omega

private theorem sd18OddPrimeFactors (n : ℕ) (npos : 0 < n) (p : ℕ) :
    p ∈ (ordCompl[2] n).primeFactors ↔ p.Prime ∧ Odd p ∧ p∣n := by
  let m := ordCompl[2] n
  have pos : 0 < m := Nat.ordCompl_pos 2 npos.ne'
  have odd : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two npos.ne')
  change p∈m.primeFactors ↔ _
  rw [Nat.mem_primeFactors_of_ne_zero pos.ne']
  constructor
  · rintro ⟨pp,dp⟩
    exact ⟨pp,odd.of_dvd_nat dp,dp.trans (Nat.ordCompl_dvd n 2)⟩
  · rintro ⟨pp,op,dp⟩
    have notTwo : ¬ 2 ∣ p := op.not_two_dvd_nat
    exact ⟨pp,Nat.dvd_ordCompl_of_dvd_not_dvd dp notTwo⟩

private abbrev sd18HasOddPrime (n : ℕ) := ∃ p : ℕ, p.Prime ∧ Odd p ∧ p∣n
private abbrev sd18HasTwoOddPrimes (n : ℕ) :=
  ∃ p q : ℕ, p.Prime ∧ Odd p ∧ p∣n ∧ q.Prime ∧ Odd q ∧ q∣n ∧ p≠q

theorem exercise18ThirdRootCriterion (n : ℕ) (large : 3≤n) :
    sd18ThirdRoot n ↔ 8∣n ∨ (4∣n ∧ sd18HasOddPrime n) ∨ sd18HasTwoOddPrimes n := by
  have pos : 0 < n := by omega
  let a := n.factorization 2
  let m := ordCompl[2] n
  let r := m.primeFactors.card
  have odd : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two pos.ne')
  have fac : 2^a*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have count : acExercise18Roots n 2 ≤ 2 ↔ (r=0 ∧ a≤2) ∨ (r=1 ∧ a≤1) := by
    rw [← fac]
    exact acExercise18AtMostTwoCondition a m odd
  have eight : 8∣n ↔ 3≤a := Nat.Prime.pow_dvd_iff_le_factorization (k := 3) Nat.prime_two pos.ne'
  have four : 4∣n ↔ 2≤a := Nat.Prime.pow_dvd_iff_le_factorization (k := 2) Nat.prime_two pos.ne'
  have one : sd18HasOddPrime n ↔ 0 < r := by
    apply Iff.trans _ Finset.card_pos.symm
    · constructor
      · rintro ⟨p,hp⟩
        exact ⟨p,(sd18OddPrimeFactors n pos p).mpr hp⟩
      · rintro ⟨p,hp⟩
        exact ⟨p,(sd18OddPrimeFactors n pos p).mp hp⟩
  have two : sd18HasTwoOddPrimes n ↔ 1 < r := by
    rw [Finset.one_lt_card]
    constructor
    · rintro ⟨p,q,hp,po,pd,hq,qo,qd,ne⟩
      exact ⟨p,(sd18OddPrimeFactors n pos p).mpr ⟨hp,po,pd⟩,
        q,(sd18OddPrimeFactors n pos q).mpr ⟨hq,qo,qd⟩,ne⟩
    · rintro ⟨p,hp,q,hq,ne⟩
      obtain ⟨ap,op,dp⟩ := (sd18OddPrimeFactors n pos p).mp hp
      obtain ⟨aq,oq,dq⟩ := (sd18OddPrimeFactors n pos q).mp hq
      exact ⟨p,q,ap,op,dp,aq,oq,dq,ne⟩
  rw [sd18ThirdRootIffCount n large,← not_le,count,eight,four,one,two]
  omega

private def sd18ThirdRootByResidues (n : ℕ) : Prop :=
  ∃ k ∈ Finset.range n, k*k%n = 1 ∧ k≠1 ∧ k≠n-1

theorem exercise18ResidueTableRepresentsRoots (n : ℕ) (large : 3≤n) :
    sd18ThirdRootByResidues n ↔ sd18ThirdRoot n := by
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨by omega⟩
  have negVal : (-1 : ZMod n).val=n-1 := by
    cases n with
    | zero => omega
    | succ n => exact ZMod.val_neg_one n
  have modSquare (x : ZMod n) : x.val*x.val%n=1 ↔ x^2=1 := by
    rw [pow_two,← ZMod.val_mul,← ZMod.val_one n]
    exact (ZMod.val_injective n).eq_iff
  constructor
  · rintro ⟨k,hk,h0,h1,h2⟩
    have val : (k : ZMod n).val=k := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    refine ⟨(k : ZMod n),(modSquare _).mp (by rwa [val]),?_,?_⟩
    · intro he
      exact h1 (by rw [← val,he,ZMod.val_one])
    · intro he
      exact h2 (by rw [← val,he,negVal])
  · rintro ⟨x,hx,h1,h2⟩
    refine ⟨x.val,Finset.mem_range.mpr x.val_lt,(modSquare x).mpr hx,?_,?_⟩
    · intro he
      exact h1 (ZMod.val_injective n (he.trans (ZMod.val_one n).symm))
    · intro he
      exact h2 (ZMod.val_injective n (he.trans negVal.symm))

private instance (n : ℕ) : Decidable (sd18ThirdRootByResidues n) := by
  unfold sd18ThirdRootByResidues
  infer_instance

theorem exercise18ThirdRootTable :
    ((Finset.Icc 3 30).filter sd18ThirdRootByResidues) = {8,12,15,16,20,21,24,28,30} := by
  decide

end ExistenceOfOtherInvolutions

end

section

section IteratedConjugation
variable {G : Type*} [Group G]

theorem exercise19IteratedConjugation (a b : G) (t : ℤ)
    (action : b*a*b⁻¹=a^t) (m : ℕ) :
    b^m*a*(b^m)⁻¹=a^(t^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      b^(m+1)*a*(b^(m+1))⁻¹ = b*(b^m*a*(b^m)⁻¹)*b⁻¹ := by rw [pow_succ']; group
      _ = b*a^(t^m)*b⁻¹ := by rw [ih]
      _ = (b*a*b⁻¹)^(t^m) := map_zpow (MulAut.conj b) a (t^m)
      _ = a^(t^(m+1)) := by rw [action,← zpow_mul,pow_succ']

theorem exercise19TwistCongruence (a b : G) (t : ℤ) (action : b*a*b⁻¹=a^t) :
    t^orderOf b ≡ 1 [ZMOD orderOf a] := by
  have e := exercise19IteratedConjugation a b t action (orderOf b)
  rw [pow_orderOf_eq_one,one_mul,inv_one,mul_one] at e
  have one : a^(t^orderOf b-1)=1 := by rw [zpow_sub,← e,zpow_one,mul_inv_cancel]
  exact (Int.modEq_iff_dvd.mpr ((orderOf_dvd_iff_zpow_eq_one).mpr one)).symm

end IteratedConjugation

end

section

section InfiniteDihedralVerification
open Subgroup

private theorem sd20NegPeriod : (-1 : ℤˣ)^2=1 := by decide
abbrev Exercise20InfiniteDihedral := CyclicTwistProduct 2 (-1 : ℤˣ) sd20NegPeriod
private def sd20Pair (x : ℤ) (j : ZMod 2) : Exercise20InfiniteDihedral :=
  twistPair 2 (-1 : ℤˣ) sd20NegPeriod x j

private theorem sd20Binary (j : ZMod 2) : j=0 ∨ j=1 :=
  (by decide : ∀ j : ZMod 2, j=0 ∨ j=1) j

private theorem sd20AddOne : (1 : ZMod 2)+1=0 := by decide
private theorem sd20ValOne : (1 : ZMod 2).val=1 := by decide

private theorem sd20Mul0 (x y : ℤ) (k : ZMod 2) :
    sd20Pair x 0 * sd20Pair y k=sd20Pair (x+y) k := by
  unfold sd20Pair
  rw [twistPairMul]
  simp [ZMod.val_zero]

private theorem sd20Mul1 (x y : ℤ) (k : ZMod 2) :
    sd20Pair x 1 * sd20Pair y k=sd20Pair (x-y) (1+k) := by
  unfold sd20Pair
  rw [twistPairMul]
  simp [sd20ValOne,sub_eq_add_neg]

private theorem sd20One : (1 : Exercise20InfiniteDihedral)=sd20Pair 0 0 := rfl

private theorem sd20NeOneWithReflection (x : ℤ) : sd20Pair x 1≠1 := by
  intro e
  rw [sd20One] at e
  exact one_ne_zero (twistPairInjective e).2

private theorem sd20InvRotation (x : ℤ) : (sd20Pair x 0)⁻¹=sd20Pair (-x) 0 :=
  inv_eq_of_mul_eq_one_right (by rw [sd20Mul0,add_neg_cancel,sd20One])

private def sd20RotationMonoidHom : Multiplicative ℤ →* Exercise20InfiniteDihedral where
  toFun x := sd20Pair x.toAdd 0
  map_one' := sd20One.symm
  map_mul' x y := (sd20Mul0 x.toAdd y.toAdd 0).symm

private theorem sd20RotationPower (k : ℤ) : (sd20Pair 1 0)^k=sd20Pair k 0 := by
  have eq : ((Multiplicative.ofAdd (1 : ℤ))^k).toAdd=k := by simp
  have h := (map_zpow sd20RotationMonoidHom (Multiplicative.ofAdd 1) k).symm
  change (sd20Pair 1 0)^k=sd20Pair ((Multiplicative.ofAdd (1 : ℤ))^k).toAdd 0 at h
  rwa [eq] at h

theorem exercise20AllReflectionsHaveOrderTwo (x : ℤ) : orderOf (sd20Pair x 1)=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime _ (sd20NeOneWithReflection x)
  rw [pow_two,sd20Mul1,sub_self,sd20AddOne,sd20One]

theorem exercise20TwoReflectionsGenerate :
    closure ({sd20Pair 0 1,sd20Pair 1 1} : Set Exercise20InfiniteDihedral)=⊤ := by
  let H := closure ({sd20Pair 0 1,sd20Pair 1 1} : Set Exercise20InfiniteDihedral)
  have a : sd20Pair 0 1 ∈ H := subset_closure (by simp)
  have b : sd20Pair 1 1 ∈ H := subset_closure (by simp)
  have r : sd20Pair 1 0 ∈ H := by
    have mem := H.mul_mem b a
    rwa [sd20Mul1,sub_zero,sd20AddOne] at mem
  apply top_unique
  intro g _
  obtain ⟨⟨k,j⟩,rfl⟩ := (cyclicTwistPairEquiv 2 (-1 : ℤˣ) sd20NegPeriod).symm.surjective g
  have mem : sd20Pair k 0 ∈ H := sd20RotationPower k ▸ H.zpow_mem r k
  rcases sd20Binary j with rfl|rfl
  · exact mem
  · have eq := H.mul_mem mem a
    rwa [sd20Mul0,add_zero] at eq

private def sd20RotationPart (M : Subgroup Exercise20InfiniteDihedral) : AddSubgroup ℤ :=
  (M.comap sd20RotationMonoidHom).toAddSubgroup

private theorem sd20PositiveGenerator (M : Subgroup Exercise20InfiniteDihedral)
    (nontrivial : ∃ k : ℤ, k≠0 ∧ sd20Pair k 0 ∈ M) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℤ, sd20Pair k 0 ∈ M ↔ ∃ z : ℤ, k=(d : ℤ)*z := by
  let A := sd20RotationPart M
  have : IsAddCyclic A := A.isAddCyclic
  obtain ⟨a,ha⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (show IsAddCyclic A by infer_instance)
  have gen (k : ℤ) : k∈A ↔ ∃ z : ℤ, k=a.val*z := by
    constructor
    · intro hk
      have m : (⟨k,hk⟩ : A) ∈ AddSubgroup.zmultiples a := ha.symm ▸ AddSubgroup.mem_top _
      obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp m
      have eq := congrArg Subtype.val hz
      exact ⟨z,by change z • a.val=k at eq; rw [zsmul_eq_mul,mul_comm] at eq; exact eq.symm⟩
    · rintro ⟨z,rfl⟩
      rw [mul_comm]
      exact (show z • a.val ∈ A from A.zsmul_mem a.property z)
  have az : a.val ≠ 0 := by
    intro e
    obtain ⟨k,kn,km⟩ := nontrivial
    obtain ⟨z,hz⟩ := (gen k).mp km
    exact kn (by rw [hz,e,zero_mul])
  refine ⟨a.val.natAbs,Int.natAbs_pos.mpr az,?_⟩
  intro k
  change k∈A ↔ _
  rw [gen]
  by_cases ab : 0 ≤ a.val
  · rw [Int.natAbs_of_nonneg ab]
  · have an : (a.val.natAbs : ℤ) = -a.val := by omega
    rw [an]
    exact ⟨fun ⟨z,hz⟩ => ⟨-z,by rw [neg_mul_neg,hz]⟩,
      fun ⟨z,hz⟩ => ⟨-z,by rw [mul_neg,← neg_mul,hz]⟩⟩

private theorem sd20NontrivialRotation (M : Subgroup Exercise20InfiniteDihedral) [M.Normal] (nt : M≠⊥) :
    ∃ k : ℤ, k≠0 ∧ sd20Pair k 0∈M := by
  by_contra no
  obtain ⟨g,gn⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp nt
  obtain ⟨⟨a,j⟩,eq⟩ := (cyclicTwistPairEquiv 2 (-1 : ℤˣ) sd20NegPeriod).symm.surjective g.val
  have hv : sd20Pair a j=g.val := eq
  have gm : sd20Pair a j ∈ M := hv ▸ g.property
  rcases sd20Binary j with rfl|rfl
  · have az : a≠0 := by
      intro h
      apply gn
      apply Subtype.ext
      exact hv.symm.trans (h ▸ sd20One.symm)
    exact no ⟨a,az,gm⟩
  · have c := ‹M.Normal›.conj_mem _ gm (sd20Pair 1 0)
    rw [sd20InvRotation,sd20Mul0,sd20Mul1,add_zero] at c
    rw [show 1+a- -1=a+2 by omega] at c
    have cc : sd20Pair (a+2) 1∈M := c
    have mul := M.mul_mem cc gm
    rw [sd20Mul1,sd20AddOne,show a+2-a=2 by omega] at mul
    exact no ⟨2,by decide,mul⟩

theorem exercise20FiniteIndexByRemainder (M : Subgroup Exercise20InfiniteDihedral) [M.Normal] (nt : M≠⊥) :
    ∃ d : ℕ, 0 < d ∧ M.index ≤ 2*d ∧ M.index≠0 := by
  obtain ⟨d,hd,hgen⟩ := sd20PositiveGenerator M (sd20NontrivialRotation M nt)
  let pick : Fin d × ZMod 2 → Exercise20InfiniteDihedral ⧸ M :=
    fun p => QuotientGroup.mk' M (sd20Pair p.1.val p.2)
  have surj : Function.Surjective pick := by
    intro b
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M b
    obtain ⟨⟨k,j⟩,rfl⟩ := (cyclicTwistPairEquiv 2 (-1 : ℤˣ) sd20NegPeriod).symm.surjective x
    let r := k%(d : ℤ)
    have dpos : 0 < (d : ℤ) := by exact_mod_cast hd
    have r0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt dpos)
    have rd : r < d := Int.emod_lt_of_pos _ dpos
    let r' : Fin d := ⟨r.toNat,by exact_mod_cast (Int.toNat_lt r0).mpr rd⟩
    have rr : (r'.val : ℤ)=r := Int.toNat_of_nonneg r0
    have fact := Int.emod_add_mul_ediv k (d : ℤ)
    have eq (z : ℤ) (form : sd20Pair (r'.val : ℤ) j * sd20Pair ((d : ℤ)*z) 0=sd20Pair k j) :
        pick (r',j) = QuotientGroup.mk' M (sd20Pair k j) := by
      have inM := (hgen _).mpr ⟨z,rfl⟩
      have triv : QuotientGroup.mk' M (sd20Pair ((d : ℤ)*z) 0)=1 := (QuotientGroup.eq_one_iff _).mpr inM
      change QuotientGroup.mk' M (sd20Pair (r'.val : ℤ) j)=_
      rw [← form,map_mul,triv,mul_one]
    refine ⟨(r',j),?_⟩
    rcases sd20Binary j with rfl|rfl
    · apply eq (k/d)
      rw [sd20Mul0,rr,fact]
    · apply eq (-(k/d))
      rw [sd20Mul1,add_zero,rr,mul_neg,sub_neg_eq_add,fact]
  let : Finite (Exercise20InfiniteDihedral ⧸ M) := Finite.of_surjective pick surj
  have bound := Nat.card_le_card_of_surjective pick surj
  rw [Nat.card_prod,Nat.card_fin,Nat.card_zmod,mul_comm] at bound
  exact ⟨d,hd,bound,Subgroup.index_ne_zero_of_finite⟩

end InfiniteDihedralVerification

end

end Arche.Lessons.Products.SemidirectProducts
