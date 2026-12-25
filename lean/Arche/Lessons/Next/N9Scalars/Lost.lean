import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! What a submodule loses modulo `r` (mod.scalars.lost). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Lost

noncomputable section

section Defs
variable {R : Type*} [CommRing R] (r : R) (X : Type*) [AddCommGroup X] [Module R X]

/-- `X[r]`, the elements that `r` kills. -/
def killed : Submodule R X := LinearMap.ker (r • LinearMap.id : X →ₗ[R] X)

/-- `r X`. -/
def multiples : Submodule R X := LinearMap.range (r • LinearMap.id : X →ₗ[R] X)

variable {r X}

theorem mem_killed {x : X} : x ∈ killed r X ↔ r • x = 0 := Iff.rfl

theorem mem_multiples {x : X} : x ∈ multiples r X ↔ ∃ y : X, r • y = x := Iff.rfl

variable {B : Type*} [AddCommGroup B] [Module R B] (r) (A : Submodule R B)

/-- The map `A/rA → B/rB`, `a + rA ↦ a + rB`. -/
def reduced : (A ⧸ multiples r A) →ₗ[R] (B ⧸ multiples r B) :=
  (multiples r A).mapQ (multiples r B) A.subtype <| by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩

theorem reduced_mk (a : A) :
    reduced r A (Submodule.Quotient.mk a) = Submodule.Quotient.mk (a : B) := rfl

/-- A class `a + rA` is lost if and only if `a ∈ rB`. -/
theorem reduced_eq_zero (a : A) :
    reduced r A (Submodule.Quotient.mk a) = 0 ↔ ∃ b : B, r • b = a := by
  rw [reduced_mk, Submodule.Quotient.mk_eq_zero, mem_multiples]

end Defs

/-! ### Steps 1 to 3

The argument is written for `A` up to isomorphism: `i : A → B` is injective with the quotient
`π : B → C`, and `p : A → A'`, `q : B → B'` are the reductions modulo `r`. Step 4 uses this freedom
for `ℤ → mℤ`, `k ↦ m k`. -/

section Main
variable {R A B C A' B' : Type*} [CommRing R] (r : R)
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']

/-- `D`, the image of `B[r]` in `C`, inside `C[r]`. -/
def image (π : B →ₗ[R] C) : Submodule R (killed r C) :=
  ((killed r B).map π).comap (killed r C).subtype

/-- Steps 1 and 2. The map `δ` that sends the class of `r b ∈ A` to the class of `b` in `C[r]/D` is
an isomorphism from the kernel `L` of `A/rA → B/rB`. -/
theorem delta (i : A →ₗ[R] B) (hi : Function.Injective i) (π : B →ₗ[R] C)
    (hπ : Function.Surjective π) (exact : ∀ b, π b = 0 ↔ ∃ a, i a = b)
    (p : A →ₗ[R] A') (hp : Function.Surjective p) (kp : ∀ a, p a = 0 ↔ ∃ a₁, r • a₁ = a)
    (q : B →ₗ[R] B') (kq : ∀ b, q b = 0 ↔ ∃ b₁, r • b₁ = b)
    (red : A' →ₗ[R] B') (hred : ∀ a, red (p a) = q (i a)) :
    ∃ E : LinearMap.ker red ≃ₗ[R] killed r C ⧸ image r π,
      ∀ (a : A) (b : B) (h : p a ∈ LinearMap.ker red) (h' : π b ∈ killed r C), r • b = i a →
        E ⟨p a, h⟩ = Submodule.Quotient.mk ⟨π b, h'⟩ := by
  -- Step 1. The class of `b` in `C` is killed by `r`, as `r b ∈ A`.
  have inKilled {a : A} {b : B} (h : r • b = i a) : π b ∈ killed r C := by
    rw [mem_killed, ← map_smul, exact]
    exact ⟨a, h.symm⟩
  -- Two names `r b` and `r b₁` of the same element of `L` give the same class modulo `D`.
  have same {a a₁ : A} {b b₁ : B} (h : r • b = i a) (h₁ : r • b₁ = i a₁) (e : p a₁ = p a) :
      (Submodule.Quotient.mk ⟨π b₁, inKilled h₁⟩ : killed r C ⧸ image r π) =
        Submodule.Quotient.mk ⟨π b, inKilled h⟩ := by
    obtain ⟨a₂, h₂⟩ := (kp (a₁ - a)).mp (by rw [map_sub, e, sub_self])
    refine (Submodule.Quotient.eq _).mpr ⟨b₁ - b - i a₂, ?_, ?_⟩
    · change r • (b₁ - b - i a₂) = 0
      rw [smul_sub, smul_sub, h, h₁, ← map_smul, h₂, map_sub, sub_self]
    · rw [map_sub, (exact _).mpr ⟨a₂, rfl⟩, sub_zero, map_sub]
      rfl
  -- Every element of `L` has a name.
  have name (x : LinearMap.ker red) : ∃ (a : A) (b : B), p a = x ∧ r • b = i a := by
    obtain ⟨a, ha⟩ := hp x
    obtain ⟨b, hb⟩ := (kq (i a)).mp (by rw [← hred, ha]; exact x.2)
    exact ⟨a, b, ha, hb⟩
  choose a b ha hb using name
  let δ : LinearMap.ker red →ₗ[R] killed r C ⧸ image r π :=
    { toFun := fun x => Submodule.Quotient.mk ⟨π (b x), inKilled (hb x)⟩
      map_add' := fun x y => by
        have h : r • (b x + b y) = i (a x + a y) := by rw [smul_add, hb, hb, map_add]
        refine (same h (hb (x + y)) ?_).trans ?_
        · rw [ha, map_add, ha, ha]; rfl
        · rw [← Submodule.Quotient.mk_add]
          exact congrArg _ (Subtype.ext (map_add π _ _))
      map_smul' := fun c x => by
        have h : r • (c • b x) = i (c • a x) := by rw [smul_comm, hb, map_smul]
        refine (same h (hb (c • x)) ?_).trans ?_
        · rw [ha, map_smul, ha]; rfl
        · rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
          exact congrArg _ (Subtype.ext (map_smul π _ _)) }
  have value (a₀ : A) (b₀ : B) (h : p a₀ ∈ LinearMap.ker red) (h' : π b₀ ∈ killed r C)
      (e : r • b₀ = i a₀) : δ ⟨p a₀, h⟩ = Submodule.Quotient.mk ⟨π b₀, h'⟩ :=
    same e (hb _) (ha _)
  -- Step 2. `δ` is surjective and injective.
  have surj : Function.Surjective δ := by
    intro z
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨b₀, rfl⟩ := hπ c
    obtain ⟨a₀, h₀⟩ := (exact (r • b₀)).mp (by rw [map_smul]; exact hc)
    refine ⟨⟨p a₀, ?_⟩, value a₀ b₀ _ hc h₀.symm⟩
    rw [LinearMap.mem_ker, hred, h₀, kq]
    exact ⟨b₀, rfl⟩
  have inj : Function.Injective δ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨b', hb', e⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    -- `b = b' + a₁` with `r b' = 0` and `a₁ ∈ A`
    obtain ⟨a₁, h₁⟩ := (exact (b x - b')).mp (by rw [map_sub, sub_eq_zero]; exact e.symm)
    have h : r • a₁ = a x := hi <| by
      rw [map_smul, h₁, smul_sub, hb, show r • b' = 0 from hb', sub_zero]
    exact Subtype.ext ((ha x).symm.trans ((kp _).mpr ⟨a₁, h⟩))
  exact ⟨LinearEquiv.ofBijective δ ⟨inj, surj⟩, value⟩

end Main

section Parts
variable {R B : Type*} [CommRing R] (r : R) [AddCommGroup B] [Module R B] (A : Submodule R B)

/-- Part (a), for a submodule `A` of `B` and `C = B/A`. -/
theorem kernel_iso :
    ∃ E : LinearMap.ker (reduced r A) ≃ₗ[R] killed r (B ⧸ A) ⧸ image r A.mkQ,
      ∀ (b : B) (hb : r • b ∈ A) (h : Submodule.Quotient.mk ⟨r • b, hb⟩ ∈ LinearMap.ker (reduced r A))
        (h' : A.mkQ b ∈ killed r (B ⧸ A)),
        E ⟨Submodule.Quotient.mk ⟨r • b, hb⟩, h⟩ = Submodule.Quotient.mk ⟨A.mkQ b, h'⟩ := by
  obtain ⟨E, hE⟩ := delta r A.subtype A.injective_subtype A.mkQ A.mkQ_surjective
    (fun b => (Submodule.Quotient.mk_eq_zero A).trans ⟨fun h => ⟨⟨b, h⟩, rfl⟩, by
      rintro ⟨a, rfl⟩; exact a.2⟩)
    (multiples r A).mkQ (multiples r A).mkQ_surjective
    (fun a => (Submodule.Quotient.mk_eq_zero _).trans mem_multiples)
    (multiples r B).mkQ (fun b => (Submodule.Quotient.mk_eq_zero _).trans mem_multiples)
    (reduced r A) (reduced_mk r A)
  exact ⟨E, fun b hb h h' => hE ⟨r • b, hb⟩ b h h' rfl⟩

/-- Step 3, part (b): (a) with a quotient of the zero module. -/
theorem injective_of_killed (h : ∀ c : B ⧸ A, r • c = 0 → c = 0) :
    Function.Injective (reduced r A) := by
  obtain ⟨E, -⟩ := kernel_iso r A
  have : Subsingleton (killed r (B ⧸ A)) :=
    ⟨fun x y => Subtype.ext ((h x x.2).trans (h y y.2).symm)⟩
  have : Subsingleton (killed r (B ⧸ A) ⧸ image r A.mkQ) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  have : Subsingleton (LinearMap.ker (reduced r A)) := E.injective.subsingleton
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.eq_bot_of_subsingleton

end Parts

/-! ### Step 4 -/

/-- Multiplication by `m` on `ℤ/n`. -/
def times (m n : ℕ) : ZMod n →ₗ[ℤ] ZMod n := LinearMap.mulLeft ℤ (m : ZMod n)

/-- Step 4. `R = B = ℤ`, `A = mℤ` and `r = n`, where `A` is reached by `k ↦ m k`. -/
theorem times_kernel (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nonempty (LinearMap.ker (times m n) ≃ₗ[ℤ] killed (n : ℤ) (ZMod m)) := by
  let c (k : ℕ) : ℤ →ₗ[ℤ] ZMod k := (Int.castAddHom (ZMod k)).toIntLinearMap
  have hc (k : ℕ) (z : ℤ) : c k z = 0 ↔ ∃ y : ℤ, (k : ℤ) • y = z := by
    change (z : ZMod k) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
  obtain ⟨E, -⟩ := delta (n : ℤ) ((m : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    (fun x y h => mul_left_cancel₀ (by exact_mod_cast (by omega : m ≠ 0)) h)
    (c m) (ZMod.intCast_surjective) (hc m) (c n) (ZMod.intCast_surjective) (hc n)
    (c n) (hc n) (times m n) (fun k => by
      change (m : ZMod n) * (k : ZMod n) = (((m : ℤ) * k : ℤ) : ZMod n)
      push_cast; rfl)
  -- `B[n] = 0`
  have zero : image (n : ℤ) (c m) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨b, hb, e⟩
    have b0 : b = 0 := (mul_eq_zero.mp (show (n : ℤ) * b = 0 from hb)).resolve_left
      (by exact_mod_cast (by omega : n ≠ 0))
    rw [Submodule.mem_bot]
    exact Subtype.ext (by rw [← Submodule.subtype_apply, ← e, b0, map_zero]; rfl)
  exact ⟨E.trans (Submodule.quotEquivOfEqBot _ zero)⟩

/-- Step 4. With `d = gcd(m, n)`, `m` divides `n k` if and only if `m/d` divides `k`. -/
theorem dvd_iff (m n k : ℕ) (hm : 1 ≤ m) : m ∣ n * k ↔ m / m.gcd n ∣ k := by
  have d0 : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n hm
  have cop : (m / m.gcd n).Coprime (n / m.gcd n) := Nat.coprime_div_gcd_div_gcd d0
  conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
  conv_lhs => rhs; lhs; rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
  rw [mul_assoc, Nat.mul_dvd_mul_iff_left d0]
  exact ⟨cop.dvd_of_dvd_mul_left, fun h => h.mul_left _⟩

/-- Step 4. `(ℤ/m)[n]` consists of the multiples of `m/d`, and these are `d` elements. -/
theorem card_killed (m n : ℕ) (hm : 1 ≤ m) :
    Nat.card (killed (n : ℤ) (ZMod m)) = m.gcd n := by
  have : NeZero m := ⟨by omega⟩
  have e : (killed (n : ℤ) (ZMod m)).toAddSubgroup =
      AddSubgroup.zmultiples ((m / m.gcd n : ℕ) : ZMod m) := by
    ext x
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod m) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
    change (n : ℤ) • (k : ZMod m) = 0 ↔ _
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, dvd_iff m n k hm]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, by push_cast; simp [mul_comm]⟩
    · rintro ⟨j, hj⟩
      have hj' : ((((m / m.gcd n : ℕ) : ℤ) * j : ℤ) : ZMod m) = ((k : ℤ) : ZMod m) := by
        have h : j • ((m / m.gcd n : ℕ) : ZMod m) = (k : ZMod m) := hj
        rw [Int.cast_natCast k, ← h, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_comm]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj'
      have hd : ((m / m.gcd n : ℕ) : ℤ) ∣ m := by
        exact_mod_cast Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n)
      have := (dvd_sub_left (dvd_mul_right _ _)).mp (hd.trans hj')
      exact_mod_cast this
  change Nat.card (killed (n : ℤ) (ZMod m)).toAddSubgroup = _
  rw [e, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by omega),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n)),
    Nat.div_div_self (Nat.gcd_dvd_left m n) (by omega)]

/-- mod.scalars.lost.proof, parts (a), (b) and (c). In (a) the isomorphism sends the class of
`r b ∈ A` to the class of `b`. -/
theorem lost {R B : Type*} [CommRing R] (r : R) [AddCommGroup B] [Module R B]
    (A : Submodule R B) :
    (∃ E : LinearMap.ker (reduced r A) ≃ₗ[R] killed r (B ⧸ A) ⧸ image r A.mkQ,
      ∀ (b : B) (hb : r • b ∈ A)
        (h : Submodule.Quotient.mk ⟨r • b, hb⟩ ∈ LinearMap.ker (reduced r A))
        (h' : A.mkQ b ∈ killed r (B ⧸ A)),
        E ⟨Submodule.Quotient.mk ⟨r • b, hb⟩, h⟩ = Submodule.Quotient.mk ⟨A.mkQ b, h'⟩) ∧
    ((∀ c : B ⧸ A, r • c = 0 → c = 0) → Function.Injective (reduced r A)) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (∀ k : ℤ, ((m * k : ℤ) : ZMod n) = times m n k) ∧
      Nonempty (LinearMap.ker (times m n) ≃ₗ[ℤ] killed (n : ℤ) (ZMod m)) ∧
      Nat.card (LinearMap.ker (times m n)) = m.gcd n := by
  refine ⟨kernel_iso r A, injective_of_killed r A, fun m n hm hn => ⟨fun k => ?_, ?_, ?_⟩⟩
  · push_cast; rfl
  · exact times_kernel m n hm hn
  · obtain ⟨E⟩ := times_kernel m n hm hn
    rw [Nat.card_congr E.toEquiv, card_killed m n hm]

end

end Arche.Lessons.Next.N9Scalars.Lost
