import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.PlaceForPairs.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.tensors.universal.place-for-pairs`, stated in the problem
"The same purpose for groups".

The group `ℤ/n` is `ZMod n`, and an integer `a` is also written for its remainder.
-/

/-- `f` is biadditive: additive in each of the two places. -/
def Biadditive {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A → B → C) : Prop :=
  (∀ a a' b, f (a + a') b = f a b + f a' b) ∧ ∀ a b b', f a (b + b') = f a b + f a b'

section
variable {C : Type*} [AddCommGroup C] {m n : ℕ}

/-- A biadditive map on `ℤ/m × ℤ/n` is known from its value at `(1, 1)`. -/
theorem Biadditive.eq_zsmul {f : ZMod m → ZMod n → C} (hf : Biadditive f) (a b : ℤ) :
    f a b = (a * b) • f 1 1 := by
  have h1 : f a b = a • f 1 b := by
    simpa using map_zsmul (AddMonoidHom.mk' (fun x => f x b) fun x y => hf.1 x y b) a 1
  have h2 : f 1 b = b • f 1 1 := by
    simpa using map_zsmul (AddMonoidHom.mk' (fun y => f 1 y) fun x y => hf.2 1 x y) b 1
  rw [h1, h2, mul_smul]

theorem Biadditive.left_zsmul {f : ZMod m → ZMod n → C} (hf : Biadditive f) :
    (m : ℤ) • f 1 1 = 0 := by
  have h := hf.eq_zsmul m 1
  have h0 := hf.eq_zsmul 0 1
  simp only [Int.cast_natCast, ZMod.natCast_self, Int.cast_zero, zero_smul, mul_one]
    at h h0
  rw [← h, h0]

theorem Biadditive.right_zsmul {f : ZMod m → ZMod n → C} (hf : Biadditive f) :
    (n : ℤ) • f 1 1 = 0 := by
  have h := hf.eq_zsmul 1 n
  have h0 := hf.eq_zsmul 1 0
  simp only [Int.cast_natCast, ZMod.natCast_self, Int.cast_zero, mul_zero, zero_smul,
    one_mul] at h h0
  rw [← h, h0]

theorem Biadditive.gcd_zsmul {f : ZMod m → ZMod n → C} (hf : Biadditive f) :
    ((Nat.gcd m n : ℕ) : ℤ) • f 1 1 = 0 := by
  rw [Nat.gcd_eq_gcd_ab, add_smul, mul_comm (m : ℤ), mul_comm (n : ℤ), mul_smul, mul_smul,
    hf.left_zsmul, hf.right_zsmul, smul_zero, smul_zero, add_zero]

/-- The map `s(a, b) = ab mod d` from `ℤ/m × ℤ/n` to `ℤ/d`, where `d = gcd(m, n)`. -/
def s (m n : ℕ) (a : ZMod m) (b : ZMod n) : ZMod (Nat.gcd m n) :=
  ZMod.castHom (Nat.gcd_dvd_left m n) _ a * ZMod.castHom (Nat.gcd_dvd_right m n) _ b

theorem s_intCast (a b : ℤ) : s m n a b = ((a * b : ℤ) : ZMod (Nat.gcd m n)) := by
  rw [s, map_intCast, map_intCast, Int.cast_mul]

theorem s_biadditive : Biadditive (s m n) :=
  ⟨fun a a' b => by rw [s, map_add, add_mul]; rfl, fun a b b' => by rw [s, map_add, mul_add]; rfl⟩

/-- For `d c = 0` there is a homomorphism on `ℤ/d` with `t ↦ t c`. -/
theorem exists_hom {d : ℕ} {c : C} (hc : (d : ℤ) • c = 0) :
    ∃ σ : ZMod d →+ C, ∀ t : ℤ, σ t = t • c :=
  ⟨ZMod.lift d ⟨zmultiplesHom C c, hc⟩, fun t => ZMod.lift_coe d _ t⟩

theorem existsUnique_hom {f : ZMod m → ZMod n → C} (hf : Biadditive f) :
    ∃! σ : ZMod (Nat.gcd m n) →+ C, ∀ a b, σ (s m n a b) = f a b := by
  obtain ⟨σ, hσ⟩ := exists_hom hf.gcd_zsmul
  refine ⟨σ, fun a b => ?_, fun τ hτ => ?_⟩
  · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    rw [s_intCast, hσ, hf.eq_zsmul]
  · ext t
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
    have h := hτ (t : ℤ) (1 : ℤ)
    rw [s_intCast, mul_one, hf.eq_zsmul, mul_one] at h
    rw [h, hσ]
end

/-- The claim `m6`. -/
theorem certificate {C : Type*} [AddCommGroup C] :
    -- on `ℤ/2 × ℤ/3` only the map `0` is biadditive
    (∀ f : ZMod 2 → ZMod 3 → C, Biadditive f ↔ ∀ a b, f a b = 0) ∧
    -- on `ℤ/4 × ℤ/6` the value `c = f 1 1` has `2 c = 0`, and each such `c` belongs to exactly one
    -- biadditive map, which is `f a b = a b c`
    (∀ f : ZMod 4 → ZMod 6 → C, Biadditive f →
      2 • f 1 1 = 0 ∧ ∀ a b : ℤ, f a b = (a * b) • f 1 1) ∧
    (∀ c : C, 2 • c = 0 → ∃! f : ZMod 4 → ZMod 6 → C, Biadditive f ∧ f 1 1 = c) ∧
    -- `s(a, b) = ab mod d` is well defined and biadditive and has the universal property
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∃! s : ZMod m → ZMod n → ZMod (Nat.gcd m n),
        (∀ a b : ℤ, s a b = ((a * b : ℤ) : ZMod (Nat.gcd m n)))) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ s : ZMod m → ZMod n → ZMod (Nat.gcd m n),
      (∀ a b : ℤ, s a b = ((a * b : ℤ) : ZMod (Nat.gcd m n))) →
      Biadditive s ∧
      ∀ f : ZMod m → ZMod n → C, Biadditive f →
        ∃! σ : ZMod (Nat.gcd m n) →+ C, ∀ a b, σ (s a b) = f a b) := by
  have uniq : ∀ (m n : ℕ) (t : ZMod m → ZMod n → ZMod (Nat.gcd m n)),
      (∀ a b : ℤ, t a b = ((a * b : ℤ) : ZMod (Nat.gcd m n))) → t = s m n := by
    intro m n t ht
    funext a b
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    rw [ht, s_intCast]
  refine ⟨fun f => ⟨fun hf a b => ?_, fun h => ⟨fun _ _ _ => ?_, fun _ _ _ => ?_⟩⟩,
    fun f hf => ⟨?_, hf.eq_zsmul⟩, fun c hc => ?_,
    fun m n _ _ => ⟨s m n, s_intCast, fun t ht => uniq m n t ht⟩, fun m n _ _ t ht => ?_⟩
  · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    have h : ((1 : ℕ) : ℤ) • f 1 1 = 0 := hf.gcd_zsmul
    rw [Nat.cast_one, one_smul] at h
    rw [hf.eq_zsmul, h, smul_zero]
  · simp only [h, add_zero]
  · simp only [h, add_zero]
  · have h : ((2 : ℕ) : ℤ) • f 1 1 = 0 := hf.gcd_zsmul
    rwa [natCast_zsmul] at h
  · obtain ⟨σ, hσ⟩ := exists_hom (d := 2) (c := c) (by rwa [natCast_zsmul])
    have hs : Biadditive (s 4 6) := s_biadditive
    refine ⟨fun a b => σ (s 4 6 a b), ⟨⟨fun a a' b => ?_, fun a b b' => ?_⟩, ?_⟩, ?_⟩
    · change σ (s 4 6 (a + a') b) = _
      rw [hs.1]
      exact map_add σ _ _
    · change σ (s 4 6 a (b + b')) = _
      rw [hs.2]
      exact map_add σ _ _
    · have h := hσ 1
      rw [one_smul] at h
      exact h
    · rintro g ⟨hg, hgc⟩
      funext a b
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
      rw [hg.eq_zsmul, hgc, s_intCast]
      exact (hσ (a * b)).symm
  · obtain rfl := uniq m n t ht
    exact ⟨s_biadditive, fun f hf => existsUnique_hom hf⟩

end Arche.Developments.PlaceForPairs.Claim6
