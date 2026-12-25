import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Exactness of a sequence of left modules, zeros at the ends, and sequences of multiplications.
The module `0` is `PUnit`. -/

namespace Arche.Lessons.First.W2Sequences.Ends

open Function

section Modules

variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `A → B → C` is exact at `B`: the image of `f` is the kernel of `g`. -/
def ExactAt (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop := LinearMap.range f = LinearMap.ker g

/-- The map `0 → A`. -/
abbrev fromZero (R A : Type*) [Ring R] [AddCommGroup A] [Module R A] : PUnit.{1} →ₗ[R] A := 0

/-- The map `A → 0`. -/
abbrev toZero (R A : Type*) [Ring R] [AddCommGroup A] [Module R A] : A →ₗ[R] PUnit.{1} := 0

/-- `0 → A → B → C → 0` is exact at `A`, at `B` and at `C`. -/
def ShortExact (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  ExactAt (fromZero R A) f ∧ ExactAt f g ∧ ExactAt g (toZero R C)

theorem ExactAt.mem_iff {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : ExactAt f g) (b : B) :
    g b = 0 ↔ ∃ a, f a = b := by
  rw [← LinearMap.mem_ker, ← h, LinearMap.mem_range]

/-- Step 1, first claim: the image of `0 → A` is zero. -/
theorem exact_left (f : A →ₗ[R] B) : ExactAt (fromZero R A) f ↔ Injective f := by
  unfold ExactAt
  rw [LinearMap.range_zero, ← LinearMap.ker_eq_bot]
  exact eq_comm

/-- Step 1, second claim: the kernel of `B → 0` is `B`. -/
theorem exact_right (f : A →ₗ[R] B) : ExactAt f (toZero R B) ↔ Surjective f := by
  unfold ExactAt
  rw [LinearMap.ker_zero, LinearMap.range_eq_top]

/-- Step 1, third claim. -/
theorem exact_both (f : A →ₗ[R] B) :
    (ExactAt (fromZero R A) f ∧ ExactAt f (toZero R B)) ↔ ∃ e : A ≃ₗ[R] B, ∀ a, e a = f a := by
  rw [exact_left, exact_right]
  constructor
  · intro h
    exact ⟨LinearEquiv.ofBijective f h, fun _ => rfl⟩
  · rintro ⟨e, he⟩
    have : (e : A → B) = f := funext he
    rw [← this]
    exact e.bijective

/-- Step 1, fourth claim: in `0 → A → 0` exactness says `{0} = A`. -/
theorem exact_zero : ExactAt (fromZero R A) (toZero R A) ↔ ∀ a : A, a = 0 := by
  unfold ExactAt
  rw [LinearMap.range_zero, LinearMap.ker_zero]
  constructor
  · intro h a
    exact (Submodule.mem_bot R).mp (h ▸ Submodule.mem_top)
  · intro h
    exact (Submodule.eq_top_iff'.mpr fun a => (Submodule.mem_bot R).mpr (h a))

/-- Step 2: `0 → ker f → A → B → coker f → 0` is exact at all four places. -/
theorem kernel_cokernel (f : A →ₗ[R] B) :
    ExactAt (fromZero R (LinearMap.ker f)) (LinearMap.ker f).subtype ∧
    ExactAt (LinearMap.ker f).subtype f ∧
    ExactAt f (LinearMap.range f).mkQ ∧
    ExactAt (LinearMap.range f).mkQ (toZero R (B ⧸ LinearMap.range f)) :=
  ⟨(exact_left _).mpr Subtype.val_injective, Submodule.range_subtype _,
    (Submodule.ker_mkQ _).symm, (exact_right _).mpr (Submodule.mkQ_surjective _)⟩

/-- Step 3: maps into the middle. -/
theorem lift_left (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h0 : ExactAt (fromZero R A) f)
    (h1 : ExactAt f g) (h : M →ₗ[R] B) (hh : g ∘ₗ h = 0) : ∃! k : M →ₗ[R] A, f ∘ₗ k = h := by
  have inj := (exact_left f).mp h0
  have ex : ∀ m, ∃ a, f a = h m := fun m =>
    (h1.mem_iff (h m)).mp (LinearMap.congr_fun hh m)
  choose k hk using ex
  refine ⟨{ toFun := k, map_add' := fun m m' => inj ?_, map_smul' := fun r m => inj ?_ }, ?_, ?_⟩
  · rw [map_add, hk, hk, hk, map_add]
  · rw [RingHom.id_apply, map_smul, hk, hk, map_smul]
  · exact LinearMap.ext hk
  · intro k' hk'
    refine LinearMap.ext fun m => inj ?_
    exact (LinearMap.congr_fun hk' m).trans (hk m).symm

/-- Step 4: maps out of the middle. -/
theorem lift_right (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h1 : ExactAt f g)
    (h2 : ExactAt g (toZero R C)) (h : B →ₗ[R] M) (hh : h ∘ₗ f = 0) :
    ∃! k : C →ₗ[R] M, k ∘ₗ g = h := by
  have sur := (exact_right g).mp h2
  have wd : ∀ b b', g b = g b' → h b = h b' := by
    intro b b' e
    obtain ⟨a, ha⟩ := (h1.mem_iff (b - b')).mp (by rw [map_sub, e, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← ha]
    exact LinearMap.congr_fun hh a
  choose s hs using sur
  have val : ∀ b, h (s (g b)) = h b := fun b => wd _ _ (hs _)
  refine ⟨{ toFun := fun c => h (s c), map_add' := fun c c' => ?_, map_smul' := fun r c => ?_ },
    LinearMap.ext val, ?_⟩
  · rw [← map_add]
    exact wd _ _ (by rw [map_add, hs, hs, hs])
  · rw [RingHom.id_apply, ← map_smul]
    exact wd _ _ (by rw [map_smul, hs, hs])
  · intro k' hk'
    refine LinearMap.ext fun c => ?_
    have := LinearMap.congr_fun hk' (s c)
    rw [LinearMap.comp_apply, hs] at this
    exact this

/-- Certifies `mod.sequences.ends.proof`: parts (a), (b), (c) and (d). -/
theorem ends (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    ((ExactAt (fromZero R A) f ↔ Injective f) ∧
      (ExactAt f (toZero R B) ↔ Surjective f) ∧
      ((ExactAt (fromZero R A) f ∧ ExactAt f (toZero R B)) ↔ ∃ e : A ≃ₗ[R] B, ∀ a, e a = f a) ∧
      (ExactAt (fromZero R A) (toZero R A) ↔ ∀ a : A, a = 0)) ∧
    (ExactAt (fromZero R (LinearMap.ker f)) (LinearMap.ker f).subtype ∧
      ExactAt (LinearMap.ker f).subtype f ∧
      ExactAt f (LinearMap.range f).mkQ ∧
      ExactAt (LinearMap.range f).mkQ (toZero R (B ⧸ LinearMap.range f))) ∧
    (ExactAt (fromZero R A) f → ExactAt f g →
      ∀ h : M →ₗ[R] B, g ∘ₗ h = 0 → ∃! k : M →ₗ[R] A, f ∘ₗ k = h) ∧
    (ExactAt f g → ExactAt g (toZero R C) →
      ∀ h : B →ₗ[R] M, h ∘ₗ f = 0 → ∃! k : C →ₗ[R] M, k ∘ₗ g = h) :=
  ⟨⟨exact_left f, exact_right f, exact_both f, exact_zero⟩, kernel_cokernel f,
    lift_left f g, lift_right f g⟩

end Modules

section Multiplication

/-- Multiplication by `a` on `ℤ/n`. -/
def mul (n : ℕ) (a : ℕ) : ZMod n →ₗ[ℤ] ZMod n := (AddMonoidHom.mulLeft (a : ZMod n)).toIntLinearMap

@[simp] theorem mul_apply (n a : ℕ) (x : ZMod n) : mul n a x = a * x := rfl

/-- The map `ℤ/4 → ℤ/12` that sends `1` to `3`. -/
def three : ZMod 4 →ₗ[ℤ] ZMod 12 :=
  (AddMonoidHom.mk' (fun x : ZMod 4 => ((3 * x.val : ℕ) : ZMod 12)) (by decide)).toIntLinearMap

/-- The remainder modulo `4` on `ℤ/12`. -/
def rem4 : ZMod 12 →ₗ[ℤ] ZMod 4 :=
  (ZMod.castHom (by norm_num : 4 ∣ 12) (ZMod 4)).toAddMonoidHom.toIntLinearMap

/-- For `n = ab` we have `ax = 0` in `ℤ/n` exactly if `x` is a multiple of `b`. -/
theorem mul_eq_zero_iff (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ZMod (a * b)) :
    (a : ZMod (a * b)) * x = 0 ↔ ∃ y : ZMod (a * b), (b : ZMod (a * b)) * y = x := by
  have : NeZero (a * b) := ⟨by positivity⟩
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left (by omega) h
    exact ⟨c, by rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]⟩
  · rintro ⟨y, rfl⟩
    rw [← mul_assoc, ← Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem exact_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ExactAt (mul (a * b) b) (mul (a * b) a) :=
  Submodule.ext fun x => (mul_eq_zero_iff a b ha hb x).symm

/-- The sequence in which `a` and `b` alternate, without an end, is exact at every place. -/
theorem exact_alternate (n a b : ℕ) (hn : n = a * b) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : ℤ) :
    ExactAt (mul n (if Even i then a else b)) (mul n (if Even (i + 1) then a else b)) := by
  by_cases h : Even i
  · rw [ite_eq_left h, ite_eq_right (by rw [Int.even_add_one]; exact not_not.mpr h), hn, Nat.mul_comm]
    exact exact_mul b a hb ha
  · rw [ite_eq_right h, ite_eq_left (Int.even_add_one.mpr h), hn]
    exact exact_mul a b ha hb

theorem range_eq_of {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B) (S : Set B)
    (h : ∀ y, (∃ x, f x = y) ↔ y ∈ S) : (LinearMap.range f : Set B) = S := Set.ext h

theorem ker_eq_of {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B) (S : Set A)
    (h : ∀ x, f x = 0 ↔ x ∈ S) : (LinearMap.ker f : Set A) = S := Set.ext h

/-- `0 → ℤ/4 → ℤ/12 → ℤ/12 → ℤ/4 → 0` with the maps `3`, `8` and the remainder: the kernel of `8`
is reached by `3`, and the image of `8` is the kernel of the remainder. -/
theorem exact_eight :
    ExactAt (fromZero ℤ (ZMod 4)) three ∧ ExactAt three (mul 12 8) ∧
    ExactAt (mul 12 8) rem4 ∧ ExactAt rem4 (toZero ℤ (ZMod 4)) := by
  have k : (LinearMap.ker (mul 12 8) : Set (ZMod 12)) = {0, 3, 6, 9} := ker_eq_of _ _ (by decide)
  have i : (LinearMap.range (mul 12 8) : Set (ZMod 12)) = {0, 4, 8} := range_eq_of _ _ (by decide)
  refine ⟨(exact_left _).mpr (by decide), SetLike.coe_injective ?_, SetLike.coe_injective ?_,
    (exact_right _).mpr (by decide)⟩
  · rw [k]
    exact range_eq_of _ _ (by decide)
  · rw [i]
    exact (ker_eq_of _ _ (by decide)).symm

/-- On `ℤ/8` with all arrows `4` the quotient of the kernel by the image has two elements. -/
theorem left_over : Nat.card (LinearMap.ker (mul 8 4) ⧸
    (LinearMap.range (mul 8 4)).comap (LinearMap.ker (mul 8 4)).subtype) = 2 := by
  set K := LinearMap.ker (mul 8 4)
  set I := (LinearMap.range (mul 8 4)).comap K.subtype
  have hK : Nat.card K = 4 := by
    have : (K : Set (ZMod 8)) = (({0, 2, 4, 6} : Finset (ZMod 8)) : Set (ZMod 8)) :=
      ker_eq_of _ _ (by decide)
    change Nat.card (K : Set (ZMod 8)) = 4
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hI : Nat.card I = 2 := by
    have le : LinearMap.range (mul 8 4) ≤ K := by
      rintro _ ⟨x, rfl⟩
      exact (by decide : ∀ x : ZMod 8, mul 8 4 (mul 8 4 x) = 0) x
    have e : Nat.card I = Nat.card (LinearMap.range (mul 8 4)) :=
      Nat.card_congr (Submodule.comapSubtypeEquivOfLe le).toEquiv
    have : (LinearMap.range (mul 8 4) : Set (ZMod 8)) =
        (({0, 4} : Finset (ZMod 8)) : Set (ZMod 8)) := range_eq_of _ _ (by decide)
    rw [e]
    change Nat.card (LinearMap.range (mul 8 4) : Set (ZMod 8)) = 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have := Submodule.card_eq_card_quotient_mul_card I
  rw [hK, hI] at this
  omega

/-- Certifies `mod.sequences.eg-multiplication`: the sequence of doublings on `ℤ/4`, two numbers in
turn, the two failures on `ℤ/8`, and the kernel and cokernel of `8` on `ℤ/12`. -/
theorem eg_multiplication :
    -- A sequence without an end
    ((LinearMap.range (mul 4 2) : Set (ZMod 4)) = {0, 2} ∧
      (LinearMap.ker (mul 4 2) : Set (ZMod 4)) = {0, 2} ∧ ExactAt (mul 4 2) (mul 4 2)) ∧
    -- Two numbers in turn
    (∀ n a b : ℕ, n = a * b → 1 ≤ a → 1 ≤ b →
      (∀ x : ZMod n, (a : ZMod n) * x = 0 ↔ ∃ y : ZMod n, (b : ZMod n) * y = x) ∧
      ∀ i : ℤ, ExactAt (mul n (if Even i then a else b)) (mul n (if Even (i + 1) then a else b))) ∧
    (ExactAt (mul 6 2) (mul 6 3) ∧ ExactAt (mul 6 3) (mul 6 2)) ∧
    -- Where it fails, all arrows 2
    (mul 8 2 ∘ₗ mul 8 2 = mul 8 4 ∧ mul 8 4 ≠ 0 ∧
      (LinearMap.range (mul 8 2) : Set (ZMod 8)) = {0, 2, 4, 6} ∧
      (LinearMap.ker (mul 8 2) : Set (ZMod 8)) = {0, 4} ∧
      LinearMap.ker (mul 8 2) < LinearMap.range (mul 8 2) ∧ ¬ ExactAt (mul 8 2) (mul 8 2)) ∧
    -- Where it fails, all arrows 4
    (mul 8 4 ∘ₗ mul 8 4 = 0 ∧
      (LinearMap.range (mul 8 4) : Set (ZMod 8)) = {0, 4} ∧
      (LinearMap.ker (mul 8 4) : Set (ZMod 8)) = {0, 2, 4, 6} ∧
      LinearMap.range (mul 8 4) < LinearMap.ker (mul 8 4) ∧ ¬ ExactAt (mul 8 4) (mul 8 4) ∧
      Nat.card (LinearMap.ker (mul 8 4) ⧸
        (LinearMap.range (mul 8 4)).comap (LinearMap.ker (mul 8 4)).subtype) = 2) ∧
    -- Kernel and cokernel
    ((LinearMap.ker (mul 12 8) : Set (ZMod 12)) = {0, 3, 6, 9} ∧
      (LinearMap.range (mul 12 8) : Set (ZMod 12)) = {0, 4, 8} ∧ three 1 = 3 ∧
      ExactAt (fromZero ℤ (ZMod 4)) three ∧ ExactAt three (mul 12 8) ∧
      ExactAt (mul 12 8) rem4 ∧ ExactAt rem4 (toZero ℤ (ZMod 4))) := by
  have r4 : (LinearMap.range (mul 4 2) : Set (ZMod 4)) = {0, 2} := range_eq_of _ _ (by decide)
  have k4 : (LinearMap.ker (mul 4 2) : Set (ZMod 4)) = {0, 2} := ker_eq_of _ _ (by decide)
  have r2 : (LinearMap.range (mul 8 2) : Set (ZMod 8)) = {0, 2, 4, 6} :=
    range_eq_of _ _ (by decide)
  have k2 : (LinearMap.ker (mul 8 2) : Set (ZMod 8)) = {0, 4} := ker_eq_of _ _ (by decide)
  have r8 : (LinearMap.range (mul 8 4) : Set (ZMod 8)) = {0, 4} := range_eq_of _ _ (by decide)
  have k8 : (LinearMap.ker (mul 8 4) : Set (ZMod 8)) = {0, 2, 4, 6} := ker_eq_of _ _ (by decide)
  have lt : ({0, 4} : Set (ZMod 8)) ⊂ {0, 2, 4, 6} := by
    refine ⟨by intro x; revert x; decide, fun h => ?_⟩
    exact (by decide : ¬ (2 : ZMod 8) ∈ ({0, 4} : Set (ZMod 8))) (h (by decide))
  have lt2 : LinearMap.ker (mul 8 2) < LinearMap.range (mul 8 2) := by
    rw [← SetLike.coe_ssubset_coe, r2, k2]
    exact lt
  have lt4 : LinearMap.range (mul 8 4) < LinearMap.ker (mul 8 4) := by
    rw [← SetLike.coe_ssubset_coe, r8, k8]
    exact lt
  refine ⟨⟨r4, k4, SetLike.coe_injective (r4.trans k4.symm)⟩, ?_, ?_,
    ⟨LinearMap.ext (by decide), fun h => ?_, r2, k2, lt2, fun h => lt2.ne h.symm⟩,
    ⟨LinearMap.ext (by decide), r8, k8, lt4, fun h => lt4.ne h, left_over⟩,
    ker_eq_of _ _ (by decide), range_eq_of _ _ (by decide), by decide, exact_eight⟩
  · intro n a b hn ha hb
    refine ⟨?_, exact_alternate n a b hn ha hb⟩
    subst hn
    exact mul_eq_zero_iff a b ha hb
  · exact ⟨exact_mul 3 2 (by norm_num) (by norm_num), exact_mul 2 3 (by norm_num) (by norm_num)⟩
  · exact (by decide : mul 8 4 1 ≠ 0) (LinearMap.congr_fun h 1)

end Multiplication

end Arche.Lessons.First.W2Sequences.Ends
