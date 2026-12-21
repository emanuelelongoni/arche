import Mathlib

namespace Arche.Lessons.Homomorphisms.KernelRoutes

open scoped Pointwise
open MulOpposite Subgroup

universe u
variable {G : Type u} {H : Type*} [Group G] [Group H]

theorem cancelInTarget (f : G → H) (mul : ∀ a b, f (a*b) = f a * f b) :
    f 1 = 1 ∧ (∀ a, f a⁻¹ = (f a)⁻¹) ∧ ∀ a (k : ℤ), f (a ^ k) = f a ^ k := by
  have s1 : f 1 = 1 := by
    have h : f 1 = f 1 * f 1 := by simpa only [one_mul] using mul 1 1
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using
      congrArg (fun x => (f 1)⁻¹ * x) h.symm
  have s2 (a : G) : f a * f a⁻¹ = 1 ∧ f a⁻¹ * f a = 1 :=
    ⟨by rw [← mul, mul_inv_cancel, s1], by rw [← mul, inv_mul_cancel, s1]⟩
  have s3 (a : G) : f a⁻¹ = (f a)⁻¹ := by
    calc
      _ = f a⁻¹ * (f a * (f a)⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = (f a⁻¹ * f a) * (f a)⁻¹ := (mul_assoc ..).symm
      _ = _ := by rw [(s2 a).2, one_mul]
  have s4 (a : G) (n : ℕ) : f (a ^ n) = f a ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, s1]
    | succ n ih => rw [pow_succ, mul, ih, pow_succ]
  refine ⟨s1, s3, ?_⟩
  intro a k
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using s4 a n
  | negSucc n =>
    -- s5. Apply natural powers to the inverse base.
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, s4, s3, inv_pow]

theorem subgroupTest (f : G →* H) :
    (∃ K : Subgroup G, (K : Set G) = {x | f x = 1}) ∧
    (∀ L : Subgroup G, ∃ M : Subgroup H, (M : Set H) = f '' (L : Set G)) ∧
    ∃ I : Subgroup H, (I : Set H) = Set.range f := by
  let s1 : Subgroup G := {
    carrier := {x | f x = 1}
    one_mem' := map_one f
    mul_mem' := by
      intro a b ha hb
      change f (a*b) = 1
      rw [map_mul, show f a = 1 from ha, show f b = 1 from hb, one_mul]
    inv_mem' := by
      intro a ha
      change f a⁻¹ = 1
      rw [map_inv, show f a = 1 from ha, inv_one] }
  let s2 (L : Subgroup G) : Subgroup H := {
    carrier := f '' (L : Set G)
    one_mem' := ⟨1, L.one_mem, map_one f⟩
    mul_mem' := by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a*b, L.mul_mem ha hb, map_mul f a b⟩
    inv_mem' := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a⁻¹, L.inv_mem ha, map_inv f a⟩ }
  -- s3. Specialize the image construction to the whole group.
  refine ⟨⟨s1, rfl⟩, fun L => ⟨s2 L, rfl⟩, s2 ⊤, ?_⟩
  exact Set.ext fun _ => ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, trivial, h⟩⟩

theorem readOffQuotient (N : Subgroup G) [N.Normal] :
    ∃ p : G →* G ⧸ N, (∀ a, p a = (a : G ⧸ N)) ∧ Function.Surjective p ∧
      p.ker = N ∧ ∀ a, p ⁻¹' {p a} = a • (N : Set G) := by
  let s1 : G →* G ⧸ N := ⟨⟨QuotientGroup.mk, rfl⟩, fun _ _ => rfl⟩
  have s2 : Function.Surjective s1 := fun x => Quotient.inductionOn x (fun a => ⟨a, rfl⟩)
  have s3 : s1.ker = N := by
    ext a
    change (a : G ⧸ N) = ((1 : G) : G ⧸ N) ↔ a ∈ N
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
  refine ⟨s1, fun _ => rfl, s2, s3, ?_⟩
  -- s4
  intro a
  ext b
  change (b : G ⧸ N) = a ↔ b ∈ a • (N : Set G)
  rw [eq_comm, QuotientGroup.eq, mem_leftCoset_iff, SetLike.mem_coe]

private theorem leftTest (f : G →* H) (a b : G) :
    f a = f b ↔ a⁻¹ * b ∈ f.ker := by
  change f a = f b ↔ f (a⁻¹ * b) = 1
  rw [map_mul, map_inv]
  exact ⟨fun h => by rw [h, inv_mul_cancel], fun h => by
    simpa only [mul_inv_cancel_left, mul_one] using congrArg (fun x => f a * x) h.symm⟩

private theorem rightTest (f : G →* H) (a b : G) :
    f a = f b ↔ b * a⁻¹ ∈ f.ker := by
  change f a = f b ↔ f (b * a⁻¹) = 1
  rw [map_mul, map_inv]
  exact ⟨fun h => by rw [h, mul_inv_cancel], fun h => by
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using
      congrArg (fun x => x * f a) h.symm⟩

theorem moveToIdentity (f : G →* H) :
    (∀ a b, f a = f b ↔ a⁻¹ * b ∈ f.ker) ∧
    (∀ a b, f a = f b ↔ b * a⁻¹ ∈ f.ker) ∧
    (∀ a, f ⁻¹' {f a} = a • (f.ker : Set G) ∧ f ⁻¹' {f a} = op a • (f.ker : Set G)) ∧
    ∀ y ∈ f.range, Nonempty (f.ker ≃ {b // f b = y}) := by
  have s1 := leftTest f
  have s2 := rightTest f
  have s3 (a : G) : f ⁻¹' {f a} = a • (f.ker : Set G) ∧
      f ⁻¹' {f a} = op a • (f.ker : Set G) := by
    constructor
    · ext b
      change f b = f a ↔ _
      rw [eq_comm, s1, mem_leftCoset_iff, SetLike.mem_coe]
    · ext b
      change f b = f a ↔ _
      rw [eq_comm, s2, mem_rightCoset_iff, SetLike.mem_coe]
  refine ⟨s1, s2, s3, ?_⟩
  -- s4. The inverse of coset translation back to K sends k to ak.
  rintro _ ⟨a, rfl⟩
  change Nonempty (f.ker ≃ ↥(f ⁻¹' {f a}))
  rw [(s3 a).1]
  exact ⟨(Subgroup.leftCosetEquivSubgroup (s := f.ker) a).symm⟩

theorem leftAndRightFibres (f : G →* H) :
    (∀ a, f ⁻¹' {f a} = a • (f.ker : Set G) ∧ f ⁻¹' {f a} = op a • (f.ker : Set G)) ∧
    f.ker.Normal := by
  have s1 (a : G) : f ⁻¹' {f a} = a • (f.ker : Set G) := by
    ext x
    change f x = f a ↔ _
    rw [eq_comm, leftTest, mem_leftCoset_iff, SetLike.mem_coe]
  have s2 (a : G) : f ⁻¹' {f a} = op a • (f.ker : Set G) := by
    ext x
    change f x = f a ↔ _
    rw [eq_comm, rightTest, mem_rightCoset_iff, SetLike.mem_coe]
  have s3 (a : G) := (s1 a).symm.trans (s2 a)
  -- s4
  exact ⟨fun a => ⟨s1 a, s2 a⟩, (normal_iff_eq_cosets f.ker).mpr s3⟩

private theorem conjugate (f : G →* H) : f.ker.Normal := by
  -- s1. The kernel is already a subgroup.
  -- s2. Check its closure under conjugation.
  constructor
  intro k hk g
  change f (g*k*g⁻¹) = 1
  rw [map_mul, map_mul, map_inv, show f k = 1 from hk, mul_one, mul_inv_cancel]

theorem conjugateLandsInKernel (f : G →* H) :
    f.ker.Normal ∧
    (∀ N : Subgroup G, ∀ [N.Normal], ∃ p : G →* G ⧸ N,
      (∀ a, p a = (a : G ⧸ N)) ∧ p.ker = N) ∧
    (∀ a, f ⁻¹' {f a} = a • (f.ker : Set G) ∧ f ⁻¹' {f a} = op a • (f.ker : Set G)) ∧
    ∀ N : Subgroup G, N.Normal ↔ ∃ (T : Type u) (_ : Group T) (p : G →* T), p.ker = N := by
  have s2 := conjugate f
  have s3 (N : Subgroup G) [N.Normal] :
      ∃ p : G →* G ⧸ N, (∀ a, p a = (a : G ⧸ N)) ∧ p.ker = N := by
    obtain ⟨p, hp, _, hk, _⟩ := readOffQuotient N
    exact ⟨p, hp, hk⟩
  have s4 (a : G) : f ⁻¹' {f a} = a • (f.ker : Set G) := by
    ext x
    change f x = f a ↔ _
    rw [eq_comm, leftTest, mem_leftCoset_iff, SetLike.mem_coe]
  have s5 := (normal_iff_eq_cosets f.ker).mp s2
  refine ⟨s2, s3, fun a => ⟨s4 a, (s4 a).trans (s5 a)⟩, ?_⟩
  -- s6. The quotient witness lives in the universe of G.
  intro N
  constructor
  · intro hn
    obtain ⟨p, _, hk⟩ := s3 N
    exact ⟨G ⧸ N, inferInstance, p, hk⟩
  · rintro ⟨T, inst, p, rfl⟩
    exact conjugate p

end Arche.Lessons.Homomorphisms.KernelRoutes

