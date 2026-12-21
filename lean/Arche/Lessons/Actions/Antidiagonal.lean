import Mathlib

namespace Arche.Lessons.Actions.Antidiagonal

variable {P : Type*} [Group P]
def Left (S : Set P) := ∃ (c : P) (U : Subgroup P), ∀ p, p ∈ S ↔ c⁻¹ * p ∈ U
def Right (S : Set P) := ∃ (c : P) (U : Subgroup P), ∀ p, p ∈ S ↔ p * c⁻¹ ∈ U
def shift (a b : P) (S : Set P) := {p | a⁻¹ * p * b⁻¹ ∈ S}

theorem shiftLeft (a b : P) (S : Set P) : Left S → Left (shift a b S) := by
  rintro ⟨c,U,hu⟩
  refine ⟨a*c*b, U.comap (MulAut.conj b).toMonoidHom, fun p => ?_⟩
  change a⁻¹ * p * b⁻¹ ∈ S ↔ b * ((a*c*b)⁻¹ * p) * b⁻¹ ∈ U
  rw [hu, show b * ((a*c*b)⁻¹ * p) * b⁻¹ = c⁻¹ * (a⁻¹ * p * b⁻¹) by group]

theorem shiftRight (a b : P) (S : Set P) : Right S → Right (shift a b S) := by
  rintro ⟨c,U,hu⟩
  refine ⟨a*c*b, U.comap (MulAut.conj a).symm.toMonoidHom, fun p => ?_⟩
  change a⁻¹ * p * b⁻¹ ∈ S ↔ a⁻¹ * (p * (a*c*b)⁻¹) * a ∈ U
  rw [hu, show a⁻¹ * (p * (a*c*b)⁻¹) * a = (a⁻¹ * p * b⁻¹) * c⁻¹ by group]

theorem undo (a b : P) (S : Set P) : shift a⁻¹ b⁻¹ (shift a b S) = S := by
  ext p
  change a⁻¹ * ((a⁻¹)⁻¹ * p * (b⁻¹)⁻¹) * b⁻¹ ∈ S ↔ _
  rw [show a⁻¹ * ((a⁻¹)⁻¹ * p * (b⁻¹)⁻¹) * b⁻¹ = p by group]

def IsSub (S : Set P) := ∃ U : Subgroup P, S = (U : Set P)

theorem throughOne (S : Set P) (h : (1 : P) ∈ S) :
    (Left S ↔ IsSub S) ∧ (Right S ↔ IsSub S) := by
  constructor
  · constructor
    · rintro ⟨c,U,hu⟩
      have m : c⁻¹ ∈ U := by simpa using (hu 1).mp h
      exact ⟨U, Set.ext fun p => (hu p).trans (U.mul_mem_cancel_left m)⟩
    · rintro ⟨U,rfl⟩
      exact ⟨1,U,fun p => by simp⟩
  · constructor
    · rintro ⟨c,U,hu⟩
      have m : c⁻¹ ∈ U := by simpa using (hu 1).mp h
      exact ⟨U, Set.ext fun p => (hu p).trans (U.mul_mem_cancel_right m)⟩
    · rintro ⟨U,rfl⟩
      exact ⟨1,U,fun p => by simp⟩

variable {G : Type*} [Group G] (H K : Subgroup G)
def fibre (g : G) : Set (H × K) := {p | p.1.val * p.2.val = g}
def abelian := ∀ x y : (H ⊓ K : Subgroup G), x.val * y.val = y.val * x.val

theorem middle (p : H × K) :
    p ∈ fibre H K 1 ↔ p.1.val ∈ H ⊓ K ∧ p.2.val = p.1.val⁻¹ := by
  change p.1.val * p.2.val = 1 ↔ _
  constructor
  · intro h
    have e := (inv_eq_of_mul_eq_one_right h).symm
    exact ⟨⟨p.1.property, by simpa [e] using K.inv_mem p.2.property⟩, e⟩
  · rintro ⟨_, e⟩
    rw [e, mul_inv_cancel]

theorem anti : IsSub (fibre H K 1) ↔ abelian H K := by
  constructor
  · rintro ⟨U,hu⟩ x y
    let d (z : (H ⊓ K : Subgroup G)) : H × K :=
      (⟨z.val, z.property.1⟩, ⟨z.val⁻¹, K.inv_mem z.property.2⟩)
    have m (z) : d z ∈ U := by
      change d z ∈ (U : Set (H × K))
      rw [← hu]
      exact (middle H K _).mpr ⟨z.property,rfl⟩
    have hm : d x * d y ∈ fibre H K 1 := by rw [hu]; exact U.mul_mem (m x) (m y)
    have he : x.val⁻¹ * y.val⁻¹ = (x.val * y.val)⁻¹ := ((middle H K _).mp hm).2
    exact inv_injective (by rw [← he, mul_inv_rev])
  · intro comm
    refine ⟨{ carrier := fibre H K 1, one_mem' := one_mul (1 : G),
              mul_mem' := ?_, inv_mem' := ?_ }, rfl⟩
    · intro p q hp hq
      obtain ⟨hx,ex⟩ := (middle H K p).mp hp
      obtain ⟨hy,ey⟩ := (middle H K q).mp hq
      change p.1.val * q.1.val * (p.2.val * q.2.val) = 1
      rw [ex,ey, comm ⟨_,hx⟩ ⟨_,hy⟩]
      group
    · intro p hp
      change p.1.val⁻¹ * p.2.val⁻¹ = 1
      rw [((middle H K p).mp hp).2, inv_inv, inv_mul_cancel]

theorem criterion (h : H) (k : K) :
    (Left (fibre H K (h.val * k.val)) ↔ abelian H K) ∧
    (Right (fibre H K (h.val * k.val)) ↔ abelian H K) ∧
    (IsSub (fibre H K 1) ↔ abelian H K) := by
  let a : H × K := (h,1)
  let b : H × K := (1,k)
  let S := fibre H K 1
  have he : fibre H K (h.val * k.val) = shift a b S := by
    ext p
    change p.1.val * p.2.val = h.val * k.val ↔
      (h.val⁻¹ * p.1.val * (1 : G)⁻¹) * ((1 : G)⁻¹ * p.2.val * k.val⁻¹) = 1
    rw [show (h.val⁻¹ * p.1.val * (1 : G)⁻¹) * ((1 : G)⁻¹ * p.2.val * k.val⁻¹) =
      h.val⁻¹ * (p.1.val * p.2.val) * k.val⁻¹ by group, mul_inv_eq_one, inv_mul_eq_iff_eq_mul]
  have m := throughOne S (one_mul (1 : G))
  rw [he]
  refine ⟨Iff.trans ⟨?_, shiftLeft a b S⟩ (m.1.trans (anti H K)),
    Iff.trans ⟨?_, shiftRight a b S⟩ (m.2.trans (anti H K)), anti H K⟩
  · intro l
    simpa only [undo] using shiftLeft a⁻¹ b⁻¹ _ l
  · intro r
    simpa only [undo] using shiftRight a⁻¹ b⁻¹ _ r

end Arche.Lessons.Actions.Antidiagonal
