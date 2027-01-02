import Mathlib

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Torsion
variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

def T : AddSubgroup A where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x = 0}
  zero_mem' := ⟨1, Nat.one_pos, one_smul _ _⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul m n y, hy, smul_zero, add_zero, mul_comm, mul_smul, hx, smul_zero]
  neg_mem' := by
    rintro x ⟨m,hm,hx⟩
    exact ⟨m,hm,by rw [smul_neg,hx,neg_zero]⟩

private lemma maps {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (x : X) (hx : x ∈ T X) : f x ∈ T Y := by
  obtain ⟨m,hm,h⟩ := hx
  exact ⟨m,hm,by rw [← map_nsmul, h, map_zero]⟩

theorem properties :
    (∀ x : A, x ∈ T A ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0) ∧
    (∀ q : A ⧸ T A, ∀ k : ℕ, 0 < k → k • q = 0 → q = 0) ∧
    (∀ f : A →+ B, ∀ x ∈ T A, f x ∈ T B) ∧
    ∀ e : A ≃+ B, (T A).map e.toAddMonoidHom = T B ∧
      ∃ E : (A ⧸ T A) ≃+ (B ⧸ T B), ∀ x : A,
        E (QuotientAddGroup.mk x) = QuotientAddGroup.mk (e x) := by
  refine ⟨fun _ => Iff.rfl, ?_, maps, ?_⟩
  · intro q k hk h
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (T A) q
    rw [← map_nsmul] at h
    obtain ⟨l,hl,hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨l*k, Nat.mul_pos hl hk, by rw [mul_smul,hx]⟩
  intro e
  have iffT (x : A) : e x ∈ T B ↔ x ∈ T A :=
    ⟨fun hx => by simpa using maps e.symm.toAddMonoidHom (e x) hx, maps e.toAddMonoidHom x⟩
  constructor
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨by rintro ⟨z,hz,he⟩; rw [← he]; exact maps e.toAddMonoidHom z hz,
      fun h => ⟨x,(iffT x).mp h,rfl⟩⟩
  let f := (QuotientAddGroup.mk' (T B)).comp e.toAddMonoidHom
  have onto : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective (T B)).comp e.surjective
  have ker : f.ker = T A := by
    ext x
    exact (QuotientAddGroup.eq_zero_iff (e x)).trans (iffT x)
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f onto), fun _ => rfl⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm1.Torsion
