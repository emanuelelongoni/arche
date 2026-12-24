import Arche.Lessons.SimplicialCohomology.TorusHomology

/-! The integral homology of the bouquet of a sphere and two circles. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.BouquetHomology
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared TorusProducts TorusHomology

section general
variable (R : Type) [CommRing R] {V : Type} [Finite V] [LinearOrder V]

/-- Two complexes with only one common vertex: a cycle of the union splits into cycles of the
parts. In terms of the augmented complex this holds in all degrees. -/
lemma split (A D : Complex V) (a : V) (h : Cone.Apex (MayerVietoris.meet A D) a) (k : ℕ) :
    Nonempty ((H R A true k × H R D true k) ≃ₗ[R] H R (MayerVietoris.union A D) true k) := by
  have none : ∀ k, Subsingleton (H R (MayerVietoris.meet A D) true k) :=
    fun k => (Cone.contraction R h k).1
  refine ⟨LinearEquiv.ofBijective (MayerVietoris.sumMap R A D true k) ⟨?_, ?_⟩⟩
  · obtain ⟨_, mid, _, _⟩ := MayerVietoris.longExact R A D true k
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨y, rfl⟩ := (mid x).mp hx
    rw [(none k).elim y 0, map_zero]
  · cases k with
    | zero => exact MayerVietoris.endpoint R A D true 0 (.inl rfl)
    | succ k =>
      obtain ⟨δ, _, ex, _⟩ := MayerVietoris.longExact R A D true k
      exact fun x => (ex x).mp ((none k).elim _ _)

/-- In positive degrees the augmented complex has the same homology. -/
lemma positive (K : Complex V) (n : ℕ) :
    Nonempty (H R K true (n+2) ≃ₗ[R] (chains R K).H (n+1)) := by
  suffices h : Nonempty (H R K true (n+2) ≃ₗ[R] H R K false (n+2)) from
    ⟨h.some.trans (bridge R K (n+1))⟩
  have e : ∀ k, diff (V := V) R true (k+2) = diff R false (k+2) := fun k => by simp [diff]
  have z : Z R K true (n+2) = Z R K false (n+2) := by rw [Z, Z, e]
  have b : B R K true (n+2) = B R K false (n+2) := by
    rw [B, B]; exact congrArg (fun f => (C R K (n+2+1)).map f) (e (n+1))
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ z) ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y.val ∈ B R K false (n+2)
    rw [← b]; exact hy
  · intro hx
    refine ⟨⟨x.val, by rw [z]; exact x.property⟩, ?_, rfl⟩
    change x.val ∈ B R K true (n+2)
    rw [b]; exact hx

/-- If the augmented complex has no homology in degree 0, then `H₀` is `R`. -/
lemma zeroth (K : Complex V) (a : V) (ha : [a].toFinset ∈ K.faces)
    (h : Subsingleton (H R K true 1)) : Nonempty ((chains R K).H 0 ≃ₗ[R] R) := by
  refine identify _ 0 (((ep R).comp (C R K 1).subtype).comp ((chains R K).Z 0).subtype)
    (fun r => ⟨⟨r • sx (n := 0) R [a] rfl ha, trivial⟩, ?_⟩) fun z => ⟨fun hz => ?_, ?_⟩
  · change ep R (r • word R [a]) = r
    rw [map_smul, word_one, ep_vtx, smul_eq_mul, mul_one]
  · have c : z.val.val ∈ Z R K true 1 := ⟨z.val.property, by
      change diff R true 1 z.val.val = 0
      have := d_low (K := K) z.val
      rw [show ep R z.val.val = 0 from hz, zero_smul] at this
      simpa [diff] using this⟩
    obtain ⟨y, hy, e⟩ := (Boundary.zeroClass (⟨_, c⟩ : Z R K true 1)).mp (h.elim _ _)
    exact ⟨⟨y, hy⟩, Subtype.ext ((bd_val (K := K) 0 ⟨y, hy⟩).trans (by simpa [diff] using e))⟩
  · rintro ⟨x, hx⟩
    change ep R z.val.val = 0
    rw [← hx]; exact ep_bd x
end general

lemma meet₁ : Cone.Apex (MayerVietoris.meet sphere circle₁) 0 := by
  rintro s ⟨h, g⟩
  change s ⊂ {0, 1, 2, 3} at h
  change s ⊂ {0, 4, 5} at g
  change insert 0 s ⊂ {0, 1, 2, 3} ∧ insert 0 s ⊂ {0, 4, 5}
  revert s; decide +kernel

lemma meet₂ : Cone.Apex (MayerVietoris.meet (MayerVietoris.union sphere circle₁) circle₂) 0 := by
  rintro s ⟨h, g⟩
  change s ⊂ {0, 1, 2, 3} ∨ s ⊂ {0, 4, 5} at h
  change s ⊂ {0, 6, 7} at g
  change (insert 0 s ⊂ {0, 1, 2, 3} ∨ insert 0 s ⊂ {0, 4, 5}) ∧ insert 0 s ⊂ {0, 6, 7}
  revert s; decide +kernel

/-- The groups of `W` are the direct sums of those of the three parts. -/
lemma parts (k : ℕ) : Nonempty (((H ℤ sphere true k × H ℤ circle₁ true k) × H ℤ circle₂ true k)
    ≃ₗ[ℤ] H ℤ bouquet true k) := by
  obtain ⟨e⟩ := split ℤ sphere circle₁ 0 meet₁ k
  obtain ⟨f⟩ := split ℤ _ circle₂ 0 meet₂ k
  exact ⟨(e.prodCongr (LinearEquiv.refl _ _)).trans f⟩

/-- Step 1 for `W`. -/
theorem bouquet_groups : Groups bouquet := by
  have s (k : ℕ) (h : k+1 ≠ 4) : Subsingleton (H ℤ sphere true k) := Cone.offTop ℤ _ _ h
  have c (k : ℕ) (h : k+1 ≠ 3) : Subsingleton (H ℤ circle₁ true k) := Cone.offTop ℤ _ _ h
  have c' (k : ℕ) (h : k+1 ≠ 3) : Subsingleton (H ℤ circle₂ true k) := Cone.offTop ℤ _ _ h
  refine ⟨zeroth ℤ bouquet 0 ?_ ?_, ?_, ?_, fun n => ?_⟩
  · exact (bouquet_faces _).mpr (by decide)
  · obtain ⟨e⟩ := parts 1
    have := s 1 (by decide); have := c 1 (by decide); have := c' 1 (by decide)
    exact e.symm.toEquiv.subsingleton
  · obtain ⟨e⟩ := parts 2
    obtain ⟨f⟩ := positive ℤ bouquet 0
    have := s 2 (by decide)
    let := Unique.mk' (H ℤ sphere true 2)
    let t : ℤ ≃ₗ[ℤ] H ℤ circle₁ true 2 := Cone.top ℤ _ _ rfl
    let t' : ℤ ≃ₗ[ℤ] H ℤ circle₂ true 2 := Cone.top ℤ _ _ rfl
    exact ⟨f.symm.trans (e.symm.trans ((LinearEquiv.uniqueProd.trans t.symm).prodCongr t'.symm))⟩
  · obtain ⟨e⟩ := parts 3
    obtain ⟨f⟩ := positive ℤ bouquet 1
    have := c 3 (by decide); have := c' 3 (by decide)
    let := Unique.mk' (H ℤ circle₁ true 3)
    let := Unique.mk' (H ℤ circle₂ true 3)
    let t : ℤ ≃ₗ[ℤ] H ℤ sphere true 3 := Cone.top ℤ _ _ rfl
    exact ⟨f.symm.trans (e.symm.trans (LinearEquiv.prodUnique.trans
      (LinearEquiv.prodUnique.trans t.symm)))⟩
  · obtain ⟨e⟩ := parts (n+4)
    obtain ⟨f⟩ := positive ℤ bouquet (n+2)
    have := s (n+4) (by omega); have := c (n+4) (by omega); have := c' (n+4) (by omega)
    exact (e.trans f).symm.toEquiv.subsingleton
end Arche.Lessons.SimplicialCohomology.BouquetHomology
