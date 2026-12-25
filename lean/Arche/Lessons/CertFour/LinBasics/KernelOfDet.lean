import Arche.Lessons.CertFour.LinBasics.Shared

namespace Arche.Lessons.CertFour.LinBasics.KernelOfDet

open Matrix Shared

variable {F : Type*} [Field F] {n : ℕ}

/-- `det : GL_n(F) → F^*`. -/
def det : GL (Fin n) F →* Fˣ where
  toFun A := Units.mk0 A.val.det A.det_ne_zero
  map_one' := Units.ext det_one
  map_mul' A B := Units.ext (det_mul A.val B.val)

theorem det_val (A : GL (Fin n) F) : (det A : F) = A.val.det := rfl

theorem ker_det : (det : GL (Fin n) F →* Fˣ).ker = SL F n := by
  ext A
  rw [MonoidHom.mem_ker, Units.ext_iff]
  rfl

variable [NeZero n]

/-- `diag(d, 1, …, 1)`. -/
def corner (n : ℕ) [NeZero n] (d : F) : Matrix (Fin n) (Fin n) F :=
  diagonal fun i => if i = 0 then d else 1

theorem det_corner (d : F) : (corner n d).det = d := by
  rw [corner, det_diagonal, Finset.prod_ite_eq' Finset.univ 0 fun _ => d, ite_eq_left (Finset.mem_univ _)]

theorem corner_mul (c d : F) : corner n c * corner n d = corner n (c * d) := by
  rw [corner, corner, corner, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem corner_one : corner n (1 : F) = 1 := by
  rw [corner, ← diagonal_one]
  congr 1
  funext i
  exact ite_self _

/-- The section `s : F^* → GL_n(F)`. -/
def s : Fˣ →* GL (Fin n) F where
  toFun d := ⟨corner n d.val, corner n d⁻¹.val, by rw [corner_mul, Units.mul_inv, corner_one],
    by rw [corner_mul, Units.inv_mul, corner_one]⟩
  map_one' := Units.ext corner_one
  map_mul' c d := Units.ext (corner_mul c.val d.val).symm

theorem det_s (d : Fˣ) : det (s d : GL (Fin n) F) = d := Units.ext (det_corner d.val)

theorem s_injective : Function.Injective (s : Fˣ → GL (Fin n) F) :=
  Function.LeftInverse.injective det_s

/-- `D = {diag(d, 1, …, 1)}`. -/
def D (F : Type*) [Field F] (n : ℕ) [NeZero n] : Subgroup (GL (Fin n) F) := s.range

theorem mem_D (A : GL (Fin n) F) : A ∈ D F n ↔ ∃ d : Fˣ, A.val = corner n d.val :=
  ⟨fun ⟨d, h⟩ => ⟨d, h ▸ rfl⟩, fun ⟨d, h⟩ => ⟨d, Units.ext h.symm⟩⟩

theorem meet : SL F n ⊓ D F n = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨h, d, rfl⟩
  have : d = 1 := by
    rw [← ker_det] at h
    exact (det_s d).symm.trans h
  rw [this, map_one]
  exact Subgroup.one_mem _

/-- `A = S M` with `M = s(det A)` and `S = A M⁻¹`, in one way. -/
theorem factor (A : GL (Fin n) F) : ∃! p : SL F n × D F n, p.1.1 * p.2.1 = A := by
  have mem : A * (s (det A))⁻¹ ∈ SL F n := by
    rw [← ker_det, MonoidHom.mem_ker, map_mul, map_inv, det_s, mul_inv_cancel]
  refine ⟨⟨⟨_, mem⟩, ⟨s (det A), det A, rfl⟩⟩, inv_mul_cancel_right _ _, ?_⟩
  rintro ⟨⟨S, hS⟩, ⟨M, hM⟩⟩ h
  -- two factorisations differ by an element of `SL ∩ D`
  have eq : S * M = A * (s (det A))⁻¹ * s (det A) := h.trans (inv_mul_cancel_right _ _).symm
  have both : (A * (s (det A))⁻¹)⁻¹ * S = s (det A) * M⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← eq, mul_inv_cancel_right]
  have one : (A * (s (det A))⁻¹)⁻¹ * S = 1 := by
    have : (A * (s (det A))⁻¹)⁻¹ * S ∈ SL F n ⊓ D F n :=
      ⟨(SL F n).mul_mem ((SL F n).inv_mem mem) hS,
        both ▸ (D F n).mul_mem ⟨det A, rfl⟩ ((D F n).inv_mem hM)⟩
    rwa [meet] at this
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (inv_mul_eq_one.mp one).symm
  · exact (mul_inv_eq_one.mp (both.symm.trans one)).symm

/-- Conjugating `s(d)`, `d ≠ 1`, by `E₁₂(1)` puts `1 - d` in the place `(1, 2)`. -/
theorem not_normal (hn : 2 ≤ n) (hF : Nat.card F ≠ 2) : ¬ (D F n).Normal := by
  intro normal
  -- a unit different from 1
  obtain ⟨d, hd⟩ : ∃ d : Fˣ, d ≠ 1 := by
    by_contra! all
    apply hF
    have : ∀ x : F, x = 0 ∨ x = 1 := fun x => by
      by_cases h : x = 0
      · exact Or.inl h
      · exact Or.inr (congrArg Units.val (all (Units.mk0 x h)))
    rw [Nat.card_eq_two_iff]
    exact ⟨0, 1, zero_ne_one, Set.eq_univ_of_forall this⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : (0 : Fin n) ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [j] at this
  let E : GL (Fin n) F := ⟨transvection 0 j 1, transvection 0 j (-1),
    by rw [transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ ne, neg_add_cancel, transvection_zero]⟩
  have entry : (E * s d * E⁻¹).val 0 j = 1 - d.val := by
    change ((transvection 0 j 1 * corner n d.val * transvection 0 j (-1) :
      Matrix (Fin n) (Fin n) F)) 0 j = _
    rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same]
    simp [corner, ne, ne.symm]
    ring
  obtain ⟨c, hc⟩ := (mem_D _).mp (normal.conj_mem (s d) ⟨d, rfl⟩ E)
  have zero : (E * s d * E⁻¹).val 0 j = 0 := by
    rw [hc]
    exact diagonal_apply_ne _ ne
  rw [entry, sub_eq_zero] at zero
  exact hd (Units.ext zero.symm)

/-- grp.linear.sl-normal-in-gl.proof-kernel-of-determinant.

For `n ≥ 1`: (1) `det` is a homomorphism of `GL_n(F)` onto `F^*` with kernel `SL_n(F)`; (2) so
`SL_n(F)` is normal, the quotient is isomorphic to `F^*` and the index is `|F^*|`, that is `q - 1`
over a field with `q` elements; (3) `D = {diag(d, 1, …, 1)}` is a subgroup isomorphic to `F^*`,
`GL_n(F)` is the internal semidirect product of `SL_n(F)` by `D`, and `D` is not normal when `n ≥ 2`
and `F` does not have exactly two elements. -/
theorem normal (F : Type*) [Field F] (n : ℕ) [NeZero n] :
    (∃ f : GL (Fin n) F →* Fˣ, (∀ A, (f A : F) = A.val.det) ∧ Function.Surjective f ∧
      f.ker = SL F n) ∧
    ((∀ A : GL (Fin n) F, A ∈ SL F n ↔ A.val.det = 1) ∧
      ∃ _ : (SL F n).Normal, Nonempty (GL (Fin n) F ⧸ SL F n ≃* Fˣ) ∧
      (SL F n).index = Nat.card Fˣ ∧ (Finite F → (SL F n).index = Nat.card F - 1)) ∧
    ((∀ A : GL (Fin n) F, A ∈ D F n ↔ ∃ d : Fˣ, A.val = diagonal fun i => if i = 0 then d.val else 1) ∧
      Nonempty (D F n ≃* Fˣ) ∧
      SL F n ⊓ D F n = ⊥ ∧ SL F n ⊔ D F n = ⊤ ∧
      (∀ A : GL (Fin n) F, ∃! p : SL F n × D F n, p.1.1 * p.2.1 = A) ∧
      (2 ≤ n → Nat.card F ≠ 2 → ¬ (D F n).Normal)) := by
  have onto : Function.Surjective (det : GL (Fin n) F → Fˣ) := fun d => ⟨s d, det_s d⟩
  -- a kernel is normal
  have nor : (SL F n).Normal := ker_det (F := F) (n := n) ▸ MonoidHom.normal_ker _
  -- the first isomorphism theorem
  let e : GL (Fin n) F ⧸ SL F n ≃* Fˣ :=
    (QuotientGroup.quotientMulEquivOfEq ker_det.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective det onto)
  have index : (SL F n).index = Nat.card Fˣ := Nat.card_congr e.toEquiv
  refine ⟨⟨det, det_val, onto, ker_det⟩, ⟨fun _ => Iff.rfl, nor, ⟨e⟩, index, fun _ => ?_⟩,
    mem_D, ⟨(MonoidHom.ofInjective s_injective).symm⟩, meet, ?_, factor, not_normal⟩
  · rw [index, Nat.card_units]
  · refine eq_top_iff.mpr fun A _ => ?_
    obtain ⟨p, hp, _⟩ := factor A
    exact hp ▸ Subgroup.mul_mem_sup p.1.2 p.2.2

end Arche.Lessons.CertFour.LinBasics.KernelOfDet
