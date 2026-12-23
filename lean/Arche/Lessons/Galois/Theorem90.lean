import Mathlib

namespace Arche.Lessons.Galois.Theorem90

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- fld.galois.theorem-90.proof (a). Independence supplies a nonzero weighted sum. -/
theorem noether (c : Gal(L/K) → L) (nz : ∀ s, c s ≠ 0)
    (hc : ∀ s t, c (s*t) = c s * s (c t)) :
    ∃ b : L, b ≠ 0 ∧ ∀ s, c s = b / s b := by
  classical
  have li := (linearIndependent_algHom_toLinearMap K L L).comp _
    (AlgEquiv.coe_toAlgHom_injective (R := K) (A₁ := L) (A₂ := L))
  obtain ⟨x,hx⟩ : ∃ x : L, ∑ t, c t * t x ≠ 0 := by
    by_contra! h
    apply nz 1
    apply Fintype.linearIndependent_iff.mp li c _ 1
    ext x
    simpa [LinearMap.sum_apply] using h x
  refine ⟨_, hx, fun s => (eq_div_iff ((map_ne_zero s).mpr hx)).2 ?_⟩
  rw [map_sum, Finset.mul_sum]
  exact Fintype.sum_bijective (fun t => s*t) (Group.mulLeft_bijective s) _ _
    (fun t => by rw [map_mul, ← mul_assoc, ← hc]; rfl)

/-- fld.galois.theorem-90.proof (b). Descend partial products to the cyclic group. -/
theorem hilbert (s : Gal(L/K)) (gen : ∀ t, t ∈ Subgroup.zpowers s)
    (a : L) (norm : ∏ t : Gal(L/K), t a = 1) :
    ∃ b : L, b ≠ 0 ∧ a = b / s b := by
  classical
  let P := fun i => ∏ j ∈ Finset.range i, (s^j) a
  have add (i j) : P (i+j) = P i * (s^i) (P j) := by
    simp only [P, Finset.prod_range_add, map_prod, pow_add, AlgEquiv.mul_apply]
  have sur (t) : ∃ i : ℕ, s^i = t := mem_powers_iff_mem_zpowers.mpr (gen t)
  choose e he using sur
  have full : P (orderOf s) = 1 := by
    rw [← norm]
    unfold P
    rw [← Fin.prod_univ_eq_prod_range]
    refine Fintype.prod_bijective (fun i : Fin (orderOf s) => s^i.val) ⟨?_,?_⟩ _ _ (fun _ => rfl)
    · exact Subtype.val_injective.comp (finEquivPowers (isOfFinOrder_of_finite s)).injective
    · intro t
      exact ⟨(finEquivPowers (isOfFinOrder_of_finite s)).symm ⟨t, e t, he t⟩,
        congrArg Subtype.val ((finEquivPowers (isOfFinOrder_of_finite s)).apply_symm_apply _)⟩
  have period (i) : P i = P (i % orderOf s) := by
    have aux (k) : P (i % orderOf s + orderOf s * k) = P (i % orderOf s) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← add_assoc, add, full, map_one, mul_one, ih]
    simpa only [Nat.mod_add_div] using aux (i / orderOf s)
  let c := fun t => P (e t)
  have cp (i : ℕ) : c (s^i) = P i :=
    (period _).trans ((congrArg P (show e (s^i) % orderOf s = i % orderOf s from
      pow_eq_pow_iff_modEq.mp (he _))).trans (period i).symm)
  have ha : a ≠ 0 := by intro h; simp [h] at norm
  have nz (t) : c t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero _).mpr ha
  have coc (t u) : c (t*u) = c t * t (c u) := by
    rw [← he t, ← he u, ← pow_add, cp, cp, cp, add]
  obtain ⟨b,hb,h⟩ := noether c nz coc
  exact ⟨b,hb,by simpa [P] using (cp 1).symm.trans (h (s^1))⟩

/-- fld.galois.theorem-90.proof. Noether's assertion and its cyclic specialization. -/
theorem theorem90 (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    (∀ c : Gal(L/K) → L, (∀ s, c s ≠ 0) →
      (∀ s t, c (s*t) = c s * s (c t)) → ∃ b : L, b ≠ 0 ∧ ∀ s, c s = b / s b) ∧
    (∀ s : Gal(L/K), (∀ t, t ∈ Subgroup.zpowers s) →
      ∀ a : L, (∏ t : Gal(L/K), t a) = 1 → ∃ b : L, b ≠ 0 ∧ a = b / s b) :=
  ⟨noether,hilbert⟩

end Arche.Lessons.Galois.Theorem90
