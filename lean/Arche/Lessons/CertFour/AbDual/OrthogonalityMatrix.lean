import Arche.Lessons.CertFour.AbDual.OrthogonalityTranslate
import Arche.Lessons.CertFour.AbDual.ExtensionCount

namespace Arche.Lessons.CertFour.AbDual.OrthogonalityMatrix
open Shared

/-- The image of a character is the group of all `m`-th roots of unity, `m` being its order. -/
theorem range_eq {G : Type*} [Group G] [Finite G] (χ : Dual G) :
    χ.range = rootsOfUnity (Nat.card χ.range) ℂ := by
  have : Finite χ.range := (Set.finite_range χ).to_subtype
  have : NeZero (Nat.card χ.range) := ⟨Nat.card_pos.ne'⟩
  apply Subgroup.eq_of_le_of_card_ge
  · intro u hu
    rw [mem_rootsOfUnity]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : χ.range)))
  · rw [Complex.card_rootsOfUnity]

/-- The sum of all `m`-th roots of unity is a geometric series. -/
theorem sum_roots (m : ℕ) (hm : m ≠ 0) [Fintype (rootsOfUnity m ℂ)] :
    ∑ u : rootsOfUnity m ℂ, ((u : ℂˣ) : ℂ) =
      ∑ i ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I / m) ^ i := by
  have hζ := Complex.isPrimitiveRoot_exp m hm
  have : NeZero m := ⟨hm⟩
  symm
  refine Finset.sum_bij (fun i _ => hζ.toRootsOfUnity ^ i) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun i _ => by simp)
  · intro i hi j hj h
    refine hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) ?_
    have := congrArg (fun u : rootsOfUnity m ℂ => ((u : ℂˣ) : ℂ)) h
    simpa using this
  · intro u _
    obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := ((u : ℂˣ) : ℂ)) (by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 u.2, Units.val_one])
    exact ⟨i, Finset.mem_range.2 hi, Subtype.ext (Units.ext (by simpa using h))⟩

/-- Relation 1: push the sum forward to the image. -/
theorem relation_one {G : Type*} [Group G] [Fintype G] (χ : Dual G) :
    (χ = 1 → ∑ g : G, (χ g : ℂ) = Fintype.card G) ∧ (χ ≠ 1 → ∑ g : G, (χ g : ℂ) = 0) := by
  classical
  refine ⟨by rintro rfl; simp, fun hχ => ?_⟩
  have : Finite χ.range := (Set.finite_range χ).to_subtype
  set m := Nat.card χ.range with hm
  have hm0 : m ≠ 0 := Nat.card_pos.ne'
  have : NeZero m := ⟨hm0⟩
  have hr : χ.range = rootsOfUnity m ℂ := range_eq χ
  have hmem : ∀ g, χ g ∈ rootsOfUnity m ℂ := fun g => by rw [← hr]; exact ⟨g, rfl⟩
  have := Fintype.ofFinite (rootsOfUnity m ℂ)
  -- every value is taken `|ker χ|` times
  have fibre : ∀ u : rootsOfUnity m ℂ,
      (Finset.univ.filter fun g : G => (⟨χ g, hmem g⟩ : rootsOfUnity m ℂ) = u).card =
        Nat.card χ.ker := by
    intro u
    obtain ⟨g₀, hg₀⟩ : (u : ℂˣ) ∈ χ.range := by rw [hr]; exact u.2
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun g => ⟨g₀⁻¹ * g, ?_⟩
        invFun := fun k => ⟨g₀ * k, ?_⟩
        left_inv := fun g => Subtype.ext (mul_inv_cancel_left g₀ g.1)
        right_inv := fun k => Subtype.ext (inv_mul_cancel_left g₀ k.1) }
    · have h1 : χ g.1 = u := congrArg Subtype.val g.2
      rw [MonoidHom.mem_ker, map_mul, map_inv, hg₀, h1, inv_mul_cancel]
    · refine Subtype.ext ?_
      change χ (g₀ * k) = u
      rw [map_mul, MonoidHom.mem_ker.1 k.2, mul_one, hg₀]
  have h1 : ∑ g : G, (χ g : ℂ) = Nat.card χ.ker * ∑ u : rootsOfUnity m ℂ, ((u : ℂˣ) : ℂ) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun g => (⟨χ g, hmem g⟩ : rootsOfUnity m ℂ)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ((u : ℂˣ) : ℂ)) fun g hg => by
      rw [← (Finset.mem_filter.1 hg).2], Finset.sum_const, fibre, nsmul_eq_mul]
  -- the image is not trivial, so the ratio of the series is not `1`
  have hm1 : 1 < m := by
    refine lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 hm0) fun h => hχ ?_
    have h2 : χ.range = ⊥ := Subgroup.card_eq_one.1 (hm ▸ h.symm)
    exact MonoidHom.range_eq_bot_iff.1 h2
  have hζ := Complex.isPrimitiveRoot_exp m hm0
  have h3 : (Complex.exp (2 * Real.pi * Complex.I / m) - 1) *
      ∑ i ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I / m) ^ i = 0 := by
    rw [mul_geom_sum, hζ.pow_eq_one, sub_self]
  rw [h1, sum_roots m hm0,
    (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hζ.ne_one hm1)), mul_zero]

/-- Source: `grp.abelian.orthogonality-relations.proof-invert-the-table`. -/
theorem orthogonality (G : Type*) [CommGroup G] [Fintype G] [Fintype (Dual G)] :
    OrthogonalityStatement G := by
  classical
  have rows : ∀ χ ψ : Dual G,
      ∑ x : G, (χ x : ℂ) * (starRingEnd ℂ) (ψ x : ℂ) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
    intro χ ψ
    simp only [OrthogonalityTranslate.value_mul_conj]
    split_ifs with h
    · exact (relation_one _).1 (mul_inv_eq_one.2 h)
    · exact (relation_one _).2 fun e => h (mul_inv_eq_one.1 e)
  -- the character table is square
  have hcard : Fintype.card (Dual G) = Fintype.card G := by
    have := ExtensionCount.card_dual G
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  let A : Matrix (Dual G) G ℂ := fun χ g => (χ g : ℂ)
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : A * ((Fintype.card G : ℂ)⁻¹ • A.conjTranspose) = 1 := by
    ext χ ψ
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    change (Fintype.card G : ℂ)⁻¹ • ∑ x : G, (χ x : ℂ) * (starRingEnd ℂ) (ψ x : ℂ) = _
    rw [rows]
    split_ifs <;> simp
  -- a right inverse of a square matrix is a left inverse
  have h2 : ((Fintype.card G : ℂ)⁻¹ • A.conjTranspose) * A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).1 h1
  have cols : ∀ g h : G,
      ∑ χ : Dual G, (χ g : ℂ) * (starRingEnd ℂ) (χ h : ℂ) = if g = h then (Fintype.card G : ℂ) else 0 := by
    intro g h
    have h3 := congrFun (congrFun h2 g) h
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply] at h3
    change (Fintype.card G : ℂ)⁻¹ • ∑ χ : Dual G, (starRingEnd ℂ) (χ g : ℂ) * (χ h : ℂ) = _ at h3
    rw [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hn] at h3
    have h4 := congrArg (starRingEnd ℂ) h3
    rw [map_sum] at h4
    simp only [map_mul, Complex.conj_conj] at h4
    rw [h4]
    split_ifs <;> simp
  refine ⟨relation_one, fun g => ?_, fun χ ψ => ⟨fun h => ?_, fun h => ?_⟩,
    fun g h => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have h3 := cols g 1
    simp only [map_one, Units.val_one, mul_one] at h3
    rw [h3]
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · rw [rows, ite_eq_left h]
  · rw [rows, ite_eq_right h]
  · rw [cols, ite_eq_left e]
  · rw [cols, ite_eq_right e]

end Arche.Lessons.CertFour.AbDual.OrthogonalityMatrix
