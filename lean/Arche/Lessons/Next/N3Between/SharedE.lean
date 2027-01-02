import Arche.Lessons.Galois.Correspondence
import Arche.Lessons.Galois.Cyclotomic
import Mathlib.Tactic

/-!
# Fields of degree two between `ℚ` and `ℚ(ζ)`, and sums of corners of a heptagon

Used by `fld.between.one-square-root.proof`, `fld.between.eg-heptagon` and
`x.fld.between.corners.solution`.
-/

namespace Arche.Lessons.Next.N3Between.SharedE

open Polynomial IntermediateField Module
open scoped Pointwise

/-! ### Square roots of rational numbers -/

section Roots

variable {x y : ℂ} {d e : ℚ}

/-- The square root of a rational number that is not a square has degree 2. -/
theorem degree_two (h : x ^ 2 = d) (hd : ¬ IsSquare d) : finrank ℚ ℚ⟮x⟯ = 2 := by
  have hi : Irreducible (X ^ 2 - C d : ℚ[X]) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb => hd ⟨b, by rw [← hb, sq]⟩
  have h0 : aeval x (X ^ 2 - C d : ℚ[X]) = 0 := by simp [h]
  have hm : (X ^ 2 - C d : ℚ[X]).Monic := monic_X_pow_sub_C d two_ne_zero
  rw [adjoin.finrank ⟨_, hm, h0⟩, ← minpoly.eq_of_irreducible_of_monic hi h0 hm,
    natDegree_X_pow_sub_C]

/-- The elements of `ℚ(x)` are `u + vx` if `x² ∈ ℚ`. -/
theorem normal_form (h : x ^ 2 = d) (hy : y ∈ ℚ⟮x⟯) : ∃ u v : ℚ, y = u + v * x := by
  have hm : (X ^ 2 - C d : ℚ[X]).Monic := monic_X_pow_sub_C d two_ne_zero
  have h0 : aeval x (X ^ 2 - C d : ℚ[X]) = 0 := by simp [h]
  have int : IsIntegral ℚ x := ⟨_, hm, h0⟩
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨q, rfl⟩ := hy
  have deg : (q %ₘ (X ^ 2 - C d)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt q hm (fun h => by
      simpa [natDegree_X_pow_sub_C] using congrArg natDegree h)
    rw [natDegree_X_pow_sub_C] at this; omega
  obtain ⟨v, u, e⟩ := exists_eq_X_add_C_of_natDegree_le_one deg
  refine ⟨u, v, ?_⟩
  change aeval x q = _
  rw [← aeval_modByMonic_eq_self_of_root h0, e]
  simp [add_comm]

/-- Two square roots generate different fields if the quotient of the two numbers is not the square
of a rational number. -/
theorem field_ne (hx : x ^ 2 = d) (hy : y ^ 2 = e) (hd : ¬ IsSquare d) (he : ¬ IsSquare e)
    (hq : ¬ IsSquare (e / d)) : ℚ⟮x⟯ ≠ ℚ⟮y⟯ := by
  intro h
  have hd0 : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  obtain ⟨u, v, rfl⟩ := normal_form hx (h ▸ mem_adjoin_simple_self ℚ y : y ∈ ℚ⟮x⟯)
  have hx' : x ∉ (⊥ : IntermediateField ℚ ℂ) := fun hb => by
    have := degree_two hx hd
    rw [adjoin_simple_eq_bot_iff.mpr hb, IntermediateField.finrank_bot] at this
    omega
  have uv : u * v = 0 := by
    by_contra huv
    refine hx' (mem_bot.mpr ⟨(e - u ^ 2 - v ^ 2 * d) / (2 * (u * v)), ?_⟩)
    have h2 : (2 * (u * v) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero huv
    simp only [eq_ratCast]
    push_cast
    rw [div_eq_iff h2]
    linear_combination -hy + (v : ℂ) ^ 2 * hx
  have key : (e : ℂ) = ((u ^ 2 + v ^ 2 * d : ℚ) : ℂ) := by
    have : ((u * v : ℚ) : ℂ) = 0 := by rw [uv, Rat.cast_zero]
    push_cast at this ⊢
    linear_combination -hy + (v : ℂ) ^ 2 * hx + 2 * x * this
  have key : e = u ^ 2 + v ^ 2 * d := by exact_mod_cast key
  rcases mul_eq_zero.mp uv with rfl | rfl
  · exact hq ⟨v, by rw [key]; field_simp; ring⟩
  · exact he ⟨u, by rw [key]; ring⟩

/-- `ℚ(x) = ℚ(y)` if `x = ±y`. -/
theorem adjoin_eq (h : x ^ 2 = y ^ 2) : ℚ⟮x⟯ = ℚ⟮y⟯ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · rfl
  · exact le_antisymm (adjoin_simple_le_iff.mpr (neg_mem (mem_adjoin_simple_self ℚ y)))
      (adjoin_simple_le_iff.mpr (neg_mem_iff.mp (mem_adjoin_simple_self ℚ (-y))))

end Roots

/-! ### The fields of degree 2 in `ℚ(ζ)` and the subgroups of index 2 -/

section Quadratic

variable {n : ℕ} [NeZero n] {z : ℂ}

/-- By the correspondence and the theorem on `ℚ(ζ)`, the fields of degree 2 in `ℚ(ζ)` are as many as
the subgroups of index 2 of the units modulo `n`. -/
theorem card_quadratic (hz : IsPrimitiveRoot z n) :
    Nat.card {M : IntermediateField ℚ ℂ // M ≤ ℚ⟮z⟯ ∧ finrank ℚ M = 2} =
      Nat.card {H : Subgroup (ZMod n)ˣ // H.index = 2} := by
  obtain ⟨-, gal, e, -⟩ := Galois.Cyclotomic.extension hz
  have fin : FiniteDimensional ℚ ℚ⟮z⟯ :=
    adjoin.finiteDimensional (hz.isIntegral (NeZero.pos n)).tower_top
  obtain ⟨left, right, -, -, deg⟩ := Galois.Correspondence.correspondence (K := ℚ) (L := ℚ⟮z⟯)
  let F : {H : Subgroup (ZMod n)ˣ // H.index = 2} →
      {M : IntermediateField ℚ ℂ // M ≤ ℚ⟮z⟯ ∧ finrank ℚ M = 2} := fun H =>
    ⟨lift (fixedField (H.1.comap (e : Gal(ℚ⟮z⟯/ℚ) →* (ZMod n)ˣ))), lift_le _, by
      rw [← (liftAlgEquiv _).toLinearEquiv.finrank_eq, (deg _).2.2,
        Subgroup.index_comap_of_surjective _ e.surjective, H.2]⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun H H' h => ?_, fun M => ?_⟩)).symm
  · have h1 := lift_injective _ (congrArg Subtype.val h)
    have h2 := left.injective h1
    exact Subtype.ext (Subgroup.comap_injective e.surjective h2)
  · obtain ⟨M, hM, h2⟩ := M
    let N : IntermediateField ℚ ℚ⟮z⟯ := restrict hM
    have hN : lift N = M := lift_restrict hM
    have key : ((N.fixingSubgroup.map (e : Gal(ℚ⟮z⟯/ℚ) →* (ZMod n)ˣ)).comap
        (e : Gal(ℚ⟮z⟯/ℚ) →* (ZMod n)ˣ)) = N.fixingSubgroup :=
      Subgroup.comap_map_eq_self_of_injective e.injective _
    refine ⟨⟨N.fixingSubgroup.map (e : Gal(ℚ⟮z⟯/ℚ) →* (ZMod n)ˣ), ?_⟩, Subtype.ext ?_⟩
    · rw [Subgroup.index_map_equiv, ← (deg _).2.2, right N,
        (liftAlgEquiv N).toLinearEquiv.finrank_eq, hN, h2]
    · change lift (fixedField _) = M
      rw [key, right N, hN]

/-- A group with four elements in which every square is 1 has three subgroups with two elements. -/
theorem three_subgroups {G : Type*} [Group G] (h4 : Nat.card G = 4) (sq : ∀ g : G, g ^ 2 = 1) :
    Nat.card {H : Subgroup G // Nat.card H = 2} = 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let F : {g : G // g ≠ 1} → {H : Subgroup G // Nat.card H = 2} := fun g =>
    ⟨Subgroup.zpowers g.1, by rw [Nat.card_zpowers]; exact orderOf_eq_prime (sq g) g.2⟩
  have mem (g x : G) : x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
    constructor
    · rintro ⟨k, rfl⟩
      have sq' : g ^ (2 : ℤ) = 1 := by exact_mod_cast sq g
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · left; change g ^ (2 * m) = 1; rw [zpow_mul, sq', one_zpow]
      · right; change g ^ (2 * m + 1) = g; rw [zpow_add_one, zpow_mul, sq', one_zpow, one_mul]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨fun g g' h => ?_, fun H => ?_⟩)]
  · classical
    have := Nat.card_congr (Equiv.optionSubtypeNe (1 : G))
    rw [Finite.card_option, h4] at this
    omega
  · have h : Subgroup.zpowers g.1 = Subgroup.zpowers g'.1 := congrArg Subtype.val h
    exact Subtype.ext (((mem _ _).mp (h ▸ Subgroup.mem_zpowers g.1)).resolve_left g.2)
  · obtain ⟨H, hH⟩ := H
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨g, hg⟩ := exists_ne (1 : H)
    have hg' : g.1 ≠ 1 := fun h => hg (Subtype.ext h)
    refine ⟨⟨g.1, hg'⟩, Subtype.ext (Subgroup.eq_of_le_of_card_ge ?_ ?_)⟩
    · exact Subgroup.zpowers_le.mpr g.2
    · exact (hH.trans (F ⟨g.1, hg'⟩).2.symm).le

/-- If the four units modulo `n` have the square 1 and `ℚ(ζ)` contains three different fields of
degree 2, then these are all. -/
theorem three_fields (hz : IsPrimitiveRoot z n) (h4 : Nat.card (ZMod n)ˣ = 4)
    (sq : ∀ g : (ZMod n)ˣ, g ^ 2 = 1) {A B D : IntermediateField ℚ ℂ}
    (hA : A ≤ ℚ⟮z⟯ ∧ finrank ℚ A = 2) (hB : B ≤ ℚ⟮z⟯ ∧ finrank ℚ B = 2)
    (hD : D ≤ ℚ⟮z⟯ ∧ finrank ℚ D = 2) (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D)
    (M : IntermediateField ℚ ℂ) :
    (M ≤ ℚ⟮z⟯ ∧ finrank ℚ M = 2) ↔ M = A ∨ M = B ∨ M = D := by
  have idx (H : Subgroup (ZMod n)ˣ) : H.index = 2 ↔ Nat.card H = 2 := by
    have := H.card_mul_index
    rw [h4] at this
    constructor <;> intro h <;> rw [h] at this <;> omega
  have c : ({M | M ≤ ℚ⟮z⟯ ∧ finrank ℚ M = 2} : Set (IntermediateField ℚ ℂ)).ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    refine (card_quadratic hz).trans ?_
    rw [Nat.card_congr (Equiv.subtypeEquivRight idx)]
    exact three_subgroups h4 sq
  have sub : ({A, B, D} : Set (IntermediateField ℚ ℂ)) ⊆ {M | M ≤ ℚ⟮z⟯ ∧ finrank ℚ M = 2} := by
    rintro _ (rfl | rfl | rfl) <;> assumption
  have eq := Set.eq_of_subset_of_ncard_le sub
    (by rw [c, Set.ncard_eq_three.mpr ⟨A, B, D, hAB, hAD, hBD, rfl⟩])
    (Set.finite_of_ncard_ne_zero (by omega))
  exact (Set.ext_iff.mp eq M).symm.trans (by simp)

end Quadratic

/-! ### Sums of corners of the heptagon -/

section Seven

/-- In a Galois extension the degree of `K(x)` is the number of the images of `x`. -/
theorem degree_eq_images {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (x : L) :
    finrank K K⟮x⟯ = (Set.range fun σ : L ≃ₐ[K] L => σ x).ncard := by
  obtain ⟨-, right, -, -, deg⟩ := Galois.Correspondence.correspondence (K := K) (L := L)
  have e : K⟮x⟯.fixingSubgroup = MulAction.stabilizer (L ≃ₐ[K] L) x := by
    ext σ
    rw [IntermediateField.mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
    refine ⟨fun h => h x (mem_adjoin_simple_self K x), fun h => ?_⟩
    have : K⟮x⟯ ≤ AlgHom.fieldEqualizer (σ : L →ₐ[K] L) (AlgHom.id K L) :=
      adjoin_simple_le_iff.mpr h
    exact fun y hy => this hy
  conv_lhs => rw [← right K⟮x⟯]
  rw [(deg _).2.2, e, MulAction.index_stabilizer]
  rfl

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The sum of the corners `w^k` with `k ∈ S`. -/
def eta {R : Type*} [CommRing R] (w : R) (S : Finset (ZMod 7)ˣ) : R :=
  ∑ u ∈ S, w ^ (u : ZMod 7).val

variable {z : ℂ}

/-- The numbers `ζ, …, ζ⁶` are linearly independent, because `ζ` has degree 6. -/
theorem independent (hz : IsPrimitiveRoot z 7) :
    LinearIndependent ℚ fun i : Fin 6 => z ^ (i.1 + 1) := by
  have int : IsIntegral ℚ z := (hz.isIntegral (by norm_num)).tower_top
  have d : (minpoly ℚ z).natDegree = 6 := by
    rw [← adjoin.finrank int, (Galois.Cyclotomic.extension hz).1]; decide
  have h := (linearIndependent_pow (K := ℚ) z).comp (Fin.cast d.symm) (Fin.cast_injective _)
  have := h.map' (LinearMap.mulLeft ℚ z)
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (hz.ne_zero (by norm_num))))
  convert this using 2 with i
  simp [pow_succ']

/-- Different sets of exponents have different sums. -/
theorem eta_injective (hz : IsPrimitiveRoot z 7) : Function.Injective (eta z) := by
  classical
  intro S T h
  let φ : (ZMod 7)ˣ → Fin 6 := fun u => ⟨(u : ZMod 7).val - 1, by
    have := ZMod.val_lt (u : ZMod 7); omega⟩
  have pos (u : (ZMod 7)ˣ) : (u : ZMod 7).val ≠ 0 := fun h => u.ne_zero ((ZMod.val_eq_zero _).mp h)
  have hφ : Function.Injective φ := fun u v h => by
    have := congrArg Fin.val h
    have hu := pos u
    have hv := pos v
    simp only [φ] at this
    exact Units.ext (ZMod.val_injective 7 (by omega))
  have li := (independent hz).comp φ hφ
  have li : LinearIndependent ℚ fun u : (ZMod 7)ˣ => z ^ (u : ZMod 7).val := by
    convert li using 2 with u
    have := pos u
    simp only [Function.comp, φ]
    congr 1; omega
  have := Fintype.linearIndependent_iff.mp li
    (fun u => (if u ∈ S then 1 else 0) - if u ∈ T then 1 else 0) (by
      simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_ite_mem, Finset.univ_inter]
      exact sub_eq_zero.mpr h)
  ext u
  have := this u
  by_cases h1 : u ∈ S <;> by_cases h2 : u ∈ T <;> simp_all

/-- The images of the sum over `S` are the sums over the sets `kS`. So the degree is the number of
these sets. -/
theorem degree_eta (hz : IsPrimitiveRoot z 7) (S : Finset (ZMod 7)ˣ) :
    (Set.range fun σ : Gal(ℚ⟮z⟯/ℚ) => σ (eta (AdjoinSimple.gen ℚ z) S)) =
      Set.range (fun k : (ZMod 7)ˣ => eta (AdjoinSimple.gen ℚ z) (k • S)) ∧
    finrank ℚ ℚ⟮eta z S⟯ = (Set.range fun σ : Gal(ℚ⟮z⟯/ℚ) => σ (eta (AdjoinSimple.gen ℚ z) S)).ncard ∧
    finrank ℚ ℚ⟮eta z S⟯ = (MulAction.stabilizer (ZMod 7)ˣ S).index := by
  classical
  obtain ⟨-, gal, e, he⟩ := Galois.Cyclotomic.extension hz
  have fin : FiniteDimensional ℚ ℚ⟮z⟯ :=
    adjoin.finiteDimensional (hz.isIntegral (by norm_num)).tower_top
  let w := AdjoinSimple.gen ℚ z
  have hw7 : w ^ 7 = 1 := Subtype.ext hz.pow_eq_one
  have coe (T : Finset (ZMod 7)ˣ) : ((eta w T : ℚ⟮z⟯) : ℂ) = eta z T := by
    change ℚ⟮z⟯.val (eta w T) = _
    simp only [eta, map_sum, map_pow]; rfl
  have act (σ : Gal(ℚ⟮z⟯/ℚ)) : σ (eta w S) = eta w (e σ • S) := by
    simp only [eta, map_sum, map_pow]
    rw [Finset.smul_finset_def, Finset.sum_image (MulAction.injective (e σ)).injOn]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [he σ, ← pow_mul, smul_eq_mul, Units.val_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hw7]
  have r : (Set.range fun σ : Gal(ℚ⟮z⟯/ℚ) => σ (eta w S)) =
      Set.range (fun k : (ZMod 7)ˣ => eta w (k • S)) := by
    rw [← e.surjective.range_comp]
    exact congrArg Set.range (funext act)
  have d : finrank ℚ ℚ⟮eta z S⟯ = (Set.range fun σ : Gal(ℚ⟮z⟯/ℚ) => σ (eta w S)).ncard := by
    rw [← degree_eq_images, ← coe, ← lift_adjoin_simple,
      (liftAlgEquiv ℚ⟮eta w S⟯).toLinearEquiv.finrank_eq]
  refine ⟨r, d, ?_⟩
  have inj : Function.Injective (eta w) := fun T T' h => eta_injective hz (by
    rw [← coe, ← coe, h])
  rw [d, r, show (fun k : (ZMod 7)ˣ => eta w (k • S)) = eta w ∘ fun k => k • S from rfl,
    Set.range_comp, Set.ncard_image_of_injective _ inj, MulAction.index_stabilizer]
  rfl

end Seven

end Arche.Lessons.Next.N3Between.SharedE
