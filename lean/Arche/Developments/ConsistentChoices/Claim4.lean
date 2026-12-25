import Arche.Lessons.First.W7Embeddings.Generator

set_option autoImplicit false

namespace Arche.Developments.ConsistentChoices.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.embeddings.count.consistent-choices`, stated in the
section "One number and its values".

The embeddings of `L` into `Ω` over `K` are the maps `L →ₐ[K] Ω`. The value of `a` under `σ` is
`σ a`.
-/

open Polynomial IntermediateField Module
open Arche.Lessons.First.W7Embeddings SharedCount

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  [FiniteDimensional K L]

/-- If the full number is reached, every embedding of `K(a)` has exactly `[L : K(a)]` extensions
to `L`: no more by the bound, and no fewer because the total is full. -/
theorem extensions (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L)
    (τ₀ : Ext (algebraMap K Ω) K⟮a⟯) : Nat.card (Ext τ₀.1 L) = finrank K⟮a⟯ L := by
  let σ := algebraMap K Ω
  have fin := (Count.step1 (L := K⟮a⟯) σ).1
  have := Fintype.ofFinite (Ext σ K⟮a⟯)
  have finE (τ : Ext σ K⟮a⟯) : Finite (Ext τ.1 L) := (Count.step1 τ.1).1
  refine (Count.step1 τ₀.1).2.antisymm (not_lt.mp fun h => ?_)
  have lt : ∑ τ : Ext σ K⟮a⟯, Nat.card (Ext τ.1 L) < ∑ _τ : Ext σ K⟮a⟯, finrank K⟮a⟯ L :=
    Finset.sum_lt_sum (fun τ _ => (Count.step1 τ.1).2) ⟨τ₀, Finset.mem_univ _, h⟩
  have total : Nat.card (Ext σ L) = finrank K L := by rw [Nat.card_congr Ext.algHom, hn]
  rw [← Nat.card_sigma, ← Nat.card_congr (Count.restrict (M := K⟮a⟯) (N := L) σ), total,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    ← finrank_mul_finrank K K⟮a⟯ L] at lt
  exact absurd (Nat.mul_le_mul_right _ (Count.step1 (L := K⟮a⟯) σ).2) (not_le.mpr lt)

omit [FiniteDimensional K L] in
/-- A value of `a` is a root of its minimal polynomial. -/
theorem value_root (σ : L →ₐ[K] Ω) (a : L) : aeval (σ a) (minpoly K a) = 0 := by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

/-- Each root is the value of exactly `[L : K(a)]` embeddings: a root is an embedding of `K(a)`,
and it has this number of extensions to `L`. -/
theorem fibre (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L) {b : Ω}
    (hb : aeval b (minpoly K a) = 0) :
    Nat.card {σ : L →ₐ[K] Ω // σ a = b} = finrank K⟮a⟯ L := by
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  let τ : K⟮a⟯ →ₐ[K] Ω := (algHomAdjoinIntegralEquiv K ha).symm
    ⟨b, (mem_aroots.mpr ⟨minpoly.ne_zero ha, hb⟩)⟩
  have hτ : τ (AdjoinSimple.gen K a) = b := algHomAdjoinIntegralEquiv_symm_apply_gen K ha _
  rw [← extensions hn a (Ext.algHom.symm τ)]
  refine Nat.card_congr
    { toFun := fun σ => ⟨σ.1.toRingHom, ?_⟩
      invFun := fun ρ => ⟨{ ρ.1 with commutes' := fun c => ?_ }, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · have : Generator.res a σ.1 = τ := Generator.determined (σ.2.trans hτ.symm)
    exact congrArg AlgHom.toRingHom this
  · exact (ρ.apply (algebraMap K K⟮a⟯ c)).trans (τ.commutes c)
  · exact (ρ.apply (AdjoinSimple.gen K a)).trans hτ

/-- The values are exactly the roots. -/
theorem values (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L) (b : Ω) :
    (∃ σ : L →ₐ[K] Ω, σ a = b) ↔ aeval b (minpoly K a) = 0 := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact value_root σ a
  · intro hb
    have h : 0 < Nat.card {σ : L →ₐ[K] Ω // σ a = b} := by
      rw [fibre hn a hb]
      exact finrank_pos
    obtain ⟨⟨σ, hσ⟩⟩ := (Nat.card_pos_iff.mp h).1
    exact ⟨σ, hσ⟩

/-- The minimal polynomial is over `Ω` a product of different factors of degree 1. -/
theorem split (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L) :
    ((minpoly K a).map (algebraMap K Ω)).Splits ∧
      ((minpoly K a).map (algebraMap K Ω)).roots.Nodup := by
  classical
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have h1 := Count.step2_count (algebraMap K Ω) (by rw [Nat.card_congr Ext.algHom, hn]) a
  rw [(card_oneRoot _ ha).2, adjoin.finrank ha,
    ← natDegree_map (p := minpoly K a) (algebraMap K Ω)] at h1
  have h2 := Multiset.toFinset_card_le ((minpoly K a).map (algebraMap K Ω)).roots
  have h3 := card_roots' ((minpoly K a).map (algebraMap K Ω))
  exact ⟨splits_iff_card_roots.mpr (by omega),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)⟩

/-- The product of all values, with repetitions, is a power of the product of the roots. Up to sign
this is the coefficient of the minimal polynomial at `X^0`. -/
theorem product [Fintype (L →ₐ[K] Ω)] (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L) :
    ∏ σ : L →ₐ[K] Ω, σ a = algebraMap K Ω
      (((-1) ^ (minpoly K a).natDegree * (minpoly K a).coeff 0) ^ finrank K⟮a⟯ L) := by
  classical
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  obtain ⟨hs, hd⟩ := split hn a
  have him : Finset.univ.image (fun σ : L →ₐ[K] Ω => σ a) = ((minpoly K a).aroots Ω).toFinset := by
    ext b
    simp [values hn, minpoly.ne_zero ha]
  have hcard (b) (hb : b ∈ ((minpoly K a).aroots Ω).toFinset) :
      ({σ : L →ₐ[K] Ω | σ a = b} : Finset _).card = finrank K⟮a⟯ L := by
    rw [← fibre hn a (mem_aroots.mp (Multiset.mem_toFinset.mp hb)).2, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hc := hs.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic ha).map _)
  rw [natDegree_map, coeff_map] at hc
  have hp := Finset.prod_comp (s := Finset.univ) (fun b : Ω => b) (fun σ : L →ₐ[K] Ω => σ a)
  rw [hp, him, Finset.prod_congr rfl fun b hb => by rw [hcard b hb], Finset.prod_pow,
    Finset.prod, Multiset.toFinset_val, aroots, hd.dedup, Multiset.map_id', map_pow, map_mul, hc,
    map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
  simp

/-- The sum of all values, with repetitions, is `[L : K(a)]` times the sum of the roots. Up to sign
this sum is the coefficient of the minimal polynomial after the leading one. -/
theorem sum [Fintype (L →ₐ[K] Ω)] (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L) :
    ∑ σ : L →ₐ[K] Ω, σ a = algebraMap K Ω (finrank K⟮a⟯ L • -(minpoly K a).nextCoeff) := by
  classical
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  obtain ⟨hs, hd⟩ := split hn a
  have him : Finset.univ.image (fun σ : L →ₐ[K] Ω => σ a) = ((minpoly K a).aroots Ω).toFinset := by
    ext b
    simp [values hn, minpoly.ne_zero ha]
  have hcard (b) (hb : b ∈ ((minpoly K a).aroots Ω).toFinset) :
      ({σ : L →ₐ[K] Ω | σ a = b} : Finset _).card = finrank K⟮a⟯ L := by
    rw [← fibre hn a (mem_aroots.mp (Multiset.mem_toFinset.mp hb)).2, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hc := hs.nextCoeff_eq_neg_sum_roots_of_monic ((minpoly.monic ha).map _)
  rw [nextCoeff_map (algebraMap K Ω).injective] at hc
  have hp := Finset.sum_comp (s := Finset.univ) (fun b : Ω => b) (fun σ : L →ₐ[K] Ω => σ a)
  rw [hp, him, Finset.sum_congr rfl fun b hb => by rw [hcard b hb], ← Finset.smul_sum,
    Finset.sum, Multiset.toFinset_val, aroots, hd.dedup, Multiset.map_id', map_nsmul, map_neg, hc,
    neg_neg]

/-- The claim `m4`. Let `L/K` be finite, with `[L : K]` embeddings into `Ω` over `K`, and `a` in
`L`. -/
theorem certificate (K L Ω : Type*) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [FiniteDimensional K L] [Fintype (L →ₐ[K] Ω)]
    (hn : Fintype.card (L →ₐ[K] Ω) = finrank K L) (a : L) :
    -- the values are exactly the roots in `Ω` of the minimal polynomial
    (∀ b : Ω, (∃ σ : L →ₐ[K] Ω, σ a = b) ↔ aeval b (minpoly K a) = 0) ∧
    -- each root is the value of exactly `[L : K(a)]` embeddings
    (∀ b : Ω, aeval b (minpoly K a) = 0 →
      Nat.card {σ : L →ₐ[K] Ω // σ a = b} = finrank K⟮a⟯ L) ∧
    -- the number of different values is `[K(a) : K]`
    Nat.card (Set.range fun σ : L →ₐ[K] Ω => σ a) = finrank K K⟮a⟯ ∧
    -- `L = K(a)` exactly if all values are different
    (K⟮a⟯ = ⊤ ↔ Function.Injective fun σ : L →ₐ[K] Ω => σ a) ∧
    -- the sum and the product of all values, with repetitions, lie in `K`
    (∃ c : K, algebraMap K Ω c = ∑ σ : L →ₐ[K] Ω, σ a) ∧
    (∃ c : K, algebraMap K Ω c = ∏ σ : L →ₐ[K] Ω, σ a) := by
  rw [← Nat.card_eq_fintype_card] at hn
  exact ⟨values hn a, fun b => fibre hn a, Generator.number hn a,
    ⟨Generator.step1, Generator.step2 hn⟩, ⟨_, (sum hn a).symm⟩, ⟨_, (product hn a).symm⟩⟩

end Arche.Developments.ConsistentChoices.Claim4
