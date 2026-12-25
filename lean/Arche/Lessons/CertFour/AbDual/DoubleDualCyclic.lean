import Arche.Lessons.CertFour.AbDual.ExtensionCount

namespace Arche.Lessons.CertFour.AbDual.DoubleDualCyclic
open Shared

/-- An element different from the identity is detected in one cyclic factor. -/
theorem detect (G : Type*) [CommGroup G] [Finite G] (g : G) (hg : g ≠ 1) :
    ∃ χ : Dual G, χ g ≠ 1 := by
  classical
  obtain ⟨s, Z, hZ, hc⟩ := exists_primary G
  choose u hu using fun i => (hc i).1.exists_generator
  obtain ⟨Φ, -, hΦ⟩ := DualOfProduct.many Z hZ
  -- `g = u₁ ^ k₁ ⋯ uₛ ^ kₛ` with `0 ≤ k_l < n_l`
  have expr : ∃ k : Fin s → ℕ, (∀ i, k i < orderOf (u i)) ∧
      g = (List.ofFn fun i => ((u i ^ k i : Z i) : G)).prod := by
    obtain ⟨a, ha⟩ := hZ.bijective.2 g
    have : ∀ i, ∃ k < orderOf (u i), u i ^ k = a i := fun i => by
      have h1 := (mem_zpowers_iff_mem_range_orderOf (x := u i)).1 (hu i (a i))
      obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 h1
      exact ⟨k, Finset.mem_range.1 hk, hk'⟩
    choose k hk hk' using this
    refine ⟨k, hk, ?_⟩
    rw [← ha, DualOfProduct.prod_ofFn hZ]
    simp only [hk']
  obtain ⟨k, hk, rfl⟩ := expr
  obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (by simp [h])
  -- a character of the factor that sends its generator to a primitive root of unity
  obtain ⟨lam, hlam⟩ := DualOfCyclic.exists_faithful (u l) (hu l) (orderOf_pos _)
  have hne : lam (u l ^ k l) ≠ 1 := by
    rw [map_pow, hlam]
    exact (DualOfCyclic.zeta_primitive _ (orderOf_pos (u l)).ne').pow_ne_one_of_pos_of_lt hl (hk l)
  refine ⟨Φ.symm (Pi.mulSingle l lam), ?_⟩
  rw [hΦ, Finset.prod_eq_single l, Pi.mulSingle_eq_same]
  · exact hne
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj]
    rfl
  · simp

/-- Source: `grp.abelian.double-dual.proof-cyclic-factors`. -/
theorem doubleDual (G : Type*) [CommGroup G] [Finite G] : DoubleDualStatement G := by
  have inj : Function.Injective (ev : G →* Dual (Dual G)) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    obtain ⟨χ, hχ⟩ := detect G g hne
    exact hχ (DFunLike.congr_fun hg χ)
  -- the sizes come from the product formula and the sizes of the cyclic factors
  have : Finite (Dual G) := ExtensionCount.finite_dual G
  have : Finite (Dual (Dual G)) := ExtensionCount.finite_dual (Dual G)
  have hcard : Nat.card G = Nat.card (Dual (Dual G)) := by
    rw [ExtensionCount.card_dual (Dual G), ExtensionCount.card_dual G]
  exact ⟨MulEquiv.ofBijective ev ((Nat.bijective_iff_injective_and_card _).2 ⟨inj, hcard⟩),
    fun _ _ => rfl⟩

end Arche.Lessons.CertFour.AbDual.DoubleDualCyclic
