import Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Degree
import Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Count

namespace Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Places
open IntermediateField Polynomial
noncomputable section

abbrev Emb (r : ℝ) := ℚ⟮r⟯ →ₐ[ℚ] ℂ
def root {r : ℝ} (σ : Emb r) := σ (AdjoinSimple.gen ℚ r)

theorem certificate (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (_pos : 0 < r) (hr : r ^ n = 2) :
    Module.finrank ℚ ℚ⟮r⟯ = n ∧ Nat.card (Emb r) = n ∧
    Function.Injective (root (r := r)) ∧
    (∀ z : ℂ, z ^ n = 2 ↔ ∃ σ : Emb r, root σ = z) ∧
    (∀ σ τ : Emb r, σ.fieldRange = τ.fieldRange ↔ root τ = root σ ∨ root τ = -root σ) ∧
    (Set.range fun σ : Emb r => σ.fieldRange).ncard = (if Odd n then n else n / 2) ∧
    (∀ (σ : Emb r) (z : ℂ), z ^ n = 2 → (z ∈ σ.fieldRange ↔ z = root σ ∨ z = -root σ)) ∧
    (Normal ℚ ℚ⟮r⟯ ↔ n = 2) := by
  classical
  obtain ⟨rank,mp,hi⟩ := Degree.degree n hn r hr
  let : Fintype (Emb r) := fintypeOfAlgHomAdjoinIntegral ℚ hi
  have card : Nat.card (Emb r) = n := by
    rw [card_algHom_adjoin_integral ℚ hi (minpoly.irreducible hi).separable
      (IsAlgClosed.splits _), mp, natDegree_X_pow_sub_C]
  let g := AdjoinSimple.gen ℚ r
  have gp : g ^ n = 2 := by
    apply Subtype.ext
    change (algebraMap ℚ⟮r⟯ ℝ (g ^ n)) = algebraMap ℚ⟮r⟯ ℝ 2
    rw [map_pow, map_ofNat]
    exact hr
  have rp (σ : Emb r) : root σ ^ n = 2 := by
    change σ g ^ n = 2
    rw [← map_pow, gp, map_ofNat]
  have poly (x : ℚ⟮r⟯) : ∃ p : ℚ[X], x = aeval g p :=
    (adjoin.powerBasis hi).exists_eq_aeval' x
  have inj : Function.Injective (root (r := r)) := by
    intro σ τ e
    change σ g = τ g at e
    apply DFunLike.ext
    intro x
    obtain ⟨p,rfl⟩ := poly x
    rw [← aeval_algHom_apply, ← aeval_algHom_apply τ, e]
  have roots (z : ℂ) : z ^ n = 2 ↔ ∃ σ : Emb r, root σ = z := by
    constructor
    · intro hz
      have mem : z ∈ (minpoly ℚ r).aroots ℂ := by
        rw [mem_aroots]
        exact ⟨minpoly.ne_zero hi, by simp [mp, hz]⟩
      exact ⟨_, algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi ⟨z,mem⟩⟩
    · rintro ⟨σ,rfl⟩
      exact rp σ
  have inside (σ : Emb r) (z : ℂ) (hz : z ^ n = 2) :
      z ∈ σ.fieldRange ↔ z = root σ ∨ z = -root σ := by
    rw [AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨x,rfl⟩
      have xp : x ^ n = g ^ n := σ.injective (by change σ (x ^ n) = σ (g ^ n); rw [map_pow, hz, gp, map_ofNat])
      have realpow : (x : ℝ) ^ n = (g : ℝ) ^ n := by
        simpa using congrArg (algebraMap ℚ⟮r⟯ ℝ) xp
      rcases (pow_eq_pow_iff_of_ne_zero (by omega : n ≠ 0)).mp realpow with e | ⟨e,_⟩
      · exact Or.inl (congrArg σ (show x = g from Subtype.ext e))
      · right
        rw [show x = -g from Subtype.ext e, map_neg]
        rfl
    · rintro (rfl | rfl)
      · exact ⟨g,rfl⟩
      · exact ⟨-g,map_neg σ g⟩
  have incl (σ τ : Emb r) (e : root τ = root σ ∨ root τ = -root σ) :
      τ.fieldRange ≤ σ.fieldRange := by
    obtain ⟨y,hy⟩ := AlgHom.mem_fieldRange.mp ((inside σ _ (rp τ)).mpr e)
    change σ y = τ g at hy
    intro z hz
    obtain ⟨x,rfl⟩ := AlgHom.mem_fieldRange.mp hz
    obtain ⟨p,rfl⟩ := poly x
    exact AlgHom.mem_fieldRange.mpr ⟨aeval y p, by rw [← aeval_algHom_apply, hy, aeval_algHom_apply]⟩
  have same (σ τ : Emb r) : σ.fieldRange = τ.fieldRange ↔ root τ = root σ ∨ root τ = -root σ := by
    constructor
    · intro e
      apply (inside σ _ (rp τ)).mp
      rw [e]
      exact AlgHom.mem_fieldRange.mpr ⟨g,rfl⟩
    · intro e
      apply le_antisymm _ (incl σ τ e)
      apply incl
      rcases e with e|e
      · exact Or.inl e.symm
      · right
        rw [e, neg_neg]
  have num := Count.count n (Nat.card_eq_fintype_card.symm.trans card) root inj roots
    (fun σ : Emb r => σ.fieldRange) same
  refine ⟨rank,card,inj,roots,same,num,inside,?_⟩
  constructor
  · intro normal
    let ι := IsScalarTower.toAlgHom ℚ ℚ⟮r⟯ ℂ
    have one : (Set.range fun σ : Emb r => σ.fieldRange) = {ι.fieldRange} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨⟨ι,rfl⟩, ?_⟩
      rintro _ ⟨σ,rfl⟩
      symm
      apply (same ι σ).mpr
      apply (inside ι _ (rp σ)).mp
      exact AlgHom.mem_fieldRange.mpr ⟨σ.restrictNormal ℚ⟮r⟯ g, σ.restrictNormal_commutes ℚ⟮r⟯ g⟩
    rw [one, Set.ncard_singleton] at num
    split_ifs at num with ho
    · omega
    · obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp ho
      omega
  · intro e
    let : Algebra.IsQuadraticExtension ℚ ℚ⟮r⟯ := ⟨rank.trans e⟩
    infer_instance

end
end Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Places
