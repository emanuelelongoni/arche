import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Arche.Lessons.InverseGalois.PrimeDegree
/-! The solution of x.fld.inverse-galois.real-roots: two real roots make all of them real. -/
namespace Arche.Lessons.InverseGalois.RealRoots
noncomputable section
open Polynomial Module Shared IntermediateField PrimeDegree

/-- x.fld.inverse-galois.real-roots.solution (a). The field `K` is embedded into the real numbers. -/
theorem kronecker {K : Type*} [Field K] [Algebra K ℝ] (f : K[X]) (irr : Irreducible f) (p : ℕ)
    (hp : p.Prime) (three : 3 ≤ p) (deg : f.natDegree = p) (rad : SolvableByRadicals f) :
    Nat.card (f.rootSet ℝ) = 1 ∨ Nat.card (f.rootSet ℝ) = p := by
  classical
  have : CharZero K := (algebraMap K ℝ).charZero
  have sep := irr.separable
  -- The degree is odd, so there is a real root.
  obtain ⟨x,hx⟩ : ∃ x : ℝ, x ∈ f.rootSet ℝ := by
    have odd : Odd (f.map (algebraMap K ℝ)).natDegree := by
      rw [natDegree_map,deg]; exact hp.odd_of_ne_two (by omega)
    obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree odd
    exact ⟨x,mem_rootSet.mpr ⟨irr.ne_zero,by rwa [IsRoot.def,eval_map_algebraMap] at hx⟩⟩
  by_cases more : ∃ y ∈ f.rootSet ℝ, y ≠ x
  · right
    obtain ⟨y,hy,ne⟩ := more
    -- The splitting field inside the complex numbers.
    let N := adjoin K (f.rootSet ℂ)
    have : IsSplittingField K N f := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    let ι : ℝ →ₐ[K] ℂ := Complex.ofRealAm.restrictScalars K
    have up {z : ℝ} (hz : z ∈ f.rootSet ℝ) : ι z ∈ f.rootSet ℂ := by
      rw [mem_rootSet] at hz ⊢
      exact ⟨hz.1,by rw [aeval_algHom_apply,hz.2,map_zero]⟩
    let lift (z : ℝ) (hz : z ∈ f.rootSet ℝ) : N := ⟨ι z,subset_adjoin _ _ (up hz)⟩
    have mem (z : ℝ) (hz : z ∈ f.rootSet ℝ) : lift z hz ∈ f.rootSet N := by
      rw [mem_rootSet]
      refine ⟨irr.ne_zero,N.val.injective ?_⟩
      exact (aeval_algHom_apply N.val _ f).symm.trans
        ((mem_rootSet.mp (up hz)).2.trans (map_zero _).symm)
    have two : SolvableByRadicals f ↔ ∀ α ∈ f.rootSet N, ∀ β ∈ f.rootSet N, α ≠ β →
        adjoin K {α,β} = ⊤ := (primeDegree (L := N) f irr p hp deg).out 1 3
    have gen := two.mp rad _ (mem x hx) _ (mem y hy)
      (fun e => ne (ι.injective (congrArg Subtype.val e)).symm)
    -- The field that two real roots generate is contained in the real numbers.
    have real (z : N) : z.1 ∈ ι.fieldRange := by
      have hz : z ∈ adjoin K {lift x hx,lift y hy} := gen ▸ mem_top
      induction hz using adjoin_induction with
      | mem z hz =>
        rcases hz with rfl|rfl
        · exact ⟨x,rfl⟩
        · exact ⟨y,rfl⟩
      | algebraMap k => exact IntermediateField.algebraMap_mem _ k
      | add _ _ _ _ h k => exact add_mem h k
      | mul _ _ _ _ h k => exact mul_mem h k
      | inv _ _ h => exact inv_mem h
    have card : Nat.card (f.rootSet ℂ) = p := by
      rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sep (IsAlgClosed.splits _),deg]
    rw [← card]
    refine Nat.card_congr (Equiv.ofBijective (fun z : f.rootSet ℝ => (⟨ι z,up z.2⟩ : f.rootSet ℂ))
      ⟨fun u v e => Subtype.ext (ι.injective (congrArg Subtype.val e)),fun w => ?_⟩)
    obtain ⟨u,hu⟩ := real ⟨w.1,subset_adjoin _ _ w.2⟩
    refine ⟨⟨u,mem_rootSet.mpr ⟨irr.ne_zero,ι.injective ?_⟩⟩,Subtype.ext hu⟩
    exact (aeval_algHom_apply ι u f).symm.trans ((congrArg (fun t => aeval t f) hu).trans
      ((mem_rootSet.mp w.2).2.trans (map_zero _).symm))
  · left
    push Not at more
    have : f.rootSet ℝ = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx,more⟩
    rw [this,Nat.card_unique]

/-- The polynomial in (b). -/
def f : ℚ[X] := X^5-C 6*X+C 3

lemma deg : f.natDegree = 5 := by unfold f; compute_degree!

/-- Eisenstein's criterion with the prime 3. -/
lemma irreducible : Irreducible f := by
  let g : ℤ[X] := X^5-C 6*X+C 3
  have hm : g.Monic := by unfold g; monicity!
  have hd : g.degree = 5 := by unfold g; compute_degree!
  have hp := (Ideal.span_singleton_prime (by decide : (3:ℤ) ≠ 0)).mpr Int.prime_three
  have hi : Irreducible g := by
    refine irreducible_of_eisenstein_criterion hp ?_ ?_ (by rw [hd]; norm_num) ?_ hm.isPrimitive
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [hd] at hn
      have : n < 5 := by exact_mod_cast hn
      interval_cases n <;> norm_num [Ideal.mem_span_singleton,g,coeff_X,coeff_C]
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      norm_num [g,coeff_X,coeff_C]
  have e : f = g.map (Int.castRingHom ℚ) := by
    have six : (C (6:ℚ) : ℚ[X]) = 6 := map_ofNat C 6
    have three : (C (3:ℚ) : ℚ[X]) = 3 := map_ofNat C 3
    simp [f,g,six,three]
  rw [e]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

/-- Three changes of sign, and Rolle's theorem for the derivative `5 x ^ 4 - 6`. -/
lemma three_real : Nat.card (f.rootSet ℝ) = 3 := by
  classical
  let F := fun x : ℝ => x^5-6*x+3
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo (by norm_num : (-2:ℝ) ≤ 0) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F (-2)) (F 0) by norm_num [F])
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F 1) (F 0) by norm_num [F])
  obtain ⟨c,hc',ec⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F 1) (F 2) by norm_num [F])
  have mem : ∀ x, F x = 0 → x ∈ f.rootSet ℝ := fun x h =>
    mem_rootSet.mpr ⟨irreducible.ne_zero,by simpa [F,f] using h⟩
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · have two : Fintype.card (f.derivative.rootSet ℝ) ≤ 2 := by
      rw [← Set.toFinset_card]
      have eq : ∀ x ∈ f.derivative.rootSet ℝ, 5*x^4-6 = 0 := by
        intro x hx
        have h := (mem_rootSet.mp hx).2
        norm_num [f,derivative_X_pow] at h
        exact h
      rcases (f.derivative.rootSet ℝ).eq_empty_or_nonempty with h|⟨t,ht⟩
      · simp [h]
      refine (Finset.card_le_card (t := {t,-t}) fun x hx => ?_).trans Finset.card_le_two
      have he := eq x (Set.mem_toFinset.mp hx)
      have ht' := eq t ht
      have sq : x^2 = t^2 := by
        have : (x^2-t^2)*(x^2+t^2) = 0 := by linear_combination (he-ht')/5
        rcases mul_eq_zero.mp this with h|h
        · linear_combination h
        · nlinarith [sq_nonneg x,sq_nonneg t]
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp sq
    exact (card_rootSet_le_derivative f).trans (by omega)
  · rw [← Set.toFinset_card]
    have ab := ha.2.trans hb.1
    have bc := hb.2.trans hc'.1
    have sub : ({a,b,c} : Finset ℝ) ⊆ (f.rootSet ℝ).toFinset := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> exact Set.mem_toFinset.mpr (mem _ (by assumption))
    simpa [ab.ne,bc.ne,(ab.trans bc).ne] using Finset.card_le_card sub

/-- x.fld.inverse-galois.real-roots.solution (b). -/
theorem quintic : ¬ SolvableByRadicals (X^5-C 6*X+C 3 : ℚ[X]) := by
  intro rad
  have h := kronecker f irreducible 5 (by decide) (by decide) deg rad
  rw [three_real] at h
  omega

/-- x.fld.inverse-galois.real-roots.solution. Both parts; in (a) `K` is a subfield of ℝ. -/
theorem realRoots :
    (∀ (K : Subfield ℝ) (f : K[X]) (p : ℕ), Irreducible f → p.Prime → 3 ≤ p → f.natDegree = p →
      SolvableByRadicals f → Nat.card (f.rootSet ℝ) = 1 ∨ Nat.card (f.rootSet ℝ) = p) ∧
    ¬ SolvableByRadicals (X^5-C 6*X+C 3 : ℚ[X]) :=
  ⟨fun _ f p irr hp three deg rad => kronecker f irr p hp three deg rad,quintic⟩

end
end Arche.Lessons.InverseGalois.RealRoots
