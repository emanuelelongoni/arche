import Mathlib
namespace Arche.Lessons.Galois.Quintic
noncomputable section
open Polynomial Polynomial.Gal
def f : ℚ[X] := X^5-C 4*X+C 2
lemma deg : f.natDegree = 5 := by unfold f; compute_degree!
lemma eisenstein : Irreducible f := by
  let g : ℤ[X] := X^5-C 4*X+C 2
  have hm : g.Monic := by unfold g; monicity!
  have hd : g.degree = 5 := by unfold g; compute_degree!
  have hp := (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr Int.prime_two
  have hi : Irreducible g := by
    refine irreducible_of_eisenstein_criterion hp ?_ ?_ (by rw [hd]; norm_num) ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [hd] at hn
      have : n < 5 := by exact_mod_cast hn
      interval_cases n <;> norm_num [Ideal.mem_span_singleton,g,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_C]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [g,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_C]
  unfold f
  rw [map_ofNat,map_ofNat]
  simpa [g] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

lemma realCount : Fintype.card (f.rootSet ℝ) = 3 := by
  classical
  let F := fun x : ℝ => x^5-4*x+2
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo (by norm_num : (-2:ℝ) ≤ 0) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F (-2)) (F 0) by norm_num [F])
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F 1) (F 0) by norm_num [F])
  obtain ⟨c,hc',ec⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F 1) (F 2) by norm_num [F])
  have mem : ∀ x, F x = 0 → x ∈ f.rootSet ℝ := by
    intro x h
    exact mem_rootSet.mpr ⟨eisenstein.ne_zero, by simpa [F,f] using h⟩
  have lower : 3 ≤ Fintype.card (f.rootSet ℝ) := by
    rw [← Set.toFinset_card]
    have ab := ha.2.trans hb.1
    have bc := hb.2.trans hc'.1
    have sub : ({a,b,c} : Finset ℝ) ⊆ (f.rootSet ℝ).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> exact Set.mem_toFinset.mpr (mem _ (by assumption))
    simpa [ab.ne,bc.ne,(ab.trans bc).ne] using Finset.card_le_card sub
  have upper : Fintype.card (f.derivative.rootSet ℝ) ≤ 2 := by
    rw [← Set.toFinset_card]
    rcases (f.derivative.rootSet ℝ).eq_empty_or_nonempty with h|⟨t,ht⟩
    · simp [h]
    have eq : ∀ x ∈ f.derivative.rootSet ℝ, 5*x^4-4 = 0 := by
      intro x hx
      have h := (mem_rootSet.mp hx).2
      norm_num [f,derivative_mul,derivative_X_pow] at h
      exact h
    refine (Finset.card_le_card (t := {t,-t}) ?_).trans Finset.card_le_two
    intro x hx
    have he := eq x (Set.mem_toFinset.mp hx)
    have ht' := eq t ht
    have hs : (x^2)^2 = (t^2)^2 := by nlinarith
    have hsq : x^2 = t^2 := by nlinarith [sq_nonneg x,sq_nonneg t]
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  exact le_antisymm ((card_rootSet_le_derivative f).trans (by omega)) lower

/-- fld.galois.quintic.proof. Conjugation supplies the transposition on five roots. -/
theorem quintic : Nonempty (f.Gal ≃* Equiv.Perm (Fin 5)) ∧
    ∀ (E : Type*) [Field E] [Algebra ℚ E] (x : E), aeval x f = 0 → x ∉ solvableByRad ℚ E := by
  classical
  have hi := eisenstein
  have hr := realCount
  have count : Fintype.card (f.rootSet ℂ) = 5 := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map,deg]
    · exact IsAlgClosed.splits _
    · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr hi.separable)
  have : Fact (f.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  let ρ := galActionHom f ℂ
  have inj := galActionHom_injective f ℂ
  have dvd : 5 ∣ Nat.card f.Gal := by
    simpa [deg] using prime_degree_dvd_card hi (by rw [deg]; decide)
  have prime : Nat.Prime (Fintype.card (f.rootSet ℂ)) := by rw [count]; decide
  have : Fact (Fintype.card (f.rootSet ℂ)).Prime := ⟨prime⟩
  have div : Fintype.card (f.rootSet ℂ) ∣ Fintype.card ρ.range := by
    rw [count, show ρ = galActionHom f ℂ from rfl, Fintype.card_eq_nat_card,
      Nat.card_congr (MonoidHom.ofInjective inj).toEquiv.symm]
    exact dvd
  obtain ⟨σ,order⟩ := exists_prime_orderOf_dvd_card _ div
  have five := (Subgroup.orderOf_coe σ).trans order
  have cycle := Equiv.Perm.isCycle_of_prime_order'' prime five
  have support := Finset.eq_univ_of_card σ.val.support (cycle.orderOf.symm.trans five)
  let τ := restrict f ℂ (Complex.conjAe.restrictScalars ℚ)
  have swap : (ρ τ).IsSwap := by
    rw [← Equiv.Perm.card_support_eq_two]
    have e := card_complex_roots_eq_card_real_add_card_not_gal_inv f
    rw [Set.toFinset_card, Set.toFinset_card,count,hr] at e
    exact Nat.add_left_cancel (n := 3) e.symm
  have full : ρ.range = ⊤ := by
    have gen := Equiv.Perm.closure_prime_cycle_swap prime cycle support swap
    rw [eq_top_iff,← gen,Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨σ.property,⟨τ,rfl⟩⟩
  let e := (MulEquiv.ofBijective ρ ⟨inj,MonoidHom.range_eq_top.mp full⟩).trans
    (Equiv.permCongrHom (Fintype.equivFinOfCardEq count))
  refine ⟨⟨e⟩,fun E _ _ x hx h => Equiv.Perm.not_isSolvable_fin_5 ?_⟩
  have := isSolvable_gal_of_irreducible h hi hx
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

