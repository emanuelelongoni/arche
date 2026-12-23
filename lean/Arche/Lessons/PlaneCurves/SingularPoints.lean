import Arche.Lessons.PlaneCurves.Rules

/-!
x.geo.plane-curves.singular-points.solution: an irreducible curve of degree `d ≥ 2` has at most
`(d-1)(d-2)/2` singular points.
-/

namespace Arche.Lessons.PlaneCurves.SingularPoints
open MvPolynomial Basic Forms Bezout Lines Gradient Matrix Rules
noncomputable section
variable {k : Type*} [Field k]

/-- A zero of `F` at which all partial derivatives are `0`. -/
def Singular (F : Hom k) (P : Plane k) : Prop :=
  eval P.rep F = 0 ∧ ∀ i, eval P.rep (pderiv i F) = 0

/-- Bézout's theorem as an upper bound for the points of a finite set. -/
lemma sum_le [IsAlgClosed k] {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hm : 1 ≤ m) (hn : 1 ≤ n) (cop : IsRelPrime F G)
    (T : Finset (Plane k)) : ∑ P ∈ T, projInt F G P ≤ (m * n : ℕ) := by
  classical
  have fin := pzeros_finite hF hG (left_ne_zero hG hn cop) cop
  rw [← sum_projInt hF hG hm hn cop, finsum_eq_sum_of_support_subset (s := fin.toFinset ∪ T)]
  · exact Finset.sum_le_sum_of_subset Finset.subset_union_right
  · intro P hP
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    left
    by_contra h
    exact hP ((projInt_eq_zero hF hG).2 h)

/-- An irreducible form has no common factor with a form `G ≠ 0` of smaller degree. -/
lemma relPrime_of_lt {F G : Hom k} {m n : ℕ} (irr : Irreducible F) (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (nG : G ≠ 0) (h : n < m) : IsRelPrime F G := by
  rw [irr.isRelPrime_iff_not_dvd]
  rintro ⟨M, rfl⟩
  obtain ⟨p, q, e, h1, _⟩ := factor_homogeneous hG nG
  have := h1.inj_right hF irr.ne_zero
  omega

/-- Step 1: an irreducible conic has no singular point. -/
theorem conic [IsAlgClosed k] {F : Hom k} (hF : F.IsHomogeneous 2) (irr : Irreducible F)
    (P : Plane k) : ¬ Singular F P := by
  classical
  intro hP
  obtain ⟨R, hR, hRP⟩ := (infinite_zeros hF (by norm_num)).exists_notMem_finset {P}
  have hne : P ≠ R := fun h => hRP (by simp [h])
  have hl := lin_homogeneous (P.rep ⨯₃ R.rep)
  obtain ⟨l1, l2⟩ := cross_vanishes P R
  have := sum_le hF hl (by norm_num) le_rfl
    (relPrime_of_lt irr hF hl (lin_ne_zero (cross_rep_ne_zero hne)) (by norm_num)) {P, R}
  rw [Finset.sum_pair hne] at this
  have h2 := two_le_projInt hF hl hP.1 l1 (funext hP.2)
  have h1 := one_le_projInt hF hl hR l2
  have := (add_le_add h2 h1).trans this
  exact absurd this (by decide)

/-- Step 2: through fewer than `(e+2 choose 2)` points there is a form `G ≠ 0` of degree `e`. -/
theorem exists_form (e : ℕ) (T : Finset (Plane k)) (h : T.card < (e + 2).choose 2) :
    ∃ G : Hom k, G.IsHomogeneous e ∧ G ≠ 0 ∧ ∀ P ∈ T, Vanishes G P := by
  let φ : S k e →ₗ[k] (T → k) :=
    LinearMap.pi fun P => (aeval P.1.rep : Hom k →ₐ[k] k).toLinearMap.comp (S k e).subtype
  have := φ.ker_ne_bot_of_finrank_lt (by
    rw [finrank_S, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact h)
  obtain ⟨G, hG, nG⟩ := (Submodule.ne_bot_iff _).1 this
  refine ⟨G.1, G.2, fun h => nG (Subtype.ext h), fun P hP => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hG) ⟨P, hP⟩
  rw [Vanishes, ← aeval_eq_eval']
  exact this

/-- Step 3: for `d = e + 3` there are not `(d-1)(d-2)/2 + 1` singular points. -/
theorem too_many [IsAlgClosed k] {F : Hom k} {e : ℕ} (hF : F.IsHomogeneous (e + 3))
    (irr : Irreducible F) (T : Finset (Plane k)) (hT : ∀ P ∈ T, Singular F P)
    (card : T.card = (e + 2) * (e + 1) / 2 + 1) : False := by
  classical
  -- `d - 3` further points of the curve
  have inf : ({P | Vanishes F P} \ (T : Set (Plane k))).Infinite :=
    (infinite_zeros hF (by omega)).sdiff T.finite_toSet
  obtain ⟨U, hU, cU⟩ := inf.exists_subset_card_eq e
  have dis : Disjoint T U := Finset.disjoint_right.2 fun P hP hP' => (hU hP).2 hP'
  have even : 2 ∣ (e + 2) * (e + 1) := by
    rw [mul_comm]; exact (Nat.even_mul_succ_self (e + 1)).two_dvd
  obtain ⟨s, hs⟩ := even
  rw [hs, Nat.mul_div_cancel_left _ (by norm_num)] at card
  have ch : 2 * (e + 1 + 2).choose 2 = (e + 3) * (e + 2) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (e + 1 + 2)).two_dvd]
    rfl
  -- the curve of degree `d - 2`
  obtain ⟨G, hG, nG, van⟩ := exists_form (k := k) (e + 1) (T ∪ U) (by
    rw [Finset.card_union_of_disjoint dis, card, cU]; nlinarith)
  have b := sum_le hF hG (by omega) (by omega) (relPrime_of_lt irr hF hG nG (by omega)) (T ∪ U)
  rw [Finset.sum_union dis] at b
  have b1 : (T.card * 2 : ℕ) ≤ ∑ P ∈ T, projInt F G P := by
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
      two_le_projInt hF hG (hT P hP).1 (van P (Finset.mem_union_left _ hP)) (funext (hT P hP).2)
  have b2 : (U.card * 1 : ℕ) ≤ ∑ P ∈ U, projInt F G P := by
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      rw [Nat.cast_one]
      exact one_le_projInt hF hG (hU hP).1 (van P (Finset.mem_union_right _ hP))
  have := (add_le_add b1 b2).trans b
  rw [card, cU] at this
  norm_cast at this
  nlinarith

/-- x.geo.plane-curves.singular-points.solution. -/
theorem singular_points [IsAlgClosed k] {F : Hom k} {d : ℕ} (hd : 2 ≤ d) (hF : F.IsHomogeneous d)
    (irr : Irreducible F) :
    {P | Singular F P}.Finite ∧ {P | Singular F P}.ncard ≤ (d - 1) * (d - 2) / 2 := by
  have key (T : Finset (Plane k)) (hT : ↑T ⊆ {P | Singular F P}) :
      T.card ≤ (d - 1) * (d - 2) / 2 := by
    by_contra hc
    obtain ⟨T', hT', c⟩ := Finset.exists_subset_card_eq (show (d - 1) * (d - 2) / 2 + 1 ≤ T.card by
      omega)
    obtain rfl | ⟨e, rfl⟩ : d = 2 ∨ ∃ e, d = e + 3 := by
      rcases hd.eq_or_lt with h | h
      · exact .inl h.symm
      · exact .inr ⟨d - 3, by omega⟩
    · obtain ⟨P, hP⟩ := Finset.card_pos.1 (by omega : 0 < T'.card)
      exact conic hF irr P (hT (hT' hP))
    · exact too_many hF irr T' (fun P hP => hT (hT' hP)) c
  have fin : {P | Singular F P}.Finite := by
    by_contra h
    obtain ⟨T, hT, c⟩ := Set.Infinite.exists_subset_card_eq h ((d - 1) * (d - 2) / 2 + 1)
    have := key T hT
    omega
  refine ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact key _ (by simp)

end
end Arche.Lessons.PlaneCurves.SingularPoints
