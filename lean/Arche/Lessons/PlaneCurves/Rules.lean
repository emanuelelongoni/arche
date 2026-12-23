import Arche.Lessons.PlaneCurves.Noether
import Arche.Lessons.PlaneCurves.ThirdPoint

/-!
More rules for intersection numbers of forms at a point of the projective plane, transported from
the affine plane, and lists of common points with multiplicities.
-/

namespace Arche.Lessons.PlaneCurves.Rules
open MvPolynomial Basic Forms Bezout Lines Gradient Matrix
open ThirdPoint (IsList)
open scoped Classical
noncomputable section
variable {k : Type*} [Field k]

section
variable {F G H : Hom k} {m n d : ℕ}

lemma projInt_comm (F G : Hom k) (P : Plane k) : projInt F G P = projInt G F P :=
  Local.interNum_comm _ _ _

lemma projInt_add (F G A : Hom k) (P : Plane k) : projInt F (G + A * F) P = projInt F G P := by
  rw [projInt, map_add, map_add, map_mul, map_mul]
  exact Local.interNum_add _ _ _ _

lemma projInt_dvd (h : G ∣ H) (P : Plane k) : projInt F G P ≤ projInt F H P :=
  Local.interNum_dvd (map_dvd _ (map_dvd _ h)) _

lemma one_le_projInt (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) {P : Plane k}
    (h1 : Vanishes F P) (h2 : Vanishes G P) : 1 ≤ projInt F G P := by
  rw [Order.one_le_iff_ne_zero, Ne, projInt_eq_zero hF hG, not_not]; exact ⟨h1, h2⟩

/-- At a common point where all partial derivatives of `F` are `0` the number is at least `2`. -/
theorem two_le_projInt (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) {P : Plane k}
    (h1 : Vanishes F P) (h2 : Vanishes G P) (hd : grad F P.rep = 0) : 2 ≤ projInt F G P := by
  have hc := chart_spec P
  refine Local.two_le_interNum ((vanishes_chart hF hc).mp h1) (fun j => ?_)
    ((vanishes_chart hG hc).mp h2)
  obtain ⟨hM, h0, hP⟩ := hc
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k _ h0
  rw [hP, Units.smul_def] at hc
  rw [← hc, grad_smul hF, smul_eq_zero] at hd
  rw [eval_pderiv_dehom_subst, hd.resolve_left (pow_ne_zero _ c.ne_zero), mulVec_zero]; rfl

lemma vanishes_mul {P : Plane k} : Vanishes (F * G) P ↔ Vanishes F P ∨ Vanishes G P := by
  rw [Vanishes, map_mul, mul_eq_zero]; rfl

lemma vanishes_of_dvd {P : Plane k} (h : F ∣ G) (hF : Vanishes F P) : Vanishes G P := by
  obtain ⟨c, rfl⟩ := h; exact vanishes_mul.mpr (.inl hF)
end

/-- By Bézout's theorem there is such a list, with `m n` entries. -/
theorem exists_list [IsAlgClosed k] {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hm : 1 ≤ m) (hn : 1 ≤ n) (cop : IsRelPrime F G) :
    ∃ s, IsList F G s ∧ s.card = m * n := by
  classical
  have fin := pzeros_finite hF hG (left_ne_zero hG hn cop) cop
  have sum := sum_projInt hF hG hm hn cop
  have sup : Function.support (projInt F G) ⊆ fin.toFinset := fun P hP => by
    rw [Set.Finite.coe_toFinset]
    by_contra h; exact hP ((projInt_eq_zero hF hG).mpr h)
  rw [finsum_eq_sum_of_support_subset _ sup] at sum
  have nt (P : Plane k) : projInt F G P ≠ ⊤ := by
    by_cases hP : P ∈ fin.toFinset
    · intro h
      have := Finset.single_le_sum (f := projInt F G) (fun _ _ => zero_le) hP
      rw [sum, h, top_le_iff] at this
      exact ENat.natCast_ne_top _ this
    · rw [Function.notMem_support.mp fun h => hP (sup h)]; simp
  choose c hc using fun P => ENat.ne_top_iff_exists.mp (nt P)
  refine ⟨∑ P ∈ fin.toFinset, c P • {P}, fun P => ?_, ?_⟩
  · rw [Multiset.count_sum', ← hc]
    simp only [Multiset.count_nsmul, Multiset.count_singleton, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have := Function.notMem_support.mp fun h' => h (sup h')
      exact (hc P).trans this
  · rw [Multiset.card_sum]
    simp only [Multiset.card_nsmul, Multiset.card_singleton, mul_one]
    rw [← Nat.cast_inj (R := ℕ∞), ← sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun P _ => hc P

/-! ### The action of a change of coordinates on the plane -/

/-- The point `M P`. -/
def act {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) (P : Plane k) : Plane k :=
  Projectivization.mk k (M.mulVec P.rep) (mulVec_ne_zero hM P.rep_ne_zero)

lemma act_mk {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) (v : Fin 3 → k) (hv : v ≠ 0) :
    act hM (Projectivization.mk k v hv) = Projectivization.mk k (M.mulVec v) (mulVec_ne_zero hM hv) := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  rw [act, Projectivization.mk_eq_mk_iff']
  exact ⟨c, by rw [← hc, Units.smul_def, mulVec_smul]⟩

lemma act_act {M N : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) (hN : IsUnit N.det)
    (h : M * N = 1) (P : Plane k) : act hM (act hN P) = P := by
  conv_rhs => rw [← P.mk_rep]
  rw [show act hN P = Projectivization.mk k (N.mulVec P.rep) (mulVec_ne_zero hN P.rep_ne_zero) from
    rfl, act_mk]
  congr 1
  rw [mulVec_mulVec, h, one_mulVec]

lemma vanishes_subst {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) {F : Hom k} {m : ℕ}
    (hF : F.IsHomogeneous m) (P : Plane k) : Vanishes (subst M F) P ↔ Vanishes F (act hM P) := by
  rw [act, vanishes_mk hF, Vanishes, eval_subst]

lemma isChart_act {M N : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) {a : Fin 2 → k}
    {P : Plane k} (h : IsChart N a P) : IsChart (M * N) a (act hM P) := by
  obtain ⟨hN, h0, rfl⟩ := h
  refine ⟨by rw [det_mul]; exact hM.mul hN, ?_, ?_⟩
  · rw [← mulVec_mulVec]; exact mulVec_ne_zero hM h0
  · rw [act_mk]; congr 1; rw [mulVec_mulVec]

/-- The intersection numbers do not change under a change of coordinates. -/
lemma projInt_subst {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) {F G : Hom k} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (P : Plane k) :
    projInt (subst M F) (subst M G) P = projInt F G (act hM P) := by
  rw [projInt_eq (isChart_act hM (chart_spec P)) hF hG, ← subst_mul, ← subst_mul]; rfl

lemma subst_inv {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) (F : Hom k) :
    subst M⁻¹ (subst M F) = F := by rw [subst_mul, mul_nonsing_inv _ hM, subst_one]

lemma subst_inv' {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) (F : Hom k) :
    subst M (subst M⁻¹ F) = F := by rw [subst_mul, nonsing_inv_mul _ hM, subst_one]

lemma relPrime_subst {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) {F G : Hom k}
    (cop : IsRelPrime F G) : IsRelPrime (subst M F) (subst M G) := fun Q h1 h2 => by
  have a := map_dvd (subst M⁻¹) h1
  have b := map_dvd (subst M⁻¹) h2
  rw [subst_inv hM] at a b
  have := (cop a b).map (subst M)
  rwa [subst_inv' hM] at this

/-- Coordinates in which a given line becomes `z = 0`. -/
lemma exists_line_coordinates {a : Fin 3 → k} (ha : a ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) k, IsUnit M.det ∧ subst M (lin a) = X 2 := by
  obtain ⟨N, hN, h⟩ : ∃ N : Matrix (Fin 3) (Fin 3) k, IsUnit N.det ∧ subst N (X 2) = lin a := by
    have e (N : Matrix (Fin 3) (Fin 3) k) (h : N 2 = a) : subst N (X 2) = lin a := by
      simp [subst, lin, h]
    by_cases h2 : a 2 = 0
    · by_cases h1 : a 1 = 0
      · have h0 : a 0 ≠ 0 := fun h0 => ha (by ext i; fin_cases i <;> assumption)
        exact ⟨!![0, 1, 0; 0, 0, 1; a 0, a 1, a 2], by simpa [det_fin_three] using h0,
          e _ (by ext i; fin_cases i <;> rfl)⟩
      · exact ⟨!![1, 0, 0; 0, 0, 1; a 0, a 1, a 2], by simpa [det_fin_three] using h1,
          e _ (by ext i; fin_cases i <;> rfl)⟩
    · exact ⟨!![1, 0, 0; 0, 1, 0; a 0, a 1, a 2], by simpa [det_fin_three] using h2,
        e _ (by ext i; fin_cases i <;> rfl)⟩
  exact ⟨N⁻¹, isUnit_nonsing_inv_det N hN, by rw [← h, subst_inv hN]⟩

end
end Arche.Lessons.PlaneCurves.Rules
