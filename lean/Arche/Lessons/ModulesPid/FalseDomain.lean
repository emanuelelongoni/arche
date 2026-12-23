import Mathlib
namespace Arche.Lessons.ModulesPid.FalseDomain
open MvPolynomial Module
variable (K : Type*) [Field K]
abbrev R := MvPolynomial Bool K
noncomputable def I : Ideal (R K) := Ideal.span {X false, X true}

lemma noConstant (p : R K) : p ∈ I K ↔ constantCoeff p = 0 := by
  have vars (i : Bool) : X i ∈ I K := by
    apply Ideal.subset_span
    cases i <;> simp
  constructor
  · have h : I K ≤ RingHom.ker constantCoeff := by
      apply Ideal.span_le.mpr
      simp [Set.insert_subset_iff, RingHom.mem_ker]
    exact fun hp => h hp
  · have h : p - C (constantCoeff p) ∈ I K := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact (I K).add_mem hp hq
      | mul_X p i => simpa using (I K).mul_mem_left p (vars i)
    intro e
    simpa [e] using h

-- Commutativity supplies the relation. Reading its i-coordinate
-- forces the other basis vector to vanish.
lemma principalOfFree {A : Type*} [CommRing A] [IsDomain A]
    (J : Ideal A) [Free A J] : J.IsPrincipal := by
  let b := Free.chooseBasis A J
  have h : Subsingleton (Free.ChooseBasisIndex A J) := by
    constructor
    intro i j
    by_contra ne
    have rel : (b j).val • b i = (b i).val • b j := by
      apply Subtype.ext
      exact mul_comm _ _
    have e := congrArg (b.coord i) rel
    apply b.ne_zero j
    apply Subtype.ext
    simpa [Basis.coord_apply, Finsupp.single_apply, ne, Ne.symm ne] using e
  apply (Submodule.rank_le_one_iff_isPrincipal J).mp
  have e := b.mk_eq_rank
  simp only [Cardinal.lift_id] at e
  rw [← e]
  rw [← Cardinal.mk_punit]
  exact Cardinal.mk_le_of_injective (f := fun _ => PUnit.unit) (fun _ _ _ => h.elim _ _)

lemma notPrincipal : ¬ (I K).IsPrincipal := by
  rintro ⟨h, e⟩
  change I K = Ideal.span {h} at e
  have hd (i : Bool) : h ∣ X i := by
    apply Ideal.mem_span_singleton.mp
    rw [← e]
    exact (noConstant K _).mpr (constantCoeff_X K i)
  have hu : IsUnit h := by
    by_contra hn
    obtain ⟨q,hq⟩ := hd false
    have uq := (prime_X.irreducible.isUnit_or_isUnit hq).resolve_left hn
    exact Bool.false_ne_true (X_dvd_X.mp (dvd_trans
      (show X false ∣ h by rw [hq]; exact (associated_mul_unit_left _ _ uq).dvd) (hd true)))
  have mem : h ∈ I K := e.symm ▸ (Ideal.subset_span (Set.mem_singleton h))
  exact (hu.map constantCoeff).ne_zero ((noConstant K h).mp mem)

/-- mod.pid.false-domain.witness -/
theorem witness : (I K).FG ∧ IsTorsionFree (R K) (I K) ∧ ¬ Free (R K) (I K) := by
  classical
  refine ⟨⟨{X false, X true}, by simp [I]⟩, inferInstance, ?_⟩
  intro hf
  exact notPrincipal K (principalOfFree _)
end Arche.Lessons.ModulesPid.FalseDomain
