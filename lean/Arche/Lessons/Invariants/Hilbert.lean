import Arche.Lessons.Invariants.Invariant
namespace Arche.Lessons.Invariants.Hilbert
open Arche.Lessons.Invariants.Invariant
noncomputable section
open MvPolynomial Finset
variable {K G σ : Type*} [Field K] [Group G]
local notation "P" => MvPolynomial σ K
variable (A : Action K G σ)

/-- Project an ideal representation to degree d, retaining only terms
whose coefficient degree plus generator degree is d. -/
lemma project {S : Set P} (hs : S ⊆ positive A) {p : P} {d : ℕ}
    (hp : p ∈ Ideal.span S) (hd : p.IsHomogeneous d)
    (B : AddSubmonoid P)
    (step : ∀ f ∈ S, ∀ e, 0 < e → f.IsHomogeneous e →
      ∀ h : P, ∀ i, h.IsHomogeneous i → e + i = d → f*h ∈ B) : p ∈ B := by
  suffices ∀ q : P, homogeneousComponent d (p*q) ∈ B by
    simpa [homogeneousComponent_eq_self hd] using this 1
  clear hd
  induction hp using Submodule.span_induction with
  | mem f hf =>
    intro q
    obtain ⟨_, e, he, fe⟩ := hs hf
    rw [← sum_homogeneousComponent q, mul_sum, map_sum]
    apply B.sum_mem
    intro i _
    have hi := homogeneousComponent_isHomogeneous i q
    rw [homogeneousComponent_of_mem (fe.mul hi)]
    split
    · exact step f hf e he fe _ i hi (by omega)
    · exact B.zero_mem
  | zero => simp
  | add x y _ _ hx hy =>
    intro q
    rw [add_mul, map_add]
    exact B.add_mem (hx q) (hy q)
  | smul a x _ hx =>
    intro q
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hx _

lemma generate (R : Reynolds A) {S : Set P} (hs : S ⊆ positive A)
    (eq : Ideal.span (positive A) = Ideal.span S) :
    Algebra.adjoin K S = fixed A := by
  let B := Algebra.adjoin K S
  have retract : ∀ f ∈ fixed A, R.R f = f := by
    intro f hf
    simpa [R.unit] using R.factor hf 1
  have main : ∀ d : ℕ, ∀ f ∈ fixed A, IsHomogeneous f d → f ∈ B := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hf hd
      by_cases h : d = 0
      · subst d
        rw [← homogeneousComponent_eq_self hd, homogeneousComponent_zero]
        exact B.algebraMap_mem _
      have mem : f ∈ Ideal.span S := by
        rw [← eq]
        exact Ideal.subset_span ⟨hf, d, Nat.pos_of_ne_zero h, hd⟩
      rw [← retract f hf]
      change f ∈ B.toAddSubmonoid.comap R.R.toAddMonoidHom
      apply project A hs mem hd
      intro x hx e he _ y i hi hi'
      change R.R (x*y) ∈ B
      rw [R.factor (hs hx).1]
      exact B.mul_mem (Algebra.subset_adjoin hx) (ih i (by omega) _ (R.inv y) (R.deg hi))
  refine le_antisymm (Algebra.adjoin_le fun _ h => (hs h).1) ?_
  intro f hf
  rw [← sum_homogeneousComponent f]
  exact B.sum_mem fun i _ => main i _ (parts A hf i) (homogeneousComponent_isHomogeneous i f)

/-- ring.invariants.hilbert.proof. Finite extraction and generation for every
choice of positive homogeneous ideal generators. -/
theorem hilbert [Finite σ] (R : Reynolds A) :
    (∃ s : Finset P, ↑s ⊆ positive A ∧ Ideal.span (positive A) = Ideal.span (s : Set P)) ∧
    ∀ S ⊆ positive A, Ideal.span (positive A) = Ideal.span S →
      Algebra.adjoin K S = fixed A := by
  constructor
  · exact (Submodule.fg_span_iff_fg_span_finset_subset _).mp
      (IsNoetherian.noetherian (Ideal.span (positive A)))
  · exact fun _ hs eq => generate A R hs eq

end
end Arche.Lessons.Invariants.Hilbert
