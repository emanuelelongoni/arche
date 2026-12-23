import Arche.Lessons.Invariants.Hilbert
namespace Arche.Lessons.Invariants.ChevalleySyzygy
noncomputable section
open MvPolynomial Finset Arche.Lessons.Invariants.Invariant
variable {G σ ι : Type*} [Group G] (A : Action ℂ G σ)
local notation "P" => MvPolynomial σ ℂ
local notation "I" => Ideal.span (positive A)

/-- A reflecting transformation in dual coordinates: its difference
from the identity on the variables has image in a line. -/
def reflecting : Set G := {s | ∃ l : P, l ≠ 0 ∧ l.IsHomogeneous 1 ∧
  ∀ i, ∃ c : ℂ, A.act s (X i) - X i = C c * l}

lemma difference {s : G} {l : P}
    (hs : ∀ i, ∃ c : ℂ, A.act s (X i) - X i = C c * l) (p : P) :
    l ∣ A.act s p - p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    obtain ⟨c,hc⟩ := hs i
    rw [map_mul,show A.act s p * A.act s (X i) - p * X i =
        (A.act s p - p) * A.act s (X i) + p * (A.act s (X i) - X i) by ring,hc]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

lemma stable (g : G) {p : P} (h : p ∈ I) : A.act g p ∈ I := by
  induction h using Submodule.span_induction with
  | mem x hx => rw [show A.act g x = x from hx.1 g]; exact Ideal.subset_span hx
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul,map_mul]; exact Ideal.mul_mem_left _ _ hx

lemma extend (gen : Subgroup.closure (reflecting A) = ⊤) (p : P)
    (h : ∀ s ∈ reflecting A, A.act s p - p ∈ I) (g : G) : A.act g p - p ∈ I := by
  have hg : g ∈ Subgroup.closure (reflecting A) := by rw [gen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy =>
    have e := Ideal.add_mem _ (stable A x hy) hx
    rw [map_sub,sub_add_sub_cancel,← AlgHom.mul_apply,← map_mul] at e
    exact e
  | inv x _ hx =>
    have e := (I).neg_mem (stable A x⁻¹ hx)
    rw [map_sub,← AlgHom.mul_apply,← map_mul,inv_mul_cancel,map_one,neg_sub] at e
    exact e

lemma quotientForm {l q : P} (hl : l.IsHomogeneous 1) (nz : l ≠ 0)
    {d : ℕ} (h : (l*q).IsHomogeneous (d+1)) : q.IsHomogeneous d := by
  have eq : homogeneousComponent (d+1) (l*q) = l * homogeneousComponent d q := by
    rw [← sum_homogeneousComponent q,mul_sum,map_sum,map_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    have hi := homogeneousComponent_isHomogeneous i q
    rw [homogeneousComponent_of_mem (hl.mul hi),homogeneousComponent_of_mem hi]
    split_ifs <;> first | rfl | omega | simp
  rw [homogeneousComponent_eq_self h] at eq
  exact (mul_left_cancel₀ nz eq).symm ▸ homogeneousComponent_isHomogeneous d q

variable [Fintype G] [Fintype ι]

/-- Step 1 of the proof of Chevalley's theorem. The distinguished coefficient
of a relation belongs to the ideal of positive homogeneous invariants. -/
theorem syzygy (gen : Subgroup.closure (reflecting A) = ⊤)
    (f : P) (hf : f ∈ fixed A) (b : ι → P) (hb : ∀ i, b i ∈ fixed A)
    (minimal : ∀ c : ι → P, (∀ i, c i ∈ fixed A) → f ≠ ∑ i, b i * c i)
    (d : ℕ) (p : P) (hp : p.IsHomogeneous d)
    (a : ι → P) (rel : f*p = ∑ i, b i * a i) : p ∈ I := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let R := reynolds A hc
  induction d generalizing p a with
  | zero =>
    have e := homogeneousComponent_eq_self hp
    rw [homogeneousComponent_zero] at e
    by_cases z : p.coeff 0 = 0
    · rw [← e,z,map_zero]; exact Ideal.zero_mem _
    let r := C (σ := σ) (p.coeff 0)⁻¹
    have pr : p*r = 1 := by
      calc
        _ = C (p.coeff 0) * r := congrArg (· * r) e.symm
        _ = 1 := by unfold r; rw [← map_mul,mul_inv_cancel₀ z,map_one]
    exfalso
    apply minimal (fun i => R.R (a i * r)) (fun _ => R.inv _)
    have h := congrArg (fun x => R.R (x*r)) rel
    simp only [mul_assoc,pr,sum_mul,map_sum,R.factor hf,
      R.factor (hb _)] at h
    simpa [R.unit] using h
  | succ d ih =>
    have diff : ∀ g, A.act g p - p ∈ I := by
      apply extend A gen
      rintro s ⟨l,nz,hl,hs⟩
      obtain ⟨q,hq⟩ := difference A hs p
      choose u hu using fun i => difference A hs (a i)
      have nextRel : f*q = ∑ i, b i * u i := by
        apply mul_left_cancel₀ nz
        rw [mul_left_comm,← hq,mul_sub,rel,mul_sum]
        have e := congrArg (A.act s) rel
        rw [map_mul,show A.act s f = f from hf s,map_sum] at e
        rw [e,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [map_mul,show A.act s (b i) = b i from hb i s,← mul_sub,hu,mul_left_comm]
      have hform := (graded A s hp).sub hp
      rw [hq] at hform
      rw [hq]
      exact Ideal.mul_mem_left _ _ (ih q (quotientForm hl nz hform) u nextRel)
    have avgDiff : average A p - p ∈ I := by
      have h := Ideal.mul_mem_left I (C (Fintype.card G : ℂ)⁻¹)
        (Ideal.sum_mem I (t := univ) (fun g _ => diff g))
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sub,
        ← mul_assoc,← map_natCast C,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h
      rw [avg]; exact h
    have mem : average A p ∈ I :=
      Ideal.subset_span ⟨R.inv _,d+1, Nat.succ_pos _, R.deg hp⟩
    simpa using (I).sub_mem mem avgDiff

end
end Arche.Lessons.Invariants.ChevalleySyzygy
