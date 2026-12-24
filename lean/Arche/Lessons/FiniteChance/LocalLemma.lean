import Mathlib
import Arche.Lessons.FiniteChance.Space
noncomputable section
open Finset Real
namespace Arche.Lessons.FiniteChance.LocalLemma
open scoped Classical
variable {Ω : Type} [Fintype Ω] (P : Space.Law Ω)
def mass (A : Finset Ω) := ∑ x ∈ A, P.w x

variable {ι : Type*} (A : ι → Finset Ω)

def avoid (S : Finset ι) := univ.filter fun x => ∀ j ∈ S, x ∉ A j

lemma monoProb {U V : Finset Ω} (h : U ⊆ V) : mass P U ≤ mass P V :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => P.pos x

lemma remove (S : Finset ι) (i : ι) :
    mass P (avoid A (insert i S)) = mass P (avoid A S) - mass P (A i ∩ avoid A S) := by
  have e : avoid A (insert i S) = avoid A S \ (A i ∩ avoid A S) := by
    ext x
    simp [avoid]
    tauto
  rw [e,mass,sum_sdiff_eq_sub (inter_subset_right)]; rfl

lemma parameter (d : ℕ) (p : ℝ) (hp : exp 1*p*(d+1) ≤ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ p ≤ q * (1-q)^d := by
  by_cases hd : d = 0
  · subst d
    refine ⟨exp (-1),(exp_pos _).le,exp_lt_one_iff.mpr (by norm_num),?_⟩
    simp only [pow_zero,mul_one,exp_neg]
    simpa [mul_comm] using (show p ≤ (exp 1)⁻¹ from by
      rw [← one_div,le_div_iff₀ (exp_pos _)]
      simpa [mul_comm] using hp)
  have D : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  let q := 1/((d : ℝ)+1)
  have Q : 0 < q := by unfold q; positivity
  refine ⟨q,Q.le,(div_lt_one (by positivity : 0 < (d:ℝ)+1)).mpr (by linarith),?_⟩
  have power : (1/(d:ℝ)+1)^d ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(d:ℝ))) d).trans ?_
    rw [← Real.exp_natCast_mul, mul_one_div,div_self D.ne']
  have inv : exp (-1) ≤ (1-q)^d := by
    rw [show 1-q = (1/(d:ℝ)+1)⁻¹ by unfold q; field_simp; ring,inv_pow,exp_neg]
    exact (one_div _).symm.le.trans ((one_div_le_one_div_of_le (by positivity) power).trans (one_div _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left inv Q.le)
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  unfold q
  rw [le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)]
  linarith

/-- prob.finite.local-lemma.proof. Bound conditional probabilities in cross-multiplied form. -/
theorem localLemma [Fintype ι] (D : ι → Finset ι) (d : ℕ) (p : ℝ)
    (degree : ∀ i, (D i).card ≤ d) (small : ∀ i, mass P (A i) ≤ p)
    (ind : ∀ i S, i ∉ S → Disjoint S (D i) →
      mass P (A i ∩ avoid A S) = mass P (A i)*mass P (avoid A S))
    (hp : exp 1*p*(d+1) ≤ 1) : 0 < mass P (avoid A univ) := by
  obtain ⟨q,q0,q1,pq⟩ := parameter d p hp
  have u := sub_pos.mpr q1
  let B S := mass P (avoid A S)
  have allS (S : Finset ι) : 0 < B S ∧ ∀ i ∉ S, mass P (A i ∩ avoid A S) ≤ q * B S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      have factor (T : Finset ι) (j : ι) (hj : j ∉ T) (h : insert j T ⊆ S) :
          (1-q)*B T ≤ B (insert j T) := by
        have sub : T ⊂ S := lt_of_lt_of_le (ssubset_insert hj) h
        have e := (ih T sub).2 j hj
        change _ ≤ mass P _
        rw [remove]
        change _ ≤ B T - _
        linarith
      have positive : 0 < B S := by
        rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
        · simp [B,h,avoid,mass,P.total]
        have e := factor (S.erase j) j (notMem_erase _ _) (by simp [hj])
        rw [insert_erase hj] at e
        exact lt_of_lt_of_le (mul_pos u (ih _ (erase_ssubset hj)).1) e
      refine ⟨positive,?_⟩
      intro i hi
      let T := S \ D i
      let R := S ∩ D i
      have join : R ∪ T = S := by ext; simp [R,T]
      have chain (U : Finset ι) (hU : U ⊆ R) : (1-q)^U.card * B T ≤ B (U ∪ T) := by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert j U hj rec =>
          obtain ⟨hjR,hUR⟩ := insert_subset_iff.mp hU
          rw [card_insert_of_notMem hj,pow_succ',mul_assoc,insert_union]
          refine (mul_le_mul_of_nonneg_left (rec hUR) u.le).trans (factor _ _ ?_ ?_)
          · simp [hj,T,(mem_inter.mp hjR).2]
          · rw [← insert_union]
            exact (union_subset_union hU (Subset.refl T)).trans join.subset
      have den := chain R (Subset.refl _)
      rw [join] at den
      have powle := pow_le_pow_of_le_one u.le (sub_le_self 1 q0)
        ((card_le_card (show R ⊆ D i from inter_subset_right)).trans (degree i))
      have bt : 0 ≤ B T := sum_nonneg fun x _ => P.pos x
      have sub : T ⊆ S := sdiff_subset
      calc
        _ ≤ mass P (A i ∩ avoid A T) := monoProb P (inter_subset_inter (Subset.refl _) (by
          intro x hx
          simp only [avoid,mem_filter,mem_univ,true_and] at hx ⊢
          exact fun j hj => hx j (sub hj)))
        _ = mass P (A i)*B T := ind i T (fun h => hi (sub h)) sdiff_disjoint
        _ ≤ (q * (1-q)^d)*B T := mul_le_mul_of_nonneg_right ((small i).trans pq) bt
        _ ≤ q * B S := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right powle bt).trans den) q0
  exact (allS univ).1
