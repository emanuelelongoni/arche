import Arche.Lessons.Characters.CountProducts

noncomputable section
namespace Arche.Lessons.Astra.ClaimsCharacters1.Ways
open Arche.Lessons.Characters Shared CentralCharacter Representation Module Finset
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] (C : ConjClasses G)
def result {k : ℕ} (u : Fin k → ↥(cl C)) : G := (List.ofFn fun i => (u i : G)).prod

lemma moment {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [IsIrreducible ρ] (k : ℕ) :
    ∑ u : Fin k → ↥(cl C), ρ (result C u) = ω ρ C ^ k • (1 : End ℂ V) := by
  induction k with
  | zero => simp [result]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => ↥(cl C))), Fintype.sum_prod_type]
    have e (x : ↥(cl C)) (u : Fin k → ↥(cl C)) :
        result C ((Fin.consEquiv (fun _ : Fin (k+1) => ↥(cl C))) (x,u)) =
          x.val * result C u := by simp [result,List.ofFn_succ,Fin.consEquiv_apply]
    simp_rw [e,map_mul,← mul_sum,ih,← sum_mul]
    have eq : ∑ x : ↥(cl C), ρ x.val = z ρ C := Finset.sum_attach _ (fun x => ρ x)
    rw [eq,scalar,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,pow_succ']

variable {W : ConjClasses G → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, IsIrreducible (R i)]

theorem certificate (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)
    (k : ℕ) :
    ((univ.filter fun u : Fin k → ↥(cl C) => result C u = 1).card : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ i, (R i).character 1 ^ 2 *
        (((cl C).card : ℂ) * (R i).character (rep C) / (R i).character 1) ^ k := by
  have e (x : G) : ConjClasses.mk x = ConjClasses.mk 1 ↔ x = 1 := by
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    simp
  have o : cl (ConjClasses.mk (1:G)) = {1} := by ext; simp [cl,e]
  have col (x : G) : (if x = 1 then (Nat.card G : ℂ) else 0) =
      ∑ i, (R i).character x * (R i).character 1 := by
    simpa [o,e,char_one] using (CountProducts.column R sep x 1).symm
  have tr (i : ConjClasses G) : ∑ u : Fin k → ↥(cl C), (R i).character (result C u) =
      ω (R i) C ^ k * (R i).character 1 := by
    unfold character
    rw [← map_sum,moment,map_smul,map_one (R i),smul_eq_mul]
  apply mul_left_cancel₀ (size_ne (G := G))
  rw [mul_inv_cancel_left₀ (size_ne (G := G))]
  calc
    _ = ∑ u : Fin k → ↥(cl C), if result C u = 1 then (Nat.card G : ℂ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      simp_rw [col]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul,tr,ω]
      ring

end Arche.Lessons.Astra.ClaimsCharacters1.Ways
