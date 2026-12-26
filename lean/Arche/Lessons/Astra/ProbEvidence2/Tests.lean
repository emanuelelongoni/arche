import Mathlib
namespace Arche.Lessons.Astra.ProbEvidence2.Tests

-- A uniform ticket chooses a block of true nulls. Independently a uniform
-- ticket spares one of five pairs of false nulls. No independence of tests is required.
abbrev TrueNull := (Fin 20 × Fin 49) ⊕ Fin 10
abbrev FalseNull := Fin 5 × Fin 2

def rejectT (i : TrueNull) (u : Fin 20) : Prop :=
  Sum.elim (fun p => p.1 = u) (fun j => j.val = u.val) i
def rejectF (i : FalseNull) (v : Fin 5) : Prop := i.1 ≠ v

instance (i u) : Decidable (rejectT i u) := by cases i <;> simp [rejectT] <;> infer_instance
instance (i v) : Decidable (rejectF i v) := by unfold rejectF; infer_instance

def count {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] : ℕ :=
  (Finset.univ.filter p).card

lemma ct (u : Fin 20) :
    count (fun i => rejectT i u) = 49 + if u.val < 10 then 1 else 0 := by
  classical
  unfold count
  have e := Finset.sum_boole (s := Finset.univ) (p := fun i => rejectT i u) (R := ℕ)
  rw [Nat.cast_id] at e
  rw [← e, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i : Fin 20, ∑ _ : Fin 49, if i = u then 1 else 0 : ℕ) +
    (∑ j : Fin 10, if j.val = u.val then 1 else 0 : ℕ) = _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases hu : u.val < 10
  · have hh (j : Fin 10) : j.val = u.val ↔ j = ⟨u.val,hu⟩ := by rw [Fin.ext_iff]
    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ,ite_true,hu,mul_one]
  · have hh (j : Fin 10) : j.val ≠ u.val := by omega
    simp [hh,hu]

lemma cf (v : Fin 5) : count (fun i => rejectF i v) = 8 := by
  classical
  unfold count
  revert v
  decide

def n (u : Fin 20) : ℚ := 49 + if u.val < 10 then 1 else 0
def avg (f : Fin 20 → ℚ) : ℚ := (∑ u, f u) / 20
def posterior (share size power : ℚ) := share*size / (share*size + (1-share)*power)

theorem witness :
    Fintype.card TrueNull = 990 ∧ Fintype.card FalseNull = 10 ∧
    (∀ i, (count (rejectT i) : ℚ) / 20 = 0.05) ∧
    (∀ i, (count (rejectF i) : ℚ) / 5 = 0.8) ∧
    (∀ u, (count (fun i => rejectT i u) : ℚ) = n u) ∧
    (∀ v, count (fun i => rejectF i v) = 8) ∧
    avg n = 49.5 ∧ (10 : ℚ)*0.8 = 8 ∧
    posterior 0.99 0.05 0.8 = avg n / (avg n + 8) ∧
    posterior 0.99 0.05 0.8 = 99/115 ∧
    (0.86 : ℚ) < 99/115 ∧ (99:ℚ)/115 < 0.87 ∧
    0.05 < avg (fun u => n u / (n u + 8)) := by
  classical
  have ha : avg n = 49.5 := by norm_num [avg, n, Fin.sum_univ_succ]
  refine ⟨by simp [TrueNull],by simp [FalseNull],?_,?_,?_,cf,ha,by norm_num,?_,?_,
    by norm_num,by norm_num,?_⟩
  · rintro (⟨a,b⟩|j)
    · change ((Finset.univ.filter fun u => a = u).card : ℚ) / 20 = _
      norm_num [Finset.filter_eq,Finset.filter_eq']
    · change ((Finset.univ.filter fun u : Fin 20 => j.val = u.val).card : ℚ) / 20 = _
      have he : (Finset.univ.filter fun u : Fin 20 => j.val = u.val) =
          {(⟨j.val, by omega⟩ : Fin 20)} := by ext; simp [Fin.ext_iff,eq_comm]
      rw [he]; norm_num
  · rintro ⟨v,b⟩
    have e : rejectF (v,b) = fun u => v ≠ u := rfl
    norm_num [count,e,Finset.filter_ne,Finset.card_erase_of_mem]
  · intro u
    rw [ct]; simp [n,apply_ite Nat.cast]
  · rw [ha]; norm_num [posterior]
  · norm_num [posterior]
  · norm_num [avg,n,Fin.sum_univ_succ]

end Arche.Lessons.Astra.ProbEvidence2.Tests

