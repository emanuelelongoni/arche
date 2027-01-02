import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Tables

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.TableDistinct
open Shared Tables

/-- The code of x^(d+1). This avoids any assumption on the label of the identity. -/
def power (n t x : ℕ) : ℕ → ℕ
  | 0 => x
  | d+1 => op n t (power n t x d) x

def weight (n t d x : ℕ) := if power n t x d = x then 1 else 0

def total (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total g k + g k

lemma total_eq (g : ℕ → ℕ) (n : ℕ) : total g n = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

def profile (n i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let count := fun d => total (weight n (table n i) d) n
  (count 2, count 3, count 4, count 8)

lemma preserves {n t : ℕ} (M : Model n) (e : M.carrier ≃ Fin n)
    (he : ∀ a b, (e (a*b)).val = op n t (e a).val (e b).val)
    (a : M.carrier) (d : ℕ) : power n t (e a).val d = (e (a^(d+1))).val := by
  induction d with
  | zero => simp [power]
  | succ d ih => rw [power, ih, ← he, pow_succ a (d+1)]

lemma weight_eq {n t : ℕ} (M : Model n) (e : M.carrier ≃ Fin n)
    (he : ∀ a b, (e (a*b)).val = op n t (e a).val (e b).val)
    (a : M.carrier) (d : ℕ) [Decidable (a^d = 1)] :
    weight n t d (e a).val = if a^d = 1 then 1 else 0 := by
  unfold weight
  simp [preserves M e he, Fin.val_inj, pow_succ]

set_option maxHeartbeats 2000000 in
lemma distinct24 : Function.Injective (fun i : Fin 15 => profile 24 i.val) := by
  apply List.nodup_ofFn.mp
  decide +kernel

lemma distinct8 : Function.Injective (fun i : Fin 5 => profile 8 i.val) := by
  apply List.nodup_ofFn.mp
  decide +kernel

lemma distinct12 : Function.Injective (fun i : Fin 5 => profile 12 i.val) := by
  apply List.nodup_ofFn.mp
  decide +kernel

/-- Counts for d = 2,3,4,8 distinguish all rows at each of the three orders. -/
theorem distinct (n i j : ℕ)
    (hi : n=8 ∧ i<5 ∨ n=12 ∧ i<5 ∨ n=24 ∧ i<15)
    (hj : n=8 ∧ j<5 ∨ n=12 ∧ j<5 ∨ n=24 ∧ j<15)
    (M N : Model n) (e : M.carrier ≃ Fin n) (f : N.carrier ≃ Fin n)
    (he : ∀ a b, (e (a*b)).val = op n (table n i) (e a).val (e b).val)
    (hf : ∀ a b, (f (a*b)).val = op n (table n j) (f a).val (f b).val)
    (iso : M.carrier ≃* N.carrier) : i = j := by
  classical
  have h (d) : total (weight n (table n i) d) n = total (weight n (table n j) d) n := by
    rw [total_eq, total_eq]
    refine Fintype.sum_equiv (e.symm.trans (iso.toEquiv.trans f)) _ _ ?_
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    simp only [Equiv.trans_apply, e.symm_apply_apply]
    rw [weight_eq M e he, weight_eq N f hf]
    simp [← map_pow]
  have eq : profile n i = profile n j := by
    unfold profile
    simp only [h]
  rcases hi with ⟨rfl,h8⟩ | ⟨rfl,h12⟩ | ⟨rfl,h24⟩
  · exact congrArg Fin.val (distinct8 (a₁ := ⟨i,h8⟩) (a₂ := ⟨j,by omega⟩) eq)
  · exact congrArg Fin.val (distinct12 (a₁ := ⟨i,h12⟩) (a₂ := ⟨j,by omega⟩) eq)
  · exact congrArg Fin.val (distinct24 (a₁ := ⟨i,h24⟩) (a₂ := ⟨j,by omega⟩) eq)

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.TableDistinct
