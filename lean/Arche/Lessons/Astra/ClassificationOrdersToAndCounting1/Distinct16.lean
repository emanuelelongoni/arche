import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Sixteen

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Distinct16
open Shared Tables Sixteen

/-- Over all ordered pairs, count the following three conditions with multiplicity:
x⁴ = 1, x² = 1 and xy = yx, and x² = y². Testing for the identity by
multiplication on y does not require a distinguished label. -/
def weight (t x y : ℕ) : ℕ :=
  let m := op 16 t
  let s := m x x
  (if m (m s s) y = y then 1 else 0) +
  (if m s y = y ∧ m x y = m y x then 1 else 0) +
  (if s = m y y then 1 else 0)

def total (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total g k + g k

lemma total_eq (g : ℕ → ℕ) (n : ℕ) : total g n = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

def score (i : ℕ) := total (fun x => total (weight (table i) x) 16) 16

set_option maxHeartbeats 4000000 in
lemma separates : Function.Injective (fun i : Fin 14 => score i.val) := by
  apply List.nodup_ofFn.mp
  decide +kernel

theorem distinct (i j : ℕ) (hi : i < 14) (hj : j < 14)
    (M N : Model 16) (e : M.carrier ≃ Fin 16) (f : N.carrier ≃ Fin 16)
    (he : ∀ a b, (e (a*b)).val = op 16 (table i) (e a).val (e b).val)
    (hf : ∀ a b, (f (a*b)).val = op 16 (table j) (f a).val (f b).val)
    (iso : M.carrier ≃* N.carrier) : i = j := by
  suffices eq : score i = score j from
    congrArg Fin.val (separates (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) eq)
  let u := e.symm.trans (iso.toEquiv.trans f)
  unfold score
  rw [total_eq, total_eq]
  refine Fintype.sum_equiv u _ _ ?_
  intro x
  rw [total_eq, total_eq]
  refine Fintype.sum_equiv u _ _ ?_
  intro y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  have hu (z) : u (e z) = f (iso z) := by simp [u]
  classical
  rw [hu,hu]
  simp only [weight,← he,← hf,Fin.val_inj,e.injective.eq_iff,f.injective.eq_iff,
    ← map_mul,iso.injective.eq_iff]

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Distinct16
