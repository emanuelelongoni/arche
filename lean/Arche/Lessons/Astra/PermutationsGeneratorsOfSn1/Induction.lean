import Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Shared

namespace Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Induction
open Shared Equiv Equiv.Perm Subgroup

variable {n : ℕ} [NeZero n]

-- Embed each smaller symmetric group by requiring the tail to be fixed.
def FixesFrom (m : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, m ≤ i.val → σ i = i

omit [NeZero n] in
lemma start {σ : Perm (Fin n)} (h : FixesFrom 0 σ) : σ = 1 :=
  Equiv.ext fun i => h i (Nat.zero_le _)

omit [NeZero n] in
lemma below {m : ℕ} {σ : Perm (Fin n)} (h : FixesFrom m σ) (i : Fin n)
    (hi : i.val < m) : (σ i).val < m := by
  by_contra! h'
  have e := σ.injective (h (σ i) h')
  rw [e] at h'
  omega

omit [NeZero n] in
lemma extend {m : ℕ} {σ : Perm (Fin n)} (h : FixesFrom (m+1) σ)
    (last : Fin n) (hl : last.val = m) (he : σ last = last) : FixesFrom m σ := by
  intro i hi
  by_cases e : i = last
  · subst i; exact he
  exact h i (by omega)

-- The representative moves the last point to 0 and then to its destination.
lemma representative (l j : Fin n) (hj : j.val ≤ l.val) :
    ∃ r ∈ closure (spokes n), r l = j ∧ FixesFrom (l.val+1) r := by
  refine ⟨swap 0 j * swap 0 l,mul_mem (spoke j) (spoke l),?_,?_⟩
  · rw [Perm.mul_apply,swap_apply_right,swap_apply_left]
  · intro i hi
    have iz : i ≠ 0 := Fin.val_ne_zero_iff.mp (by omega)
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne iz (show i ≠ l by omega),
      swap_apply_of_ne_of_ne iz (show i ≠ j by omega)]

lemma fill (m : ℕ) (hm : m ≤ n) (σ : Perm (Fin n)) (h : FixesFrom m σ) :
    σ ∈ closure (spokes n) := by
  induction m generalizing σ with
  | zero => rw [start h]; exact one_mem _
  | succ m ih =>
    let l : Fin n := ⟨m,hm⟩
    obtain ⟨r,hr,rl,tail⟩ := representative l (σ l) (Nat.le_of_lt_succ (below h l (by simp [l])))
    have fixes : FixesFrom (m+1) (r⁻¹ * σ) := by
      intro i hi
      rw [Perm.mul_apply,h i hi]
      exact r.symm_apply_eq.mpr (tail i hi).symm
    have same : (r⁻¹ * σ) l = l := r.symm_apply_eq.mpr rl.symm
    have member := ih (by omega) _ (extend fixes l rfl same)
    simpa using mul_mem hr member

theorem stabiliser (_hn : 2 ≤ n) : Generates n := by
  apply fromSpokes
  apply top_unique
  intro σ _
  exact fill n le_rfl σ (fun i hi => by omega)

-- Move the entry currently at p rightwards one place at a time up to l.
omit [NeZero n] in
lemma bubble (l p : Fin n) (hp : p ≤ l) (σ : Perm (Fin n)) (pos : σ p = l)
    (tail : FixesFrom (l.val+1) σ) :
    ∃ w : List (Perm (Fin n)), (∀ s ∈ w, s ∈ steps n) ∧ FixesFrom l.val (σ * w.prod) := by
  by_cases e : p = l
  · subst p
    exact ⟨[],by simp,by simpa using extend tail l rfl pos⟩
  let q : Fin n := ⟨p.val+1,by omega⟩
  have hq : q.val = p.val + 1 := rfl
  have move : (σ * swap p q) q = l := by rw [Perm.mul_apply,swap_apply_right,pos]
  have next : FixesFrom (l.val+1) (σ * swap p q) := by
    intro i hi
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (show i ≠ p by omega)
      (show i ≠ q by omega),tail i hi]
  obtain ⟨w,hw,done'⟩ := bubble l q (by omega) _ move next
  refine ⟨swap p q :: w,?_,?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact ⟨p,q,rfl,rfl⟩
    exact hw s hs
  · rw [List.prod_cons,← mul_assoc]; exact done'
termination_by l.val - p.val
decreasing_by omega

omit [NeZero n] in
lemma sortRow (m : ℕ) (hm : m ≤ n) (σ : Perm (Fin n)) (h : FixesFrom m σ) :
    ∃ w : List (Perm (Fin n)), (∀ s ∈ w, s ∈ steps n) ∧ σ * w.prod = 1 := by
  induction m generalizing σ with
  | zero => exact ⟨[],by simp,by simp [start h]⟩
  | succ m ih =>
    let l : Fin n := ⟨m,hm⟩
    obtain ⟨p,hp⟩ := σ.surjective l
    have ple : p ≤ l := by
      by_contra! gt
      have ep := h p (show l.val + 1 ≤ p.val from gt)
      exact gt.ne (hp.symm.trans ep)
    obtain ⟨u,hu,rest⟩ := bubble l p ple σ hp h
    obtain ⟨v,hv,done'⟩ := ih (by omega) _ rest
    refine ⟨u ++ v,?_,?_⟩
    · intro s hs
      exact (List.mem_append.mp hs).elim (hu s) (hv s)
    · rw [List.prod_append,← mul_assoc]; exact done'

theorem sorting (_hn : 2 ≤ n) : Generates n := by
  apply fromSteps
  apply top_unique
  intro σ _
  obtain ⟨w,hw,e⟩ := sortRow n le_rfl σ (fun i hi => by omega)
  have h : w.prod ∈ closure (steps n) :=
    (closure (steps n)).list_prod_mem fun s hs => subset_closure (hw s hs)
  rw [eq_inv_of_mul_eq_one_left e]
  exact inv_mem h

end Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Induction
