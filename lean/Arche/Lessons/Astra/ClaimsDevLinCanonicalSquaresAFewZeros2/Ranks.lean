import Arche.Lessons.Next.LinCanonical.Square

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Ranks
open Module LinearMap
open Arche.Lessons.Next.LinCanonical.Square

def ranks (a b c j : ℕ) := if j = 0 then 9 else if j = 1 then a else if j = 2 then b else c
def drops (a b c j : ℕ) := ranks a b c (j-1) - ranks a b c j

abbrev E (c : ℕ) := (Fin (9-c) → ℂ) × (Fin c → ℂ)

def Realized (a b c : ℕ) :=
  finrank ℂ (E c) = 9 ∧ ∃ T : End ℂ (E c), rk T = ranks a b c

lemma realize (a b c : ℕ) (h : a ≤ 9) (i : b ≤ a) (j : c ≤ b)
    (u : a-b ≤ 9-a) (v : b-c ≤ a-b) : Realized a b c := by
  let V := Fin (9-c) → ℂ
  let W := Fin c → ℂ
  have dim : finrank ℂ (E c) = 9 := by simp [E, finrank_prod]; omega
  have mono : ∀ k, 1 ≤ k → drops a b c (k+1) ≤ drops a b c k := by
    intro k hk
    unfold drops ranks
    split_ifs <;> omega
  have stop : ∀ k, 3 < k → drops a b c k = 0 := by
    intro k hk
    unfold drops ranks
    split_ifs <;> omega
  have sum : ∑ k ∈ Finset.range 3, drops a b c (k+1) = finrank ℂ V := by
    simp [V,Finset.sum_range_succ,drops,ranks]
    omega
  obtain ⟨N,hn⟩ := exists_falls _ mono 3 stop sum
  let T := N.prodMap (1 : End ℂ W)
  have plus (k : ℕ) : rk T k = rk N k + c := by
    have pow : T ^ k = (N ^ k).prodMap (1 : End ℂ W) := by
      induction k with
      | zero => rw [pow_zero,pow_zero,prodMap_one]
      | succ k ih => rw [pow_succ, ih, show T = _ from rfl, prodMap_mul, one_mul, pow_succ]
    unfold rk
    rw [pow,range_prodMap,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod]
    rw [show range (1 : End ℂ W) = ⊤ from range_id]
    simp [W]
  refine ⟨dim,T,funext fun k => ?_⟩
  induction k with
  | zero => rw [rk_zero,dim]; rfl
  | succ k ih =>
    have e := hn (k+1) (by omega)
    simp only [fall,drops,Nat.add_sub_cancel] at e
    have r := rk_succ_le N k
    have d : ranks a b c (k+1) ≤ ranks a b c k := by
      clear e ih hn r
      rcases k with _|_|_|k
      · exact h
      · exact i
      · exact j
      · rfl
    rw [plus] at ih ⊢
    omega

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def Fits (T : End ℂ V) (a b c : ℕ) :=
  rk T 1 = a ∧ rk T 2 = b ∧ ∀ k ≥ 3, rk T k = c

lemma check (T : End ℂ V) (dim : finrank ℂ V = 9) (a b c : ℕ) (h : Fits T a b c) :
    fall T = drops a b c ∧
    ((∃ S : End ℂ V, T = S ^ 2) ↔
      ((9-a = a-b → Even (9-a)) ∧ (a-b = b-c → Even (a-b)))) := by
  have r : rk T = ranks a b c := by
    ext k
    unfold ranks
    split_ifs with h0 h1 h2
    · rw [h0,rk_zero,dim]
    · rw [h1,h.1]
    · rw [h2,h.2.1]
    · exact h.2.2 k (by omega)
  have e : fall T = drops a b c := by unfold fall drops; rw [r]
  refine ⟨e,?_,?_⟩
  · intro root
    obtain ⟨S,eq⟩ := root
    have cond : CondC T := eq.symm ▸ necessary S
    unfold CondC at cond
    rw [e] at cond
    exact ⟨cond 1 le_rfl,cond 2 (by decide)⟩
  · rintro ⟨ha,hb⟩
    apply complex_root
    intro k hk
    rw [e]
    by_cases h1 : k = 1
    · subst k; exact ha
    by_cases h2 : k = 2
    · subst k; exact hb
    have zero : drops a b c (k+1) = 0 := by
      have k3 : 3 ≤ k := by omega
      simp [drops,ranks, show k ≠ 0 by omega, h1,h2, show k+1 ≠ 2 by omega]
    intro eq
    rw [eq, zero]
    decide

theorem certificate :
    Realized 5 2 0 ∧ Realized 6 3 2 ∧ Realized 7 5 5 ∧ Realized 9 9 9 ∧
    ∀ T : End ℂ V, finrank ℂ V = 9 →
    (Fits T 5 2 0 → fall T = drops 5 2 0 ∧ ∃ S : End ℂ V, T = S ^ 2) ∧
    (Fits T 6 3 2 → fall T = drops 6 3 2 ∧ ¬ ∃ S : End ℂ V, T = S ^ 2) ∧
    (Fits T 7 5 5 → fall T = drops 7 5 5 ∧ ∃ S : End ℂ V, T = S ^ 2) ∧
    (Fits T 9 9 9 → fall T = drops 9 9 9 ∧ IsUnit T ∧ ∃ S : End ℂ V, T = S ^ 2) := by
  refine ⟨by apply realize <;> decide, by apply realize <;> decide,
    by apply realize <;> decide, by apply realize <;> decide, fun T dim => ?_⟩
  refine ⟨fun h => ⟨(check T dim _ _ _ h).1,(check T dim _ _ _ h).2.mpr (by decide)⟩,
    fun h => ⟨(check T dim _ _ _ h).1,mt (check T dim _ _ _ h).2.mp (by decide)⟩,
    fun h => ⟨(check T dim _ _ _ h).1,(check T dim _ _ _ h).2.mpr (by decide)⟩,
    fun h => ⟨(check T dim _ _ _ h).1,?_,(check T dim _ _ _ h).2.mpr (by decide)⟩⟩
  rw [LinearMap.isUnit_iff_range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have e := h.1
  unfold rk at e
  rw [pow_one] at e
  exact e.trans dim.symm

end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Ranks
