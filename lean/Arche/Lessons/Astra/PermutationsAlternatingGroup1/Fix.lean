import Mathlib

namespace Arche.Lessons.Astra.PermutationsAlternatingGroup1.Fix

open Equiv Equiv.Perm
variable {n : ℕ}

def liftPerm (σ : Perm (Fin n)) : Perm (Fin (n+1)) := σ.viaFintypeEmbedding Fin.castSuccEmb

lemma lift_three {σ : Perm (Fin n)} (h : σ.IsThreeCycle) : (liftPerm σ).IsThreeCycle := by
  rw [IsThreeCycle, liftPerm, viaFintypeEmbedding, cycleType_extendDomain]
  exact h

lemma lift_prod (l : List (Perm (Fin n))) :
    (l.map liftPerm).prod = liftPerm l.prod := by
  induction l with
  | nil =>
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftPerm]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih,List.prod_cons]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftPerm,mul_apply]

/-- No inversion ends at the fixed final point. All earlier comparisons are unchanged. -/
lemma lift_sign (σ : Perm (Fin n)) : sign (liftPerm σ) = sign σ := by
  have formula {m : ℕ} (s : Perm (Fin m)) :
      sign s = ∏ j, ∏ i, if i < j then (if s i < s j then (1:ℤˣ) else -1) else 1 := by
    rw [sign_eq_prod_prod_Iio]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp
  rw [formula, formula, Fin.prod_univ_castSucc]
  simp [Fin.prod_univ_castSucc, liftPerm, Fin.castSucc_lt_last,  show ∀ x : Fin n, ¬ Fin.last n < x.castSucc from fun x => (Fin.castSucc_lt_last x).not_gt]

lemma reduce (τ : Perm (Fin (n+1))) (fix : τ (Fin.last n) = Fin.last n) :
    ∃ σ : Perm (Fin n), liftPerm σ = τ := by
  have small (i : Fin n) : (τ i.castSucc).val < n := by
    have h : τ i.castSucc ≠ Fin.last n := by
      rw [← fix]
      exact τ.injective.ne (Fin.castSucc_lt_last i).ne
    exact (show τ i.castSucc < Fin.last n from lt_of_le_of_ne (Fin.le_last _) h)
  let f (i : Fin n) : Fin n := ⟨_,small i⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.castSucc_injective _ (τ.injective (congrArg Fin.castSucc e))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftPerm,fix]
  · rw [liftPerm,viaFintypeEmbedding_castSuccEmb_castSucc]
    rfl


lemma small (hn : n ≤ 2) (σ : Perm (Fin n)) :
    ¬ σ.IsThreeCycle ∧ (σ ∈ alternatingGroup (Fin n) → σ = 1) := by
  have bound := σ.supportFinset.card_le_univ
  rw [Fintype.card_fin] at bound
  constructor
  · intro h
    have := h.card_supportFinset
    omega
  · intro he
    by_contra ne
    have low := two_le_card_supportFinset_of_ne_one ne
    have odd := (card_supportFinset_eq_two.mp
      (show σ.supportFinset.card = 2 by omega)).sign_eq
    rw [mem_alternatingGroup.mp he] at odd
    exact absurd odd (by decide)

lemma decompose (n : ℕ) (σ : Perm (Fin n)) (he : σ ∈ alternatingGroup (Fin n)) :
    ∃ l : List (Perm (Fin n)), l.length ≤ n - 2 ∧ (∀ c ∈ l, c.IsThreeCycle) ∧ l.prod = σ := by
  induction n with
  | zero => exact ⟨[], le_rfl, by simp, ((small (by decide) σ).2 he).symm⟩
  | succ n ih =>
    by_cases h : n+1 ≤ 2
    · exact ⟨[], Nat.zero_le _, by simp, ((small h σ).2 he).symm⟩
    let z := Fin.last n
    obtain ⟨ρ, kind, home⟩ : ∃ ρ : Perm (Fin (n+1)), (ρ = 1 ∨ ρ.IsThreeCycle) ∧ ρ (σ z) = z := by
      by_cases fixed : σ z = z
      · exact ⟨1,.inl rfl,fixed⟩
      obtain ⟨k,_,hk⟩ : ∃ k ∈ (Finset.univ : Finset (Fin (n+1))),
          k ∉ ({σ z,z} : Finset (Fin (n+1))) :=
        Finset.exists_mem_notMem_of_card_lt_card
          (Finset.card_le_two.trans_lt (by simp; omega))
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      exact ⟨swap (σ z) k * swap (σ z) z,
        .inr (isThreeCycle_swap_mul_swap_same (Ne.symm hk.1) fixed hk.2),
        by rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm fixed) (Ne.symm hk.2)]⟩
    have er : ρ ∈ alternatingGroup (Fin (n+1)) :=
      kind.elim (fun eq => eq.symm ▸ (alternatingGroup _).one_mem) IsThreeCycle.mem_alternatingGroup
    obtain ⟨τ,ht⟩ := reduce (ρ * σ) home
    have even : τ ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup, ← lift_sign, ht]
      exact mem_alternatingGroup.mp ((alternatingGroup _).mul_mem er he)
    obtain ⟨l,bound,cycles,prod⟩ := ih τ even
    have eq : (l.map liftPerm).prod = ρ * σ := by rw [lift_prod,prod,ht]
    have lifted : ∀ c ∈ l.map liftPerm, c.IsThreeCycle := by
      intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      exact lift_three (cycles b hb)
    rcases kind with rfl|three
    · exact ⟨_, by rw [List.length_map]; omega, lifted, by simpa using eq⟩
    · refine ⟨ρ⁻¹ :: l.map liftPerm, by simp only [List.length_cons,List.length_map]; omega,
        ?_, by rw [List.prod_cons,eq,inv_mul_cancel_left]⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact three.inv
      · exact lifted c hc

theorem fix_a_point (n : ℕ) :
    Subgroup.closure {σ : Perm (Fin n) | σ.IsThreeCycle} = alternatingGroup (Fin n) ∧
    (∀ σ ∈ alternatingGroup (Fin n), ∃ l : List (Perm (Fin n)),
      l.length ≤ n - 2 ∧ (∀ c ∈ l, c.IsThreeCycle) ∧ l.prod = σ) ∧
    (n ≤ 2 → alternatingGroup (Fin n) = ⊥ ∧ ∀ σ : Perm (Fin n), ¬ σ.IsThreeCycle) := by
  refine ⟨le_antisymm ((Subgroup.closure_le _).mpr fun _ h => IsThreeCycle.mem_alternatingGroup h)
    ?_, decompose n, fun h => ⟨eq_bot_iff.mpr ?_, fun σ => (small h σ).1⟩⟩
  · intro σ he
    obtain ⟨l,_,cycles,rfl⟩ := decompose n σ he
    exact Subgroup.list_prod_mem _ fun c hc => Subgroup.subset_closure (cycles c hc)
  · exact fun σ he => Subgroup.mem_bot.mpr ((small h σ).2 he)

end Arche.Lessons.Astra.PermutationsAlternatingGroup1.Fix
