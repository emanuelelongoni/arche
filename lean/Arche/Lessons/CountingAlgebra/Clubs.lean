import Mathlib

open Matrix Finset Module
namespace Arche.Lessons.CountingAlgebra.Clubs

private abbrev K := ZMod 2
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

private def v (A : Finset V) (x : V) : K := if x ∈ A then 1 else 0

private lemma common (A B : Finset V) : v A ⬝ᵥ v B = ((A ∩ B).card : K) := by
  have he : A ∩ B = univ.filter (fun x => x ∈ A ∧ x ∈ B) := by ext; simp
  rw [he, ← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ A <;> simp [v,h]

/-- comb.algebraic.oddtown.proof — dot a dependence with each club. -/
theorem oddtown (A : I → Finset V) (ho : ∀ i, Odd (A i).card)
    (he : ∀ i j, i ≠ j → Even (A i ∩ A j).card) : Fintype.card I ≤ Fintype.card V := by
  classical
  have li : LinearIndependent K (fun i => v (A i)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    have h := congrArg (fun w => w ⬝ᵥ v (A j)) hc
    simp only [sum_dotProduct, smul_dotProduct, common, zero_dotProduct] at h
    rw [sum_eq_single j] at h
    · simpa [(ho j).natCast_zmod_two] using h
    · intro i _ hi
      simp [(he i j hi).natCast_zmod_two]
    · simp
  simpa using li.fintype_card_le_finrank

omit [DecidableEq V] in
private lemma extend (S : Set (V → K)) (w : V → K)
    (h : ∀ x ∈ S, x ⬝ᵥ w = 0) : ∀ x ∈ Submodule.span K S, x ⬝ᵥ w = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ a b => simp [add_dotProduct,a,b]
  | smul a x _ b => simp [smul_dotProduct,b]

/-- comb.algebraic.eventown.proof — extend twice and count in the orthogonal space. -/
theorem eventown (A : I → Finset V) (hd : Function.Injective A)
    (he : ∀ i j, Even (A i ∩ A j).card) :
    Fintype.card I ≤ 2 ^ (Fintype.card V / 2) := by
  classical
  let S := Set.range fun i => v (A i)
  let W := Submodule.span K S
  let B : LinearMap.BilinForm K (V → K) := dotProductBilin K K
  have sub : W ≤ B.orthogonal W := by
    intro w hw x hx
    apply extend S w _ x hx
    rintro _ ⟨i,rfl⟩
    rw [dotProduct_comm]
    apply extend S _ _ w hw
    rintro _ ⟨j,rfl⟩
    rw [common]
    exact (he j i).natCast_zmod_two
  have nd : B.Nondegenerate := by
    constructor
    · exact fun x h => dotProduct_eq_zero x h
    · exact fun x h => dotProduct_eq_zero x fun y => (dotProduct_comm x y).trans (h y)
  have dim := Submodule.finrank_mono sub
  rw [LinearMap.BilinForm.finrank_orthogonal nd, finrank_pi] at dim
  let f : I → W := fun i => ⟨v (A i), Submodule.subset_span (Set.mem_range_self i)⟩
  have inj : Function.Injective f := by
    intro i j h
    apply hd
    ext x
    have e : v (A i) x = v (A j) x := congrFun (congrArg Subtype.val h) x
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [v,hi,hj] at e ⊢
  have bound := Fintype.card_le_of_injective f inj
  rw [Module.card_eq_pow_finrank (K := K) (V := ↥W), ZMod.card] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega))

private def club {k : ℕ} (s : Finset (Fin k)) := s ×ˢ (univ : Finset Bool)

/-- comb.algebraic.false-even.witness — every union of couples, including the empty one. -/
theorem couples (k : ℕ) :
    Fintype.card (Fin k × Bool) = 2*k ∧ Fintype.card (Finset (Fin k)) = 2^k ∧
    Function.Injective (@club k) ∧ (∀ s t : Finset (Fin k), Even (club s ∩ club t).card) ∧
    2^k = (2 : ℕ)^((2*k)/2) ∧ (2:ℕ)^3 > 2*3 ∧
    (4 ≤ k → k^2 ≤ 2^k) := by
  refine ⟨by simp [mul_comm], by simp, ?_, ?_, by simp, by decide, ?_⟩
  · intro s t h
    ext i
    simpa [club] using (show (i,true) ∈ club s ↔ (i,true) ∈ club t by rw [h])
  · intro s t
    have h : club s ∩ club t = club (s ∩ t) := by ext; simp [club]
    rw [h]
    simp [club]
  · intro hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith

private def join (s : Finset V) := insertNone s

/-- x.comb.algebraic.mixed-clubs.solution — adjoin one universal member and exhibit the triangle. -/
theorem mixed (A : I → Finset V) (he : ∀ i, Even (A i).card)
    (ho : ∀ i j, i ≠ j → Odd (A i ∩ A j).card) :
    Fintype.card I ≤ Fintype.card V + 1 ∧
    ∃ C : Fin 3 → Finset (Fin 3), (∀ i, (C i).card = 2) ∧
      ∀ i j, i ≠ j → (C i ∩ C j).card = 1 := by
  constructor
  · rw [← Fintype.card_option]
    apply oddtown (fun i => join (A i))
    · intro i
      simp [join, he i]
    · intro i j h
      have e : join (A i) ∩ join (A j) = join (A i ∩ A j) := by
        ext x
        cases x <;> simp [join]
      rw [e]
      simp [join, ho i j h]
  exact ⟨fun i => univ.erase i, by decide, by decide⟩

end Arche.Lessons.CountingAlgebra.Clubs
