import Arche.Lessons.Ramsey.Schur

namespace Arche.Lessons.Astra.ClaimsRamsey1.Clubs
open Finset Ramsey

theorem products (c : ℕ) (hc : 1 ≤ c) (f : ℕ → Fin c) :
    ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ f x = f y ∧ f x = f (x*y) := by
  obtain ⟨_,h⟩ := Schur.schur c hc
  obtain ⟨u,v,_,hu,_,hv,_,_,_,rfl,h₁,h₂⟩ := h (fun i => f (2^i))
  refine ⟨2^u,2^v,?_,?_,h₁,by rwa [← pow_add]⟩
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hu
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv

def club (n i j : ℕ) := univ.filter (fun x : Fin n => i ≤ x.val ∧ x.val < j)

lemma pair (i j : ℕ) (lt : i < j) :
    ({i,j} : Finset ℕ).min' (by simp) = i ∧
    ({i,j} : Finset ℕ).max' (by simp) = j := by
  simp [min_eq_left lt.le,max_eq_right lt.le]

theorem clubs : ∃ N : ℕ, ∀ n ≥ N, ∀ f : Finset (Fin n) → Fin 7,
    ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ f A = f B ∧ f A = f (A ∪ B) := by
  obtain ⟨N,hN⟩ := Hypergraph.finitePart (C := Fin 7) (r := 2) (m := 3)
    (by decide) (by decide)
  refine ⟨N,fun n hn f => ?_⟩
  let g (s : Finset ℕ) := if h : s.Nonempty then f (club n (s.min' h) (s.max' h)) else 0
  obtain ⟨Y,sub,card,d,mono⟩ := hN g
  let t := Y.orderEmbOfFin card
  have mem (i : Fin 3) : t i ∈ Y := Y.orderEmbOfFin_mem card i
  have same (i j : Fin 3) (lt : i < j) : f (club n (t i) (t j)) = d := by
    have l := t.strictMono lt
    have H : g {t i,t j} = d := mono _ (by simp [Set.insert_subset_iff,mem]) (by simp [l.ne])
    unfold g at H
    rw [dite_eq_left (by simp), (pair _ _ l).1,(pair _ _ l).2] at H
    exact H
  have ij : t 0 < t 1 := t.strictMono (by decide)
  have jk : t 1 < t 2 := t.strictMono (by decide)
  have bound : t 2 < N := mem_range.mp (sub (mem 2))
  refine ⟨club n (t 0) (t 1),club n (t 1) (t 2),
    ⟨⟨t 0,by omega⟩,by simp [club,ij]⟩,⟨⟨t 1,by omega⟩,by simp [club,jk]⟩,?_,
    (same 0 1 (by decide)).trans (same 1 2 (by decide)).symm,?_⟩
  · rw [disjoint_left]
    simp only [club,mem_filter,mem_univ,true_and]
    intros; omega
  · have u : club n (t 0) (t 1) ∪ club n (t 1) (t 2) = club n (t 0) (t 2) := by
      ext x
      simp only [club,mem_union,mem_filter,mem_univ,true_and]
      omega
    rw [u,same 0 1 (by decide),same 0 2 (by decide)]
end Arche.Lessons.Astra.ClaimsRamsey1.Clubs
