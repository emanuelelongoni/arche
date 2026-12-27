import Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Words
import Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Cosets
import Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Exponent
namespace Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Schur
open Words Subgroup

variable (G : Type*) [Group G] [(center G).FiniteIndex]

theorem certificate :
    let n := (center G).index
    Finite (commutator G) ∧
    (∀ g ∈ commutator G, ∃ l : List (commutatorSet G), l.length ≤ n^3 ∧
      (l.map Subtype.val).prod = g) ∧
    Nat.card (commutator G) ≤ n^(2*n^3) ∧
    (∀ g ∈ commutator G, orderOf g ∣ n) := by
  intro n
  let m := Nat.card (commutatorSet G)
  have fm : Finite (commutatorSet G) := (Cosets.bound G).1
  have hm : m ≤ n^2 := (Cosets.bound G).2
  have hn : 0 < n := index_pos
  have len : n*m ≤ n^3 := (Nat.mul_le_mul_left n hm).trans_eq (by ring)
  let eval := fun f : Fin (n*m) → commutatorSet G => value (List.ofFn f)
  have incl : (commutator G : Set G) ⊆ Set.range eval := by
    intro g hg
    obtain ⟨l,hl,le⟩ := shortest (show g ∈ commutator G from hg)
    let e : commutatorSet G := ⟨1,one_mem_commutatorSet G⟩
    let r := l ++ List.replicate (n*m-l.length) e
    have hlen : r.length = n*m := by
      simp only [r,List.length_append,List.length_replicate]
      exact Nat.add_sub_of_le le
    have val : value r = g := by rw [app,copies,hl]; simp [e]
    have existsFn : ∀ k : ℕ, r.length = k → ∃ f : Fin k → commutatorSet G, List.ofFn f = r := by
      rintro _ rfl
      exact ⟨r.get,List.ofFn_get r⟩
    obtain ⟨f,hf⟩ := existsFn _ hlen
    exact ⟨f,by simp only [eval,hf,val]⟩
  have fin : Finite (commutator G) := (Set.finite_range eval).subset incl
  refine ⟨fin,?_,?_,fun _ hg => orderOf_dvd_iff_pow_eq_one.mpr (Exponent.kills hg)⟩
  · intro g hg
    obtain ⟨l,hl,le⟩ := shortest hg
    exact ⟨l,le.trans len,hl⟩
  · calc
      _ ≤ Nat.card (Fin (n*m) → commutatorSet G) :=
        (Set.ncard_le_ncard incl (Set.finite_range eval)).trans (Finite.card_range_le _)
      _ = m^(n*m) := by rw [Nat.card_fun,Nat.card_fin]
      _ ≤ (n^2)^(n*m) := Nat.pow_le_pow_left hm _
      _ ≤ (n^2)^(n^3) := Nat.pow_le_pow_right (by positivity) len
      _ = _ := (pow_mul n 2 (n^3)).symm

end Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Schur
