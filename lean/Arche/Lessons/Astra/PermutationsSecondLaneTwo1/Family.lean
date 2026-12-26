import Mathlib
namespace Arche.Lessons.Astra.PermutationsSecondLaneTwo1.Family

open Finset
variable {α : Type*} [DecidableEq α]

/-- A possibly infinite family of finite sets on an arbitrary ground type. -/
theorem sets_that_meet_in_all_but_one (k : ℕ) (hk : 1 ≤ k)
    (F : Set (Finset α)) (two : F.Nontrivial)
    (size : ∀ A ∈ F, A.card = k)
    (meet : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = k - 1) :
    (∃ K : Finset α, K.card = k-1 ∧ ∀ A ∈ F, K ⊆ A) ∨
    (∃ Q : Finset α, Q.card = k+1 ∧ ∀ A ∈ F, A ⊆ Q) := by
  obtain ⟨A,hA,B,hB,ne⟩ := two
  let K := A ∩ B
  let Q := A ∪ B
  have kK : K.card = k-1 := meet A hA B hB ne
  have kQ : Q.card = k+1 := by
    have e : Q.card + K.card = A.card + B.card := card_union_add_card_inter A B
    rw [kK, size A hA, size B hB] at e
    omega
  have sub : K ⊆ Q := fun _ h => mem_union_left _ (mem_inter.mp h).1
  -- Step 1. Once x is absent, it accounts for the whole loss in each intersection.
  have inside (C : Finset α) (hC : C ∈ F) (miss : ¬ K ⊆ C) :
      ∃ x ∈ K, C = Q.erase x := by
    obtain ⟨x,hx,out⟩ := not_subset.mp miss
    have keep (T : Finset α) (hT : T ∈ F) (xt : x ∈ T) : T.erase x ⊆ C := by
      have diff : C ≠ T := by rintro rfl; contradiction
      have e : C ∩ T = T.erase x := by
        apply eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨yc,yt⟩ := mem_inter.mp hy
          exact mem_erase.mpr ⟨fun yx => out (yx ▸ yc), yt⟩
        · rw [card_erase_of_mem xt, size T hT, meet C hC T hT diff]
      rw [← e]
      exact inter_subset_left
    refine ⟨x,hx,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro y hy
      obtain ⟨yx,yQ⟩ := mem_erase.mp hy
      rcases mem_union.mp yQ with ya | yb
      · exact keep A hA (mem_inter.mp hx).1 (mem_erase.mpr ⟨yx,ya⟩)
      · exact keep B hB (mem_inter.mp hx).2 (mem_erase.mpr ⟨yx,yb⟩)
    · rw [size C hC,card_erase_of_mem (sub hx),kQ]
      omega
  -- Step 2. Leaving Q forces the whole of K and just one more point.
  have outside (D : Finset α) (hD : D ∈ F) (out : ¬ D ⊆ Q) :
      ∃ z ∉ Q, D = insert z K := by
    have kd : K ⊆ D := by
      by_contra miss
      obtain ⟨x,_,e⟩ := inside D hD miss
      exact out (e ▸ erase_subset _ _)
    obtain ⟨z,zd,zq⟩ := not_subset.mp out
    have zk : z ∉ K := fun h => zq (sub h)
    refine ⟨z,zq,Eq.symm (eq_of_subset_of_card_le (insert_subset zd kd) ?_)⟩
    rw [card_insert_of_notMem zk,kK,size D hD]
    omega
  -- Step 3. The two exceptional kinds would meet in only k-2 points.
  by_cases all : ∀ C ∈ F, K ⊆ C
  · exact Or.inl ⟨K,kK,all⟩
  push Not at all
  obtain ⟨C,hC,miss⟩ := all
  obtain ⟨x,hx,h⟩ := inside C hC miss
  refine Or.inr ⟨Q,kQ,fun D hD => ?_⟩
  by_contra out
  obtain ⟨z,hz,e⟩ := outside D hD out
  have diff : C ≠ D := by
    intro eq
    exact out (eq ▸ (show C ⊆ Q by rw [h]; exact erase_subset _ _))
  have small : C ∩ D = K.erase x := by
    rw [h,e]
    ext y
    simp only [mem_inter, mem_erase, mem_insert]
    exact ⟨fun ⟨⟨yx,yq⟩,yk⟩ => ⟨yx,yk.resolve_left fun yz => hz (yz ▸ yq)⟩,
      fun ⟨yx,yk⟩ => ⟨⟨yx,sub yk⟩,Or.inr yk⟩⟩
  have need := meet C hC D hD diff
  rw [small, card_erase_of_mem hx] at need
  have pos := card_pos.mpr (show K.Nonempty from ⟨x,hx⟩)
  omega

/-- For edges, the common part is a vertex or the whole family lies on three vertices. -/
theorem edges (F : Set (Finset α)) (two : F.Nontrivial)
    (size : ∀ A ∈ F, A.card = 2)
    (meet : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1) :
    (∃ x : α, ∀ A ∈ F, x ∈ A) ∨
    (∃ Q : Finset α, Q.card = 3 ∧ ∀ A ∈ F, A ⊆ Q) := by
  rcases sets_that_meet_in_all_but_one 2 (by decide) F two size meet with
    ⟨K,kK,all⟩ | tri
  · obtain ⟨x, rfl⟩ := card_eq_one.mp kK
    exact Or.inl ⟨x,fun A hA => all A hA (mem_singleton_self x)⟩
  · exact Or.inr tri

end Arche.Lessons.Astra.PermutationsSecondLaneTwo1.Family
