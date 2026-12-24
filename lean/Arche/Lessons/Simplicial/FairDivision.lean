import Mathlib
import Arche.Lessons.Simplicial.SpernerDoors
import Arche.Lessons.Simplicial.SpernerChains
import Arche.Lessons.Simplicial.Brouwer

noncomputable section
namespace Arche.Lessons.Simplicial.FairDivision
open SpernerChains SpernerDoors Brouwer Filter Topology Classical
variable {n : ℕ}
abbrev Person (n : ℕ) := Fin (n+1)

-- The fallback is only for vertices outside the triangulation.
def owner (x : V (Person n)) : Person n := ⟨x.2 % (n+1), Nat.mod_lt _ (by omega)⟩

lemma owners {r : ℕ} {p : Bool × List (V (Person n))} (h : Room (r+1) p) :
    ∀ j : Person n, ∃ x ∈ p.2, owner x = j := by
  unfold Room at h
  rw [rooms] at h
  obtain ⟨q,hq,t,ht,e⟩ := bind_mem h
  have rank := (flag rfl ht).1
  rw [length_room hq,List.length_map,base,Finset.length_toList,Finset.card_univ,
    Fintype.card_fin] at rank
  intro j
  have hj : j.val ∈ p.2.map Prod.snd := by
    rw [e,rank,List.mem_reverse,List.mem_range]
    exact j.isLt
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hj
  exact ⟨x,hx,Fin.ext (by simp [owner,he,Nat.mod_eq_of_lt j.isLt])⟩

variable (best : Person n → Person n → Δ (Person n) → Prop)
    (someBest : ∀ j x, ∃ i, best j i x)
    (positive : ∀ j i x, best j i x → 0 < x.val i)
include someBest positive in
lemma assigned (r : ℕ) :
    ∃ p, Room (r+1) p ∧ ∃ x : Person n → V (Person n), (∀ j, x j ∈ p.2) ∧
      ∃ π : Equiv.Perm (Person n), ∀ j, best j (π j) (x j).1 := by
  choose lab hl using fun x : V (Person n) => someBest (owner x) x.1
  obtain ⟨p,hp,perm⟩ := rainbow (r+1) lab (fun x => positive _ _ _ (hl x))
  choose x hx ho using owners hp
  have nd := perm.symm.nodup (show (base (Person n)).Nodup from Finset.nodup_toList _)
  have inj : Function.Injective (lab ∘ x) := by
    intro i j h
    have e := List.inj_on_of_nodup_map nd (hx i) (hx j) h
    exact (ho i).symm.trans ((congrArg owner e).trans (ho j))
  let π := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  refine ⟨p,hp,x,hx,π,fun j => ?_⟩
  have h := hl (x j)
  rw [ho] at h
  exact h

include someBest positive in
/-- top.simplicial.fair-division.proof, closed preferences on interval lengths. -/
theorem fair (closed : ∀ j i (x : ℕ → Δ (Person n)) z,
    (∀ k, best j i (x k)) → Tendsto x atTop (𝓝 z) → best j i z) :
    ∃ z, ∃ π : Equiv.Perm (Person n), ∀ j, best j (π j) z := by
  choose p hp x hx π good using assigned best someBest positive
  obtain ⟨σ,inf⟩ := Finite.exists_infinite_fiber π
  have hi : (Set.ofPred (fun k => π k = σ)).Infinite := by
    exact Set.infinite_coe_iff.mp inf
  let φ := Nat.nth fun k => π k = σ
  have constant (k) : π (φ k) = σ := Nat.nth_mem_of_infinite hi k
  obtain ⟨z,ψ,_,lim⟩ := converge 1 p hp x hx φ (Nat.nth_strictMono hi)
  refine ⟨z,σ,fun j => closed j (σ j) _ z ?_ (lim j)⟩
  intro k
  have h := good (φ (ψ k)) j
  rw [constant] at h
  exact h


end Arche.Lessons.Simplicial.FairDivision
