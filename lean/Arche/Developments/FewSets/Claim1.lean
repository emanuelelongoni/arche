import Arche.Lessons.First.W4Topology.Progressions

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.FewSets

/-!
Certificate for the claim `m1` of `dev.top.nearness.base-criterion.a-few-sets`, stated in the opening
and in the section "Open sets made of progressions".

`P a d` is the set of all `a + k * d` with `k` an integer; `progs` is the family of all `P a d` with
`d ≥ 1`. Both are defined in the certificate of `top.nearness.eg-progressions`.
-/

open Arche.Lessons.First.W4Topology.Bases
open Arche.Lessons.First.W4Topology.Progressions

/-- The sequence `s` converges to `x`: every open set that contains `x` contains all terms from some
place on. -/
def Converges {X : Type*} (T : TopologicalSpace X) (s : ℕ → X) (x : X) : Prop :=
  ∀ U, IsOpen[T] U → x ∈ U → ∃ N, ∀ n ≥ N, s n ∈ U

/-- The topology of the progressions: `U` is open if with each of its elements `a` it contains `P a d`
for some `d ≥ 1`. The three fields prove that this is a topology. -/
@[instance_reducible]
def progTop : TopologicalSpace ℤ where
  IsOpen U := ∀ a ∈ U, ∃ d : ℤ, 1 ≤ d ∧ P a d ⊆ U
  isOpen_univ _ _ := ⟨1, le_rfl, subset_univ _⟩
  isOpen_inter U V hU hV a ha := by
    obtain ⟨m, hm, h⟩ := hU a ha.1
    obtain ⟨n, hn, k⟩ := hV a ha.2
    exact ⟨m * n, one_le_mul_of_one_le_of_one_le hm hn,
      (P_mul_subset a m n).trans (inter_subset_inter h k)⟩
  isOpen_sUnion S hS := by
    rintro a ⟨U, hU, ha⟩
    obtain ⟨d, hd, h⟩ := hS U hU a ha
    exact ⟨d, hd, h.trans (subset_sUnion_of_mem hU)⟩

theorem open_P (a : ℤ) {d : ℤ} (hd : 1 ≤ d) : IsOpen[progTop] (P a d) := fun _ hx =>
  ⟨d, hd, (P_eq hx).symm.subset⟩

/-- The progressions are a base of this topology. -/
theorem progTop_isBase : IsBase progTop progs := by
  refine ⟨?_, fun U hU x hx => ?_⟩
  · rintro _ ⟨a, d, hd, rfl⟩
    exact open_P a hd
  · obtain ⟨d, hd, h⟩ := hU x hx
    exact ⟨P x d, ⟨x, d, hd, rfl⟩, self_mem x d, h⟩

namespace Claim1

/-- The claim `m1`. -/
theorem certificate :
    -- the progressions
    (∀ a d x : ℤ, x ∈ P a d ↔ ∃ k : ℤ, x = a + k * d) ∧
    -- for `n ≥ d ≥ 1` the number `n!` is a multiple of `d`
    (∀ d n : ℕ, 1 ≤ d → d ≤ n → d ∣ n.factorial) ∧
    P 1 2 ∩ P 1 3 = P 1 6 ∧ P 0 2 ∩ P 1 4 = ∅ ∧
    -- the open sets of the text are the open sets of a topology
    (∀ U : Set ℤ, IsOpen[progTop] U ↔ ∀ a ∈ U, ∃ d : ℤ, 1 ≤ d ∧ P a d ⊆ U) ∧
    (∀ (a m n : ℤ) (U V : Set ℤ), P a m ⊆ U → P a n ⊆ V → P a (m * n) ⊆ U ∩ V) ∧
    -- `1!, 2!, 3!, …` converges to `0` and to no other integer
    ∀ x : ℤ, Converges progTop (fun n => ((n + 1).factorial : ℤ)) x ↔ x = 0 := by
  refine ⟨fun _ _ _ => Iff.rfl, fun d n hd h => Nat.dvd_factorial hd h, ?_, ?_, fun _ => Iff.rfl,
    fun a m n U V h k => (P_mul_subset a m n).trans (inter_subset_inter h k), fun x => ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_P]
    omega
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    simp only [mem_inter_iff, mem_P] at hx
    omega
  · rw [← (progressions.2 progTop progTop_isBase).2.2.1 x]
    constructor
    · intro h U hU hx
      obtain ⟨N, hN⟩ := h U hU hx
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hN m (by omega)
    · intro h U hU hx
      obtain ⟨N, hN⟩ := h U hU hx
      exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩

end Claim1

end Arche.Developments.FewSets
