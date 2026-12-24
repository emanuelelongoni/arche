import Mathlib.Topology.MetricSpace.PiNat
import Arche.Lessons.Recognition.Partition

/-!
# Addresses in a tree of clopen sets

A tree gives a set `A s` to each finite sequence `s`. As in Mathlib's `PiNat.res`, the last member
of the finite sequence is the head of the list, and `res a k` consists of the first `k` members of
`a`. The lemmas are the common part of the last steps of the proofs of
`top.characterisations.cantor`, `top.characterisations.rationals` and
`top.characterisations.irrationals`.
-/

open Set Filter Topology TopologicalSpace PiNat

namespace Arche.Lessons.Recognition.Scheme

open Partition

variable {X β : Type*} [MetricSpace X]

/-- A tree of nonempty clopen sets: the whole space is cut again and again into disjoint parts, and
the diameters tend to `0` along each branch. -/
structure Tree (A : List β → Set X) : Prop where
  root : A [] = univ
  clopen : ∀ s, IsClopen (A s)
  nonempty : ∀ s, (A s).Nonempty
  union : ∀ s, ⋃ b, A (b :: s) = A s
  disjoint : ∀ s, Pairwise fun b c => Disjoint (A (b :: s)) (A (c :: s))
  small : ∀ a : ℕ → β, ∀ ε : ℝ, 0 < ε → ∃ k, Small ε (A (res a k))

variable {A : List β → Set X}

theorem Tree.child_subset (h : Tree A) (b : β) (s : List β) : A (b :: s) ⊆ A s :=
  (subset_iUnion (fun b => A (b :: s)) b).trans (h.union s).subset

theorem Tree.antitone (h : Tree A) (a : ℕ → β) : Antitone fun k => A (res a k) :=
  antitone_nat_of_succ_le fun _ => h.child_subset _ _

/-- For each `k` every point lies in a set of length `k`, and these continue each other. -/
theorem Tree.exists_address (h : Tree A) (x : X) : ∃ a : ℕ → β, ∀ k, x ∈ A (res a k) := by
  have hs : ∀ s : List β, ∃ b, x ∈ A s → x ∈ A (b :: s) := by
    intro s
    by_cases hx : x ∈ A s
    · obtain ⟨b, hb⟩ := mem_iUnion.mp ((h.union s).ge hx)
      exact ⟨b, fun _ => hb⟩
    · obtain ⟨b, -⟩ := mem_iUnion.mp ((h.union s).ge (h.nonempty s).some_mem)
      exact ⟨b, fun h => absurd h hx⟩
  choose g hg using hs
  let L : ℕ → List β := fun k => k.rec [] fun _ s => g s :: s
  have hL : ∀ k, res (fun k => g (L k)) k = L k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [res_succ, ih]
  refine ⟨fun k => g (L k), fun k => ?_⟩
  rw [hL]
  induction k with
  | zero => exact h.root ▸ mem_univ x
  | succ k ih => exact hg _ ih

theorem Tree.length_unique (h : Tree A) {x : X} : ∀ {s t : List β}, s.length = t.length →
    x ∈ A s → x ∈ A t → s = t
  | [], [], _, _, _ => rfl
  | b :: s, c :: t, hl, hs, ht => by
    have := h.length_unique (Nat.succ.inj hl) (h.child_subset _ _ hs) (h.child_subset _ _ ht)
    subst this
    by_cases hbc : b = c
    · rw [hbc]
    · exact (disjoint_left.mp (h.disjoint s hbc) hs ht).elim

/-- The sequence `a(x)` with `x` in all the sets that belong to its beginnings. -/
noncomputable def Tree.address (h : Tree A) (x : X) : ℕ → β := (h.exists_address x).choose

theorem Tree.mem_address (h : Tree A) (x : X) (k : ℕ) : x ∈ A (res (h.address x) k) :=
  (h.exists_address x).choose_spec k

theorem Tree.eq_address (h : Tree A) {x : X} {a : ℕ → β} (ha : ∀ k, x ∈ A (res a k)) :
    h.address x = a :=
  res_injective <| funext fun k =>
    h.length_unique (by simp) (h.mem_address x k) (ha k)

theorem Tree.mem_iff (h : Tree A) (x : X) (a : ℕ → β) (k : ℕ) :
    x ∈ A (res a k) ↔ h.address x ∈ cylinder a k := by
  rw [cylinder_eq_res]
  constructor
  · exact fun hx => h.length_unique (by simp) (h.mem_address x k) hx
  · intro hx
    have : res (h.address x) k = res a k := hx
    exact this ▸ h.mem_address x k

/-- The branch of a sequence contains at most one point. -/
theorem Tree.branch_unique (h : Tree A) {a : ℕ → β} {x y : X} (hx : ∀ k, x ∈ A (res a k))
    (hy : ∀ k, y ∈ A (res a k)) : x = y := by
  by_contra hne
  have hd := dist_pos.mpr hne
  obtain ⟨k, hk⟩ := h.small a _ (half_pos hd)
  linarith [hk x (hx k) y (hy k)]

theorem Tree.address_injective (h : Tree A) : Function.Injective h.address := fun x y hxy =>
  h.branch_unique (h.mem_address x) (hxy ▸ h.mem_address y)

/-- The sets of the branch of `x` get into each neighbourhood of `x`. -/
theorem Tree.branch_inside (h : Tree A) {a : ℕ → β} {x : X} (hx : ∀ k, x ∈ A (res a k)) {O : Set X}
    (hO : O ∈ 𝓝 x) : ∃ k, A (res a k) ⊆ O := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp hO
  obtain ⟨k, hk⟩ := h.small a _ (half_pos hr)
  exact ⟨k, fun y hy => hrO (Metric.mem_ball.mpr
    ((hk y hy x (hx k)).trans_lt (half_lt_self hr)))⟩

/-- The sets `[s]` and the sets of the tree correspond, and both are bases. -/
theorem Tree.isEmbedding_address [TopologicalSpace β] [DiscreteTopology β] (h : Tree A) :
    IsEmbedding h.address := by
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_, h.address_injective⟩
  ext O
  rw [mem_comap]
  constructor
  · intro hO
    obtain ⟨k, hk⟩ := h.branch_inside (h.mem_address x) hO
    exact ⟨cylinder (h.address x) k, (isOpen_cylinder _ _ k).mem_nhds (self_mem_cylinder _ k),
      fun y hy => hk ((h.mem_iff y _ k).mpr hy)⟩
  · rintro ⟨V, hV, hVO⟩
    obtain ⟨-, ⟨b, k, rfl⟩, hb, hbV⟩ :=
      (isTopologicalBasis_cylinders fun _ : ℕ => β).mem_nhds_iff.mp hV
    exact mem_of_superset ((h.clopen _).isOpen.mem_nhds ((h.mem_iff x b k).mpr hb))
      fun y hy => hVO (hbV ((h.mem_iff y b k).mp hy))

end Arche.Lessons.Recognition.Scheme
