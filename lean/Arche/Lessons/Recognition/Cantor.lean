import Mathlib.Topology.Instances.CantorSet
import Arche.Lessons.Recognition.Scheme

/-!
# How to recognise the Cantor space

The three steps of `top.characterisations.cantor.proof`. A node of the tree remembers the present
round, the pieces of this round that it still contains, and how many digits separate it from them.
-/

open Set Filter Topology TopologicalSpace PiNat

namespace Arche.Lessons.Recognition.Cantor

open Partition Scheme

universe u

/-! ### Step 1 -/

section Halving

variable {X : Type*} [MetricSpace X]

theorem exists_ne_of_open (hi : ∀ x : X, ¬ IsOpen {x}) {C : Set X} (hC : IsOpen C) {x : X}
    (hx : x ∈ C) : ∃ y ∈ C, y ≠ x := by
  by_contra hn
  push Not at hn
  exact hi x ((eq_singleton_iff_unique_mem.mpr ⟨hx, hn⟩) ▸ hC)

/-- A nonempty clopen set is split into two, by the first claim with a smaller bound. -/
theorem split [SeparableSpace X] (h0 : ZeroDim X) (hi : ∀ x : X, ¬ IsOpen {x}) {D : Set X}
    (hD : IsClopen D) (hne : D.Nonempty) :
    ∃ E F, IsClopen E ∧ IsClopen F ∧ E.Nonempty ∧ F.Nonempty ∧ Disjoint E F ∧ E ∪ F = D := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hyx⟩ := exists_ne_of_open hi hD.isOpen hx
  have hd := dist_pos.mpr hyx
  have key : ∀ {ι : Type} (W : ι → Set X), Pieces D (dist y x / 2) W →
      ∃ E F, IsClopen E ∧ IsClopen F ∧ E.Nonempty ∧ F.Nonempty ∧ Disjoint E F ∧ E ∪ F = D := by
    intro ι W hW
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hW.union.ge hx)
    have hsub : W i ⊆ D := (subset_iUnion W i).trans hW.union.subset
    refine ⟨W i, D \ W i, hW.clopen i, hD.diff (hW.clopen i), ⟨x, hxi⟩, ⟨y, hy, fun hyi => ?_⟩,
      disjoint_sdiff_right, union_sdiff_cancel hsub⟩
    linarith [hW.small i y hyi x hxi]
  rcases exists_pieces h0 hD ⟨x, hx⟩ (half_pos hd) with ⟨n, W, hW⟩ | ⟨W, hW⟩
  · exact key W hW
  · exact key W hW

/-- The number of the sets can be increased by one. -/
theorem one_more [SeparableSpace X] (h0 : ZeroDim X) (hi : ∀ x : X, ¬ IsOpen {x}) {C : Set X}
    {ε : ℝ} {m : ℕ} {W : Fin (m + 1) → Set X} (hW : Pieces C ε W) :
    ∃ V : Fin (m + 1 + 1) → Set X, Pieces C ε V := by
  obtain ⟨E, F, hE, hF, hE0, hF0, hEF, hu⟩ := split h0 hi (hW.clopen 0) (hW.nonempty 0)
  have hEW : E ⊆ W 0 := hu ▸ subset_union_left
  have hFW : F ⊆ W 0 := hu ▸ subset_union_right
  have h0s : ∀ i : Fin m, Disjoint (W 0) (W i.succ) := fun i =>
    hW.disjoint (Fin.succ_ne_zero i).symm
  refine ⟨Fin.cons E (Fin.cons F fun i => W i.succ), ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases hE (Fin.cases hF fun i => hW.clopen _)
  · exact Fin.cases hE0 (Fin.cases hF0 fun i => hW.nonempty _)
  · exact Fin.cases (fun x hx y hy => hW.small 0 x (hEW hx) y (hEW hy))
      (Fin.cases (fun x hx y hy => hW.small 0 x (hFW hx) y (hFW hy)) fun i => hW.small _)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · refine Fin.cases (fun _ => hEF) (fun j _ => ?_) j
      exact (h0s j).mono_left hEW
    · refine Fin.cases (fun _ => hEF.symm) (fun i _ => ?_) i
      exact ((h0s i).mono_left hEW).symm
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (h rfl).elim
      · exact fun _ => (h0s j).mono_left hFW
      · exact fun _ => ((h0s i).mono_left hFW).symm
      · exact fun h => hW.disjoint fun h' => h (by rw [h'])
  · rw [← hW.union]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, ← hu, mem_union,
      or_assoc]

theorem power_of_two [CompactSpace X] [SeparableSpace X] (h0 : ZeroDim X)
    (hi : ∀ x : X, ¬ IsOpen {x}) {C : Set X} (hC : IsClopen C) (hne : C.Nonempty) {ε : ℝ}
    (hε : 0 < ε) : ∃ n, 1 ≤ n ∧ ∃ W : (Fin n → Bool) → Set X, Pieces C ε W := by
  have hm : ∃ m, ∃ W : Fin (m + 1) → Set X, Pieces C ε W := by
    rcases exists_pieces h0 hC hne hε with ⟨m, W, hW⟩ | ⟨W, hW⟩
    · cases m with
      | zero =>
        obtain ⟨x, hx⟩ := hne
        obtain ⟨i, -⟩ := mem_iUnion.mp (hW.union.ge hx)
        exact i.elim0
      | succ m => exact ⟨m, W, hW⟩
    · exact (not_finite_iff_infinite.mpr inferInstance (hW.finite hC.isClosed.isCompact)).elim
  obtain ⟨m, hm⟩ := hm
  have more : ∀ k, ∃ W : Fin (m + k + 1) → Set X, Pieces C ε W := by
    intro k
    induction k with
    | zero => exact hm
    | succ k ih => exact let ⟨_, hW⟩ := ih; one_more h0 hi hW
  have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  obtain ⟨W, hW⟩ := more (2 ^ (m + 1) - (m + 1))
  have hc : m + (2 ^ (m + 1) - (m + 1)) + 1 = Fintype.card (Fin (m + 1) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  exact ⟨m + 1, by omega, _, hW.reindex ((Fintype.equivFin _).trans (finCongr hc.symm))⟩

end Halving

/-! ### Step 2 -/

section TheTree

variable {X : Type*} [MetricSpace X]

/-- A set of the tree in the round `j + 1`: it is cut into pieces `F t` of diameter at most
`1 / (j + 1)`, which are named by the sequences `t` of the missing length `r`. -/
structure Node (X : Type*) [MetricSpace X] where
  C : Set X
  j : ℕ
  r : ℕ
  F : (Fin r → Bool) → Set X
  pieces : Pieces C (1 / ((j : ℝ) + 1)) F

theorem Node.clopen (N : Node X) : IsClopen N.C :=
  N.pieces.union ▸ isClopen_iUnion_of_finite N.pieces.clopen

theorem Node.nonempty (N : Node X) : N.C.Nonempty :=
  let ⟨x, hx⟩ := N.pieces.nonempty fun _ => false
  ⟨x, N.pieces.union ▸ mem_iUnion.mpr ⟨_, hx⟩⟩

/-- Within a round: `C_{sb}` is the union of the pieces whose name begins with `b`. -/
theorem descend {C : Set X} {j r : ℕ} {F : (Fin (r + 1) → Bool) → Set X}
    (h : Pieces C (1 / ((j : ℝ) + 1)) F) :
    ∃ M : Bool → Node X, ⋃ b, (M b).C = C ∧ (Pairwise fun b c => Disjoint (M b).C (M c).C) ∧
      ∀ b, (M b).j = j ∧ (M b).r = r := by
  refine ⟨fun b => ⟨⋃ t : Fin r → Bool, F (Fin.cons b t), j, r, fun t => F (Fin.cons b t),
    fun t => h.clopen _, fun t => h.nonempty _, fun t => h.small _,
    fun t t' ht => h.disjoint fun h' => ht (Fin.cons_right_injective (α := fun _ => Bool) b h'),
    rfl⟩, ?_, ?_, fun b => ⟨rfl, rfl⟩⟩
  · refine Eq.trans ?_ h.union
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨b, t, hx⟩ => ⟨_, hx⟩, fun ⟨t, hx⟩ => ⟨t 0, Fin.tail t, by
      rwa [Fin.cons_self_tail]⟩⟩
  · intro b c hbc
    refine disjoint_iUnion_left.mpr fun t => disjoint_iUnion_right.mpr fun t' =>
      h.disjoint fun h' => hbc ?_
    simpa using congrFun h' 0

theorem children [CompactSpace X] [SeparableSpace X] (h0 : ZeroDim X)
    (hi : ∀ x : X, ¬ IsOpen {x}) (N : Node X) :
    ∃ M : Bool → Node X, ⋃ b, (M b).C = N.C ∧ (Pairwise fun b c => Disjoint (M b).C (M c).C) ∧
      ∀ b, (N.r = 0 → (M b).j = N.j + 1) ∧ (N.r ≠ 0 → (M b).j = N.j ∧ (M b).r + 1 = N.r) := by
  obtain ⟨C, j, r, F, h⟩ := N
  cases r with
  | zero =>
    -- a new round
    obtain ⟨n, hn, W, hW⟩ := power_of_two h0 hi (Node.clopen ⟨C, j, 0, F, h⟩)
      (Node.nonempty ⟨C, j, 0, F, h⟩) (ε := 1 / (((j + 1 : ℕ) : ℝ) + 1)) (by positivity)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨M, h1, h2, h3⟩ := descend hW
    exact ⟨M, h1, h2, fun b => ⟨fun _ => (h3 b).1, fun h => (h rfl).elim⟩⟩
  | succ r =>
    obtain ⟨M, h1, h2, h3⟩ := descend h
    exact ⟨M, h1, h2, fun b => ⟨fun h => absurd h (Nat.succ_ne_zero r),
      fun _ => ⟨(h3 b).1, congrArg (· + 1) (h3 b).2⟩⟩⟩

/-- At the end of a round a set is one of the pieces of this round. -/
theorem Node.small (N : Node X) (hr : N.r = 0) : Small (1 / ((N.j : ℝ) + 1)) N.C := by
  obtain ⟨C, j, r, F, h⟩ := N
  obtain rfl : r = 0 := hr
  have : C = F default := by
    rw [← h.union]
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨t, ht⟩ => Subsingleton.elim t default ▸ ht, fun h => ⟨_, h⟩⟩
  exact this ▸ h.small default

theorem exists_tree [CompactSpace X] [SeparableSpace X] [Nonempty X] (h0 : ZeroDim X)
    (hi : ∀ x : X, ¬ IsOpen {x}) : ∃ A : List Bool → Set X, Tree A := by
  obtain ⟨n, -, W, hW⟩ := power_of_two h0 hi isClopen_univ univ_nonempty
    (ε := 1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)
  choose M hMu hMd hM using children h0 hi
  let node : List Bool → Node X := fun s => s.rec ⟨univ, 0, n, W, hW⟩ fun b _ N => M N b
  have hnode : ∀ b s, node (b :: s) = M (node s) b := fun _ _ => rfl
  refine ⟨fun s => (node s).C, rfl, fun s => (node s).clopen, fun s => (node s).nonempty,
    fun s => hMu (node s), fun s => hMd (node s), fun a ε hε => ?_⟩
  -- every round ends
  have finish : ∀ r k, (node (res a k)).r = r →
      ∃ l, (node (res a l)).r = 0 ∧ (node (res a l)).j = (node (res a k)).j := by
    intro r
    induction r with
    | zero => exact fun k hk => ⟨k, hk, rfl⟩
    | succ r ih =>
      intro k hk
      have h := (hM (node (res a k)) (a k)).2 (by omega)
      rw [← hnode, ← res_succ] at h
      obtain ⟨l, h1, h2⟩ := ih (k + 1) (by have := h.2; rw [hk] at this; exact Nat.succ.inj this)
      exact ⟨l, h1, h2.trans h.1⟩
  have rounds : ∀ J, ∃ l, (node (res a l)).r = 0 ∧ (node (res a l)).j = J := by
    intro J
    induction J with
    | zero => exact finish _ 0 rfl
    | succ J ih =>
      obtain ⟨l, h1, h2⟩ := ih
      have h := (hM (node (res a l)) (a l)).1 h1
      rw [← hnode, ← res_succ] at h
      obtain ⟨m, h3, h4⟩ := finish _ (l + 1) rfl
      exact ⟨m, h3, by rw [h4, h, h2]⟩
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
  obtain ⟨l, h1, h2⟩ := rounds J
  refine ⟨l, fun x hx y hy => ((node (res a l)).small h1 x hx y hy).trans ?_⟩
  rw [h2]
  exact hJ.le

end TheTree

/-! ### Step 3 -/

theorem homeomorph_of_tree {X : Type*} [MetricSpace X] [CompactSpace X] {A : List Bool → Set X}
    (h : Tree A) : Nonempty (X ≃ₜ (ℕ → Bool)) := by
  have hex : ∀ a : ℕ → Bool, (⋂ k, A (res a k)).Nonempty := fun a =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun k => h.antitone a k.le_succ) (fun k => h.nonempty _)
      (h.clopen _).isClosed.isCompact fun k => (h.clopen _).isClosed
  choose f hf using hex
  have hf' : ∀ a k, f a ∈ A (res a k) := fun a => mem_iInter.mp (hf a)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      exact (h.eq_address (hf' a)).symm.trans (h.eq_address (hab ▸ hf' b))
    · exact fun x => ⟨h.address x, h.branch_unique (hf' _) (h.mem_address x)⟩
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun a O hO => ?_
    obtain ⟨k, hk⟩ := h.branch_inside (hf' a) hO
    refine mem_map.mpr <| mem_of_superset ((isOpen_cylinder _ a k).mem_nhds (self_mem_cylinder a k))
      fun b hb => hk ?_
    rw [cylinder_eq_res] at hb
    have hb' : res b k = res a k := hb
    exact hb' ▸ hf' b k
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont).symm⟩

theorem brouwer (X : Type*) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] [Nonempty X] (hi : ∀ x : X, ¬ IsOpen {x}) :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  let := metrizableSpaceMetric X
  obtain ⟨h0, _⟩ := compact_zeroDim X
  obtain ⟨A, hA⟩ := exists_tree h0 hi
  exact homeomorph_of_tree hA

/-! ### The Cantor space and the two examples -/

/-- A sequence can be changed in one late place. -/
theorem sequences_not_isolated {β : Type*} [TopologicalSpace β] [DiscreteTopology β] [Nontrivial β]
    (x : ℕ → β) : ¬ IsOpen {x} := by
  intro h
  obtain ⟨-, ⟨y, k, rfl⟩, hx, hsub⟩ :=
    (isTopologicalBasis_cylinders fun _ : ℕ => β).exists_subset_of_mem_open (mem_singleton x) h
  obtain ⟨b, hb⟩ := exists_ne (x k)
  have hmem : Function.update x k b ∈ cylinder y k := by
    rw [← mem_cylinder_iff_eq.mp hx]
    exact update_mem_cylinder x k b
  have := congrFun (hsub hmem : Function.update x k b = x) k
  exact hb (by simpa using this)

/-- The numbers `∑ 2 aₙ / 3ⁿ` with `aₙ ∈ {0, 1}`; the sum begins with `n = 0`, so the exponent is
`n + 1`. -/
def ternary : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ n, a n = 0 ∨ a n = 1) ∧ x = ∑' n, 2 * (a n : ℝ) / 3 ^ (n + 1)}

def digit (b : Bool) : Fin 3 := if b then 2 else 0

theorem ternary_homeomorph : Nonempty (ternary ≃ₜ (ℕ → Bool)) := by
  let φ : (ℕ → Bool) → ℝ := fun a => Real.ofDigits fun n => digit (a n)
  have hc : Continuous φ := Real.continuous_ofDigits.comp
    (continuous_pi fun n => (continuous_of_discreteTopology (f := digit)).comp (continuous_apply n))
  have hi : Function.Injective φ := by
    intro a b hab
    have h1 : ∀ c : Bool, digit c ≠ 1 := by decide
    have h2 : Function.Injective digit := by decide
    have := ofDigits_zero_two_sequence_unique (fun n => h1 (a n)) (fun n => h1 (b n)) hab
    exact funext fun n => h2 (congrFun this n)
  have hr : range φ = ternary := by
    have hφ : ∀ a : ℕ → Bool, φ a = ∑' n, 2 * ((a n).toNat : ℝ) / 3 ^ (n + 1) := by
      intro a
      refine tsum_congr fun n => ?_
      cases h : a n <;> simp [Real.ofDigitsTerm, digit, h, div_eq_mul_inv]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun n => (a n).toNat, fun n => by cases a n <;> simp, hφ a⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun n => decide (a n = 1), ?_⟩
      rw [hφ]
      refine tsum_congr fun n => ?_
      rcases ha n with h | h <;> simp [h]
  exact hr ▸ ⟨((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph).symm⟩

/-- top.characterisations.cantor.proof -/
theorem cantor :
    (∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
      [TotallyDisconnectedSpace X] [Nonempty X], (∀ x : X, ¬ IsOpen {x}) →
        Nonempty (X ≃ₜ (ℕ → Bool))) ∧
    (Nonempty (ℕ → Bool) ∧ CompactSpace (ℕ → Bool) ∧ MetrizableSpace (ℕ → Bool) ∧
      TotallyDisconnectedSpace (ℕ → Bool) ∧ ∀ x : ℕ → Bool, ¬ IsOpen {x}) ∧
    Nonempty ((ℕ → Fin 3) ≃ₜ (ℕ → Bool)) ∧ Nonempty (ternary ≃ₜ (ℕ → Bool)) :=
  ⟨fun X => brouwer X, ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    sequences_not_isolated⟩, brouwer _ sequences_not_isolated, ternary_homeomorph⟩

end Arche.Lessons.Recognition.Cantor
