import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.SixteenMatrices.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.rank.normal.sixteen-matrices`: the problem "The same
question for sets".
-/

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Two maps are of the same kind if bijections of the source and of the target carry one to the
other. -/
def SameKind {X Y : Type*} (f g : X → Y) : Prop :=
  ∃ (p : X ≃ X) (q : Y ≃ Y), g = q ∘ f ∘ p

/-- Being of the same kind is an equivalence relation. -/
def kinds (X Y : Type*) : Setoid (X → Y) where
  r := SameKind
  iseqv :=
    { refl := fun f => ⟨.refl X, .refl Y, rfl⟩
      symm := by
        rintro f _ ⟨p, q, rfl⟩
        exact ⟨p.symm, q.symm, by funext x; simp⟩
      trans := by
        rintro f _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
        exact ⟨p'.trans p, q.trans q', by funext x; simp⟩ }

/-- The number of elements that `f` sends to `y`. -/
def over (f : X → Y) (y : Y) : ℕ := (Finset.univ.filter fun x => f x = y).card

/-- The list of the numbers of elements over the points of `Y`, without regard to order. -/
def numbers (f : X → Y) : Multiset ℕ := Finset.univ.val.map (over f)

omit [DecidableEq Y] in
/-- If two families of numbers agree up to order, a bijection of the places carries one to the
other. -/
theorem exists_equiv (c d : Y → ℕ)
    (h : (Finset.univ.val.map c : Multiset ℕ) = Finset.univ.val.map d) :
    ∃ q : Y ≃ Y, ∀ y, d (q y) = c y := by
  have hn : ∀ n, Fintype.card {y // c y = n} = Fintype.card {y // d y = n} := by
    intro n
    have := congrArg (Multiset.count n) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter, eq_comm] using this
  let e : ∀ n, {y // c y = n} ≃ {y // d y = n} := fun n => Fintype.equivOfCardEq (hn n)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv d)), fun y => ?_⟩
  exact (e (c y) ⟨y, rfl⟩).2

/-- Two maps are of the same kind exactly if their lists agree up to order. -/
theorem sameKind_iff (f g : X → Y) : SameKind f g ↔ numbers f = numbers g := by
  constructor
  · rintro ⟨p, q, rfl⟩
    have h : ∀ y, over (q ∘ f ∘ p) (q y) = over f y := by
      intro y
      refine Finset.card_equiv p fun x => ?_
      simp
    have h' : over f = over (q ∘ f ∘ p) ∘ q := funext fun y => (h y).symm
    have hq : (Finset.univ.val.map q : Multiset Y) = Finset.univ.val := by
      simp
    rw [numbers, numbers, h', ← Multiset.map_map, hq]
  · intro h
    obtain ⟨q, hq⟩ := exists_equiv (over f) (over g) h
    have hc : ∀ y, Fintype.card {x // q.symm (g x) = y} = Fintype.card {x // f x = y} := by
      intro y
      rw [Fintype.card_subtype, Fintype.card_subtype]
      refine Eq.trans ?_ (hq y)
      simp [over, Equiv.symm_apply_eq]
    let e : ∀ y, {x // q.symm (g x) = y} ≃ {x // f x = y} := fun y => Fintype.equivOfCardEq (hc y)
    let p : X ≃ X := (Equiv.sigmaFiberEquiv fun x => q.symm (g x)).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f))
    have hp : ∀ x, f (p x) = q.symm (g x) := fun x => (e (q.symm (g x)) ⟨x, rfl⟩).2
    exact ⟨p, q, by funext x; simp [hp]⟩

/-- The numbers in the list add up to the number of elements of `X`. -/
theorem sum_numbers (f : X → Y) : (numbers f).sum = Fintype.card X :=
  (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _).symm

/-- Every list of `|Y|` numbers with the sum `|X|` is the list of a map. -/
theorem exists_numbers (s : Multiset ℕ) (hc : s.card = Fintype.card Y)
    (hs : s.sum = Fintype.card X) : ∃ f : X → Y, numbers f = s := by
  obtain ⟨c, rfl⟩ : ∃ c : Y → ℕ, (Finset.univ.val.map c : Multiset ℕ) = s := by
    induction s using Quotient.inductionOn with
    | h l =>
      have hl : Fintype.card Y = l.length := by simpa using hc.symm
      let e : Y ≃ Fin l.length := Fintype.equivFinOfCardEq hl
      refine ⟨fun y => l.get (e y), ?_⟩
      have he : (Finset.univ.val.map e : Multiset _) = Finset.univ.val := by
        simp
      change Multiset.map (l.get ∘ e) _ = _
      rw [← Multiset.map_map, he]
      simp [Fin.univ_def]
  have hX : Fintype.card X = Fintype.card (Σ y, Fin (c y)) := by
    rw [← hs, Fintype.card_sigma]; simp
  let e : X ≃ Σ y, Fin (c y) := Fintype.equivOfCardEq hX
  refine ⟨fun x => (e x).1, ?_⟩
  have h : over (fun x => (e x).1) = c := by
    funext y
    rw [over, ← Fintype.card_subtype,
      Fintype.card_congr ((e.subtypeEquiv fun x => Iff.rfl).trans (Equiv.sigmaSubtype y)),
      Fintype.card_fin]
  rw [numbers, h]

/-- If `X` and `Y` both have `n` elements, there are as many kinds of maps as partitions of `n`. -/
theorem card_kinds (n : ℕ) (hX : Fintype.card X = n) (hY : Fintype.card Y = n) :
    Nat.card (Quotient (kinds X Y)) = Fintype.card (Nat.Partition n) := by
  rw [← Nat.card_eq_fintype_card]
  have hz : ∀ s : Multiset ℕ,
      s = s.filter (· ≠ 0) + Multiset.replicate (s.card - (s.filter (· ≠ 0)).card) 0 := by
    intro s
    have h := Multiset.filter_add_not (fun k : ℕ => k ≠ 0) s
    have h0 : s.filter (fun k => ¬ k ≠ 0) = Multiset.replicate
        (s.card - (s.filter (· ≠ 0)).card) 0 := by
      rw [Multiset.eq_replicate]
      refine ⟨?_, fun k hk => not_not.1 (Multiset.mem_filter.1 hk).2⟩
      have := congrArg Multiset.card h
      rw [Multiset.card_add] at this
      omega
    rw [← h0, h]
  have hcard : ∀ f : X → Y, (numbers f).card = n := fun f => by simp [numbers, hY]
  let F : Quotient (kinds X Y) → Nat.Partition n :=
    Quotient.lift (fun f => Nat.Partition.ofSums n (numbers f) ((sum_numbers f).trans hX))
      fun f g h => Nat.Partition.ext (by simp [(sameKind_iff f g).1 h])
  refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with | h f => ?_
    induction b using Quotient.inductionOn with | h g => ?_
    intro h
    have hp : (numbers f).filter (· ≠ 0) = (numbers g).filter (· ≠ 0) :=
      congrArg Nat.Partition.parts h
    refine Quotient.sound ((sameKind_iff f g).2 ?_)
    rw [hz (numbers f), hz (numbers g), hp, hcard, hcard]
  · intro P
    have hle : P.parts.card ≤ n := by
      have := Multiset.card_nsmul_le_sum (s := P.parts) (a := 1) fun x hx => P.parts_pos hx
      simpa [P.parts_sum] using this
    obtain ⟨f, hf⟩ := exists_numbers (X := X) (Y := Y)
      (P.parts + Multiset.replicate (n - P.parts.card) 0)
      (by simp [hY, hle]) (by simp [P.parts_sum, hX])
    refine ⟨Quotient.mk _ f, Nat.Partition.ext ?_⟩
    change (numbers f).filter (· ≠ 0) = P.parts
    rw [hf, Multiset.filter_add, Multiset.filter_eq_self.2 fun x hx => (P.parts_pos hx).ne',
      Multiset.filter_eq_nil.2, add_zero]
    intro x hx
    simp [Multiset.eq_of_mem_replicate hx]

end

/-- If a list without repetitions holds partitions of `n` only, and every descending list of positive
numbers with the sum `n` stands in it, then its length is the number of partitions of `n`. -/
theorem card_partition (n : ℕ) (l : List (Multiset ℕ)) (hl : l.Nodup)
    (valid : ∀ m ∈ l, (∀ x ∈ m, 0 < x) ∧ m.sum = n)
    (search : ∀ t : List ℕ, t.Pairwise (· ≥ ·) → (∀ x ∈ t, 0 < x) → t.sum = n →
      (t : Multiset ℕ) ∈ l) : Fintype.card (Nat.Partition n) = l.length := by
  have inj : Function.Injective (Nat.Partition.parts (n := n)) := fun _ _ => Nat.Partition.ext
  have complete : (Finset.univ : Finset (Nat.Partition n)).image Nat.Partition.parts =
      l.toFinset := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨q, rfl⟩
      have e : (q.parts.sort (· ≥ ·) : Multiset ℕ) = q.parts := Multiset.sort_eq _ _
      rw [← e]
      refine search _ (Multiset.pairwise_sort _ _)
        (fun x hx => q.parts_pos ((Multiset.mem_sort _).mp hx)) ?_
      rw [← Multiset.sum_coe, e, q.parts_sum]
    · intro h
      exact ⟨⟨m, fun {i} hi => (valid m h).1 i hi, (valid m h).2⟩, rfl⟩
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ inj, complete,
    List.toFinset_card_of_nodup hl]

/-- The five partitions of 4 that the page lists are all. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  refine card_partition 4 [{4}, {3, 1}, {2, 2}, {2, 1, 1}, {1, 1, 1, 1}] (by decide +kernel)
    (by decide) fun t ord pos sum => ?_
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;>
    simp only [List.pairwise_cons, List.mem_cons, List.sum_cons, List.sum_nil, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at ord pos sum
  · omega
  · obtain rfl : a = 4 := by omega
    decide
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
    all_goals decide
  · obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 := by omega
    decide
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    decide
  · omega

/-- The seven partitions of 5 that the page lists are all. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  refine card_partition 5 [{5}, {4, 1}, {3, 2}, {3, 1, 1}, {2, 2, 1}, {2, 1, 1, 1},
    {1, 1, 1, 1, 1}] (by decide +kernel) (by decide) fun t ord pos sum => ?_
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.pairwise_cons, List.mem_cons, List.sum_cons, List.sum_nil, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at ord pos sum
  · omega
  · obtain rfl : a = 5 := by omega
    decide
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 4 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by omega
    all_goals decide
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
      (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1) := by omega
    all_goals decide
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    decide
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
    decide
  · omega

/-- The claim `m6`. -/
theorem certificate :
    -- the same kind exactly if the numbers over the points of `Y` agree up to order
    (∀ (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq Y] (f g : X → Y),
      (∃ (p : X ≃ X) (q : Y ≃ Y), g = q ∘ f ∘ p) ↔
        (Finset.univ.val.map fun y => (Finset.univ.filter fun x => f x = y).card : Multiset ℕ) =
          Finset.univ.val.map fun y => (Finset.univ.filter fun x => g x = y).card) ∧
    -- the numbers of kinds
    (∀ (X Y : Type*) [Fintype X] [Fintype Y], Fintype.card X = 4 → Fintype.card Y = 4 →
      Nat.card (Quotient (kinds X Y)) = 5) ∧
    (∀ (X Y : Type*) [Fintype X] [Fintype Y], Fintype.card X = 5 → Fintype.card Y = 5 →
      Nat.card (Quotient (kinds X Y)) = 7) ∧
    -- the numbers of partitions
    (Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7) ∧
    -- the solutions of `T v = y` are a shifted copy of the kernel
    (∀ (K V Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (T : V →ₗ[K] Y) (y : Y) (v₀ : V), T v₀ = y → ∀ v, T v = y ↔ v - v₀ ∈ LinearMap.ker T) := by
  refine ⟨fun X Y _ _ _ f g => sameKind_iff f g, fun X Y _ _ hX hY => ?_, fun X Y _ _ hX hY => ?_,
    ⟨card_partition_four, card_partition_five⟩, ?_⟩
  · classical exact (card_kinds 4 hX hY).trans card_partition_four
  · classical exact (card_kinds 5 hX hY).trans card_partition_five
  · rintro K V Y _ _ _ _ _ T _ v₀ rfl v
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

end Arche.Developments.SixteenMatrices.Claim6
