import Arche.Lessons.First.W9Series.BellTriangle

set_option autoImplicit false

namespace Arche.Developments.NamesChange.Claim2

open Finset Arche.Lessons.First.W9Series
open Bell (B addBlock addBlock_bijective parts_addBlock card_insert_partitions)
open BellTriangle (IsTable formula formula_zero formula_isTable determined)

/-!
Certificate for the claim `m2` of `dev.comb.genfun.labelled.names-change`, stated in the opening and
in the problem "The triangle and the restaurant".

A partition of a finite set `N` is a `Finpartition N`: a set `P.parts` of non-empty disjoint blocks
with the union `N`. `B n` is the number of partitions of the set of the first `n` numbers.
-/

/-- The number of partitions depends only on the number of elements, for sets in any universe. -/
lemma card_partitions {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (N : Finset α), #N = n → Nat.card (Finpartition N) = B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    rcases n with _ | n
    · obtain rfl := card_eq_zero.mp hN
      rw [Bell.B_zero]
      exact Nat.card_unique (α := Finpartition (⊥ : Finset α))
    · obtain ⟨a, s, ha, rfl, hs⟩ := card_eq_succ.mp hN
      rw [card_insert_partitions ha fun K hK =>
        ih _ (Nat.lt_succ_of_le (hs ▸ card_le_card hK)) K rfl, hs, Bell.recursion]

/-- The partitions of the new guest `g`, the friends `F` and the strangers `T`, in which no block
contains `g` and a stranger. -/
abbrev Allowed {α : Type*} [DecidableEq α] (g : α) (F T : Finset α) : Type _ :=
  {P : Finpartition (insert g (F ∪ T)) // ∀ b ∈ P.parts, g ∈ b → ∀ x ∈ T, x ∉ b}

section Count

variable {α : Type*} [DecidableEq α] {g : α} {F T : Finset α}

/-- After the block of `g` is added, the partition is allowed exactly if all strangers are among the
elements `K` outside this block. -/
lemma allowed_iff (hg : g ∉ F ∪ T) (p : Σ K : {K // K ∈ (F ∪ T).powerset}, Finpartition K.1) :
    (∀ b ∈ (addBlock hg p).parts, g ∈ b → ∀ x ∈ T, x ∉ b) ↔ T ⊆ p.1.1 := by
  rw [parts_addBlock]
  constructor
  · intro h x hx
    by_contra hK
    exact h _ (mem_insert_self _ _) (mem_insert_self _ _) x hx
      (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_right _ hx, hK⟩))
  · intro h b hb hgb x hx hxb
    rcases mem_insert.mp hb with rfl | hb
    · rcases mem_insert.mp hxb with rfl | hxb
      · exact hg (mem_union_right _ hx)
      · exact (mem_sdiff.mp hxb).2 (h hx)
    · exact hg (mem_powerset.mp p.1.2 (p.2.le hb hgb))

/-- The same partition, of a set that is written in another way. -/
lemma copy_heq {K L : Finset α} (h : K = L) (P : Finpartition K) : HEq (P.copy h) P := by
  subst h
  rfl

/-- The elements outside the block of `g` are the strangers and any set of friends. -/
lemma card_allowed (hg : g ∉ F ∪ T) (hd : Disjoint F T) :
    Nat.card (Allowed g F T) = ∑ j ∈ range (#F + 1), (#F).choose j * B (#T + j) := by
  classical
  let e : Allowed g F T ≃ Σ J : {J // J ∈ F.powerset}, Finpartition (J.1 ∪ T) :=
    ((Equiv.ofBijective _ (addBlock_bijective hg)).subtypeEquiv fun p =>
      (allowed_iff hg p).symm).symm.trans
    { toFun := fun p => ⟨⟨p.1.1.1 \ T, mem_powerset.mpr fun x hx => by
          obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
          exact (mem_union.mp (mem_powerset.mp p.1.1.2 h1)).resolve_right h2⟩,
          p.1.2.copy (sdiff_union_of_subset p.2).symm⟩
      invFun := fun q => ⟨⟨⟨q.1.1 ∪ T, mem_powerset.mpr
          (union_subset_union_left (mem_powerset.mp q.1.2))⟩, q.2⟩, subset_union_right⟩
      left_inv := by
        rintro ⟨⟨⟨K, hK⟩, P⟩, h⟩
        have e : K \ T ∪ T = K := sdiff_union_of_subset h
        exact Subtype.ext (Sigma.ext (Subtype.ext e) (copy_heq e.symm P))
      right_inv := by
        rintro ⟨⟨J, hJ⟩, P⟩
        have e : (J ∪ T) \ T = J := union_sdiff_cancel_right
          (disjoint_of_subset_left (mem_powerset.mp hJ) hd)
        exact Sigma.ext (Subtype.ext e) (copy_heq (congrArg (· ∪ T) e.symm) P) }
  rw [Nat.card_congr e, Nat.card_sigma,
    sum_coe_sort F.powerset fun J => Nat.card (Finpartition (J ∪ T))]
  rw [sum_congr rfl fun J hJ => by
    rw [card_partitions _ _ rfl, card_union_of_disjoint
      (disjoint_of_subset_left (mem_powerset.mp hJ) hd), add_comm],
    sum_powerset_apply_card (fun j => B (#T + j))]
  rfl

end Count

/-- The claim `m2`. -/
theorem certificate (t : ℕ → ℕ → ℕ) (h0 : t 0 0 = 1) (h1 : ∀ n, t (n + 1) 0 = t n n)
    (h2 : ∀ n k, k < n → t n (k + 1) = t n k + t (n - 1) k) :
    -- the numbers in front count the partitions of a set with `n` elements
    (∀ {α : Type*} [DecidableEq α] (N : Finset α), t #N 0 = Nat.card (Finpartition N)) ∧
    -- the first values
    (t 0 0 = 1 ∧ t 1 0 = 1 ∧ t 2 0 = 2 ∧ t 3 0 = 5 ∧ t 4 0 = 15 ∧ t 5 0 = 52) ∧
    -- the new guest `g`, the friends `F` and the strangers `T`
    (∀ {α : Type*} [DecidableEq α] (n k : ℕ) (g : α) (F T : Finset α), k ≤ n →
      g ∉ F → g ∉ T → Disjoint F T → #F = k → #T = n - k →
      #(insert g (F ∪ T)) = n + 1 ∧
      t n k = Nat.card {P : Finpartition (insert g (F ∪ T)) //
        ¬ ∃ b ∈ P.parts, g ∈ b ∧ ∃ x ∈ T, x ∈ b}) := by
  have ht : IsTable t := ⟨h0, h1, fun n k h => h2 (n + 1) k (Nat.lt_succ_of_le h)⟩
  have hB (n : ℕ) : t n 0 = B n :=
    (determined ht formula_isTable n 0 n.zero_le).trans (formula_zero n)
  obtain ⟨v0, v1, v2, v3, v4, v5, -⟩ := Bell.values
  refine ⟨fun N => (hB _).trans (card_partitions _ N rfl).symm,
    by simp only [hB]; exact ⟨v0, v1, v2, v3, v4, v5⟩, ?_⟩
  intro α _ n k g F T hk hF hT hd cF cT
  have hg : g ∉ F ∪ T := by simp [hF, hT]
  refine ⟨by rw [card_insert_of_notMem hg, card_union_of_disjoint hd]; omega, ?_⟩
  rw [determined ht formula_isTable n k hk, formula, ← cT, ← cF, ← card_allowed hg hd]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
    simp only [not_exists, not_and])

end Arche.Developments.NamesChange.Claim2
