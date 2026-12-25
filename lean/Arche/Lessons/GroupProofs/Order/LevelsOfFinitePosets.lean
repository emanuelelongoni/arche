import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Antichain
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Sigma
import Mathlib.Tactic

/-!
# Heights, levels and covers by antichains in finite posets

Certificates for two proofs of the order cluster. A finite chain is given as a `Finset` in which any two
elements are comparable; its length is its number of elements less one, so a chain of length `k` has
`k + 1` elements and is not empty. Antichains are non-empty where they are asserted to exist.
-/

namespace Arche.Lessons.GroupProofs.Order.LevelsOfFinitePosets

variable {P : Type*} [PartialOrder P]

/-- `h` is the greatest length of a finite chain of `P`. -/
def IsHeight (P : Type*) [PartialOrder P] (h : ℕ) : Prop :=
  IsGreatest {k | ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = k + 1} h

/-- `k` is the greatest length of a finite chain whose greatest element is `x`. -/
def IsHeightAt (x : P) (k : ℕ) : Prop :=
  IsGreatest {k | ∃ C : Finset P,
    IsChain (· ≤ ·) (C : Set P) ∧ IsGreatest (C : Set P) x ∧ C.card = k + 1} k

/-- A finite chain can be listed in increasing order. -/
theorem list_chain {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {n : ℕ} (hn : C.card = n) :
    ∃ c : Fin n → P, StrictMono c ∧ ∀ y, y ∈ C ↔ ∃ i, c i = y := by
  classical
  let _ : LinearOrder C :=
    { (inferInstance : PartialOrder C) with
      le_total := fun a b => hC.total a.2 b.2
      toDecidableLE := Classical.decRel _ }
  let e := monoEquivOfFin C (k := n) (by simpa using hn)
  refine ⟨fun i => (e i : P), fun i j hij => e.strictMono hij, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (e i).2

/-- A chain and an antichain have at most one common element, so a cover by antichains has at least as
many members as a chain has elements. -/
theorem card_chain_le_cover {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {m : ℕ}
    (A : Fin m → Set P) (hA : ∀ i, IsAntichain (· ≤ ·) (A i)) (hcover : ⋃ i, A i = Set.univ) :
    C.card ≤ m := by
  have h : ∀ x : P, ∃ i, x ∈ A i := fun x => Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)
  choose f hf using h
  have := Finset.card_le_card_of_injOn (s := C) (t := (Finset.univ : Finset (Fin m))) f
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro x hx y hy hxy
      by_contra hne
      have hy' : y ∈ A (f x) := by rw [show f x = f y from hxy]; exact hf y
      rcases hC.total hx hy with h | h
      · exact hA (f x) (hf x) hy' hne h
      · exact hA (f x) hy' (hf x) (Ne.symm hne) h)
  simpa using this

omit [PartialOrder P] in
theorem exists_greatest [Finite P] (p : Finset P → Prop) (hp : ∃ C, p C ∧ C.card = 1) :
    ∃ k, IsGreatest {k | ∃ C : Finset P, p C ∧ C.card = k + 1} k := by
  have := Fintype.ofFinite P
  have hb : BddAbove {k | ∃ C : Finset P, p C ∧ C.card = k + 1} := by
    refine ⟨Fintype.card P, ?_⟩
    rintro k ⟨C, _, hC⟩
    have := C.card_le_univ
    omega
  obtain ⟨C, hC, h1⟩ := hp
  exact ⟨_, Nat.sSup_mem ⟨0, C, hC, h1⟩ hb, fun _ hk => le_csSup hb hk⟩

theorem exists_height [Finite P] [Nonempty P] : ∃ h, IsHeight P h := by
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  exact exists_greatest _ ⟨{x}, by simp, by simp⟩

theorem exists_heightAt [Finite P] (x : P) : ∃ k, IsHeightAt x k := by
  obtain ⟨k, hk⟩ := exists_greatest
    (fun C : Finset P => IsChain (· ≤ ·) (C : Set P) ∧ IsGreatest (C : Set P) x)
    ⟨{x}, by simp, by simp⟩
  exact ⟨k, by simpa only [IsHeightAt, and_assoc] using hk⟩

/-- Statement 1: a longest chain ending at `x` is extended by `y > x`. -/
theorem heightAt_lt {x y : P} (hxy : x < y) {k l : ℕ} (hk : IsHeightAt x k) (hl : IsHeightAt y l) :
    k < l := by
  classical
  obtain ⟨C, hC, hx, hcard⟩ := hk.1
  have below : ∀ c ∈ C, c < y := fun c hc => (hx.2 hc).trans_lt hxy
  have hy : y ∉ C := fun h => lt_irrefl y (below y h)
  refine hl.2 ⟨insert y C, ?_, ⟨by simp, ?_⟩, by rw [Finset.card_insert_of_notMem hy, hcard]⟩
  · rw [Finset.coe_insert]
    exact hC.insert fun c hc _ => Or.inr (below c hc).le
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact le_rfl
    · exact (below c hc).le

theorem heightAt_le {h : ℕ} (hh : IsHeight P h) {x : P} {k : ℕ} (hk : IsHeightAt x k) : k ≤ h := by
  obtain ⟨C, hC, _, hcard⟩ := hk.1
  exact hh.2 ⟨C, hC, hcard⟩

/-- In a longest chain `c₀ < ⋯ < c_h` the element `c_k` has height `k`: a longer chain ending at `c_k`,
followed by `c_{k+1} < ⋯ < c_h`, would be a chain of length more than `h`. -/
theorem level_nonempty {h : ℕ} (hh : IsHeight P h) (ht : P → ℕ) (hht : ∀ x, IsHeightAt x (ht x))
    {k : ℕ} (hk : k ≤ h) : ∃ x, ht x = k := by
  classical
  obtain ⟨C, hC, hcard⟩ := hh.1
  obtain ⟨c, hc, hmem⟩ := list_chain hC hcard
  let K : Fin (h + 1) := ⟨k, by omega⟩
  refine ⟨c K, le_antisymm ?_ ?_⟩
  · obtain ⟨D, hD, hgr, hDcard⟩ := (hht (c K)).1
    let T : Finset P := (Finset.Ioi K).image c
    have hTcard : T.card = h - k := by
      rw [Finset.card_image_of_injective _ hc.injective, Fin.card_Ioi]
      change h + 1 - 1 - k = h - k
      omega
    have hDT : ∀ d ∈ D, ∀ t ∈ T, d < t := by
      intro d hd t htT
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp htT
      exact (hgr.2 hd).trans_lt (hc (Finset.mem_Ioi.mp hi))
    have hdisj : Disjoint D T :=
      Finset.disjoint_left.mpr fun d hd hdT => lt_irrefl d (hDT d hd d hdT)
    have hchain : IsChain (· ≤ ·) ((D ∪ T : Finset P) : Set P) := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with ha | ha <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hb | hb
      · exact hD ha hb hab
      · exact Or.inl (hDT a ha b hb).le
      · exact Or.inr (hDT b hb a ha).le
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        rcases le_total i j with hij | hij
        · exact Or.inl (hc.monotone hij)
        · exact Or.inr (hc.monotone hij)
    have hle : ht (c K) + 1 + (h - k) - 1 ≤ h :=
      hh.2 ⟨D ∪ T, hchain, by rw [Finset.card_union_of_disjoint hdisj, hDcard, hTcard]; omega⟩
    omega
  · refine (hht (c K)).2 ⟨(Finset.Iic K).image c, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb _
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      rcases le_total i j with hij | hij
      · exact Or.inl (hc.monotone hij)
      · exact Or.inr (hc.monotone hij)
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨K, by simp, rfl⟩)
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      exact hc.monotone (Finset.mem_Iic.mp hi)
    · rw [Finset.card_image_of_injective _ hc.injective, Fin.card_Iic]

/-- `s` chains of `r` elements side by side: the bound `r s` is attained. -/
theorem bound_attained (r s : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Finite Q), Nat.card Q = r * s ∧
      (∀ C : Finset Q, IsChain (· ≤ ·) (C : Set Q) → C.card ≤ r) ∧
      ∀ A : Finset Q, IsAntichain (· ≤ ·) (A : Set Q) → A.card ≤ s := by
  refine ⟨Σ _ : Fin s, Fin r, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · simp [mul_comm]
  · intro C hC
    have := Finset.card_le_card_of_injOn (s := C) (t := (Finset.univ : Finset (Fin r)))
      (fun q => q.2) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        rintro ⟨i, a⟩ hx ⟨j, b⟩ hy hab
        obtain rfl : a = b := hab
        rcases hC.total hx hy with h | h
        · have e : i = j := (Sigma.le_def.mp h).fst
          rw [e]
        · have e : i = j := (Sigma.le_def.mp h).fst.symm
          rw [e])
    simpa using this
  · intro A hA
    have := Finset.card_le_card_of_injOn (s := A) (t := (Finset.univ : Finset (Fin s)))
      (fun q => q.1) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        rintro ⟨i, a⟩ hx ⟨j, b⟩ hy hab
        obtain rfl : i = j := hab
        by_contra hne
        rcases le_total a b with h | h
        · exact hA hx hy hne (Sigma.mk_le_mk_iff.mpr h)
        · exact hA hy hx (Ne.symm hne) (Sigma.mk_le_mk_iff.mpr h))
    simpa using this

/-- `grp.order.height-and-levels.proof-heights-rise-along-the-order`.
A longest chain ending at `x` is extended by any `y > x`, so heights rise along the order and levels are
antichains; the `k`-th element of a longest chain has height `k`; a chain meets an antichain at most
once. The bound `r s` counts the elements level by level. -/
theorem levels_by_heights (P : Type*) [PartialOrder P] [Finite P] :
    (Nonempty P → ∃ h, IsHeight P h) ∧ (∀ x : P, ∃ k, IsHeightAt x k) ∧
    (∀ (h : ℕ) (ht : P → ℕ), IsHeight P h → (∀ x, IsHeightAt x (ht x)) →
      (∀ x y, x < y → ht x < ht y) ∧
      (∀ k ≤ h, {x | ht x = k}.Nonempty ∧ IsAntichain (· ≤ ·) {x | ht x = k}) ∧
      (∀ x, ∃ k ≤ h, x ∈ {x | ht x = k}) ∧
      (∀ k l, k ≠ l → Disjoint {x | ht x = k} {x | ht x = l}) ∧
      (∀ (m : ℕ) (A : Fin m → Set P), (∀ i, IsAntichain (· ≤ ·) (A i)) →
        ⋃ i, A i = Set.univ → h + 1 ≤ m)) ∧
    (∀ r s : ℕ, (∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ r) →
      (∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ s) → Nat.card P ≤ r * s) ∧
    (∀ r s : ℕ, r * s < Nat.card P →
      (∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ r < C.card) ∨
      ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ s < A.card) ∧
    (∀ r s : ℕ, ∃ (Q : Type) (_ : PartialOrder Q) (_ : Finite Q), Nat.card Q = r * s ∧
      (∀ C : Finset Q, IsChain (· ≤ ·) (C : Set Q) → C.card ≤ r) ∧
      ∀ A : Finset Q, IsAntichain (· ≤ ·) (A : Set Q) → A.card ≤ s) := by
  classical
  have anti : ∀ ht : P → ℕ, (∀ x, IsHeightAt x (ht x)) → ∀ k,
      IsAntichain (· ≤ ·) {x | ht x = k} := by
    intro ht hht k x hx y hy hne hle
    have := heightAt_lt (lt_of_le_of_ne hle hne) (hht x) (hht y)
    rw [show ht x = k from hx, show ht y = k from hy] at this
    exact lt_irrefl k this
  have bound : ∀ r s : ℕ, (∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ r) →
      (∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ s) → Nat.card P ≤ r * s := by
    intro r s hr hs
    have := Fintype.ofFinite P
    rcases isEmpty_or_nonempty P with he | hne
    · simp
    obtain ⟨h, hh⟩ := exists_height (P := P)
    choose ht hht using fun x : P => exists_heightAt x
    obtain ⟨C, hC, hcard⟩ := hh.1
    have hhr : h + 1 ≤ r := hcard ▸ hr C hC
    have := Finset.card_le_mul_card_image_of_maps_to (s := (Finset.univ : Finset P))
      (t := Finset.range (h + 1)) (f := ht)
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (heightAt_le hh (hht x)))) s
      (fun k _ => hs _ (by
        intro x hx y hy
        exact anti ht hht k (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2))
    rw [Finset.card_range, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
    exact this.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right s hhr)
  refine ⟨fun _ => exists_height, exists_heightAt, ?_, bound, ?_, bound_attained⟩
  · intro h ht hh hht
    refine ⟨fun x y hxy => heightAt_lt hxy (hht x) (hht y),
      fun k hk => ⟨level_nonempty hh ht hht hk, anti ht hht k⟩,
      fun x => ⟨ht x, heightAt_le hh (hht x), rfl⟩, ?_, ?_⟩
    · intro k l hkl
      exact Set.disjoint_left.mpr fun x hx hy => hkl ((show ht x = k from hx) ▸ hy)
    · intro m A hA hcover
      obtain ⟨C, hC, hcard⟩ := hh.1
      exact hcard ▸ card_chain_le_cover hC A hA hcover
  · intro r s hlt
    by_contra hno
    refine absurd (bound r s (fun C hC => ?_) fun A hA => ?_) (not_le.mpr hlt)
    · exact not_lt.mp fun h => hno (Or.inl ⟨C, hC, h⟩)
    · exact not_lt.mp fun h => hno (Or.inr ⟨A, hA, h⟩)

/-- Peel off the maximal elements: a finite non-empty subset of `P` whose chains have at most `h + 1`
elements is a union of at most `h + 1` antichains. -/
theorem peel (S : Finset P) : ∀ h : ℕ, S.Nonempty →
    (∀ C ⊆ S, IsChain (· ≤ ·) (C : Set P) → C.card ≤ h + 1) →
    ∃ m ≤ h + 1, ∃ A : Fin m → Set P,
      (∀ i, (A i).Nonempty ∧ IsAntichain (· ≤ ·) (A i)) ∧ ⋃ i, A i = (S : Set P) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro h hne hchain
    let M : Finset P := S.filter fun m => ∀ y ∈ S, ¬ m < y
    have hMS : M ⊆ S := Finset.filter_subset _ _
    have above : ∀ x ∈ S, ∃ m ∈ M, x ≤ m := by
      intro x hx
      obtain ⟨m, hxm, hm⟩ := S.exists_le_maximal hx
      exact ⟨m, Finset.mem_filter.mpr ⟨hm.prop, fun y hy => hm.not_gt hy⟩, hxm⟩
    have hMne : M.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨m, hm, _⟩ := above x hx
      exact ⟨m, hm⟩
    have hManti : IsAntichain (· ≤ ·) (M : Set P) := by
      intro a ha b hb hab hle
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2 b (hMS hb) (lt_of_le_of_ne hle hab)
    by_cases hall : M = S
    · refine ⟨1, by omega, fun _ => (M : Set P), fun _ => ⟨hMne, hManti⟩, ?_⟩
      rw [Set.iUnion_const, hall]
    · have hss : S \ M ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he => ?_⟩
        obtain ⟨m, hm⟩ := hMne
        exact (Finset.mem_sdiff.mp (he.symm ▸ hMS hm : m ∈ S \ M)).2 hm
      have hrest : (S \ M).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro he
        exact hall (Finset.Subset.antisymm hMS (Finset.sdiff_eq_empty_iff_subset.mp he))
      have shorter : ∀ C ⊆ S \ M, C.Nonempty → IsChain (· ≤ ·) (C : Set P) → C.card + 1 ≤ h + 1 := by
        intro C hCS hCne hC
        obtain ⟨c, hc⟩ := C.exists_maximal hCne
        have hgr : ∀ d ∈ C, d ≤ c := by
          intro d hd
          rcases hC.total hd hc.prop with hle | hle
          · exact hle
          · exact hc.le_of_ge hd hle
        obtain ⟨hcS, hcM⟩ := Finset.mem_sdiff.mp (hCS hc.prop)
        obtain ⟨y, hy, hcy⟩ : ∃ y ∈ S, c < y := by
          by_contra hno
          exact hcM (Finset.mem_filter.mpr ⟨hcS, fun y hy hlt => hno ⟨y, hy, hlt⟩⟩)
        obtain ⟨m, hm, hym⟩ := above y hy
        have hlt : ∀ d ∈ C, d < m := fun d hd => (hgr d hd).trans_lt (hcy.trans_le hym)
        have hmC : m ∉ C := fun h' => lt_irrefl m (hlt m h')
        rw [← Finset.card_insert_of_notMem hmC]
        refine hchain _ (Finset.insert_subset (hMS hm) (hCS.trans Finset.sdiff_subset)) ?_
        rw [Finset.coe_insert]
        exact hC.insert fun d hd _ => Or.inr (hlt d hd).le
      obtain ⟨z, hz⟩ := hrest
      have hpos := shorter {z} (Finset.singleton_subset_iff.mpr hz) ⟨z, by simp⟩ (by simp)
      rw [Finset.card_singleton] at hpos
      obtain ⟨m, hm, A, hA, hU⟩ := ih (S \ M) hss (h - 1) ⟨z, hz⟩ (by
        intro C hCS hC
        rcases C.eq_empty_or_nonempty with rfl | hCne
        · simp
        · have := shorter C hCS hCne hC
          omega)
      refine ⟨m + 1, by omega, Fin.cons (M : Set P) A, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => exact ⟨hMne, hManti⟩
        | succ i => exact hA i
      · ext x
        rw [Set.mem_iUnion, Fin.exists_fin_succ]
        have hx : (∃ i, x ∈ A i) ↔ x ∈ S \ M := by
          rw [← Set.mem_iUnion, hU, Finset.mem_coe]
        simp only [Fin.cons_zero, Fin.cons_succ, hx, Finset.mem_coe, Finset.mem_sdiff]
        constructor
        · rintro (h' | h')
          · exact hMS h'
          · exact h'.1
        · intro hxS
          by_cases hxM : x ∈ M
          · exact Or.inl hxM
          · exact Or.inr ⟨hxS, hxM⟩

/-- `grp.order.height-and-levels.proof-peel-off-the-maximal-elements`.
Induction on the size: the maximal elements form an antichain, and a chain avoiding them can be extended
by one of them, so what is left has smaller height. The lower bound is that a longest chain meets each
antichain at most once. -/
theorem least_antichain_cover (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    (∃ h, IsHeight P h) ∧ ∀ h, IsHeight P h →
      IsLeast {m : ℕ | ∃ A : Fin m → Set P,
        (∀ i, (A i).Nonempty ∧ IsAntichain (· ≤ ·) (A i)) ∧ ⋃ i, A i = Set.univ} (h + 1) := by
  refine ⟨exists_height, fun h hh => ?_⟩
  have := Fintype.ofFinite P
  obtain ⟨L, hL, hcard⟩ := hh.1
  have lower : ∀ (m : ℕ) (A : Fin m → Set P),
      (∀ i, (A i).Nonempty ∧ IsAntichain (· ≤ ·) (A i)) → ⋃ i, A i = Set.univ → h + 1 ≤ m :=
    fun m A hA hU => hcard ▸ card_chain_le_cover hL A (fun i => (hA i).2) hU
  obtain ⟨m, hm, A, hA, hU⟩ := peel (Finset.univ : Finset P) h Finset.univ_nonempty (by
    intro C _ hC
    by_contra hlt
    have := hh.2 ⟨C, hC, (by omega : C.card = (C.card - 1) + 1)⟩
    omega)
  rw [Finset.coe_univ] at hU
  obtain rfl : m = h + 1 := le_antisymm hm (lower m A hA hU)
  exact ⟨⟨A, hA, hU⟩, fun m' ⟨A', hA', hU'⟩ => lower m' A' hA' hU'⟩

end Arche.Lessons.GroupProofs.Order.LevelsOfFinitePosets
