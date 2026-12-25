import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# Counting: the number of elements, and the rules of sum, part, fibre and product

A count of `X` up to `n` is a bijection from `{1, …, n}` to `X`. Everything is proved from this
definition. Mathlib's cardinalities are not used, except to evaluate a finite sum of equal numbers.
-/

namespace Arche.Lessons.First.W9Counting.Number

open Function

/-- The first numbers `{1, …, n}`; empty for `n = 0`. -/
abbrev Seg (n : ℕ) : Type := {i : ℕ // 1 ≤ i ∧ i ≤ n}

/-- `X` has a count up to `n`: a bijection from `{1, …, n}` to `X`. -/
def HasCount (X : Type*) (n : ℕ) : Prop := ∃ c : Seg n → X, Bijective c

/-! ### The number does not depend on the way of counting -/

/-- `comb.tally.well-defined.proof`, step 1: exchange `f m` and `n`, then remove the last element
on both sides. -/
theorem le_of_injective : ∀ {n m : ℕ} (f : Seg m → Seg n), Injective f → m ≤ n := by
  intro n
  induction n with
  | zero =>
    intro m f _
    by_contra h
    have := (f ⟨1, le_rfl, by omega⟩).2
    omega
  | succ n ih =>
    intro m f hf
    rcases m with _ | m
    · omega
    let last : Seg (m + 1) := ⟨m + 1, by omega, le_rfl⟩
    let top : Seg (n + 1) := ⟨n + 1, by omega, le_rfl⟩
    -- the exchange of `f m` and `n`
    let t : Equiv.Perm (Seg (n + 1)) := Equiv.swap (f last) top
    let g : Seg (m + 1) → Seg (n + 1) := t ∘ f
    have hg : Injective g := t.injective.comp hf
    have hlast : g last = top := Equiv.swap_apply_left _ _
    -- the other numbers go to numbers that are not `n`
    have hne : ∀ i : Seg m, (g ⟨i.1, i.2.1, by have := i.2.2; omega⟩).1 ≠ n + 1 := by
      intro i hi
      have h : g ⟨i.1, i.2.1, by have := i.2.2; omega⟩ = g last := by
        rw [hlast]; exact Subtype.ext hi
      have h' : i.1 = m + 1 := congrArg Subtype.val (hg h)
      have := i.2.2
      omega
    let g' : Seg m → Seg n := fun i =>
      ⟨(g ⟨i.1, i.2.1, by have := i.2.2; omega⟩).1, (g _).2.1, by
        have h1 := hne i
        have h2 := (g ⟨i.1, i.2.1, by have := i.2.2; omega⟩).2.2
        omega⟩
    have hg' : Injective g' := by
      intro i j hij
      have h : g ⟨i.1, i.2.1, by have := i.2.2; omega⟩ =
          g ⟨j.1, j.2.1, by have := j.2.2; omega⟩ := by
        have h0 : (g' i).1 = (g' j).1 := congrArg Subtype.val hij
        exact Subtype.ext h0
      have h' : i.1 = j.1 := Subtype.mk.inj (hg h)
      exact Subtype.ext h'
    have := ih g' hg'
    omega

/-- `comb.tally.well-defined.proof`, step 2: the least preimages give an injective map in the other
direction. -/
theorem ge_of_surjective {m n : ℕ} (f : Seg m → Seg n) (hf : Surjective f) : n ≤ m := by
  classical
  have ex : ∀ y : Seg n, ∃ x : ℕ, ∃ hx : 1 ≤ x ∧ x ≤ m, f ⟨x, hx⟩ = y := fun y => by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨x.1, x.2, hx⟩
  let h : Seg n → Seg m := fun y => ⟨Nat.find (ex y), (Nat.find_spec (ex y)).1⟩
  have hfh : ∀ y, f (h y) = y := fun y => (Nat.find_spec (ex y)).2
  have hh : Injective h := fun y z hyz => by rw [← hfh y, ← hfh z, hyz]
  exact le_of_injective h hh

/-- `comb.tally.well-defined.proof`, step 3: two counts of one set end at the same number. -/
theorem count_unique {X : Type*} {m n : ℕ} (hm : HasCount X m) (hn : HasCount X n) : m = n := by
  obtain ⟨c, hc⟩ := hm
  obtain ⟨d, hd⟩ := hn
  let e := Equiv.ofBijective d hd
  have hb : Bijective (e.symm ∘ c) := e.symm.bijective.comp hc
  exact le_antisymm (le_of_injective _ hb.1) (ge_of_surjective _ hb.2)

/-- Certifies `comb.tally.well-defined.proof`: parts (a), (b) and (c). -/
theorem well_defined :
    (∀ m n : ℕ, (∃ f : Seg m → Seg n, Injective f) → m ≤ n) ∧
    (∀ m n : ℕ, (∃ f : Seg m → Seg n, Surjective f) → m ≥ n) ∧
    (∀ (X : Type*) (m n : ℕ), HasCount X m → HasCount X n → m = n) :=
  ⟨fun _ _ ⟨f, hf⟩ => le_of_injective f hf, fun _ _ ⟨f, hf⟩ => ge_of_surjective f hf,
    fun _ _ _ => count_unique⟩

/-! ### The claims made in the definition `comb.tally.number` -/

/-- Only the empty set has a count up to `0`, and it has one. -/
theorem hasCount_zero_iff {X : Type*} : HasCount X 0 ↔ IsEmpty X := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨i, -⟩ := hc.2 x
    have := i.2
    omega
  · intro h
    refine ⟨fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega), fun x => h.elim x⟩

/-- If `c` is a count of `X` and `f : X → Y` a bijection, then `f ∘ c` is a count of `Y`. -/
theorem HasCount.map {X Y : Type*} {n : ℕ} (h : HasCount X n) (f : X → Y) (hf : Bijective f) :
    HasCount Y n := by
  obtain ⟨c, hc⟩ := h
  exact ⟨f ∘ c, hf.comp hc⟩

/-- `comb.tally.number`: two finite sets have the same number of elements exactly if there is a
bijection between them. -/
theorem same_number_iff {X Y : Type*} {m n : ℕ} (hX : HasCount X m) (hY : HasCount Y n) :
    m = n ↔ ∃ f : X → Y, Bijective f := by
  constructor
  · rintro rfl
    obtain ⟨c, hc⟩ := hX
    obtain ⟨d, hd⟩ := hY
    exact ⟨d ∘ (Equiv.ofBijective c hc).symm, hd.comp (Equiv.bijective _)⟩
  · rintro ⟨f, hf⟩
    exact count_unique (hX.map f hf) hY

/-- `comb.tally.number`: two counts `c`, `c'` of one set differ by exactly one permutation, namely
`s = c⁻¹ ∘ c'`. -/
theorem counts_differ {X : Type*} {n : ℕ} (c c' : Seg n → X) (hc : Bijective c)
    (hc' : Bijective c') :
    ∃! s : Equiv.Perm (Seg n), c' = c ∘ s := by
  refine ⟨(Equiv.ofBijective c' hc').trans (Equiv.ofBijective c hc).symm, ?_, ?_⟩
  · funext i
    exact ((Equiv.ofBijective c hc).apply_symm_apply (c' i)).symm
  · intro s hs
    ext1 i
    apply hc.1
    refine (congrFun hs i).symm.trans ?_
    exact ((Equiv.ofBijective c hc).apply_symm_apply (c' i)).symm

/-- `comb.tally.number`: with a count `c`, every `c ∘ s` is a count. Together with `counts_differ`
this says that the counts form a torsor under the permutations. -/
theorem count_comp_perm {X : Type*} {n : ℕ} (c : Seg n → X) (hc : Bijective c)
    (s : Equiv.Perm (Seg n)) : Bijective (c ∘ s) := hc.comp s.bijective

/-! ### The rules -/

variable {α β : Type*}

/-- A set with one element has a count up to `1`. -/
theorem hasCount_singleton (a : α) : HasCount ({a} : Set α) 1 := by
  refine ⟨fun _ => ⟨a, rfl⟩, fun i j _ => Subtype.ext ?_, fun x => ⟨⟨1, le_rfl, le_rfl⟩, ?_⟩⟩
  · have := i.2; have := j.2; omega
  · exact Subtype.ext x.2.symm

/-- `comb.tally.rules.proof`, step 1: `i ≤ m` goes to `c i`, and `m + j` goes to `d j`. -/
theorem sum_rule {A B : Set α} {m n : ℕ} (hA : HasCount A m) (hB : HasCount B n)
    (hAB : A ∩ B = ∅) : HasCount (A ∪ B : Set α) (m + n) := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨d, hd⟩ := hB
  have no : ∀ x, x ∈ A → x ∈ B → False := fun x h1 h2 => by
    have : x ∈ A ∩ B := ⟨h1, h2⟩
    rw [hAB] at this
    exact this
  let e : Seg (m + n) → (A ∪ B : Set α) := fun i =>
    if h : i.1 ≤ m then ⟨(c ⟨i.1, i.2.1, h⟩).1, Or.inl (c _).2⟩
    else ⟨(d ⟨i.1 - m, by omega, by have := i.2.2; omega⟩).1, Or.inr (d _).2⟩
  have e1 : ∀ (i : Seg (m + n)) (h : i.1 ≤ m), (e i).1 = (c ⟨i.1, i.2.1, h⟩).1 := fun i h => by
    simp only [e, dite_eq_left h]
  have e2 : ∀ (i : Seg (m + n)) (h : ¬ i.1 ≤ m),
      (e i).1 = (d ⟨i.1 - m, by omega, by have := i.2.2; omega⟩).1 := fun i h => by
    simp only [e, dite_eq_right h]
  refine ⟨e, ?_, ?_⟩
  · -- no element is reached twice
    intro i j hij
    have hij' : (e i).1 = (e j).1 := congrArg Subtype.val hij
    by_cases hi : i.1 ≤ m <;> by_cases hj : j.1 ≤ m
    · rw [e1 i hi, e1 j hj] at hij'
      have h := congrArg Subtype.val (hc.1 (Subtype.ext hij'))
      exact Subtype.ext h
    · rw [e1 i hi, e2 j hj] at hij'
      exact (no _ (c _).2 (hij' ▸ (d _).2)).elim
    · rw [e2 i hi, e1 j hj] at hij'
      exact (no _ (c _).2 (hij' ▸ (d _).2)).elim
    · rw [e2 i hi, e2 j hj] at hij'
      have h : i.1 - m = j.1 - m := congrArg Subtype.val (hd.1 (Subtype.ext hij'))
      exact Subtype.ext (by omega)
  · -- every element is reached
    rintro ⟨x, hx | hx⟩
    · obtain ⟨i, hi⟩ := hc.2 ⟨x, hx⟩
      have hm := i.2
      refine ⟨⟨i.1, by omega, by omega⟩, Subtype.ext ?_⟩
      rw [e1 _ hm.2]
      exact congrArg Subtype.val hi
    · obtain ⟨j, hj⟩ := hd.2 ⟨x, hx⟩
      have hn := j.2
      refine ⟨⟨m + j.1, by omega, by omega⟩, Subtype.ext ?_⟩
      rw [e2 _ (by simp only; omega)]
      have h : (⟨m + j.1 - m, by omega, by omega⟩ : Seg n) = j := Subtype.ext (by simp)
      simp only [h, hj]

/-- `comb.tally.rules.proof`, step 2, for `B = {1, …, n}`: a part is finite, by induction on `n`. -/
theorem part_of_seg : ∀ (n : ℕ) (A : Set ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) → ∃ m, HasCount A m := by
  intro n
  induction n with
  | zero =>
    intro A hA
    exact ⟨0, hasCount_zero_iff.2 ⟨fun a => by have := hA a.1 a.2; omega⟩⟩
  | succ n ih =>
    intro A hA
    obtain ⟨m, hm⟩ := ih (A \ {n + 1}) (fun a ha => by
      have h1 := hA a ha.1
      have h2 : a ≠ n + 1 := ha.2
      omega)
    by_cases h : n + 1 ∈ A
    · refine ⟨m + 1, ?_⟩
      have := sum_rule hm (hasCount_singleton (n + 1)) (by ext; simp)
      rwa [Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 h)] at this
    · exact ⟨m, by rwa [Set.sdiff_singleton_eq_self h] at hm⟩

/-- `comb.tally.rules.proof`, step 2: a part of a finite set is finite; a count of `B` carries the
question to `{1, …, n}`. -/
theorem part_finite {A B : Set α} {n : ℕ} (hB : HasCount B n) (hAB : A ⊆ B) :
    ∃ m, HasCount A m := by
  obtain ⟨c, hc⟩ := hB
  obtain ⟨m, hm⟩ := part_of_seg n {i | ∃ h : 1 ≤ i ∧ i ≤ n, (c ⟨i, h⟩).1 ∈ A} (fun _ ha => ha.1)
  refine ⟨m, hm.map (fun i => ⟨(c ⟨i.1, i.2.1⟩).1, i.2.2⟩) ⟨?_, ?_⟩⟩
  · intro i j hij
    have h0 : (c ⟨i.1, i.2.1⟩).1 = (c ⟨j.1, j.2.1⟩).1 := by
      have h1 := congrArg Subtype.val hij
      exact h1
    have h : i.1 = j.1 := Subtype.mk.inj (hc.1 (Subtype.ext h0))
    exact Subtype.ext h
  · rintro ⟨a, ha⟩
    obtain ⟨i, hi⟩ := hc.2 ⟨a, hAB ha⟩
    have hi' : (c i).1 = a := congrArg Subtype.val hi
    exact ⟨⟨i.1, i.2, by rw [show (⟨i.1, i.2⟩ : Seg n) = i from rfl, hi']; exact ha⟩,
      Subtype.ext hi'⟩

/-- `comb.tally.rules.proof`, step 2: `|B| = |A| + |B \ A|`. -/
theorem part_rule {A B : Set α} {n : ℕ} (hB : HasCount B n) (hAB : A ⊆ B) :
    ∃ m, HasCount A m ∧ m ≤ n ∧ (m = n → A = B) := by
  obtain ⟨m, hm⟩ := part_finite hB hAB
  obtain ⟨r, hr⟩ := part_finite hB (Set.sdiff_subset : B \ A ⊆ B)
  have h := sum_rule hm hr (Set.inter_sdiff_self A B)
  rw [Set.union_sdiff_cancel hAB] at h
  have hn : n = m + r := count_unique hB h
  refine ⟨m, hm, by omega, fun hmn => ?_⟩
  obtain rfl : r = 0 := by omega
  have he := hasCount_zero_iff.1 hr
  exact hAB.antisymm fun b hb => by
    by_contra hbA
    exact he.elim ⟨b, hb, hbA⟩

/-- `comb.tally.rules.proof`, step 3, for sets `A` and `B`: induction on `|B|`, removing one
element `b` of `B` and its fibre. -/
theorem fibre_rule_set (f : α → β) (k : β → ℕ) : ∀ (n : ℕ) (B : Set β) (A : Set α),
    HasCount B n → (∀ a ∈ A, f a ∈ B) → (∀ b ∈ B, HasCount {a | a ∈ A ∧ f a = b} (k b)) →
    HasCount A (∑ᶠ b ∈ B, k b) := by
  intro n
  induction n with
  | zero =>
    intro B A hB hf _
    have hB := hasCount_zero_iff.1 hB
    obtain rfl : B = ∅ := Set.eq_empty_of_isEmpty B
    rw [finsum_mem_empty]
    exact hasCount_zero_iff.2 ⟨fun a => hf a.1 a.2⟩
  | succ n ih =>
    intro B A hB hf hk
    obtain ⟨c, hc⟩ := id hB
    obtain ⟨b, hb⟩ := c ⟨1, le_rfl, by omega⟩
    -- `B \ {b}` has one element fewer
    have hB' : HasCount (B \ {b} : Set β) n := by
      obtain ⟨r, hr⟩ := part_finite hB (Set.sdiff_subset : B \ {b} ⊆ B)
      have h := sum_rule hr (hasCount_singleton b) (by ext; simp)
      rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 hb)] at h
      obtain rfl : n = r := by have := count_unique hB h; omega
      exact hr
    have hA' : HasCount {a | a ∈ A ∧ f a ∈ B \ {b}} (∑ᶠ y ∈ B \ {b}, k y) := by
      refine ih (B \ {b}) _ hB' (fun a ha => ha.2) (fun y hy => ?_)
      have : {a | a ∈ {a | a ∈ A ∧ f a ∈ B \ {b}} ∧ f a = y} = {a | a ∈ A ∧ f a = y} := by
        ext a
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, h.2 ▸ hy⟩, h.2⟩
      rw [this]
      exact hk y hy.1
    have h := sum_rule (hk b hb) hA' (by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      tauto)
    have hU : {a | a ∈ A ∧ f a = b} ∪ {a | a ∈ A ∧ f a ∈ B \ {b}} = A := by
      ext a
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      have := hf a
      tauto
    rw [hU] at h
    have hfin : (B \ {b}).Finite := by
      obtain ⟨d, hd⟩ := hB'
      have : Finite (Seg n) := (Set.finite_Icc 1 n).to_subtype
      exact Set.finite_coe_iff.1 (Finite.of_surjective d hd.2)
    have hS : ∑ᶠ y ∈ B, k y = k b + ∑ᶠ y ∈ B \ {b}, k y := by
      rw [← finsum_mem_insert k (by simp) hfin, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hb]
    rwa [hS]

variable {X Y : Type*}

/-- `comb.tally.rules.proof`, step 3: a set is counted by the fibres of a map to a finite set. -/
theorem fibre_rule {n : ℕ} (f : X → Y) (k : Y → ℕ) (hY : HasCount Y n)
    (hk : ∀ y, HasCount {x | f x = y} (k y)) : HasCount X (∑ᶠ y, k y) := by
  have h := fibre_rule_set f k n Set.univ Set.univ
    (hY.map (fun y => ⟨y, trivial⟩)
      ⟨fun _ _ h => congrArg Subtype.val h, fun y => ⟨y.1, rfl⟩⟩)
    (fun _ _ => trivial) (fun y _ => by simpa using hk y)
  rw [finsum_mem_univ] at h
  exact h.map Subtype.val ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩

/-- A sum of equal numbers `k` over a set with `n` elements is `k n`. -/
theorem finsum_const_count {n : ℕ} (hY : HasCount Y n) (k : ℕ) : ∑ᶠ _ : Y, k = k * n := by
  obtain ⟨d, hd⟩ := hY
  rw [← finsum_comp_equiv (Equiv.ofBijective d hd)]
  have : Fintype (Seg n) := Fintype.subtype (Finset.Icc 1 n) (by simp)
  have hc : Fintype.card (Seg n) = n := by
    rw [Fintype.card_of_subtype (Finset.Icc 1 n) (by simp)]; simp
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul, mul_comm]

/-- `comb.tally.rules.proof`, step 3, all fibres of size `k`. -/
theorem fibre_rule_const {n k : ℕ} (f : X → Y) (hY : HasCount Y n)
    (hk : ∀ y, HasCount {x | f x = y} k) : HasCount X (k * n) :=
  finsum_const_count hY k ▸ fibre_rule f (fun _ => k) hY hk

/-- `comb.tally.rules.proof`, step 4: the fibre of `(a, b) ↦ a` over `a` is `{a} × B`. -/
theorem product_rule {m n : ℕ} (hX : HasCount X m) (hY : HasCount Y n) :
    HasCount (X × Y) (m * n) := by
  rw [mul_comm]
  refine fibre_rule_const Prod.fst hX fun x => hY.map (fun y => ⟨(x, y), rfl⟩) ⟨?_, ?_⟩
  · intro y z h
    exact congrArg (fun p => p.1.2) h
  · rintro ⟨⟨x', y⟩, rfl⟩
    exact ⟨y, rfl⟩

/-- Certifies `comb.tally.rules.proof`: the rules (a) sum, (b) part, (c) fibre, with the case of
equal fibres, and (d) product. By `count_unique` each number of elements is the only one. -/
theorem rules :
    (∀ (A B : Set α) (m n : ℕ), HasCount A m → HasCount B n → A ∩ B = ∅ →
      HasCount (A ∪ B : Set α) (m + n)) ∧
    (∀ (A B : Set α) (n : ℕ), HasCount B n → A ⊆ B →
      ∃ m, HasCount A m ∧ m ≤ n ∧ (m = n → A = B)) ∧
    (∀ (f : X → Y) (k : Y → ℕ) (n : ℕ), HasCount Y n → (∀ y, HasCount {x | f x = y} (k y)) →
      HasCount X (∑ᶠ y, k y)) ∧
    (∀ (f : X → Y) (k n : ℕ), HasCount Y n → (∀ y, HasCount {x | f x = y} k) →
      HasCount X (k * n)) ∧
    (∀ m n : ℕ, HasCount X m → HasCount Y n → HasCount (X × Y) (m * n)) :=
  ⟨fun _ _ _ _ => sum_rule, fun _ _ _ => part_rule, fun f k _ => fibre_rule f k,
    fun f _ _ => fibre_rule_const f, fun _ _ => product_rule⟩

end Arche.Lessons.First.W9Counting.Number
