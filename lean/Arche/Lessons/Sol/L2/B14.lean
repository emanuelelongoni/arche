import Mathlib

/-! Worked solutions of exercises 8 to 15 on closure operators and Galois connections. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L2.B14

universe u v w

/-! ### Exercise 8 -/

private lemma sub8 {G : Type u} [Group G] (S : Set G) (hne : S.Nonempty)
    (hfin : ∀ s ∈ S, IsOfFinOrder s) :
    (Subsemigroup.closure S : Set G) = (Subgroup.closure S : Set G) := by
  set T := Subsemigroup.closure S with hT
  have hpow : ∀ x ∈ T, ∀ n : ℕ, 0 < n → x ^ n ∈ T := by
    intro x hx n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hx
      · rw [pow_succ]; exact T.mul_mem (ih hk) hx
  have hinvS : ∀ s ∈ S, s⁻¹ ∈ T := by
    intro s hs
    have hsT : s ∈ T := Subsemigroup.subset_closure hs
    have hm : 0 < orderOf s := (hfin s hs).orderOf_pos
    by_cases h1 : orderOf s = 1
    · rw [orderOf_eq_one_iff] at h1
      subst h1; simpa using hsT
    · have e : s⁻¹ = s ^ (orderOf s - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hm, pow_orderOf_eq_one]
      rw [e]; exact hpow s hsT _ (by omega)
  have hinv : ∀ x ∈ T, x⁻¹ ∈ T := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem y hy => exact hinvS y hy
    | mul a b _ _ iha ihb => rw [mul_inv_rev]; exact T.mul_mem ihb iha
  have h1 : (1 : G) ∈ T := by
    obtain ⟨s, hs⟩ := hne
    have := T.mul_mem (Subsemigroup.subset_closure hs) (hinvS s hs)
    simpa using this
  let K : Subgroup G :=
    { carrier := T
      mul_mem' := T.mul_mem
      one_mem' := h1
      inv_mem' := fun hx => hinv _ hx }
  apply Set.Subset.antisymm
  · have : T ≤ (Subgroup.closure S).toSubmonoid.toSubsemigroup :=
      Subsemigroup.closure_le.2 Subgroup.subset_closure
    exact this
  · have : Subgroup.closure S ≤ K := (Subgroup.closure_le K).2 Subsemigroup.subset_closure
    exact this

private lemma prods8 {G : Type u} [Group G] (S : Set G) :
    (Subsemigroup.closure S : Set G)
      = {x | ∃ l : List G, l ≠ [] ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = x} := by
  apply Set.Subset.antisymm
  · intro x (hx : x ∈ Subsemigroup.closure S)
    change ∃ l : List G, l ≠ [] ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = x
    induction hx using Subsemigroup.closure_induction with
    | mem y hy => exact ⟨[y], by simp, by simpa using hy, by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨l, hl, hlS, rfl⟩ := iha
      obtain ⟨m, _, hmS, rfl⟩ := ihb
      refine ⟨l ++ m, by simp [hl], ?_, by simp⟩
      intro s hs
      rcases List.mem_append.1 hs with h | h
      exacts [hlS s h, hmS s h]
  · rintro x ⟨l, hl, hlS, rfl⟩
    induction l with
    | nil => exact absurd rfl hl
    | cons a t ih =>
      have ha : a ∈ Subsemigroup.closure S := Subsemigroup.subset_closure (hlS a (by simp))
      by_cases ht : t = []
      · subst ht; simpa using ha
      · rw [List.prod_cons]
        exact Subsemigroup.mul_mem _ ha (ih ht (fun s hs => hlS s (by simp [hs])))

/-- `x.grp.order.closure-operator.08.solution`. -/
theorem subsemigroup_generated :
    ((AddSubsemigroup.closure ({1} : Set ℤ) : Set ℤ) = {n : ℤ | 1 ≤ n} ∧
      (AddSubgroup.closure ({1} : Set ℤ) : Set ℤ) = Set.univ ∧
      (AddSubsemigroup.closure ({1} : Set ℤ) : Set ℤ)
        ≠ (AddSubgroup.closure ({1} : Set ℤ) : Set ℤ)) ∧
    (∀ (G : Type u) [Group G] (S : Set G),
      (Subsemigroup.closure S : Set G)
        = {x | ∃ l : List G, l ≠ [] ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = x}) ∧
    (∀ (G : Type u) [Group G] (S : Set G), S.Nonempty → (∀ s ∈ S, IsOfFinOrder s) →
      (Subsemigroup.closure S : Set G) = (Subgroup.closure S : Set G)) ∧
    (∀ (G : Type u) [Group G] [Finite G] (S : Set G), S.Nonempty →
      (Subsemigroup.closure S : Set G) = (Subgroup.closure S : Set G)) ∧
    (∀ (G : Type u) [Group G],
      (Subsemigroup.closure (∅ : Set G) : Set G) = ∅ ∧
      (Subgroup.closure (∅ : Set G) : Set G) = {1}) := by
  have h1 : (AddSubsemigroup.closure ({1} : Set ℤ) : Set ℤ) = {n : ℤ | 1 ≤ n} := by
    apply Set.Subset.antisymm
    · intro x (hx : x ∈ AddSubsemigroup.closure ({1} : Set ℤ))
      change 1 ≤ x
      induction hx using AddSubsemigroup.closure_induction with
      | mem y hy =>
        rw [Set.mem_singleton_iff] at hy
        subst hy; show (1 : ℤ) ≤ 1; omega
      | add a b _ _ iha ihb =>
        have ha : 1 ≤ a := iha
        have hb : 1 ≤ b := ihb
        show 1 ≤ a + b
        omega
    · intro x hx
      change 1 ≤ x at hx
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k + 1 := ⟨(x - 1).toNat, by omega⟩
      change ((k : ℤ) + 1) ∈ AddSubsemigroup.closure ({1} : Set ℤ)
      induction k with
      | zero => exact AddSubsemigroup.subset_closure (by simp)
      | succ n ih =>
        rw [Nat.cast_succ]
        exact AddSubsemigroup.add_mem _ (ih (by omega)) (AddSubsemigroup.subset_closure rfl)
  have h2 : (AddSubgroup.closure ({1} : Set ℤ) : Set ℤ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact AddSubgroup.mem_closure_singleton.2 ⟨x, by simp⟩
  refine ⟨⟨h1, h2, ?_⟩, fun G _ S => prods8 S, fun G _ S a b => sub8 S a b,
    fun G _ _ S a => sub8 S a (fun s _ => isOfFinOrder_of_finite s),
    fun G _ => ⟨by simp, by simp⟩⟩
  rw [h1, h2]
  intro h
  have h0 : (0 : ℤ) ∈ {n : ℤ | 1 ≤ n} := by rw [h]; trivial
  exact absurd (show (1 : ℤ) ≤ 0 from h0) (by omega)

/-! ### Exercise 9 -/

/-- The closure on the natural numbers whose closed sets are the finite sets and everything. -/
noncomputable def finCl : ClosureOperator (Set ℕ) :=
  ClosureOperator.ofPred (fun A => by classical exact if A.Finite then A else Set.univ)
    (fun A => A.Finite ∨ A = Set.univ)
    (fun A => by
      classical
      split_ifs
      · exact le_rfl
      · exact Set.subset_univ _)
    (fun A => by
      classical
      split_ifs with h
      · exact Or.inl h
      · exact Or.inr rfl)
    (fun A B hAB hB => by
      classical
      rcases hB with hB | hB
      · rw [ite_eq_left (hB.subset hAB)]; exact hAB
      · rw [hB]; exact Set.subset_univ _)

/-- `x.grp.order.closure-operator.09.solution`. -/
theorem find_the_wrong_step :
    (∀ (X : Type u) (c : ClosureOperator (Set X)) (I : Type v) (C : I → Set X),
      (⋃ i, C i) ⊆ c (⋃ i, C i) ∧
      (⋃ i, c (C i)) ⊆ c (⋃ i, C i) ∧
      (∀ x i, c (C i) = C i → x ∈ c (C i) → x ∈ ⋃ j, C j) ∧
      (c (⋃ i, C i) ⊆ ⋃ i, C i → c (⋃ i, C i) = ⋃ i, C i)) ∧
    (∀ (X : Type u) (c : ClosureOperator (Set X)),
      (∀ (A : Set X), ∀ x ∈ c A, ∃ F : Set X, F.Finite ∧ F ⊆ A ∧ x ∈ c F) →
      ∀ (I : Type v) [Nonempty I] (C : I → Set X), (∀ i j, C i ⊆ C j ∨ C j ⊆ C i) →
        c (⋃ i, C i) = ⋃ i, c (C i)) ∧
    (∃ (c : ClosureOperator (Set ℕ)) (C : ℕ → Set ℕ),
      (∀ A, c A = A ↔ A.Finite ∨ A = Set.univ) ∧
      (∀ n, C n = (fun k => 2 * k) '' Set.Iic n) ∧
      Monotone C ∧ (∀ n, c (C n) = C n) ∧
      (⋃ n, C n) = {m | Even m} ∧
      c (⋃ n, C n) = Set.univ ∧
      (⋃ n, c (C n)) = {m | Even m} ∧
      c (⋃ n, C n) ≠ ⋃ n, c (C n) ∧
      c (⋃ n, C n) ≠ ⋃ n, C n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X c I C
    refine ⟨c.le_closure _, ?_, ?_, ?_⟩
    · exact Set.iUnion_subset fun i => c.monotone (Set.subset_iUnion C i)
    · intro x i hi hx
      rw [hi] at hx
      exact Set.mem_iUnion.2 ⟨i, hx⟩
    · intro h
      exact Set.Subset.antisymm h (c.le_closure _)
  · intro X c alg I _ C chain
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨F, hF, hFU, hxF⟩ := alg _ x hx
      have dir : Directed (· ⊆ ·) C := by
        intro i j
        rcases chain i j with h | h
        exacts [⟨j, h, subset_rfl⟩, ⟨i, subset_rfl, h⟩]
      obtain ⟨i, hi⟩ := dir.exists_mem_subset_of_finset_subset_biUnion
        (s := hF.toFinset) (by simpa using hFU)
      exact Set.mem_iUnion.2 ⟨i, c.monotone (by simpa using hi) hxF⟩
    · exact Set.iUnion_subset fun i => c.monotone (Set.subset_iUnion C i)
  · classical
    have app : ∀ A : Set ℕ, finCl A = if A.Finite then A else Set.univ := fun A => rfl
    have closed : ∀ A : Set ℕ, finCl A = A ↔ A.Finite ∨ A = Set.univ := by
      intro A
      rw [app]
      split_ifs with h
      · simp [h]
      · simp [h, eq_comm]
    let C : ℕ → Set ℕ := fun n => (fun k => 2 * k) '' Set.Iic n
    have fin : ∀ n, (C n).Finite := fun n => (Set.finite_Iic n).image _
    have cC : ∀ n, finCl (C n) = C n := fun n => (closed _).2 (Or.inl (fin n))
    have un : (⋃ n, C n) = {m | Even m} := by
      ext m
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, C, Set.mem_image, Set.mem_Iic]
      constructor
      · rintro ⟨n, k, _, rfl⟩
        exact even_two_mul k
      · rintro ⟨k, rfl⟩
        exact ⟨k, k, le_rfl, by omega⟩
    have inf : ¬ ({m : ℕ | Even m}).Finite := by
      apply Set.Infinite.not_finite
      apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k)
      · intro a b h
        simpa using h
      · intro k
        exact even_two_mul k
    have cU : finCl (⋃ n, C n) = Set.univ := by
      rw [un, app, ite_eq_right inf]
    have cCU : (⋃ n, finCl (C n)) = {m | Even m} := by
      simp only [cC]; exact un
    have ne : (Set.univ : Set ℕ) ≠ {m | Even m} := by
      intro h
      have : (1 : ℕ) ∈ {m : ℕ | Even m} := h ▸ Set.mem_univ 1
      exact Nat.not_even_one this
    refine ⟨finCl, C, closed, fun _ => rfl, ?_, cC, un, cU, cCU, ?_, ?_⟩
    · intro a b h
      exact Set.image_mono (Set.Iic_subset_Iic.2 h)
    · rw [cU, cCU]; exact ne
    · rw [cU, un]; exact ne

/-! ### Exercise 10 -/

/-- `x.grp.order.closure-operator.10.solution`. -/
theorem order_the_lines :
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] (f : P → Q) (g : Q → P),
      (∀ x y, y ≤ f x ↔ x ≤ g y) → Antitone f → ∀ x : P,
        x ≤ g (f x) ∧
        f x ≤ f (g (f x)) ∧
        (x ≤ g (f x) → f (g (f x)) ≤ f x) ∧
        (f x ≤ f (g (f x)) → f (g (f x)) ≤ f x → f (g (f x)) = f x)) ∧
    (let C : Set (Multiplicative (ZMod 2)) → Set (Multiplicative (ZMod 2)) :=
       fun A => Set.centralizer A
     C ∅ = Set.univ ∧ C {1} = Set.univ ∧ ¬ Function.Injective C ∧
       C (C {1}) = Set.univ ∧ C (C {1}) ≠ {1}) := by
  constructor
  · intro P Q _ _ f g h hf x
    refine ⟨(h x (f x)).1 le_rfl, (h (g (f x)) (f x)).2 le_rfl, fun a => hf a,
      fun b c => le_antisymm c b⟩
  · intro C
    have all : ∀ A : Set (Multiplicative (ZMod 2)), C A = Set.univ := by
      intro A
      apply Set.eq_univ_of_forall
      intro x m _
      exact mul_comm _ _
    have ne : (Set.univ : Set (Multiplicative (ZMod 2))) ≠ {1} := by
      intro h
      have h' : Multiplicative.ofAdd (1 : ZMod 2) ∈ ({1} : Set (Multiplicative (ZMod 2))) :=
        h ▸ Set.mem_univ _
      rw [Set.mem_singleton_iff, ofAdd_eq_one] at h'
      exact one_ne_zero h'
    refine ⟨all _, all _, ?_, all _, ?_⟩
    · intro inj
      have : (∅ : Set (Multiplicative (ZMod 2))) = {1} := inj (by rw [all, all])
      exact (Set.singleton_nonempty _).ne_empty this.symm
    · rw [all]; exact ne

/-! ### Exercise 11 -/

/-- `x.grp.order.closure-operator.11.solution`. -/
theorem divisibility_closed_sets :
    let N : Finset ℕ := {1, 2, 3, 4, 5, 6}
    let ρ : Finset ℕ → Finset ℕ := fun A => N.filter fun y => ∀ a ∈ A, a ∣ y
    let l : Finset ℕ → Finset ℕ := fun B => N.filter fun x => ∀ b ∈ B, x ∣ b
    let L : Finset (Finset ℕ) :=
      {{1}, {1, 2}, {1, 3}, {1, 2, 4}, {1, 5}, {1, 2, 3, 6}, {1, 2, 3, 4, 5, 6}}
    let R : Finset (Finset ℕ) :=
      {{1, 2, 3, 4, 5, 6}, {2, 4, 6}, {3, 6}, {4}, {5}, {6}, ∅}
    N.powerset.filter (fun A => l (ρ A) = A) = L ∧
    N.powerset.filter (fun B => ρ (l B) = B) = R ∧
    L.card = 7 ∧ R.card = 7 ∧
    ρ {1} = N ∧ ρ {1, 2} = {2, 4, 6} ∧ ρ {1, 3} = {3, 6} ∧ ρ {1, 2, 4} = {4} ∧
    ρ {1, 5} = {5} ∧ ρ {1, 2, 3, 6} = {6} ∧ ρ N = ∅ ∧
    (∀ A ∈ L, ρ A ∈ R ∧ l (ρ A) = A) ∧ (∀ B ∈ R, l B ∈ L ∧ ρ (l B) = B) ∧
    (∀ A ∈ L, ∀ A' ∈ L, A ⊆ A' ↔ ρ A' ⊆ ρ A) ∧
    ρ {4, 6} = ∅ := by
  decide +kernel

/-! ### Exercise 12 -/

section Ex12

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

private def cent (A : Finset G) : Finset G := Finset.univ.filter fun x => ∀ a ∈ A, a * x = x * a

private lemma coe_cent (A : Finset G) :
    (cent A : Set G) = Set.centralizer (A : Set G) := by
  ext x
  simp [cent, Set.mem_centralizer_iff]

private lemma range_cent (L : Finset (Finset G))
    (h : (Finset.univ.powerset.image (cent (G := G))) = L) :
    Set.range (fun A : Set G => Set.centralizer A) = (fun s : Finset G => (s : Set G)) '' (L : Set _) := by
  classical
  ext S
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨cent A.toFinset, ?_, ?_⟩
    · rw [← h]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simp))
    · simp [coe_cent]
  · rintro ⟨s, hs, rfl⟩
    rw [← h, Finset.mem_coe, Finset.mem_image] at hs
    obtain ⟨A, _, rfl⟩ := hs
    exact ⟨(A : Set G), (coe_cent A).symm⟩

end Ex12

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev D4 := DihedralGroup 4
private abbrev Q8 := QuaternionGroup 2

private def S3list : Finset (Finset S3) :=
  {Finset.univ, {1, Equiv.swap 0 1}, {1, Equiv.swap 0 2}, {1, Equiv.swap 1 2},
    {1, Equiv.swap 0 1 * Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2) ^ 2}, {1}}

private lemma s3_image : Finset.univ.powerset.image (cent (G := S3)) = S3list := by
  decide +kernel

private lemma s3_subgroups : Finset.univ.powerset.filter
    (fun s : Finset S3 => (1 : S3) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) = S3list := by
  decide +kernel

private lemma s3_card : S3list.card = 6 := by decide +kernel

private def D4list : Finset (Finset D4) :=
  {Finset.univ,
    {1, .r 1, .r 1 ^ 2, .r 1 ^ 3},
    {1, .r 1 ^ 2, .sr 0, .r 1 ^ 2 * .sr 0},
    {1, .r 1 ^ 2, .r 1 * .sr 0, .r 1 ^ 3 * .sr 0},
    {1, .r 1 ^ 2}}

private lemma d4_image : Finset.univ.powerset.image (cent (G := D4)) = D4list := by
  decide +kernel

private lemma d4_card : D4list.card = 5 := by decide +kernel

private def Q8list : Finset (Finset Q8) :=
  {Finset.univ,
    {1, .a 1, .a 1 ^ 2, .a 1 ^ 3},
    {1, .xa 0, .xa 0 ^ 2, .xa 0 ^ 3},
    {1, .xa 1, .xa 1 ^ 2, .xa 1 ^ 3},
    {1, .a 2}}

private lemma q8_image : Finset.univ.powerset.image (cent (G := Q8)) = Q8list := by
  decide +kernel

private lemma q8_card : Q8list.card = 5 := by decide +kernel

/-- `x.grp.order.closure-operator.12.solution`. -/
theorem commuting_closed_sets :
    (∀ (G : Type u) [Group G] (A : Set G),
      Set.centralizer A = ⋂ a ∈ A, Set.centralizer {a}) ∧
    (∀ (G : Type u) [Group G] (A : Set G),
      Set.centralizer (Set.univ : Set G) = (Subgroup.center G : Set G) ∧
      Set.centralizer (Set.univ : Set G) ⊆ Set.centralizer A) ∧
    (∀ (G : Type u) [Group G] (x : G), x ∉ Subgroup.center G →
      Set.centralizer {x} ≠ Set.univ ∧ x ∈ Set.centralizer {x} ∧
        (Subgroup.center G : Set G) ⊆ Set.centralizer {x}) ∧
    (Set.range (fun A : Set (Equiv.Perm (Fin 3)) => Set.centralizer A)
        = Set.range (fun H : Subgroup (Equiv.Perm (Fin 3)) => (H : Set (Equiv.Perm (Fin 3)))) ∧
      (Set.range (fun A : Set (Equiv.Perm (Fin 3)) => Set.centralizer A)).ncard = 6) ∧
    (let r : DihedralGroup 4 := .r 1
     let s : DihedralGroup 4 := .sr 0
     Set.range (fun A : Set (DihedralGroup 4) => Set.centralizer A)
        = {Set.univ, (Subgroup.zpowers r : Set (DihedralGroup 4)),
            {1, r ^ 2, s, r ^ 2 * s}, {1, r ^ 2, r * s, r ^ 3 * s}, {1, r ^ 2}} ∧
      (Set.range (fun A : Set (DihedralGroup 4) => Set.centralizer A)).ncard = 5) ∧
    (let i : QuaternionGroup 2 := .a 1
     let j : QuaternionGroup 2 := .xa 0
     let k : QuaternionGroup 2 := i * j
     Set.range (fun A : Set (QuaternionGroup 2) => Set.centralizer A)
        = {Set.univ, (Subgroup.zpowers i : Set (QuaternionGroup 2)),
            (Subgroup.zpowers j : Set (QuaternionGroup 2)),
            (Subgroup.zpowers k : Set (QuaternionGroup 2)), {1, i ^ 2}} ∧
      (Set.range (fun A : Set (QuaternionGroup 2) => Set.centralizer A)).ncard = 5 ∧
      i ^ 4 = 1 ∧ i ^ 2 ≠ 1 ∧ j ^ 2 = i ^ 2 ∧ k ^ 2 = i ^ 2 ∧ i * j * k = i ^ 2) := by
  have inj : ∀ (G : Type) (L : Finset (Finset G)),
      ((fun s : Finset G => (s : Set G)) '' (L : Set _)).ncard = L.card := by
    intro G L
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  have noncentral : ∀ (G : Type u) [Group G] (x : G), x ∉ Subgroup.center G →
      Set.centralizer {x} ≠ Set.univ ∧ x ∈ Set.centralizer {x} ∧
        (Subgroup.center G : Set G) ⊆ Set.centralizer {x} := by
    intro G _ x hx
    refine ⟨fun h => hx ?_, ?_, ?_⟩
    · rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Set.centralizer {x} := h ▸ Set.mem_univ g
      exact (hg x rfl).symm
    · rintro m rfl
      rfl
    · rintro g hg m rfl
      exact (Subgroup.mem_center_iff.1 hg m)
  refine ⟨?_, ?_, noncentral, ?_, ?_, ?_⟩
  · intro G _ A
    ext x
    simp [Set.mem_centralizer_iff]
  · intro G _ A
    refine ⟨?_, Set.centralizer_subset (Set.subset_univ A)⟩
    rw [Set.centralizer_univ]
    rfl
  · rw [range_cent _ s3_image]
    refine ⟨?_, by rw [inj, s3_card]⟩
    ext S
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [← s3_subgroups, Finset.mem_coe, Finset.mem_filter] at hs
      obtain ⟨-, h1, hm⟩ := hs
      let H : Subgroup S3 :=
        { carrier := s
          one_mem' := h1
          mul_mem' := fun ha hb => hm _ ha _ hb
          inv_mem' := fun {a} ha => by
            have hp : ∀ n : ℕ, a ^ n ∈ s := by
              intro n
              induction n with
              | zero => simpa using h1
              | succ n ih => rw [pow_succ]; exact hm _ ih _ ha
            have e : a⁻¹ = a ^ (orderOf a - 1) := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
            rw [e]
            exact hp _ }
      exact ⟨H, rfl⟩
    · rintro ⟨H, rfl⟩
      classical
      refine ⟨(H : Set S3).toFinset, ?_, by simp⟩
      rw [← s3_subgroups, Finset.mem_coe, Finset.mem_filter]
      refine ⟨by simp, by simp, ?_⟩
      intro a ha b hb
      simp only [Set.mem_toFinset, SetLike.mem_coe] at ha hb ⊢
      exact H.mul_mem ha hb
  · intro r s
    have zr : (Subgroup.zpowers r : Set D4) = (({1, r, r ^ 2, r ^ 3} : Finset D4) : Set D4) := by
      have ho : orderOf r = 4 := DihedralGroup.orderOf_r_one
      ext x
      rw [SetLike.mem_coe, (isOfFinOrder_of_finite r).mem_zpowers_iff_mem_range_orderOf, ho]
      simp [Finset.range_add_one]
      tauto
    rw [range_cent _ d4_image]
    refine ⟨?_, by rw [inj, d4_card]⟩
    rw [zr]
    simp only [D4list, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, Finset.coe_univ, r, s]
  · intro i j k
    have o4 : ∀ x : Q8, x ^ 4 = 1 → x ^ 2 ≠ 1 →
        (Subgroup.zpowers x : Set Q8) = (({1, x, x ^ 2, x ^ 3} : Finset Q8) : Set Q8) := by
      intro x h4 h2
      have ho : orderOf x = 4 :=
        orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
      ext y
      rw [SetLike.mem_coe, (isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf, ho]
      simp [Finset.range_add_one]
      tauto
    have zi := o4 i (by decide +kernel) (by decide +kernel)
    have zj := o4 j (by decide +kernel) (by decide +kernel)
    have zk := o4 k (by decide +kernel) (by decide +kernel)
    have ek : (({1, k, k ^ 2, k ^ 3} : Finset Q8)) = {1, .xa 1, .xa 1 ^ 2, .xa 1 ^ 3} := by
      decide +kernel
    have ei : i ^ 2 = (.a 2 : Q8) := by decide +kernel
    rw [range_cent _ q8_image]
    refine ⟨?_, by rw [inj, q8_card], by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
    have e2 : ({1, i ^ 2} : Set Q8) = {1, .a 2} := by rw [ei]
    rw [zi, zj, zk, ek, e2]
    simp only [Q8list, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, Finset.coe_univ, i, j]

/-! ### Exercise 13 -/

/-- `x.grp.order.closure-operator.13.solution`. -/
theorem centraliser_identities (G : Type u) [Group G] :
    (∀ A : Set G, A ⊆ Set.centralizer (Set.centralizer A)) ∧
    (∀ A : Set G, Set.centralizer (Set.centralizer (Set.centralizer A)) = Set.centralizer A) ∧
    (∀ A : Set G, Set.centralizer A = Set.centralizer (Subgroup.closure A : Set G)) ∧
    (∀ A : Set G, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ↔ A ⊆ Set.centralizer A) ∧
    (∀ H : Subgroup G, (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) →
      ((∀ K : Subgroup G, (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) → H ≤ K → K = H) ↔
        Set.centralizer (H : Set G) = (H : Set G))) := by
  have a : ∀ A : Set G, A ⊆ Set.centralizer (Set.centralizer A) :=
    fun A => Set.subset_centralizer_centralizer
  have b : ∀ A : Set G,
      Set.centralizer (Set.centralizer (Set.centralizer A)) = Set.centralizer A :=
    fun A => Set.Subset.antisymm (Set.centralizer_subset (a A)) (a _)
  have c : ∀ A : Set G, Set.centralizer A = Set.centralizer (Subgroup.closure A : Set G) := by
    intro A
    apply Set.Subset.antisymm
    · have : Subgroup.closure A ≤ Subgroup.centralizer (Set.centralizer A) :=
        (Subgroup.closure_le _).2 (a A)
      have h := Set.centralizer_subset
        (show (Subgroup.closure A : Set G) ⊆ Set.centralizer (Set.centralizer A) from this)
      rwa [b] at h
    · exact Set.centralizer_subset Subgroup.subset_closure
  have d : ∀ A : Set G, (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ↔ A ⊆ Set.centralizer A := by
    intro A
    constructor
    · intro h x hx m hm
      exact h m hm x hx
    · intro h x hx y hy
      exact h hy x hx
  refine ⟨a, b, c, d, ?_⟩
  intro H hH
  have hsub : (H : Set G) ⊆ Set.centralizer H := (d _).1 hH
  constructor
  · intro max
    refine Set.Subset.antisymm ?_ hsub
    intro x hx
    set T : Set G := insert x (H : Set G) with hT
    have Tc : T ⊆ Set.centralizer T := by
      apply (d T).1
      rintro y (rfl | hy) z (rfl | hz)
      · rfl
      · exact (hx z hz).symm
      · exact hx y hy
      · exact hH y hy z hz
    have Kc : (Subgroup.closure T : Set G) ⊆ Set.centralizer (Subgroup.closure T : Set G) := by
      rw [← c T]
      have : Subgroup.closure T ≤ Subgroup.centralizer T := (Subgroup.closure_le _).2 Tc
      exact this
    have le : H ≤ Subgroup.closure T := fun y hy =>
      Subgroup.subset_closure (Set.mem_insert_of_mem _ hy)
    have e := max _ ((d _).2 Kc) le
    have : x ∈ Subgroup.closure T := Subgroup.subset_closure (Set.mem_insert _ _)
    rwa [e] at this
  · intro h K hK le
    refine le_antisymm ?_ le
    intro x hx
    have : x ∈ Set.centralizer (H : Set G) := fun y hy => hK y (le hy) x hx
    rwa [h] at this

/-! ### Exercise 14 -/

open scoped Pointwise in
/-- `x.grp.order.closure-operator.14.solution`. -/
theorem image_and_preimage (G : Type u) (H : Type v) [Group G] [Group H] (f : G →* H) :
    (∀ (A : Subgroup G) (B : Subgroup H), A.map f ≤ B ↔ A ≤ B.comap f) ∧
    (∀ (I : Sort w) (A : I → Subgroup G),
      (Subgroup.closure (⋃ i, (A i : Set G))).map f
        = Subgroup.closure (⋃ i, ((A i).map f : Set H))) ∧
    (∀ (I : Sort w) (B : I → Subgroup H), (⨅ i, B i).comap f = ⨅ i, (B i).comap f) ∧
    (∀ A : Subgroup G, (((A.map f).comap f : Subgroup G) : Set G) = (A : Set G) * (f.ker : Set G)) ∧
    (∀ B : Subgroup H, (B.comap f).map f = B ⊓ f.range) ∧
    (∃ e : {A : Subgroup G // f.ker ≤ A} ≃o {B : Subgroup H // B ≤ f.range},
      (∀ A, (e A).1 = A.1.map f) ∧ (∀ B, (e.symm B).1 = B.1.comap f)) := by
  have mc : ∀ B : Subgroup H, (B.comap f).map f = B ⊓ f.range := by
    intro B
    rw [Subgroup.map_comap_eq, inf_comm]
  have cm : ∀ A : Subgroup G, f.ker ≤ A → (A.map f).comap f = A := fun A h =>
    Subgroup.comap_map_eq_self h
  refine ⟨fun A B => Subgroup.map_le_iff_le_comap, ?_, fun I B => Subgroup.comap_iInf f B, ?_, mc,
    ?_⟩
  · intro I A
    have h : ∀ (K : Type u) [Group K] (C : I → Subgroup K),
        Subgroup.closure (⋃ i, (C i : Set K)) = ⨆ i, C i := by
      intro K _ C
      rw [Subgroup.iSup_eq_closure]
    have h' : ∀ (C : I → Subgroup H), Subgroup.closure (⋃ i, (C i : Set H)) = ⨆ i, C i := by
      intro C
      rw [Subgroup.iSup_eq_closure]
    rw [h G A, h' (fun i => (A i).map f), Subgroup.map_iSup]
  · intro A
    rw [Subgroup.comap_map_eq, Subgroup.mul_normal]
  · let e : {A : Subgroup G // f.ker ≤ A} ≃o {B : Subgroup H // B ≤ f.range} :=
      { toFun := fun A => ⟨A.1.map f, Subgroup.map_le_range f A.1⟩
        invFun := fun B => ⟨B.1.comap f, Subgroup.ker_le_comap f B.1⟩
        left_inv := fun A => Subtype.ext (cm A.1 A.2)
        right_inv := fun B => Subtype.ext (by
          show (B.1.comap f).map f = B.1
          rw [mc, inf_eq_left.2 B.2])
        map_rel_iff' := by
          intro A A'
          show A.1.map f ≤ A'.1.map f ↔ A.1 ≤ A'.1
          rw [Subgroup.map_le_iff_le_comap, cm A'.1 A'.2] }
    exact ⟨e, fun _ => rfl, fun _ => rfl⟩

/-! ### Exercise 15 -/

private lemma finsub {G : Type u} [Group G] {I : Type v} (H : I → Subgroup G) (x : G)
    (hx : x ∈ Subgroup.closure (⋃ i, (H i : Set G))) :
    ∃ J : Finset I, x ∈ Subgroup.closure (⋃ j ∈ J, (H j : Set G)) := by
  classical
  have mono : ∀ J J' : Finset I, J ⊆ J' →
      Subgroup.closure (⋃ j ∈ J, (H j : Set G)) ≤ Subgroup.closure (⋃ j ∈ J', (H j : Set G)) :=
    fun J J' h => Subgroup.closure_mono (Set.biUnion_subset_biUnion_left (fun _ a => h a))
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    exact ⟨{i}, Subgroup.subset_closure (by simpa using hi)⟩
  | one => exact ⟨∅, one_mem _⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨J, hJ⟩ := iha
    obtain ⟨J', hJ'⟩ := ihb
    exact ⟨J ∪ J', mul_mem (mono _ _ Finset.subset_union_left hJ)
      (mono _ _ Finset.subset_union_right hJ')⟩
  | inv a _ ih =>
    obtain ⟨J, hJ⟩ := ih
    exact ⟨J, inv_mem hJ⟩

private lemma fwd {G : Type u} [Group G] (K : Subgroup G) (hK : K.FG) {I : Type v}
    (H : I → Subgroup G) (h : K ≤ Subgroup.closure (⋃ i, (H i : Set G))) :
    ∃ J : Finset I, K ≤ Subgroup.closure (⋃ j ∈ J, (H j : Set G)) := by
  classical
  obtain ⟨S, rfl, hSf⟩ := (Subgroup.fg_iff K).1 hK
  obtain ⟨F, rfl⟩ := hSf.exists_finset_coe
  have key : ∀ x ∈ F, ∃ J : Finset I, x ∈ Subgroup.closure (⋃ j ∈ J, (H j : Set G)) :=
    fun x hx => finsub H x (h (Subgroup.subset_closure hx))
  choose J hJ using key
  refine ⟨F.attach.biUnion fun x => J x.1 x.2, ?_⟩
  rw [Subgroup.closure_le]
  intro x hx
  have hx' : x ∈ F := hx
  refine Subgroup.closure_mono (Set.biUnion_subset_biUnion_left fun j hj => ?_) (hJ x hx')
  exact Finset.mem_biUnion.2 ⟨⟨x, hx'⟩, Finset.mem_attach _ _, hj⟩

/-- `x.grp.order.closure-operator.15.solution`. -/
theorem finitely_generated_and_chains (G : Type u) [Group G] :
    (∀ K : Subgroup G, K.FG →
      ∀ (I : Type v) (H : I → Subgroup G), K ≤ Subgroup.closure (⋃ i, (H i : Set G)) →
        ∃ J : Finset I, K ≤ Subgroup.closure (⋃ j ∈ J, (H j : Set G))) ∧
    (∀ K : Subgroup G,
      (∀ (I : Type u) (H : I → Subgroup G), K ≤ Subgroup.closure (⋃ i, (H i : Set G)) →
        ∃ J : Finset I, K ≤ Subgroup.closure (⋃ j ∈ J, (H j : Set G))) → K.FG) ∧
    (Group.FG G → ∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C →
      (∀ M ∈ C, M ≠ ⊤) → (⋃ M ∈ C, (M : Set G)) ≠ Set.univ) ∧
    (Countable G → ¬ Group.FG G → ∃ H : ℕ → Subgroup G,
      Monotone H ∧ (∀ n, H n ≠ ⊤) ∧ (⋃ n, (H n : Set G)) = Set.univ) := by
  refine ⟨fun K hK I H h => fwd K hK H h, ?_, ?_, ?_⟩
  · intro K hK
    classical
    obtain ⟨J, hJ⟩ := hK K (fun x => Subgroup.zpowers (x : G)) (by
      intro x hx
      exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨⟨x, hx⟩, Subgroup.mem_zpowers x⟩))
    refine (Subgroup.fg_iff K).2 ⟨(J.image (fun x : K => (x : G)) : Set G), le_antisymm ?_ ?_,
      Finset.finite_toSet _⟩
    · rw [Subgroup.closure_le]
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
      exact x.2
    · refine hJ.trans ?_
      rw [Subgroup.closure_le]
      refine Set.iUnion₂_subset fun x hx => ?_
      have : Subgroup.zpowers (x : G)
          ≤ Subgroup.closure (J.image (fun x : K => (x : G)) : Set G) := by
        rw [Subgroup.zpowers_le]
        exact Subgroup.subset_closure (Finset.mem_image_of_mem _ hx)
      exact this
  · intro hG C hne hC proper hU
    obtain ⟨S0, hS0, hSf⟩ := (Subgroup.fg_iff _).1 (Group.fg_def.1 hG)
    obtain ⟨S, rfl⟩ := hSf.exists_finset_coe
    have dir : DirectedOn (fun M N : Subgroup G => (M : Set G) ⊆ N) C := hC.directedOn
    obtain ⟨M, hM, hSM⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun M : Subgroup G => (M : Set G)) hne dir (s := S) (by rw [hU]; exact Set.subset_univ _)
    apply proper M hM
    rw [eq_top_iff, ← hS0, Subgroup.closure_le]
    exact hSM
  · intro _ hG
    obtain ⟨g, hg⟩ := exists_surjective_nat G
    refine ⟨fun n => Subgroup.closure (g '' Set.Iio n), ?_, ?_, ?_⟩
    · intro a b h
      exact Subgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))
    · intro n h
      apply hG
      exact Group.fg_def.2 ((Subgroup.fg_iff _).2 ⟨_, h, (Set.finite_Iio n).image _⟩)
    · apply Set.eq_univ_of_forall
      intro x
      obtain ⟨k, rfl⟩ := hg x
      exact Set.mem_iUnion.2 ⟨k + 1, Subgroup.subset_closure ⟨k, Nat.lt_succ_self k, rfl⟩⟩

end Arche.Lessons.Sol.L2.B14
