import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.SubgroupLattice

open Set Subgroup

-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds
theorem meetsAndJoinsByIntersections {X : Type*} (I : Set (Set X))
    (closed : ∀ F ⊆ I, ⋂₀ F ∈ I) (F : Set I) :
    (∃ m : I, IsGLB F m) ∧ ∃ j : I, IsLUB F j := by
  have meet (F : Set I) : ∃ m : I, IsGLB F m := by
    let m : I := ⟨⋂₀ (Subtype.val '' F), closed _ (fun A h => by
      obtain ⟨a, _, rfl⟩ := h
      exact a.property)⟩
    refine ⟨m, ?_, ?_⟩
    · intro a ha x hx
      exact mem_sInter.mp hx a.val ⟨a, ha, rfl⟩
    · intro b hb x hx
      apply mem_sInter.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact hb ha hx
  obtain ⟨j, hj⟩ := meet (upperBounds F)
  refine ⟨meet F, j, ?_, ?_⟩
  · intro a ha
    exact hj.2 (fun u hu => hu ha)
  · intro u hu
    exact hj.1 hu

-- grp.foundations.order-isomorphism-preserves-bounds.proof-pull-back-an-upper-bound
theorem preserveJoin {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q)
    (S : Set P) (s : P) (h : IsLUB S s) : IsLUB (f '' S) (f s) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact f.monotone (h.1 hx)
  · intro u hu
    obtain ⟨t, rfl⟩ := f.surjective u
    apply f.monotone
    apply h.2
    intro x hx
    exact f.le_iff_le.mp (hu ⟨x, hx, rfl⟩)

theorem preserveMeet {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q)
    (S : Set P) (s : P) (h : IsGLB S s) : IsGLB (f '' S) (f s) :=
  preserveJoin f.dual S s h

variable {G : Type*} [Group G]

-- grp.foundations.subgroups-form-a-complete-lattice.proof-apply-the-intersection-theorem
theorem subgroupMeetAndJoinFromAbove {I : Type*} (H : I → Subgroup G) :
    ((⨅ i, H i : Subgroup G) : Set G) = ⋂ i, (H i : Set G) ∧
    ((⨆ i, H i : Subgroup G) : Set G) =
      ⋂₀ {s : Set G | ∃ K : Subgroup G, (K : Set G) = s ∧ ⋃ i, (H i : Set G) ⊆ s} := by
  constructor
  · ext x
    simp only [SetLike.mem_coe, mem_iInf, mem_iInter]
  · ext x
    rw [iSup_eq_closure H, SetLike.mem_coe, mem_closure, mem_sInter]
    constructor
    · intro h s hs
      obtain ⟨K, rfl, hs⟩ := hs
      exact h K hs
    · intro h K hK
      exact h _ ⟨K, rfl, hK⟩

-- grp.foundations.subgroups-form-a-complete-lattice.proof-build-the-join-from-products
theorem subgroupJoinByProducts {I : Type*} (H : I → Subgroup G) :
    ((⨆ i, H i : Subgroup G) : Set G) = {x : G | ∃ l : List G, (∀ a ∈ l, ∃ i, a ∈ H i) ∧ l.prod = x} := by
  have revInv (l : List G) : (l.reverse.map Inv.inv).prod = l.prod⁻¹ := by
    induction l with
    | nil => simp
    | cons h t ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.prod_cons, mul_inv_rev]
      simp
  let W : Subgroup G :=
    { carrier := {x : G | ∃ l : List G, (∀ a ∈ l, ∃ i, a ∈ H i) ∧ l.prod = x}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        refine ⟨u ++ v, ?_, List.prod_append ..⟩
        intro a ha
        rcases List.mem_append.mp ha with hl | hr
        · exact hu a hl
        · exact hv a hr
      inv_mem' := by
        rintro _ ⟨u, h, rfl⟩
        refine ⟨u.reverse.map Inv.inv, ?_, revInv u⟩
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        obtain ⟨i, hi⟩ := h b (List.mem_reverse.mp hb)
        exact ⟨i, (H i).inv_mem hi⟩ }
  have upper (i : I) : H i ≤ W := by
    intro x hx
    exact ⟨[x], fun a ha => ⟨i, List.mem_singleton.mp ha ▸ hx⟩, by simp⟩
  have contained (K : Subgroup G) (h : ∀ i, H i ≤ K) : W ≤ K := by
    rintro x ⟨l, hl, rfl⟩
    induction l with
    | nil => exact K.one_mem
    | cons a l ih =>
      obtain ⟨i, hi⟩ := hl a List.mem_cons_self
      exact K.mul_mem (h i hi) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  have eq : (⨆ i, H i) = W := le_antisymm (iSup_le upper) (contained _ (fun i => le_iSup H i))
  rw [eq]
  rfl

section Integers

private def multiples (n : ℕ) : AddSubgroup ℤ where
  carrier := {x | (n : ℤ) ∣ x}
  zero_mem' := dvd_zero _
  add_mem' := dvd_add
  neg_mem' := fun h => dvd_neg.mpr h

-- grp.foundations.lattice-of-z.proof-containment-is-divisibility
theorem multiplesOrder (m n : ℕ) : multiples m ≤ multiples n ↔ n ∣ m := by
  constructor
  · intro h
    have h' : (n : ℤ) ∣ (m : ℤ) := h (show (m : ℤ) ∈ multiples m from dvd_refl _)
    exact_mod_cast h'
  · intro h _ hx
    exact dvd_trans (by exact_mod_cast h) hx

theorem multiplesMeet (m n : ℕ) : multiples m ⊓ multiples n = multiples (Nat.lcm m n) := by
  ext x
  change ((m : ℤ) ∣ x ∧ (n : ℤ) ∣ x) ↔ (Nat.lcm m n : ℤ) ∣ x
  have lift (k : ℕ) : (k : ℤ) ∣ x ↔ k ∣ x.natAbs := by rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  rw [lift, lift, lift, Nat.lcm_dvd_iff]

private def sumMultiples (m n : ℕ) : AddSubgroup ℤ where
  carrier := {x | ∃ a b : ℤ, a * (m : ℤ) + b * (n : ℤ) = x}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by ring⟩

theorem multiplesJoinAsSums (m n : ℕ) : multiples m ⊔ multiples n = sumMultiples m n := by
  apply le_antisymm
  · apply sup_le
    · rintro x ⟨a, rfl⟩
      exact ⟨a, 0, by ring⟩
    · rintro x ⟨b, rfl⟩
      exact ⟨0, b, by ring⟩
  · rintro _ ⟨a, b, rfl⟩
    exact (multiples m ⊔ multiples n).add_mem
      ((show multiples m ≤ multiples m ⊔ multiples n from le_sup_left)
        (show a * (m : ℤ) ∈ multiples m from ⟨a, mul_comm ..⟩))
      ((show multiples n ≤ multiples m ⊔ multiples n from le_sup_right)
        (show b * (n : ℤ) ∈ multiples n from ⟨b, mul_comm ..⟩))

-- grp.foundations.lattice-of-z.proof-transport-gcd-and-lcm
private theorem lcmByPrimeBounds (m n k : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) :
    m ∣ k ∧ n ∣ k ↔ Nat.lcm m n ∣ k := by
  rw [← Nat.factorization_le_iff_dvd hm hk, ← Nat.factorization_le_iff_dvd hn hk,
    ← Nat.factorization_le_iff_dvd (Nat.lcm_ne_zero hm hn) hk, Nat.factorization_lcm hm hn]
  exact sup_le_iff.symm

private theorem gcdByPrimeBounds (m n k : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) :
    k ∣ m ∧ k ∣ n ↔ k ∣ Nat.gcd m n := by
  rw [← Nat.factorization_le_iff_dvd hk hm, ← Nat.factorization_le_iff_dvd hk hn,
    ← Nat.factorization_le_iff_dvd hk (Nat.gcd_ne_zero_left hm), Nat.factorization_gcd hm hn]
  exact le_inf_iff.symm

end Integers

section Maximal

def MaximalProper (M : Subgroup G) : Prop :=
  M ≠ ⊤ ∧ ∀ K : Subgroup G, M < K → K = ⊤

private theorem finiteSetFitsOneMember (S : Finset G) (C : Set (Subgroup G)) (ne : C.Nonempty)
    (directed : DirectedOn (· ≤ ·) C) (h : ∀ s ∈ S, ∃ K ∈ C, s ∈ K) :
    ∃ K ∈ C, ∀ s ∈ S, s ∈ K := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨K, hK⟩ := ne; exact ⟨K, hK, by simp⟩
  | insert x S hx ih =>
    obtain ⟨A, hA, hxA⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨B, hB, hSB⟩ := ih (fun s hs => h s (Finset.mem_insert_of_mem hs))
    obtain ⟨K, hK, leA, leB⟩ := directed A hA B hB
    refine ⟨K, hK, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact leA hxA
    · exact leB (hSB s hs)

private theorem properDirectedSup (S : Finset G) (generates : Subgroup.closure (S : Set G) = ⊤)
    (C : Set (Subgroup G)) (ne : C.Nonempty) (directed : DirectedOn (· ≤ ·) C)
    (proper : ∀ K ∈ C, K ≠ ⊤) : sSup C ≠ ⊤ := by
  intro top
  have h (s : G) (_ : s ∈ S) : ∃ K ∈ C, s ∈ K := by
    apply (mem_sSup_of_directedOn ne directed).mp
    rw [top]
    exact mem_top _
  obtain ⟨K, hK, hS⟩ := finiteSetFitsOneMember S C ne directed h
  have le : Subgroup.closure (S : Set G) ≤ K := (Subgroup.closure_le K).mpr hS
  rw [generates] at le
  exact proper K hK (top_le_iff.mp le)

-- grp.foundations.finitely-generated-has-maximal.proof-union-of-chain-stays-proper
theorem maximalByZorn (S : Finset G) (generates : Subgroup.closure (S : Set G) = ⊤)
    (H : Subgroup G) (proper : H ≠ ⊤) : ∃ M : Subgroup G, H ≤ M ∧ MaximalProper M := by
  classical
  let P : Set (Subgroup G) := {K | H ≤ K ∧ K ≠ ⊤}
  have bound (C : Set (Subgroup G)) (sub : C ⊆ P) (chain : IsChain (· ≤ ·) C)
      (K : Subgroup G) (hK : K ∈ C) : ∃ U ∈ P, ∀ A ∈ C, A ≤ U := by
    refine ⟨sSup C, ?_, fun _ h => le_sSup h⟩
    exact ⟨(sub hK).1.trans (le_sSup hK),
      properDirectedSup S generates C ⟨K, hK⟩ chain.directedOn (fun A h => (sub h).2)⟩
  obtain ⟨M, hM, maximal⟩ := zorn_le_nonempty₀ P bound H ⟨le_rfl, proper⟩
  refine ⟨M, hM, maximal.1.2, ?_⟩
  intro K gt
  by_contra ht
  exact (not_le_of_gt gt) (maximal.2 ⟨hM.trans gt.le, ht⟩ gt.le)

-- grp.foundations.finitely-generated-has-maximal.proof-enumerate-the-elements
theorem maximalByEnumeration (S : Finset G) (generates : Subgroup.closure (S : Set G) = ⊤)
    (H : Subgroup G) (proper : H ≠ ⊤) (g : ℕ → G) (onto : Function.Surjective g) :
    ∃ M : Subgroup G, H ≤ M ∧ MaximalProper M := by
  classical
  let step (K : Subgroup G) (x : G) := Subgroup.closure (insert x (K : Set G))
  have inStep (K : Subgroup G) (x : G) : x ∈ step K x := subset_closure (mem_insert _ _)
  let A : ℕ → Subgroup G := Nat.rec H (fun n K => if step K (g n) = ⊤ then K else step K (g n))
  have recursion (n : ℕ) :
      A (n + 1) = if step (A n) (g n) = ⊤ then A n else step (A n) (g n) := rfl
  have increasing : Monotone A := by
    apply monotone_nat_of_le_succ
    intro n
    rw [recursion]
    split
    · exact le_rfl
    · intro x hx
      exact subset_closure (mem_insert_of_mem _ hx)
  have stablyProper (n : ℕ) : A n ≠ ⊤ := by
    induction n with
    | zero => exact proper
    | succ n ih =>
      rw [recursion]
      split
      · exact ih
      · assumption
  let C := range A
  have directed : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨A (max i j), mem_range_self _, increasing (le_max_left _ _), increasing (le_max_right _ _)⟩
  let M := sSup C
  have grows (k : ℕ) : A k ≤ M := le_sSup (mem_range_self _)
  refine ⟨M, grows 0, properDirectedSup S generates C ⟨A 0, mem_range_self (f := A) 0⟩ directed ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact stablyProper i
  · intro K gt
    have hex : ∃ x ∈ K, x ∉ M := by
      by_contra no
      apply not_le_of_gt gt
      intro x hx
      by_contra hm
      exact no ⟨x, hx, hm⟩
    obtain ⟨x, hx, hxM⟩ := hex
    obtain ⟨n, rfl⟩ := onto x
    have rejected : step (A n) (g n) = ⊤ := by
      by_contra he
      have hm : g n ∈ A (n + 1) := by
        rw [recursion, ite_eq_right he]
        exact inStep _ _
      exact hxM (grows (n + 1) hm)
    have le : step (A n) (g n) ≤ K := by
      apply (Subgroup.closure_le K).mpr
      intro y hy
      rcases mem_insert_iff.mp hy with rfl | hm
      · exact hx
      · exact gt.le (grows n hm)
    rw [rejected] at le
    exact top_le_iff.mp le

-- grp.foundations.unique-maximal-subgroup.proof-element-outside-generates
theorem uniqueMaximalGivesGenerator [Fintype G] (M : Subgroup G) (maximal : MaximalProper M)
    (only : ∀ K : Subgroup G, MaximalProper K → K = M) :
    ∃ g : G, Subgroup.closure ({g} : Set G) = ⊤ := by
  classical
  have outside : ∃ g : G, g ∉ M := by
    by_contra he
    apply maximal.1
    apply top_le_iff.mp
    intro g _
    by_contra hm
    exact he ⟨g, hm⟩
  obtain ⟨g, hg⟩ := outside
  refine ⟨g, ?_⟩
  by_contra proper
  have full : Subgroup.closure ((Finset.univ : Finset G) : Set G) = ⊤ := by
    rw [Finset.coe_univ, ← Subgroup.coe_top, Subgroup.closure_eq]
  obtain ⟨K, le, hk⟩ := maximalByZorn Finset.univ full _ proper
  exact hg (only K hk ▸ le (subset_closure (mem_singleton g)))

end Maximal

section RationalMaximal

private def sumWithIntegerMultiples (M : AddSubgroup ℚ) (x : ℚ) : AddSubgroup ℚ where
  carrier := {q | ∃ m ∈ M, ∃ k : ℤ, q = m + (k : ℚ) * x}
  zero_mem' := ⟨0, M.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, k, rfl⟩ ⟨b, hb, l, rfl⟩
    exact ⟨a + b, M.add_mem ha hb, k + l, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, k, rfl⟩
    exact ⟨-a, M.neg_mem ha, -k, by push_cast; ring⟩

private theorem rationalDecomposition (M : AddSubgroup ℚ) (x : ℚ) (hx : x ∉ M)
    (maximal : ∀ K : AddSubgroup ℚ, M < K → K = ⊤) (q : ℚ) :
    ∃ m ∈ M, ∃ k : ℤ, q = m + (k : ℚ) * x := by
  let K := sumWithIntegerMultiples M x
  have bigger : M ≤ K := fun y hy => ⟨y, hy, 0, by simp⟩
  have notSmaller : ¬ K ≤ M := by
    intro le
    exact hx (le (show x ∈ K from ⟨0, M.zero_mem, 1, by simp⟩))
  have top := maximal K (lt_of_le_not_ge bigger notSmaller)
  exact (show q ∈ K by rw [top]; exact AddSubgroup.mem_top _)

private theorem positiveMultipleInRationalSubgroup (M : AddSubgroup ℚ) (x : ℚ)
    (write : ∀ q : ℚ, ∃ m ∈ M, ∃ k : ℤ, q = m + (k : ℚ) * x) :
    ∃ d : ℕ, 0 < d ∧ (d : ℚ) * x ∈ M := by
  obtain ⟨m, hm, k, eq⟩ := write (x / 2)
  have he : ((1 - 2 * k : ℤ) : ℚ) * x = m + m := by push_cast; linarith
  have hm' : ((1 - 2 * k : ℤ) : ℚ) * x ∈ M := he.symm ▸ M.add_mem hm hm
  let n : ℤ := 1 - 2 * k
  have ne : n ≠ 0 := by dsimp [n]; omega
  refine ⟨n.natAbs, Int.natAbs_pos.mpr ne, ?_⟩
  rcases le_or_gt 0 n with pos | neg
  · have hcast : (n.natAbs : ℚ) = (n : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) (show (n.natAbs : ℤ) = n by omega)
    rw [hcast]
    exact hm'
  · have hcast : (n.natAbs : ℚ) = -(n : ℚ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (Int.cast : ℤ → ℚ) (show (n.natAbs : ℤ) = -n by omega)
    rw [hcast, neg_mul]
    exact M.neg_mem hm'

-- grp.foundations.q-no-maximal-subgroup.proof-divide-the-missing-element
theorem rationalMaximalImpossibleA (M : AddSubgroup ℚ) (x : ℚ) (hx : x ∉ M)
    (maximal : ∀ K : AddSubgroup ℚ, M < K → K = ⊤) : False := by
  classical
  have write := rationalDecomposition M x hx maximal
  have some := positiveMultipleInRationalSubgroup M x write
  let d := Nat.find some
  obtain ⟨pos, hd⟩ := Nat.find_spec some
  have d0 : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt pos
  obtain ⟨m, hm, k, eq⟩ := write (x / d)
  have he : x = (d : ℚ) * m + (k : ℚ) * ((d : ℚ) * x) := by
    have e := (div_eq_iff d0).mp eq
    linear_combination e
  apply hx
  rw [he]
  have term1 := M.nsmul_mem hm d
  have term2 := M.zsmul_mem hd k
  exact M.add_mem (by simpa only [nsmul_eq_mul] using term1)
    (by simpa only [zsmul_eq_mul] using term2)

-- grp.foundations.q-no-maximal-subgroup.proof-a-multiple-of-everything
theorem rationalMaximalImpossibleB (M : AddSubgroup ℚ) (x : ℚ) (hx : x ∉ M)
    (maximal : ∀ K : AddSubgroup ℚ, M < K → K = ⊤) : False := by
  have write := rationalDecomposition M x hx maximal
  obtain ⟨d, pos, hd⟩ := positiveMultipleInRationalSubgroup M x write
  have d0 : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt pos
  have allScaled (y : ℚ) : (d : ℚ) * y ∈ M := by
    obtain ⟨m, hm, k, rfl⟩ := write y
    have he : (d : ℚ) * (m + (k : ℚ) * x) = (d : ℚ) * m + (k : ℚ) * ((d : ℚ) * x) := by ring
    rw [he]
    exact M.add_mem (by simpa only [nsmul_eq_mul] using M.nsmul_mem hm d)
      (by simpa only [zsmul_eq_mul] using M.zsmul_mem hd k)
  apply hx
  have owned := allScaled (x / d)
  rwa [mul_div_cancel₀ _ d0] at owned

end RationalMaximal

-- grp.foundations.finitely-many-subgroups.proof-union-of-cyclic-subgroups
theorem finiteOfFinitelyManySubgroups [Finite (Subgroup G)] : Finite G := by
  have periodic (g : G) : IsOfFinOrder g := by
    by_contra inf
    have zero := orderOf_eq_zero_iff.mpr inf
    let p (n : ℕ) := zpowers (g ^ ((n : ℤ) + 1))
    have noEqual (i j : ℕ) (less : i < j) : p i ≠ p j := by
      intro he
      have h : g ^ ((i : ℤ) + 1) ∈ p j := he ▸ mem_zpowers _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
      rw [← zpow_mul] at hk
      have hd := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr hk
      rw [zero, Nat.cast_zero, zero_dvd_iff] at hd
      have pos : 0 < (i : ℤ) + 1 := by omega
      have lt : (i : ℤ) + 1 < (j : ℤ) + 1 := by omega
      exact (not_le_of_gt lt) (Int.le_of_dvd pos ⟨k, by linarith⟩)
    have inj : Function.Injective p := by
      intro i j h
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (noEqual i j lt h).elim
      · exact eq
      · exact (noEqual j i gt h.symm).elim
    exact (Infinite.of_injective p inj).not_finite ‹Finite (Subgroup G)›
  let C : Set (Subgroup G) := range zpowers
  have hs : C.Finite := toFinite _
  have subFinite (K : Subgroup G) (hK : K ∈ C) : (K : Set G).Finite := by
    obtain ⟨g, rfl⟩ := hK
    exact Set.finite_coe_iff.mp (finite_zpowers.mpr (periodic g))
  have unionFinite := hs.biUnion subFinite
  have covered : (⋃ K ∈ C, (K : Set G)) = univ := by
    apply eq_univ_of_forall
    intro g
    exact mem_iUnion.mpr ⟨zpowers g, mem_iUnion.mpr ⟨mem_range_self g, mem_zpowers g⟩⟩
  rw [covered] at unionFinite
  exact Set.finite_univ_iff.mp unionFinite

section IntegerLattice

private theorem multiplesSurjective : Function.Surjective multiples := by
  intro H
  let := H.isAddCyclic
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_zsmul_surjective (G := H)
  refine ⟨g.val.natAbs, ?_⟩
  ext x
  have absDvd : (g.val.natAbs : ℤ) ∣ x ↔ g.val ∣ x := by
    simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  change ((g.val.natAbs : ℤ) ∣ x) ↔ x ∈ H
  rw [absDvd]
  constructor
  · rintro ⟨k, rfl⟩
    rw [mul_comm]
    have hm := H.zsmul_mem g.property k
    rwa [zsmul_eq_mul] at hm
  · intro hx
    obtain ⟨k, he⟩ := hg ⟨x, hx⟩
    have eq := congrArg Subtype.val he
    change k • g.val = x at eq
    rw [zsmul_eq_mul, mul_comm] at eq
    exact ⟨k, eq.symm⟩

private theorem multiplesInjective : Function.Injective multiples := by
  intro m n e
  exact Nat.dvd_antisymm ((multiplesOrder n m).mp e.symm.le) ((multiplesOrder m n).mp e.le)

-- Proof A extracts the gcd from the subgroup of sums before extracting a Bézout expression.
theorem multiplesJoinByIntegerSubgroups (m n : ℕ) :
    multiples m ⊔ multiples n = multiples (Nat.gcd m n) := by
  rw [multiplesJoinAsSums]
  obtain ⟨d, hd⟩ := multiplesSurjective (sumMultiples m n)
  have dividesLeft : d ∣ m := by
    apply (multiplesOrder m d).mp
    rw [hd, ← multiplesJoinAsSums]
    exact le_sup_left
  have dividesRight : d ∣ n := by
    apply (multiplesOrder n d).mp
    rw [hd, ← multiplesJoinAsSums]
    exact le_sup_right
  have largest : Nat.gcd m n ∣ d := by
    apply (multiplesOrder d (Nat.gcd m n)).mp
    rw [hd]
    rintro _ ⟨a, b, rfl⟩
    change (Nat.gcd m n : ℤ) ∣ a * (m : ℤ) + b * (n : ℤ)
    exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_left m n) a)
      (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_right m n) b)
  rw [← hd, Nat.dvd_antisymm (Nat.dvd_gcd dividesLeft dividesRight) largest]

-- Proof B compares bounds under the reverse divisibility correspondence.
theorem multiplesMeetByTransport (m n : ℕ) : multiples (Nat.lcm m n) = multiples m ⊓ multiples n := by
  apply le_antisymm
  · exact le_inf ((multiplesOrder _ _).mpr (Nat.dvd_lcm_left _ _))
      ((multiplesOrder _ _).mpr (Nat.dvd_lcm_right _ _))
  · obtain ⟨k, hk⟩ := multiplesSurjective (multiples m ⊓ multiples n)
    rw [← hk]
    apply (multiplesOrder _ _).mpr
    have dm := (multiplesOrder k m).mp (hk.symm ▸ (inf_le_left : multiples m ⊓ multiples n ≤ multiples m))
    have dn := (multiplesOrder k n).mp (hk.symm ▸ (inf_le_right : multiples m ⊓ multiples n ≤ multiples n))
    by_cases hm : m = 0
    · simp [hm]
      exact Nat.zero_dvd.mp (hm ▸ dm)
    by_cases hn : n = 0
    · simp [hn]
      exact Nat.zero_dvd.mp (hn ▸ dn)
    by_cases hz : k = 0
    · exact hz.symm ▸ dvd_zero _
    exact (lcmByPrimeBounds m n k hm hn hz).mp ⟨dm, dn⟩

theorem multiplesJoinByTransport (m n : ℕ) : multiples (Nat.gcd m n) = multiples m ⊔ multiples n := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := multiplesSurjective (multiples m ⊔ multiples n)
    rw [← hk]
    apply (multiplesOrder _ _).mpr
    have dm := (multiplesOrder m k).mp (hk.symm ▸ (le_sup_left : multiples m ≤ multiples m ⊔ multiples n))
    have dn := (multiplesOrder n k).mp (hk.symm ▸ (le_sup_right : multiples n ≤ multiples m ⊔ multiples n))
    by_cases hm : m = 0
    · simpa only [hm, Nat.gcd_zero_left] using dn
    by_cases hn : n = 0
    · simpa only [hn, Nat.gcd_zero_right] using dm
    have hk0 : k ≠ 0 := fun h => hm (Nat.zero_dvd.mp (h ▸ dm))
    exact (gcdByPrimeBounds m n k hm hn hk0).mp ⟨dm, dn⟩
  · exact sup_le ((multiplesOrder _ _).mpr (Nat.gcd_dvd_left _ _))
      ((multiplesOrder _ _).mpr (Nat.gcd_dvd_right _ _))

end IntegerLattice

section Examples

-- grp.foundations.pair-quarter-turns-and-rectangle
example : (List.range 4).map (fun n => n • (1 : ZMod 4)) = [0,1,2,3] ∧
    (List.range 4).map (fun n => n • (3 : ZMod 4)) = [0,3,2,1] ∧
    (2 : ℕ) • (2 : ZMod 4) = 0 := by decide

example : ((1,0) : ZMod 2 × ZMod 2) + (0,1) = (1,1) ∧
    (∀ x : ZMod 2 × ZMod 2, x + x = 0) := by decide

-- grp.foundations.eg-diagrams-of-z8-and-q8, the Z/8 chain
example : (List.range 8).map (fun n => n • (3 : ZMod 8)) = [0,3,6,1,4,7,2,5] ∧
    (List.range 8).map (fun n => n • (5 : ZMod 8)) = [0,5,2,7,4,1,6,3] ∧
    (List.range 8).map (fun n => n • (7 : ZMod 8)) = [0,7,6,5,4,3,2,1] ∧
    (List.range 4).map (fun n => n • (2 : ZMod 8)) = [0,2,4,6] ∧
    (List.range 4).map (fun n => n • (6 : ZMod 8)) = [0,6,4,2] ∧
    (List.range 2).map (fun n => n • (4 : ZMod 8)) = [0,4] := by decide

-- grp.foundations.eg-maximal-and-minimal-subgroups-of-z
theorem nonzeroMultiplesHaveProperNonzeroSubgroup (n : ℕ) (h : 0 < n) :
    (⊥ : AddSubgroup ℤ) < multiples (2 * n) ∧ multiples (2 * n) < multiples n := by
  constructor
  · apply bot_lt_iff_ne_bot.mpr
    intro he
    have mem : ((2 * n : ℕ) : ℤ) ∈ multiples (2 * n) := dvd_refl _
    rw [he, AddSubgroup.mem_bot] at mem
    omega
  · refine lt_of_le_not_ge ((multiplesOrder _ _).mpr ⟨2, mul_comm ..⟩) ?_
    intro he
    have bound := Nat.le_of_dvd h ((multiplesOrder _ _).mp he)
    omega

-- grp.foundations.eg-subspaces-of-r3, failure of closure for two incomparable lines
theorem sumOutsideDistinctSubspaces {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P Q : Submodule F V) (x y : V) (hx : x ∈ P) (hy : y ∈ Q) (hxQ : x ∉ Q) (hyP : y ∉ P) :
    x + y ∉ (P : Set V) ∪ Q := by
  rintro (h | h)
  · apply hyP
    have he := P.sub_mem h hx
    simpa only [add_sub_cancel_left] using he
  · apply hxQ
    have he := Q.sub_mem h hy
    simpa only [add_sub_cancel_right] using he

-- grp.foundations.false-closure-under-two-intersections-suffices, the cofinite tails
theorem cofiniteTailsHaveNoLowerBound (S : Set ℕ) (cofinite : Sᶜ.Finite)
    (bounds : ∀ n : ℕ, S ⊆ Ici (n + 1)) : False := by
  have empty : S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    have xx : x + 1 ≤ x := bounds x h
    omega
  rw [empty, Set.compl_empty] at cofinite
  exact Set.infinite_univ cofinite

-- x.grp.foundations.subgroup-lattice.17(a), the finite generators lie in a single stage
theorem increasingProperUnionIsProper (S : Finset G)
    (generates : Subgroup.closure (S : Set G) = ⊤)
    (A : ℕ → Subgroup G) (increasing : Monotone A) (proper : ∀ n, A n ≠ ⊤) :
    (⨆ n, A n) ≠ ⊤ := by
  rw [← sSup_range]
  apply properDirectedSup S generates (range A) ⟨A 0, mem_range_self (f := A) 0⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨A (max i j), mem_range_self _, increasing (le_max_left _ _), increasing (le_max_right _ _)⟩
  · rintro _ ⟨i, rfl⟩
    exact proper i

end Examples

end Arche.Lessons.Foundations.SubgroupLattice
