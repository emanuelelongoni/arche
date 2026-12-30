import Mathlib
import Arche.Lessons.CertFour.PermCycles.Squares

/-!
Witnesses for false claims about permutations (parity, classes, subgroups of small index).
The points `1, ..., n` of the atoms are `0, ..., n - 1` here; permutations compose right first.
-/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L3.B21

open Equiv Equiv.Perm

/-- The products of two disjoint transpositions of `n` points. -/
def doubleTranspositions (n : ℕ) : Set (Perm (Fin n)) :=
  {σ | ∃ a b c d : Fin n, [a, b, c, d].Nodup ∧ σ = swap a b * swap c d}

/-- `grp.permutations.false-double-transpositions-generate-a4.witness` -/
theorem double_transpositions_witness :
    (∃ V : Subgroup (Perm (Fin 4)),
      (V : Set (Perm (Fin 4))) = insert 1 (doubleTranspositions 4) ∧
      Nat.card V = 4 ∧
      Subgroup.closure (doubleTranspositions 4) = V ∧
      V ≤ alternatingGroup (Fin 4) ∧ V ≠ alternatingGroup (Fin 4) ∧
      ∀ σ ∈ V, ¬ σ.IsThreeCycle) ∧
    (∀ (α : Type) [DecidableEq α] (a b c d e : α), [a, b, c, d, e].Nodup →
      (swap a b * swap c d) * (swap a b * swap d e) = swap c d * swap d e ∧
      (swap c d * swap d e) c = d ∧ (swap c d * swap d e) d = e ∧
      (swap c d * swap d e) e = c ∧
      ∀ x, x ≠ c → x ≠ d → x ≠ e → (swap c d * swap d e) x = x) ∧
    ¬ ∀ n : ℕ, 4 ≤ n →
      Subgroup.closure (doubleTranspositions n) = alternatingGroup (Fin n) := by
  have hD : ∀ σ : Perm (Fin 4), σ ∈ doubleTranspositions 4 ↔
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ σ = swap a b * swap c d := fun _ => Iff.rfl
  have dec : DecidablePred (· ∈ insert (1 : Perm (Fin 4)) (doubleTranspositions 4)) :=
    fun σ => decidable_of_iff (σ = 1 ∨
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ σ = swap a b * swap c d) Iff.rfl
  have hmul : ∀ x y : Perm (Fin 4),
      x ∈ insert (1 : Perm (Fin 4)) (doubleTranspositions 4) →
      y ∈ insert (1 : Perm (Fin 4)) (doubleTranspositions 4) →
      x * y ∈ insert (1 : Perm (Fin 4)) (doubleTranspositions 4) := by
    unfold doubleTranspositions; simp only [Set.mem_insert_iff]; decide +kernel
  have hinv : ∀ x : Perm (Fin 4),
      x ∈ insert (1 : Perm (Fin 4)) (doubleTranspositions 4) →
      x⁻¹ ∈ insert (1 : Perm (Fin 4)) (doubleTranspositions 4) := by
    unfold doubleTranspositions; simp only [Set.mem_insert_iff]; decide +kernel
  let V : Subgroup (Perm (Fin 4)) :=
    { carrier := insert 1 (doubleTranspositions 4)
      one_mem' := Set.mem_insert _ _
      mul_mem' := fun hx hy => hmul _ _ hx hy
      inv_mem' := fun hx => hinv _ hx }
  have hcard : Nat.card V = 4 := by
    let s : Finset (Perm (Fin 4)) := Finset.univ.filter (fun σ => σ = 1 ∨
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ σ = swap a b * swap c d)
    have : (V : Set (Perm (Fin 4))) = (s : Set (Perm (Fin 4))) := by
      ext σ
      simp only [s, Finset.coe_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    change Nat.card (V : Set (Perm (Fin 4))) = 4
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide +kernel
  have hcl : Subgroup.closure (doubleTranspositions 4) = V := by
    apply le_antisymm
    · rw [Subgroup.closure_le]; exact Set.subset_insert _ _
    · rintro x (rfl | hx)
      · exact one_mem _
      · exact Subgroup.subset_closure hx
  have hle : V ≤ alternatingGroup (Fin 4) := by
    intro x hx
    rcases hx with rfl | ⟨a, b, c, d, h, rfl⟩
    · exact one_mem _
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      rw [mem_alternatingGroup, map_mul, sign_swap h.1.1, sign_swap h.2.2.1]
      decide
  have hne : V ≠ alternatingGroup (Fin 4) := by
    intro h
    have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [← h, hcard] at h12
    omega
  have h3 : ∀ σ ∈ V, ¬ σ.IsThreeCycle := by
    intro σ hσ h
    have ho : orderOf (⟨σ, hσ⟩ : V) = 3 := by
      rw [Subgroup.orderOf_mk]; exact h.orderOf
    have := orderOf_dvd_natCard (⟨σ, hσ⟩ : V)
    rw [ho, hcard] at this
    omega
  refine ⟨⟨V, rfl, hcard, hcl, hle, hne, h3⟩, ?_, ?_⟩
  · intro α _ a b c d e h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at h
    obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := h
    have hd1 : Perm.Disjoint (swap a b) (swap c d) := by
      intro x
      by_cases hx : x = a ∨ x = b
      · right
        rcases hx with rfl | rfl
        · exact swap_apply_of_ne_of_ne hac had
        · exact swap_apply_of_ne_of_ne hbc hbd
      · left; rw [not_or] at hx; exact swap_apply_of_ne_of_ne hx.1 hx.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hd1.commute.eq, mul_assoc, ← mul_assoc (swap a b), swap_mul_self, one_mul]
    · simp [Perm.mul_apply, swap_apply_of_ne_of_ne hcd hce]
    · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hce) (Ne.symm hde)]
    · rw [Perm.mul_apply, swap_apply_right, swap_apply_right]
    · intro x h1 h2 h3
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h2]
  · intro h
    exact hne (hcl.symm.trans (h 4 le_rfl))

/-- A cycle of length `k` cannot be written with fewer than `k - 1` transpositions. -/
theorem le_length_of_swaps {n : ℕ} (σ : Perm (Fin n)) (hσ : σ.IsCycle)
    (L : List (Fin n × Fin n)) (hL : (L.map fun p => swap p.1 p.2).prod = σ) :
    σ.supportFinset.card ≤ L.length + 1 := by
  let f : (Fin n → ℚ) →ₗ[ℚ] (Fin L.length → ℚ) :=
    LinearMap.pi fun i =>
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) (L.get i).1 -
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) (L.get i).2
  obtain ⟨x, hx, hcyc⟩ := hσ
  have hinv : ∀ (M : List (Fin n × Fin n)) (g : Fin n → ℚ), (∀ p ∈ M, g p.1 = g p.2) →
      ∀ y, g ((M.map fun p => swap p.1 p.2).prod y) = g y := by
    intro M g
    induction M with
    | nil => intro _ y; rfl
    | cons p M ih =>
      intro h y
      rw [List.map_cons, List.prod_cons, Perm.mul_apply]
      have hs : ∀ z, g (swap p.1 p.2 z) = g z := by
        intro z
        have hp := h p List.mem_cons_self
        rcases eq_or_ne z p.1 with rfl | h1
        · rw [swap_apply_left, hp]
        rcases eq_or_ne z p.2 with rfl | h2
        · rw [swap_apply_right, hp]
        rw [swap_apply_of_ne_of_ne h1 h2]
      rw [hs]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) y
  have hker : ∀ g ∈ LinearMap.ker f, ∀ y ∈ σ.supportFinset, g y = g x := by
    intro g hg y hy
    have hg' : ∀ p ∈ L, g p.1 = g p.2 := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
      have := congrFun (LinearMap.mem_ker.1 hg) i
      simpa [f, sub_eq_zero] using this
    have h1 : ∀ y, g (σ y) = g y := fun y => hL ▸ hinv L g hg' y
    have h2 : ∀ (k : ℕ) (y), g ((σ ^ k) y) = g y := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih => intro y; rw [pow_succ, Perm.mul_apply, ih, h1]
    obtain ⟨k, hk⟩ := (hcyc (mem_supportFinset_iff.1 hy : σ y ≠ y)).exists_nat_pow_eq
    rw [← hk, h2]
  let r : LinearMap.ker f →ₗ[ℚ] (((σ.supportFinset)ᶜ : Finset (Fin n)) → ℚ) × ℚ :=
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.proj i.1) (LinearMap.proj x)).comp
      (LinearMap.ker f).subtype
  have hr : Function.Injective r := by
    intro g h e
    apply Subtype.ext
    funext y
    have e1 := congrArg Prod.fst e
    have e2 : g.1 x = h.1 x := congrArg Prod.snd e
    by_cases hy : y ∈ σ.supportFinset
    · rw [hker g.1 g.2 y hy, hker h.1 h.2 y hy, e2]
    · exact congrFun e1 ⟨y, Finset.mem_compl.2 hy⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective hr
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at h1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2 h3
  have h4 : σ.supportFinset.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  omega

/-- `grp.permutations.false-even-length-cycle-is-even.witness` -/
theorem even_length_cycle_witness :
    ((swap 0 1 : Perm (Fin 2)).IsCycle ∧ (swap 0 1 : Perm (Fin 2)).supportFinset.card = 2 ∧
      sign (swap 0 1 : Perm (Fin 2)) = -1) ∧
    ((finRotate 4).IsCycle ∧ (finRotate 4).supportFinset.card = 4 ∧ sign (finRotate 4) = -1 ∧
      finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧ finRotate 4 3 = 0) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)), σ.IsCycle →
      sign σ = (-1) ^ (σ.supportFinset.card - 1) ∧
      (∃ L : List (Fin n × Fin n), L.length = σ.supportFinset.card - 1 ∧
        (∀ p ∈ L, p.1 ≠ p.2) ∧ (L.map fun p => swap p.1 p.2).prod = σ) ∧
      (∀ L : List (Fin n × Fin n), (L.map fun p => swap p.1 p.2).prod = σ →
        σ.supportFinset.card - 1 ≤ L.length) ∧
      (Even σ.supportFinset.card → sign σ = -1) ∧
      (Odd σ.supportFinset.card → sign σ = 1)) ∧
    ¬ ∀ (n : ℕ) (σ : Perm (Fin n)), σ.IsCycle → Even σ.supportFinset.card → sign σ = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsw : sign (swap 0 1 : Perm (Fin 2)) = -1 := sign_swap h01
  have hc2 : (swap 0 1 : Perm (Fin 2)).supportFinset.card = 2 := card_supportFinset_swap h01
  refine ⟨⟨isCycle_swap h01, hc2, hsw⟩,
    ⟨isCycle_finRotate, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ?_, ?_⟩
  · intro n σ hσ
    have h2 := hσ.two_le_card_supportFinset
    have hs : sign σ = (-1) ^ (σ.supportFinset.card - 1) := by
      rw [hσ.sign]
      obtain ⟨m, hm⟩ : ∃ m, σ.supportFinset.card = m + 1 := ⟨σ.supportFinset.card - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_neg]
    refine ⟨hs, ?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx, _⟩ := id hσ
      have hlen : (toList σ x).length = σ.supportFinset.card := by
        rw [length_toList, hσ.cycleOf_eq hx]
      have hnd := nodup_toList σ x
      refine ⟨(toList σ x).zip (toList σ x).tail, ?_, ?_, ?_⟩
      · rw [List.length_zip, List.length_tail, hlen]; omega
      · rintro ⟨a, b⟩ hp
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hp
        rw [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at he
        intro hab
        have : a = b := hab
        have := (hnd.getElem_inj_iff).1 ((he.1.trans this).trans he.2.symm)
        omega
      · have e : (((toList σ x).zip (toList σ x).tail).map fun p => swap p.1 p.2)
            = List.zipWith swap (toList σ x) (toList σ x).tail := by
          rw [List.zip, List.map_zipWith]
        rw [e]
        change (toList σ x).formPerm = σ
        rw [formPerm_toList, hσ.cycleOf_eq hx]
    · intro L hL
      have := le_length_of_swaps σ hσ L hL
      omega
    · intro he
      rw [hs]
      apply Odd.neg_one_pow
      rcases he with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    · intro ho
      rw [hs]
      apply Even.neg_one_pow
      rcases ho with ⟨k, hk⟩
      exact ⟨k, by omega⟩
  · intro h
    have := h 2 (swap 0 1) (isCycle_swap h01) (by rw [hc2]; decide)
    rw [hsw] at this
    exact absurd this (by decide)

/-- A finite group of order `2 m` with `m` odd has a subgroup of index `2`. -/
theorem index_two_of_twice_odd (G : Type*) [Group G] [Finite G] (m : ℕ) (hm : Odd m)
    (hG : Nat.card G = 2 * m) : ∃ H : Subgroup G, H.index = 2 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 m)
  let f : G →* Perm G := MulAction.toPermHom G G
  have hf : ∀ x, f a x = a * x := fun _ => rfl
  have ha1 : a ≠ 1 := by
    intro h; rw [h, orderOf_one] at ha; omega
  have ho : orderOf (f a) = 2 := by
    rw [orderOf_injective f MulAction.toPerm_injective, ha]
  have hsupp : (f a).supportFinset = Finset.univ := by
    ext x
    simp only [mem_supportFinset_iff, Finset.mem_univ, iff_true, ne_eq]
    rw [hf]
    intro h
    exact ha1 (mul_right_cancel (h.trans (one_mul x).symm))
  obtain ⟨k, hk⟩ := cycleType_prime_order (σ := f a) (by rw [ho]; exact Nat.prime_two)
  rw [ho] at hk
  have hsum := sum_cycleType (f a)
  rw [hk, Multiset.sum_replicate, hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, hG,
    smul_eq_mul] at hsum
  have hkm : k + 1 = m := by omega
  have hs : sign (f a) = -1 := by
    rw [sign_of_cycleType, hk, Multiset.sum_replicate, Multiset.card_replicate, hkm, smul_eq_mul]
    apply Odd.neg_one_pow
    obtain ⟨j, hj⟩ := hm
    exact ⟨3 * j + 1, by omega⟩
  let g : G →* ℤˣ := sign.comp f
  have hsur : Function.Surjective g := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one g⟩
    · exact ⟨a, hs⟩
  refine ⟨g.ker, ?_⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsur, Subgroup.card_top,
    Nat.card_eq_fintype_card]
  rfl

/-- `grp.permutations.false-even-order-has-index-two-subgroup.witness` -/
theorem even_order_index_two_witness :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2) ∧
    (∀ (G : Type*) [Group G] [Finite G], Even (Nat.card G) → Nat.card G < 12 →
      ∃ H : Subgroup G, H.index = 2) ∧
    (∃ a : alternatingGroup (Fin 4), orderOf a = 2 ∧ (Subgroup.zpowers a).index = 6) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 → ∀ g : G, g ^ 2 ∈ H) ∧
    (∀ x : alternatingGroup (Fin 4),
      (∃ y : alternatingGroup (Fin 4), y ^ 2 = x) ↔ x = 1 ∨ orderOf x = 3) ∧
    Nat.card {x : alternatingGroup (Fin 4) // ∃ y : alternatingGroup (Fin 4), y ^ 2 = x} = 9 ∧
    Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} = 8 ∧
    (∀ (G : Type*) [Group G] [Finite G] (m : ℕ), Odd m → Nat.card G = 2 * m →
      ∃ H : Subgroup G, H.index = 2) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → ∃ H : Subgroup G, H.index = 2 := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h3 : ∀ x : alternatingGroup (Fin 4), orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := by
    intro x
    constructor
    · intro h
      refine ⟨h ▸ pow_orderOf_eq_one x, ?_⟩
      rintro rfl
      rw [orderOf_one] at h
      omega
    · rintro ⟨h1, h2⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime h1 h2
  have hsq : ∀ x : alternatingGroup (Fin 4),
      (∃ y : alternatingGroup (Fin 4), y ^ 2 = x) ↔ x = 1 ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by
    decide +kernel
  have c9 : Nat.card {x : alternatingGroup (Fin 4) // ∃ y : alternatingGroup (Fin 4), y ^ 2 = x}
      = 9 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hno : ∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2 := by
    intro H hH
    have h6 : Nat.card H = 6 := by
      have := H.card_mul_index
      rw [hH, h12] at this
      omega
    have hle : Nat.card {x : alternatingGroup (Fin 4) // ∃ y : alternatingGroup (Fin 4), y ^ 2 = x}
        ≤ Nat.card H := by
      refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_⟩) ?_
      · obtain ⟨y, hy⟩ := x.2
        exact hy ▸ Subgroup.sq_mem_of_index_two hH y
      · intro x y h
        exact Subtype.ext (congrArg (fun z : H => (z : alternatingGroup (Fin 4))) h)
    omega
  refine ⟨h12, hno, ?_, ?_, fun G _ H hH g => Subgroup.sq_mem_of_index_two hH g, ?_, c9, ?_,
    fun G _ _ m hm hG => index_two_of_twice_odd G m hm hG, ?_⟩
  · intro G _ _ he hlt
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h2 : ∀ k : ℕ, Nat.card G = 2 ^ (k + 1) → ∃ H : Subgroup G, H.index = 2 := by
      intro k hk
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := k)
        (hk ▸ pow_dvd_pow 2 (Nat.le_succ k))
      refine ⟨H, ?_⟩
      have := H.card_mul_index
      rw [hH, hk, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    obtain ⟨r, hr⟩ := he
    have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact index_two_of_twice_odd G 1 (by decide) (by omega)
    · exact h2 1 (by rw [hr]; rfl)
    · exact index_two_of_twice_odd G 3 (by decide) (by omega)
    · exact h2 2 (by rw [hr]; rfl)
    · exact index_two_of_twice_odd G 5 (by decide) (by omega)
  · have hm : swap (0 : Fin 4) 1 * swap 2 3 ∈ alternatingGroup (Fin 4) := by
      rw [mem_alternatingGroup]; decide
    have ho : orderOf (⟨_, hm⟩ : alternatingGroup (Fin 4)) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine orderOf_eq_prime (Subtype.ext ?_) (fun h => ?_)
      · change (swap (0 : Fin 4) 1 * swap 2 3) ^ 2 = 1
        decide
      · have h' : swap (0 : Fin 4) 1 * swap 2 3 = 1 := congrArg Subtype.val h
        exact absurd h' (by decide)
    refine ⟨_, ho, ?_⟩
    have := (Subgroup.zpowers (⟨_, hm⟩ : alternatingGroup (Fin 4))).card_mul_index
    rw [Nat.card_zpowers, ho, h12] at this
    omega
  · intro x
    rw [h3]
    exact hsq x
  · rw [Nat.card_congr (Equiv.subtypeEquivRight h3), Nat.card_eq_fintype_card]
    decide +kernel
  · intro h
    obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) (by rw [h12]; decide)
    exact hno H hH

/-- `grp.permutations.false-even-order-means-odd.witness` -/
theorem even_order_witness :
    (orderOf (swap 0 1 * swap 2 3 : Perm (Fin 4)) = 2 ∧
      (swap 0 1 : Perm (Fin 4)).IsSwap ∧ (swap 2 3 : Perm (Fin 4)).IsSwap ∧
      sign (swap 0 1 * swap 2 3 : Perm (Fin 4)) = 1) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)),
      orderOf σ = σ.cycleType.lcm ∧
      sign σ = (-1) ^ (σ.cycleType.filter Even).card ∧
      ((∃ ℓ ∈ σ.cycleType, Even ℓ) → Even (orderOf σ)) ∧
      (sign σ = -1 ↔ Odd (σ.cycleType.filter Even).card) ∧
      (Odd (orderOf σ) → (∀ ℓ ∈ σ.cycleType, Odd ℓ) ∧ sign σ = 1)) ∧
    ¬ ∀ (n : ℕ) (σ : Perm (Fin n)), Even (orderOf σ) → sign σ = -1 := by
  have ho : orderOf (swap 0 1 * swap 2 3 : Perm (Fin 4)) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hs : sign (swap 0 1 * swap 2 3 : Perm (Fin 4)) = 1 := by decide
  refine ⟨⟨ho, ⟨0, 1, by decide, rfl⟩, ⟨2, 3, by decide, rfl⟩, hs⟩, ?_, ?_⟩
  · intro n σ
    have hsign : sign σ = (-1) ^ (σ.cycleType.filter Even).card := by
      rw [sign_of_cycleType']
      induction σ.cycleType using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons]
        rcases Nat.even_or_odd a with h | h
        · rw [ite_eq_left h, h.neg_one_pow, Multiset.card_add, Multiset.card_singleton,
            pow_add, pow_one]
        · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), h.neg_one_pow, neg_neg, one_mul, zero_add]
    have hl := (lcm_cycleType σ).symm
    have hev : (∃ ℓ ∈ σ.cycleType, Even ℓ) → Even (orderOf σ) := by
      rintro ⟨ℓ, hℓ, he⟩
      rw [even_iff_two_dvd] at he ⊢
      exact he.trans (hl ▸ Multiset.dvd_lcm hℓ)
    refine ⟨hl, hsign, hev, ?_, ?_⟩
    · rw [hsign]
      exact neg_one_pow_eq_neg_one_iff_odd (by decide)
    · intro hodd
      have hall : ∀ ℓ ∈ σ.cycleType, ¬ Even ℓ := fun ℓ hℓ he =>
        Nat.not_even_iff_odd.2 hodd (hev ⟨ℓ, hℓ, he⟩)
      refine ⟨fun ℓ hℓ => Nat.not_even_iff_odd.1 (hall ℓ hℓ), ?_⟩
      rw [hsign, Multiset.filter_eq_nil.2 hall, Multiset.card_zero, pow_zero]
  · intro h
    have := h 4 (swap 0 1 * swap 2 3) (by rw [ho]; decide)
    rw [hs] at this
    exact absurd this (by decide)

/-- `grp.permutations.false-every-class-splits.witness` -/
theorem every_class_splits_witness :
    let d₁ : Perm (Fin 4) := swap 0 1 * swap 2 3
    let d₂ : Perm (Fin 4) := swap 0 2 * swap 1 3
    let d₃ : Perm (Fin 4) := swap 0 3 * swap 1 2
    let g : Perm (Fin 4) := swap 0 2 * swap 2 1
    let h : Perm (Fin 4) := swap 0 1 * swap 1 2
    (g 0 = 2 ∧ g 2 = 1 ∧ g 1 = 0 ∧ h 0 = 1 ∧ h 1 = 2 ∧ h 2 = 0) ∧
    (sign g = 1 ∧ sign h = 1 ∧ g * d₁ * g⁻¹ = d₂ ∧ h * d₁ * h⁻¹ = d₃) ∧
    (d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧ sign d₁ = 1) ∧
    (∀ x : Perm (Fin 4), (∃ τ : Perm (Fin 4), τ * d₁ * τ⁻¹ = x) ↔ x = d₁ ∨ x = d₂ ∨ x = d₃) ∧
    (∀ x : Perm (Fin 4), (∃ π ∈ alternatingGroup (Fin 4), π * d₁ * π⁻¹ = x) ↔
      x = d₁ ∨ x = d₂ ∨ x = d₃) ∧
    (sign (swap 0 1 : Perm (Fin 4)) = -1 ∧ swap 0 1 * d₁ = d₁ * swap 0 1) ∧
    (∀ (n : ℕ) (σ ρ : Perm (Fin n)), sign ρ = -1 → ρ * σ = σ * ρ →
      ∀ τ : Perm (Fin n), ∃ π ∈ alternatingGroup (Fin n), π * σ * π⁻¹ = τ * σ * τ⁻¹) ∧
    ¬ ∀ (n : ℕ) (σ : Perm (Fin n)), σ ∈ alternatingGroup (Fin n) →
      ∃ x y : Perm (Fin n), IsConj σ x ∧ IsConj σ y ∧
        (¬ ∃ π ∈ alternatingGroup (Fin n), π * x * π⁻¹ = y) ∧
        ∀ z, IsConj σ z → (∃ π ∈ alternatingGroup (Fin n), π * x * π⁻¹ = z) ∨
          (∃ π ∈ alternatingGroup (Fin n), π * y * π⁻¹ = z) := by
  intro d₁ d₂ d₃ g h
  have gen : ∀ (n : ℕ) (σ ρ : Perm (Fin n)), sign ρ = -1 → ρ * σ = σ * ρ →
      ∀ τ : Perm (Fin n), ∃ π ∈ alternatingGroup (Fin n), π * σ * π⁻¹ = τ * σ * τ⁻¹ := by
    intro n σ ρ hρ hc τ
    rcases Int.units_eq_one_or (sign τ) with hτ | hτ
    · exact ⟨τ, mem_alternatingGroup.2 hτ, rfl⟩
    · refine ⟨τ * ρ, mem_alternatingGroup.2 (by rw [map_mul, hτ, hρ]; decide), ?_⟩
      have : ρ * σ * ρ⁻¹ = σ := by rw [hc, mul_inv_cancel_right]
      calc τ * ρ * σ * (τ * ρ)⁻¹ = τ * (ρ * σ * ρ⁻¹) * τ⁻¹ := by group
        _ = τ * σ * τ⁻¹ := by rw [this]
  have hg : sign g = 1 := by decide
  have hh : sign h = 1 := by decide
  have e2 : g * d₁ * g⁻¹ = d₂ := by decide
  have e3 : h * d₁ * h⁻¹ = d₃ := by decide
  have hcl : ∀ τ : Perm (Fin 4), τ * d₁ * τ⁻¹ = d₁ ∨ τ * d₁ * τ⁻¹ = d₂ ∨ τ * d₁ * τ⁻¹ = d₃ := by
    decide +kernel
  have ha : ∀ x : Perm (Fin 4), (x = d₁ ∨ x = d₂ ∨ x = d₃) →
      ∃ π ∈ alternatingGroup (Fin 4), π * d₁ * π⁻¹ = x := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨1, one_mem _, by group⟩
    · exact ⟨g, mem_alternatingGroup.2 hg, e2⟩
    · exact ⟨h, mem_alternatingGroup.2 hh, e3⟩
  have hodd : sign (swap 0 1 : Perm (Fin 4)) = -1 := by decide
  have hcomm : swap 0 1 * d₁ = d₁ * swap 0 1 := by decide
  refine ⟨by decide, ⟨hg, hh, e2, e3⟩, by decide, ?_, ?_, ⟨hodd, hcomm⟩, gen, ?_⟩
  · intro x
    constructor
    · rintro ⟨τ, rfl⟩; exact hcl τ
    · intro hx
      obtain ⟨π, _, e⟩ := ha x hx
      exact ⟨π, e⟩
  · intro x
    constructor
    · rintro ⟨π, _, rfl⟩; exact hcl π
    · exact ha x
  · intro H
    obtain ⟨x, y, hx, hy, hne, _⟩ := H 4 d₁ (mem_alternatingGroup.2 (by decide))
    obtain ⟨a, ha'⟩ := isConj_iff.1 hx
    obtain ⟨b, hb⟩ := isConj_iff.1 hy
    obtain ⟨p, hp, ep⟩ := gen 4 d₁ (swap 0 1) hodd hcomm a
    obtain ⟨q, hq, eq⟩ := gen 4 d₁ (swap 0 1) hodd hcomm b
    refine hne ⟨q * p⁻¹, mul_mem hq (inv_mem hp), ?_⟩
    rw [← ha', ← hb, ← ep, ← eq]
    group

/-- `grp.permutations.false-every-even-permutation-is-a-square.witness` -/
theorem even_not_square_witness :
    let c : Perm (Fin 6) := swap 0 1 * swap 1 2 * swap 2 3
    let t : Perm (Fin 6) := swap 4 5
    let σ : Perm (Fin 6) := c * t
    (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3 ∧ c 3 = 0 ∧ c.IsCycle ∧ t.IsCycle ∧ c.Disjoint t ∧
      σ.cycleType = {4, 2} ∧ sign σ = 1 ∧ ¬ ∃ τ : Perm (Fin 6), τ ^ 2 = σ) ∧
    (∀ n : ℕ, n ≤ 5 → ∀ π : Perm (Fin n), sign π = 1 → ∃ τ : Perm (Fin n), τ ^ 2 = π) ∧
    (∀ π : Perm (Fin 6), (sign π = 1 ∧ ¬ ∃ τ : Perm (Fin 6), τ ^ 2 = π) ↔
      π.cycleType = {4, 2}) ∧
    (∀ (n : ℕ) (τ : Perm (Fin n)), sign (τ ^ 2) = 1) ∧
    (¬ ∃ H : Subgroup (Perm (Fin 6)),
      (H : Set (Perm (Fin 6))) = {π | ∃ τ : Perm (Fin 6), τ ^ 2 = π}) ∧
    ¬ ∀ (n : ℕ) (π : Perm (Fin n)), sign π = 1 → ∃ τ : Perm (Fin n), τ ^ 2 = π := by
  intro c t σ
  have crit : ∀ (n : ℕ) (π : Perm (Fin n)), (∃ τ : Perm (Fin n), τ ^ 2 = π) ↔
      ∀ ℓ : ℕ, Even ℓ → Even (π.cycleType.count ℓ) := by
    intro n π
    rw [← Arche.Lessons.CertFour.PermCycles.Squares.squareEachCycleThenInterleave]
    exact ⟨fun ⟨τ, h⟩ => ⟨τ, h.symm⟩, fun ⟨τ, h⟩ => ⟨τ, h.symm⟩⟩
  have key : ∀ (n : ℕ), n ≤ 6 → ∀ π : Perm (Fin n), sign π = 1 →
      (¬ ∃ τ : Perm (Fin n), τ ^ 2 = π) → n = 6 ∧ π.cycleType = {4, 2} := by
    intro n hn π hs hns
    have hsum : π.cycleType.sum ≤ n := by
      rw [sum_cycleType]
      exact (Finset.card_le_univ _).trans (by simp)
    have hsplit : π.cycleType =
        Multiset.replicate (π.cycleType.count 2) 2 + Multiset.replicate (π.cycleType.count 3) 3 +
        Multiset.replicate (π.cycleType.count 4) 4 + Multiset.replicate (π.cycleType.count 5) 5 +
        Multiset.replicate (π.cycleType.count 6) 6 := by
      ext ℓ
      simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases hℓ : ℓ ∈ π.cycleType
      · have h1 := two_le_of_mem_cycleType hℓ
        have h2 : ℓ ≤ 6 := (Multiset.le_sum_of_mem hℓ).trans (hsum.trans hn)
        interval_cases ℓ <;> simp
      · rw [Multiset.count_eq_zero.2 hℓ]
        have z : ∀ k, ℓ = k → π.cycleType.count k = 0 := fun k h =>
          h ▸ Multiset.count_eq_zero.2 hℓ
        symm
        simp only [Nat.add_eq_zero_iff, ite_eq_right_iff]
        exact ⟨⟨⟨⟨fun h => z 2 h.symm, fun h => z 3 h.symm⟩, fun h => z 4 h.symm⟩,
          fun h => z 5 h.symm⟩, fun h => z 6 h.symm⟩
    have hs' : Even (π.cycleType.sum + π.cycleType.card) := by
      rw [sign_of_cycleType] at hs
      exact (neg_one_pow_eq_one_iff_even (by decide)).1 hs
    rw [hsplit] at hsum hs'
    simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.card_add,
      Multiset.card_replicate, smul_eq_mul] at hsum hs'
    have hodd : ¬ (Even (π.cycleType.count 2) ∧ Even (π.cycleType.count 4) ∧
        Even (π.cycleType.count 6)) := by
      rintro ⟨h2, h4, h6⟩
      apply hns
      rw [crit]
      intro ℓ he
      by_cases hℓ : ℓ ∈ π.cycleType
      · have h1 := two_le_of_mem_cycleType hℓ
        have h3 : ℓ ≤ 6 := (Multiset.le_sum_of_mem hℓ).trans
          ((sum_cycleType π ▸ (Finset.card_le_univ _).trans (by simp)).trans hn)
        interval_cases ℓ
        · exact h2
        · exact absurd he (by decide)
        · exact h4
        · exact absurd he (by decide)
        · exact h6
      · rw [Multiset.count_eq_zero.2 hℓ]; exact Even.zero
    simp only [Nat.even_iff] at hodd hs'
    have r : π.cycleType.count 2 = 1 ∧ π.cycleType.count 3 = 0 ∧ π.cycleType.count 4 = 1 ∧
        π.cycleType.count 5 = 0 ∧ π.cycleType.count 6 = 0 ∧ n = 6 := by
      have hp : (π.cycleType.count 2 + π.cycleType.count 4 + π.cycleType.count 6) % 2 = 0 := by
        omega
      have b2 : π.cycleType.count 2 ≤ 3 := by omega
      have b4 : π.cycleType.count 4 ≤ 1 := by omega
      have b6 : π.cycleType.count 6 ≤ 1 := by omega
      generalize π.cycleType.count 2 = a2 at *
      generalize π.cycleType.count 4 = a4 at *
      generalize π.cycleType.count 6 = a6 at *
      interval_cases a2 <;> interval_cases a4 <;> interval_cases a6 <;> omega
    obtain ⟨r2, r3, r4, r5, r6, r7⟩ := r
    refine ⟨r7, ?_⟩
    rw [hsplit, r2, r3, r4, r5, r6]
    decide
  have hc : c.IsCycle := by
    have h : ∀ y : Fin 6, c y ≠ y → ∃ k : Fin 4, (c ^ (k : ℕ)) 0 = y := by decide
    refine ⟨0, by decide, fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := h y hy
    exact ⟨(k : ℕ), by rw [zpow_natCast]; exact hk⟩
  have ht : t.IsCycle := isCycle_swap (by decide)
  have hd : c.Disjoint t := by
    intro x
    revert x
    decide
  have hct : σ.cycleType = {4, 2} := by decide
  have hs : sign σ = 1 := by decide
  have hns : ∀ π : Perm (Fin 6), π.cycleType = {4, 2} →
      sign π = 1 ∧ ¬ ∃ τ : Perm (Fin 6), τ ^ 2 = π := by
    intro π h
    refine ⟨by rw [sign_of_cycleType, h]; decide, fun hsq => ?_⟩
    have := (crit 6 π).1 hsq 4 (by decide)
    rw [h] at this
    exact absurd this (by decide)
  have h5 : ∀ n : ℕ, n ≤ 5 → ∀ π : Perm (Fin n), sign π = 1 → ∃ τ : Perm (Fin n), τ ^ 2 = π := by
    intro n hn π h
    by_contra hh
    have := (key n (by omega) π h hh).1
    omega
  refine ⟨⟨by decide, by decide, by decide, by decide, hc, ht, hd, hct, hs, (hns σ hct).2⟩,
    h5, ?_, ?_, ?_, ?_⟩
  · intro π
    constructor
    · rintro ⟨h1, h2⟩; exact (key 6 le_rfl π h1 h2).2
    · exact hns π
  · intro n τ
    rw [map_pow]
    exact Int.units_sq _
  · rintro ⟨H, hH⟩
    have mem : ∀ π, π ∈ H ↔ ∃ τ : Perm (Fin 6), τ ^ 2 = π := by
      intro π
      rw [← SetLike.mem_coe, hH]; rfl
    have h3 : alternatingGroup (Fin 6) ≤ H := by
      rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
      intro π hπ
      rw [SetLike.mem_coe, mem]
      refine ⟨π ^ 2, ?_⟩
      have h : π ^ 3 = 1 := hπ.orderOf ▸ pow_orderOf_eq_one π
      rw [← pow_mul, pow_succ, h, one_mul]
    exact (hns σ hct).2 ((mem σ).1 (h3 (mem_alternatingGroup.2 hs)))
  · intro h
    exact (hns σ hct).2 (h 6 σ hs)

/-- `grp.permutations.false-every-hom-from-sn-factors-through-the-sign.witness` -/
theorem hom_factors_through_sign_witness :
    (¬ ∃ ψ : ℤˣ → Perm (Fin 3), ∀ x, MonoidHom.id (Perm (Fin 3)) x = ψ (sign x)) ∧
    (sign (1 : Perm (Fin 3)) = sign (finRotate 3) ∧
      finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 ∧
      (1 : Perm (Fin 3)) ≠ finRotate 3) ∧
    (∀ (n : ℕ) (A : Type*) [CommGroup A] (φ : Perm (Fin n) →* A) (π τ : Perm (Fin n)),
      φ (π * τ * π⁻¹) = φ π * φ τ * (φ π)⁻¹ ∧ φ π * φ τ * (φ π)⁻¹ = φ τ) ∧
    ((swap 0 1 : Perm (Fin 3)) ≠ swap 0 2 ∧ (swap 0 1 : Perm (Fin 3)) ≠ swap 1 2 ∧
      (swap 0 2 : Perm (Fin 3)) ≠ swap 1 2 ∧
      ∀ τ : Perm (Fin 3), τ.IsSwap → τ = swap 0 1 ∨ τ = swap 0 2 ∨ τ = swap 1 2) ∧
    ¬ ∀ (n : ℕ) (G : Type) [Group G] (φ : Perm (Fin n) →* G),
      ∃ ψ : ℤˣ →* G, φ = ψ.comp sign := by
  have hs : sign (1 : Perm (Fin 3)) = sign (finRotate 3) := by decide
  have hne : (1 : Perm (Fin 3)) ≠ finRotate 3 := by decide
  have hno : ¬ ∃ ψ : ℤˣ → Perm (Fin 3), ∀ x, MonoidHom.id (Perm (Fin 3)) x = ψ (sign x) := by
    rintro ⟨ψ, h⟩
    apply hne
    have h1 := h 1
    have h2 := h (finRotate 3)
    rw [MonoidHom.id_apply] at h1 h2
    rw [h1, h2, hs]
  refine ⟨hno, ⟨hs, by decide, by decide, by decide, hne⟩, ?_, ?_, ?_⟩
  · intro n A _ φ π τ
    exact ⟨by rw [map_mul, map_mul, map_inv], by rw [mul_comm (φ π), mul_inv_cancel_right]⟩
  · refine ⟨by decide, by decide, by decide, ?_⟩
    rintro τ ⟨x, y, h, rfl⟩
    revert x y
    decide
  · intro h
    obtain ⟨ψ, hψ⟩ := h 3 (Perm (Fin 3)) (MonoidHom.id _)
    exact hno ⟨ψ, fun x => DFunLike.congr_fun hψ x⟩

/-- The elements of the subgroup generated by `(1 2)` and `(3 4)`. -/
def kleinW : Finset (Perm (Fin 4)) := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}

/-- The identity and the three double transpositions. -/
def kleinV : Finset (Perm (Fin 4)) :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

/-- `grp.permutations.false-every-klein-four-in-s4-is-normal.witness` -/
theorem klein_four_not_normal_witness :
    (∃ W V : Subgroup (Perm (Fin 4)),
      (∀ x, x ∈ W ↔ x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3) ∧
      (∀ x, x ∈ V ↔ x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨
        x = swap 0 3 * swap 1 2) ∧
      Nat.card W = 4 ∧ (∀ a ∈ W, ∀ b ∈ W, a * b = b * a) ∧ (∀ a ∈ W, a ≠ 1 → orderOf a = 2) ∧
      IsKleinFour W ∧ IsKleinFour V ∧ Nonempty (W ≃* V) ∧
      V.Normal ∧ ¬ W.Normal ∧
      Nat.card {x : W // (x : Perm (Fin 4)).IsSwap} = 2) ∧
    ((swap 0 1 : Perm (Fin 4)).Disjoint (swap 2 3) ∧ orderOf (swap 0 1 : Perm (Fin 4)) = 2 ∧
      orderOf (swap 2 3 : Perm (Fin 4)) = 2) ∧
    (swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ : Perm (Fin 4)) = swap 2 1 ∧
    Nat.card {x : Perm (Fin 4) // IsConj (swap 0 1) x} = 6 ∧
    ¬ ∀ H : Subgroup (Perm (Fin 4)), IsKleinFour H → H.Normal := by
  let W : Subgroup (Perm (Fin 4)) :=
    { carrier := (kleinW : Set (Perm (Fin 4)))
      one_mem' := by decide
      mul_mem' := fun {a b} ha hb =>
        (by decide : ∀ a ∈ kleinW, ∀ b ∈ kleinW, a * b ∈ kleinW) a ha b hb
      inv_mem' := fun {a} ha => (by decide : ∀ a ∈ kleinW, a⁻¹ ∈ kleinW) a ha }
  let V : Subgroup (Perm (Fin 4)) :=
    { carrier := (kleinV : Set (Perm (Fin 4)))
      one_mem' := by decide
      mul_mem' := fun {a b} ha hb =>
        (by decide : ∀ a ∈ kleinV, ∀ b ∈ kleinV, a * b ∈ kleinV) a ha b hb
      inv_mem' := fun {a} ha => (by decide : ∀ a ∈ kleinV, a⁻¹ ∈ kleinV) a ha }
  have mW : ∀ x, x ∈ W ↔ x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3 := by
    intro x
    change x ∈ kleinW ↔ _
    simp [kleinW]
  have mV : ∀ x, x ∈ V ↔ x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨
      x = swap 0 3 * swap 1 2 := by
    intro x
    change x ∈ kleinV ↔ _
    simp [kleinV]
  have cW : Nat.card W = 4 := by
    change Nat.card kleinW = 4
    rw [Nat.card_eq_finsetCard]; decide
  have cV : Nat.card V = 4 := by
    change Nat.card kleinV = 4
    rw [Nat.card_eq_finsetCard]; decide
  have commW : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a := fun a ha b hb =>
    (by decide : ∀ a ∈ kleinW, ∀ b ∈ kleinW, a * b = b * a) a ha b hb
  have sqW : ∀ a ∈ W, a * a = 1 := fun a ha =>
    (by decide : ∀ a ∈ kleinW, a * a = 1) a ha
  have sqV : ∀ a ∈ V, a * a = 1 := fun a ha =>
    (by decide : ∀ a ∈ kleinV, a * a = 1) a ha
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ordW : ∀ a ∈ W, a ≠ 1 → orderOf a = 2 := fun a ha h =>
    orderOf_eq_prime (by rw [pow_two]; exact sqW a ha) h
  have klein : ∀ (H : Subgroup (Perm (Fin 4))), Nat.card H = 4 → (∀ a ∈ H, a * a = 1) →
      IsKleinFour H := by
    intro H h4 hsq
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    refine ⟨h4, ?_⟩
    have hd : Monoid.exponent H ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun a => by
      apply Subtype.ext
      simpa [pow_two] using hsq a.1 a.2
    have h1 : Monoid.exponent H ≠ 1 := by
      rw [Ne, Monoid.exp_eq_one_iff]
      exact not_subsingleton H
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact absurd h h1
    · exact h
  have kW := klein W cW sqW
  have kV := klein V cV sqV
  have nV : V.Normal := by
    constructor
    intro a ha g
    exact (by decide +kernel : ∀ a ∈ kleinV, ∀ g : Perm (Fin 4), g * a * g⁻¹ ∈ kleinV) a ha g
  have nW : ¬ W.Normal := by
    intro h
    have h1 : swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ ∈ kleinW :=
      h.conj_mem (swap 0 1) ((mW _).2 (Or.inr (Or.inl rfl))) (swap 0 2)
    exact absurd h1 (by decide)
  have c2 : Nat.card {x : W // (x : Perm (Fin 4)).IsSwap} = 2 := by
    have e : ∀ x : Perm (Fin 4), (x ∈ W ∧ x.IsSwap) ↔ x ∈ ({swap 0 1, swap 2 3} : Finset _) := by
      intro x
      change (x ∈ kleinW ∧ ∃ a b : Fin 4, a ≠ b ∧ x = swap a b) ↔ _
      revert x
      decide +kernel
    rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ W) IsSwap).trans
      (Equiv.subtypeEquivRight e)), Nat.card_eq_finsetCard]
    decide
  refine ⟨⟨W, V, mW, mV, cW, commW, ordW, kW, kV, IsKleinFour.nonempty_mulEquiv,
    nV, nW, c2⟩,
    ?_, by decide, ?_, fun h => nW (h W kW)⟩
  · refine ⟨fun x => by revert x; decide, orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime (by decide) (by decide)⟩
  · have e : ∀ x : Perm (Fin 4), IsConj (swap 0 1) x ↔
        x ∈ Finset.univ.filter (fun x => ∃ c : Perm (Fin 4), c * swap 0 1 * c⁻¹ = x) := by
      intro x
      rw [Finset.mem_filter, isConj_iff]
      simp
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_finsetCard]
    decide +kernel

end Arche.Lessons.Sol.L3.B21
