import Arche.Lessons.Next.N7Chains.Joins
import Arche.Lessons.ArithmeticFunctions.DivisorLattice

namespace Arche.Lessons.Next.N7Chains.Generate
open Finset Matchings.Mobius Shared

/-! ## Lists sorted by what they generate -/

section Hall
variable {G : Type*} [Group G]

/-- The lists whose members generate the subgroup `K`, counted in `K` or in `G`. -/
lemma tuples_eq (k : ℕ) (K : Subgroup G) :
    tuples k K = Nat.card {h : Fin k → G // Subgroup.closure (Set.range h) = K} := by
  have gen (h : Fin k → K) : (Subgroup.closure (Set.range h)).map K.subtype =
      Subgroup.closure (Set.range fun i => (h i : G)) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  have top : (⊤ : Subgroup K).map K.subtype = K := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine Nat.card_congr
    { toFun := fun h => ⟨fun i => (h.1 i : G), by rw [← gen, h.2, top]⟩
      invFun := fun h => ⟨fun i => ⟨h.1 i, h.2.le (Subgroup.subset_closure ⟨i, rfl⟩)⟩, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Subgroup.map_injective K.subtype_injective
  rw [gen, top]; exact h.2

variable [Finite G] [Fintype (Subgroup G)] [LocallyFiniteOrder (Subgroup G)]
  [LocallyFiniteOrderBot (Subgroup G)] [DecidableEq (Subgroup G)] [DecidableLE (Subgroup G)]

omit [Fintype (Subgroup G)] [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
  [DecidableLE (Subgroup G)] in
/-- Step 1: each list in `H` generates exactly one subgroup `K` of `H`. -/
lemma sorted (k : ℕ) (H : Subgroup G) :
    Nat.card H ^ k = ∑ K ∈ Iic H, tuples k K := by
  classical
  have := Fintype.ofFinite G
  have inH (h : Fin k → G) : Subgroup.closure (Set.range h) ≤ H ↔ ∀ i, h i ∈ H := by
    rw [Subgroup.closure_le, Set.range_subset_iff]; rfl
  have all : Nat.card H ^ k = #{h : Fin k → G | Subgroup.closure (Set.range h) ≤ H} := by
    have a : Nat.card (Fin k → H) = Nat.card H ^ k := by simp
    rw [← a, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.trans ?_ (Equiv.subtypeEquivRight fun h => (inH h).symm))
    exact Equiv.subtypePiEquivPi.symm
  rw [all, card_eq_sum_card_fiberwise (f := fun h => Subgroup.closure (Set.range h)) (t := Iic H)
    fun h hh => by simpa using hh]
  refine sum_congr rfl fun K hK => ?_
  rw [tuples_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
  congr 1; ext h
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun a => a.2, fun a => ⟨a ▸ mem_Iic.mp hK, a⟩⟩

/-- comb.chains.generating-tuples.proof. P. Hall's formula, and the subgroups without weight. -/
theorem generatingTuples (k : ℕ) :
    (tuples k G : ℤ) = ∑ H : Subgroup G, mu H ⊤ * (Nat.card H : ℤ) ^ k ∧
    ∀ H : Subgroup G, H ≠ ⊤ →
      (∀ S : Finset (Subgroup G), (∀ M ∈ S, IsCoatom M) → S.inf id ≠ H) → mu H ⊤ = 0 := by
  constructor
  · -- step 2
    have inv := (invert (fun H : Subgroup G => (Nat.card H : ℤ) ^ k)
      (fun H : Subgroup G => (tuples k H : ℤ))).mp
      (fun H => by rw [← Nat.cast_sum, ← sorted]; push_cast; rfl) ⊤
    have whole : tuples k (⊤ : Subgroup G) = tuples k G := by rw [tuples_eq]; rfl
    rw [← whole, inv]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  · -- step 3
    intro H _ h
    exact (Joins.joins (Subgroup G) H).2.2.2 h
end Hall

/-! ## Weights read off from a finite table of the subgroups -/

section Table
variable {G : Type*} [Group G] [Fintype (Subgroup G)] [LocallyFiniteOrder (Subgroup G)]
  [LocallyFiniteOrderBot (Subgroup G)] [DecidableEq (Subgroup G)] [DecidableLE (Subgroup G)]
  {ι : Type*} [DecidableEq ι] (L : Finset ι) (e : Subgroup G → ι)
  (inj : Function.Injective e) (maps : ∀ H, e H ∈ L) (onto : ∀ a ∈ L, ∃ H, e H = a)

omit [LocallyFiniteOrder (Subgroup G)] [LocallyFiniteOrderBot (Subgroup G)]
  [DecidableEq (Subgroup G)] [DecidableLE (Subgroup G)] [DecidableEq ι] in
include inj maps onto in
lemma table_sum {M : Type*} [AddCommMonoid M] (f : ι → M) : ∑ H, f (e H) = ∑ a ∈ L, f a :=
  sum_bij (fun H _ => e H) (fun H _ => maps H) (fun _ _ _ _ h => inj h)
    (fun a ha => (onto a ha).imp fun _ h => ⟨mem_univ _, h⟩) fun _ _ => rfl

include inj maps onto in
/-- Values that satisfy the equations of the table are the weights. -/
lemma table_weights (r : ι → ι → Prop) [DecidableRel r] (hr : ∀ H K, H ≤ K ↔ r (e H) (e K))
    (w : ι → ℤ) (hw : ∀ a ∈ L, ∑ b ∈ L with r a b, w b = if a = e ⊤ then 1 else 0)
    (H : Subgroup G) : mu H ⊤ = w (e H) := by
  refine col_unique ⊤ (fun H => w (e H)) (fun H _ => ?_) H le_top
  rw [show Icc H ⊤ = univ.filter (H ≤ ·) by ext; simp, sum_filter]
  simp only [hr]
  rw [table_sum L e inj maps onto fun b => if r (e H) b then w b else 0, ← sum_filter,
    hw _ (maps H)]
  exact if_congr inj.eq_iff rfl rfl
end Table

/-! ## Cyclic groups -/

section Cyclic
variable {C : Type*} [Group C] [IsCyclic C] [Finite C] [Fintype (Subgroup C)]
  [LocallyFiniteOrder (Subgroup C)] [LocallyFiniteOrderBot (Subgroup C)]
  [DecidableEq (Subgroup C)] [DecidableLE (Subgroup C)]

omit [Fintype (Subgroup C)] [LocallyFiniteOrder (Subgroup C)] [LocallyFiniteOrderBot (Subgroup C)]
  [DecidableEq (Subgroup C)] [DecidableLE (Subgroup C)] in
/-- For each divisor `d` there is a subgroup with `d` elements. -/
lemma exists_card {d : ℕ} (h : d ∣ Nat.card C) : ∃ H : Subgroup C, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have pos : 0 < Nat.card C := Nat.card_pos
  refine ⟨Subgroup.zpowers (g ^ (Nat.card C / d)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd pos h)
    (Nat.pos_of_dvd_of_pos h pos)).ne' (hg.symm ▸ Nat.div_dvd_of_dvd h), hg,
    Nat.div_div_self h pos.ne']

omit [Fintype (Subgroup C)] in
open ArithmeticFunctions in
/-- By part (c) of `nt.functions.divisor-lattice`. -/
lemma cyclic_weight (H : Subgroup C) :
    mu H ⊤ = ArithmeticFunction.moebius (Nat.card C / Nat.card H) := by
  let F : Subgroup C → DivisorLattice.D (Nat.card C) := fun H =>
    ⟨Nat.card H, Nat.mem_divisors.mpr ⟨H.card_subgroup_dvd_card, Nat.card_pos.ne'⟩⟩
  have ord (H K : Subgroup C) : F H ≤ F K ↔ H ≤ K := IsCyclic.subgroup_le_iff_card_dvd.symm
  have bridge : mu H ⊤ = PosetInversion.mu H ⊤ :=
    row_unique H (PosetInversion.mu H) (fun K h => PosetInversion.row h) ⊤ le_top
  rw [bridge, DivisorLattice.transport le_top F (fun H _ K _ => ord H K) fun q _ => ?_,
    DivisorLattice.divisor _ _ ((ord _ _).mpr le_top)]
  · simp [F]
  · obtain ⟨K, hK⟩ := exists_card (Nat.dvd_of_mem_divisors q.mem)
    have e : F K = q := DivisorLattice.D.ext hK
    subst e
    exact ⟨K, mem_Icc.mpr ⟨(ord _ _).mp (mem_Icc.mp ‹_›).1, le_top⟩, rfl⟩

/-- Only products of different primes count, and the sum is the product multiplied out. -/
lemma multiply_out (n k : ℕ) (hn : n ≠ 0) :
    ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) ^ k / (e : ℚ) ^ k) =
      (n : ℚ) ^ k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ k) := by
  have only : ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) ^ k / (e : ℚ) ^ k) =
      ∑ e ∈ n.divisors with Squarefree e,
        (ArithmeticFunction.moebius e : ℚ) * ((n : ℚ) ^ k / (e : ℚ) ^ k) := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rfl
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
  have expand : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ k) =
      ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, (-(1 / (p : ℚ) ^ k)) := by
    simp only [sub_eq_add_neg]; exact prod_one_add _
  rw [only, expand, mul_sum]
  refine sum_nbij' Nat.primeFactors (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn)
  · intro s hs
    have sub : (∏ p ∈ s, p) ∣ ∏ p ∈ n.primeFactors, p :=
      prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨sub.trans n.prod_primeFactors_dvd, hn⟩,
      n.squarefree_prod_primeFactors.squarefree_of_dvd sub⟩
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · exact fun _ hs => Nat.primeFactors_prod fun _ hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  · intro d hd
    obtain ⟨-, sq⟩ := mem_filter.mp hd
    have m : (ArithmeticFunction.moebius d : ℚ) = ∏ p ∈ d.primeFactors, (-1 : ℚ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors _ _
        Subset.rfl]
      push_cast
      exact prod_congr rfl fun p hp => by
        rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]; simp
    have c : (d : ℚ) ^ k = ∏ p ∈ d.primeFactors, (p : ℚ) ^ k := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
      push_cast; rw [prod_pow]
    rw [m, c, mul_div_assoc', mul_comm, mul_div_assoc, ← prod_div_distrib]
    congr 1
    exact prod_congr rfl fun p _ => by ring

omit [Fintype (Subgroup C)] [LocallyFiniteOrder (Subgroup C)] [LocallyFiniteOrderBot (Subgroup C)]
  [DecidableEq (Subgroup C)] [DecidableLE (Subgroup C)] in
/-- Step 1 for a cyclic group with `n` elements. -/
lemma cyclic_count (k : ℕ) : (tuples k C : ℚ) =
    (Nat.card C : ℚ) ^ k * ∏ p ∈ (Nat.card C).primeFactors, (1 - 1 / (p : ℚ) ^ k) := by
  classical
  have := Fintype.ofFinite (Subgroup C)
  have n0 : Nat.card C ≠ 0 := Nat.card_pos.ne'
  have hall : (tuples k C : ℚ) = ∑ H : Subgroup C,
      (ArithmeticFunction.moebius (Nat.card C / Nat.card H) : ℚ) * (Nat.card H : ℚ) ^ k := by
    have h := (generatingTuples (G := C) k).1
    simp only [cyclic_weight] at h
    exact_mod_cast h
  have byOrder : ∑ H : Subgroup C,
      (ArithmeticFunction.moebius (Nat.card C / Nat.card H) : ℚ) * (Nat.card H : ℚ) ^ k =
      ∑ d ∈ (Nat.card C).divisors,
        (ArithmeticFunction.moebius (Nat.card C / d) : ℚ) * (d : ℚ) ^ k := by
    refine sum_bij (fun H _ => Nat.card H) ?_ ?_ ?_ fun _ _ => rfl
    · exact fun H _ => Nat.mem_divisors.mpr ⟨H.card_subgroup_dvd_card, n0⟩
    · exact fun H _ K _ h => IsCyclic.subgroup_eq_iff_card_eq.mpr h
    · intro d hd
      obtain ⟨H, hH⟩ := exists_card (Nat.dvd_of_mem_divisors hd)
      exact ⟨H, mem_univ _, hH⟩
  rw [hall, byOrder, ← multiply_out _ k n0, ← Nat.sum_div_divisors]
  refine sum_congr rfl fun e he => ?_
  have h := Nat.dvd_of_mem_divisors he
  have e0 : (e : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  rw [Nat.div_div_self h n0, Nat.cast_div h e0, div_pow]

end Cyclic

/-! ## The symmetric group of three points -/

section Three
open Equiv

/-- The six subgroups of `S₃`, as sets. -/
def six : Finset (Finset (Perm (Fin 3))) :=
  {{1}, {1, swap 0 1}, {1, swap 0 2}, {1, swap 1 2},
    {1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1}, univ}

/-- Every set that contains `1` and is closed under products is one of the six. -/
lemma closed_sets : ∀ S : Finset (Perm (Fin 3)), 1 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → S ∈ six := by
  decide +kernel

lemma six_closed : ∀ S ∈ six, 1 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ ∀ a ∈ S, a⁻¹ ∈ S := by
  decide +kernel

/-- The weights: `1`, then `-1` for the four maximal ones, then `-(1 - 4) = 3`. -/
def value (S : Finset (Perm (Fin 3))) : ℤ := if #S = 6 then 1 else if #S = 1 then 3 else -1

open scoped Classical in
lemma three : (∀ H : Subgroup (Perm (Fin 3)), mu H ⊤ =
      if H = ⊤ then 1 else if H = ⊥ then 3 else -1) ∧
    (∀ d, #{H : Subgroup (Perm (Fin 3)) | Nat.card H = d} = #{S ∈ six | #S = d}) ∧
    Fintype.card (Subgroup (Perm (Fin 3))) = 6 ∧
    (∀ H : Subgroup (Perm (Fin 3)), H ≠ ⊤ → H ≠ ⊥ → IsCoatom H) ∧
    ∑ H : Subgroup (Perm (Fin 3)), mu H ⊤ * (Nat.card H : ℤ) ^ 2 = 36 - 3 * 4 - 9 + 3 := by
  let e : Subgroup (Perm (Fin 3)) → Finset (Perm (Fin 3)) := fun H => univ.filter (· ∈ H)
  have me (H) (x) : x ∈ e H ↔ x ∈ H := by simp [e]
  have ord (H K) : H ≤ K ↔ e H ⊆ e K := by simp only [subset_iff, me]; rfl
  have inj : Function.Injective e := fun H K h => by ext x; rw [← me, h, me]
  have maps (H) : e H ∈ six := closed_sets _ ((me H 1).mpr H.one_mem) fun a ha b hb =>
    (me H _).mpr (H.mul_mem ((me H a).mp ha) ((me H b).mp hb))
  have onto (S) (hS : S ∈ six) : ∃ H, e H = S := by
    obtain ⟨o, m, i⟩ := six_closed S hS
    refine ⟨{ carrier := S, one_mem' := o, mul_mem' := fun {a b} ha hb => m a ha b hb,
              inv_mem' := fun {a} ha => i a ha }, ?_⟩
    ext x; rw [me]; exact Iff.rfl
  have et : e ⊤ = univ := by ext x; simp [e]
  have eb : e ⊥ = {1} := by ext x; simp [e]
  have card (H : Subgroup (Perm (Fin 3))) : Nat.card H = #(e H) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have w (H) : mu H ⊤ = value (e H) :=
    table_weights six e inj maps onto (· ⊆ ·) ord value (by rw [et]; decide +kernel) H
  have ends : ∀ S ∈ six, (#S = 6 ↔ S = univ) ∧ (#S = 1 ↔ S = {1}) := by decide +kernel
  have flat : ∀ S ∈ six, ∀ T ∈ six, S ≠ {1} → S ⊂ T → T = univ := by decide +kernel
  refine ⟨fun H => ?_, fun d => ?_, ?_, fun H ht hb => ⟨ht, fun K hK => ?_⟩, ?_⟩
  · have := ends _ (maps H)
    rw [w, value]
    simp only [this.1, this.2, ← et, ← eb, inj.eq_iff]
  · simp only [card, card_filter]
    exact table_sum six e inj maps onto fun S => if #S = d then 1 else 0
  · rw [← card_univ, card_eq_sum_ones, table_sum six e inj maps onto fun _ => 1]
    decide +kernel
  · apply inj
    rw [et]
    refine flat _ (maps H) _ (maps K) (fun h => hb (inj (h.trans eb.symm))) ?_
    rw [Finset.ssubset_def, ← ord, ← ord]; exact ⟨hK.le, hK.not_ge⟩
  · simp only [w, card]
    rw [table_sum six e inj maps onto fun S => value S * (#S : ℤ) ^ 2]
    decide +kernel
end Three

open scoped Classical in
/-- x.comb.chains.dials.solution. Cyclic groups, the dial, and `S₃`. -/
theorem dials :
    -- (a)
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (Nat.card {h : Fin k → ZMod n // AddSubgroup.closure (Set.range h) = ⊤} : ℚ) /
        Nat.card (Fin k → ZMod n) = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ k)) ∧
    -- (b)
    (Nat.card {p : ZMod 10 × ZMod 10 // ∀ x, ∃ s t : ℕ, x = s • p.1 + t • p.2} : ℚ) /
      Nat.card (ZMod 10 × ZMod 10) = 18 / 25 ∧
    (1 - 1 / 4) * (1 - 1 / 25) = (18 / 25 : ℚ) ∧
    -- (c)
    ((∀ H : Subgroup (Equiv.Perm (Fin 3)), mu H ⊤ =
        if H = ⊤ then 1 else if H = ⊥ then 3 else -1) ∧
      #{H : Subgroup (Equiv.Perm (Fin 3)) | Nat.card H = 2} = 3 ∧
      #{H : Subgroup (Equiv.Perm (Fin 3)) | Nat.card H = 3} = 1 ∧
      Fintype.card (Subgroup (Equiv.Perm (Fin 3))) = 6 ∧
      ∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ → H ≠ ⊥ → IsCoatom H) ∧
    tuples 2 (Equiv.Perm (Fin 3)) = 18 ∧
    (Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
      Subgroup.closure {p.1, p.2} = ⊤} : ℚ) /
      Nat.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = 1 / 2 := by
  have a (n k : ℕ) (hn : 1 ≤ n) :
      (Nat.card {h : Fin k → ZMod n // AddSubgroup.closure (Set.range h) = ⊤} : ℚ) =
        (n : ℚ) ^ k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ k) := by
    have : NeZero n := ⟨by omega⟩
    have c := cyclic_count (C := Multiplicative (ZMod n)) k
    have e : Nat.card (Multiplicative (ZMod n)) = n := Nat.card_zmod n
    rw [e] at c
    rw [← c]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (Fin k → ZMod n)) fun h => ?_)
    rw [← AddSubgroup.toSubgroup.injective.eq_iff, AddSubgroup.toSubgroup_closure]
    exact Iff.rfl
  have pair {A : Type} (q : A × A → Prop) (r : (Fin 2 → A) → Prop)
      (h : ∀ f, r f ↔ q (f 0, f 1)) : Nat.card {p // q p} = Nat.card {f // r f} :=
    (Nat.card_congr (Equiv.subtypeEquiv (finTwoArrowEquiv A) h)).symm
  refine ⟨fun n k hn _ => ?_, ?_, by norm_num, ?_, ?_⟩
  · have : NeZero n := ⟨by omega⟩
    have n0 : (n : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
    rw [a n k hn, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    push_cast
    field_simp
  · rw [pair _ (fun h : Fin 2 → ZMod 10 => AddSubgroup.closure (Set.range h) = ⊤), a 10 2 (by norm_num)]
    · have : (10 : ℕ).primeFactors = {2, 5} := by decide +kernel
      rw [this, Nat.card_prod, Nat.card_zmod]
      norm_num
    · intro f
      rw [show Set.range f = {f 0, f 1} by ext; simp [Fin.exists_fin_two, eq_comm], eq_top_iff]
      constructor
      · intro h x
        obtain ⟨m, n, e⟩ := AddSubgroup.mem_closure_pair.mp (h (AddSubgroup.mem_top x))
        -- `-x` is a positive multiple of `x`
        have pos (m : ℤ) (y : ZMod 10) : ∃ s : ℕ, m • y = s • y := by
          refine ⟨(m % 10).toNat, ?_⟩
          rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
          conv_lhs => rw [← Int.emod_add_mul_ediv m 10]
          rw [add_smul, mul_comm, mul_smul, show (10 : ℤ) • y = 0 by revert y; decide]
          simp
        obtain ⟨s, hs⟩ := pos m (f 0)
        obtain ⟨t, ht⟩ := pos n (f 1)
        exact ⟨s, t, by rw [← hs, ← ht, e]⟩
      · intro h x _
        obtain ⟨s, t, e⟩ := h x
        rw [e]
        exact add_mem (nsmul_mem (AddSubgroup.subset_closure (by simp)) _)
          (nsmul_mem (AddSubgroup.subset_closure (by simp)) _)
  · obtain ⟨w, c, six, m, -⟩ := three
    exact ⟨w, (c 2).trans (by decide +kernel), (c 3).trans (by decide +kernel), six, m⟩
  · have t : tuples 2 (Equiv.Perm (Fin 3)) = 18 := by
      have h := (generatingTuples (G := Equiv.Perm (Fin 3)) 2).1
      rw [three.2.2.2.2] at h
      norm_num at h
      exact_mod_cast h
    refine ⟨t, ?_⟩
    rw [pair _ (fun h : Fin 2 → Equiv.Perm (Fin 3) => Subgroup.closure (Set.range h) = ⊤)]
    · rw [show Nat.card {f : Fin 2 → Equiv.Perm (Fin 3) // Subgroup.closure (Set.range f) = ⊤} = 18
        from t]
      simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
      norm_num
    · intro f
      rw [show Set.range f = {f 0, f 1} by ext; simp [Fin.exists_fin_two, eq_comm]]

end Arche.Lessons.Next.N7Chains.Generate
