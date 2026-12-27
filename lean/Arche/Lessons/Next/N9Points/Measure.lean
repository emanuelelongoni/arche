import Arche.Lessons.Next.N9Points.Pictures
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Counting in a lattice by a map `d` that satisfies the formula for two elements: such a lattice is
modular, and it is distributive exactly if the formula for three elements holds. Then the three
examples of the exercise: lines in a plane, positive whole numbers, subgroups of the group of the
square.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Points.Measure

open Arche.Lessons.GroupProofs.Order
open DistributiveLattices (Distributive Modular)
open MapsQuotientsAndPentagon (N5 failing_triple_spans_a_pentagon)

universe u

/-! ## `alg.points.count` -/

section Count

variable {L : Type u} [Lattice L]

/-- The two conditions on `d`: it grows strictly, and the formula for two holds. -/
structure Counting (d : L → ℝ) : Prop where
  strict : ∀ x y, x < y → d x < d y
  two : ∀ x y, d x + d y = d (x ⊓ y) + d (x ⊔ y)

/-- The formula for three. -/
def Three (d : L → ℝ) : Prop := ∀ x y z,
  d (x ⊔ y ⊔ z) = d x + d y + d z - d (x ⊓ y) - d (x ⊓ z) - d (y ⊓ z) + d (x ⊓ y ⊓ z)

/-- Step 1. A pentagon would give `d(a) = d(c)` with `a < c`. -/
theorem modular {d : L → ℝ} (hd : Counting d) : Modular L := by
  by_contra h
  have : ∃ S : Sublattice L, Nonempty (N5 ≃o S) := by
    by_contra h'
    exact h (((failing_triple_spans_a_pentagon (L := L)).2.1.out 1 3).2 h')
  obtain ⟨S, ⟨e⟩⟩ := this
  have hm : (e .a : L) ⊓ (e .b : L) = (e .c : L) ⊓ (e .b : L) := by
    have : e .a ⊓ e .b = e .c ⊓ e .b := by rw [← map_inf, ← map_inf]; rfl
    exact congrArg Subtype.val this
  have hj : (e .a : L) ⊔ (e .b : L) = (e .c : L) ⊔ (e .b : L) := by
    have : e .a ⊔ e .b = e .c ⊔ e .b := by rw [← map_sup, ← map_sup]; rfl
    exact congrArg Subtype.val this
  have ac : (e .a : L) < e .c :=
    e.strictMono ((failing_triple_spans_a_pentagon (L := L)).1.1.2.1)
  have h1 := hd.two (e .a) (e .b)
  have h2 := hd.two (e .c) (e .b)
  rw [hm, hj] at h1
  have := hd.strict _ _ ac
  linarith

/-- Step 2. The formula for three at `x, y, z` says that `x ∧ (y ∨ z)` and `(x ∧ y) ∨ (x ∧ z)` have the
same value, and for a strict `d` this means that they are equal. -/
theorem distributive_iff {d : L → ℝ} (hd : Counting d) : Distributive L ↔ Three d := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
  have h1 := hd.two x (y ⊔ z)
  have h2 := hd.two y z
  have h3 := hd.two (x ⊓ y) (x ⊓ z)
  rw [← sup_assoc] at h1
  rw [show x ⊓ y ⊓ (x ⊓ z) = x ⊓ y ⊓ z by rw [← inf_inf_distrib_left, inf_assoc]] at h3
  have le : x ⊓ y ⊔ x ⊓ z ≤ x ⊓ (y ⊔ z) :=
    sup_le (inf_le_inf_left x le_sup_left) (inf_le_inf_left x le_sup_right)
  have same : x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z ↔ d (x ⊓ (y ⊔ z)) = d (x ⊓ y ⊔ x ⊓ z) := by
    refine ⟨congrArg d, fun h => ?_⟩
    by_contra ne
    exact (hd.strict _ _ (lt_of_le_of_ne le (Ne.symm ne))).ne' h
  rw [same]
  constructor <;> intro h <;> linarith

/-- `alg.points.count.proof`. Let `d : L → ℝ` grow strictly and satisfy the formula for two. Then `L`
is modular, and it is distributive if and only if the formula for three holds for all `x, y, z`. -/
theorem count (d : L → ℝ) (strict : ∀ x y, x < y → d x < d y)
    (two : ∀ x y, d x + d y = d (x ⊓ y) + d (x ⊔ y)) :
    (∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    ((∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ↔ ∀ x y z,
      d (x ⊔ y ⊔ z) = d x + d y + d z - d (x ⊓ y) - d (x ⊓ z) - d (y ⊓ z) + d (x ⊓ y ⊓ z)) :=
  ⟨modular ⟨strict, two⟩, distributive_iff ⟨strict, two⟩⟩

end Count

/-! ## `x.alg.points.count` -/

section Plane

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The dimension satisfies the two conditions on the subspaces. -/
theorem dimension : Counting fun U : Submodule K V => (finrank K U : ℝ) where
  strict _ _ h := Nat.cast_lt.2 (Submodule.finrank_lt_finrank_of_lt h)
  two U W := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U W
    have : (finrank K U + finrank K W : ℝ) = finrank K ↥(U ⊔ W) + finrank K ↥(U ⊓ W) := by
      exact_mod_cast this.symm
    change (finrank K U : ℝ) + finrank K W = finrank K ↥(U ⊓ W) + finrank K ↥(U ⊔ W)
    linarith

/-- Two different lines have only `0` in common. -/
theorem lines_meet {U W : Submodule K V} (hU : finrank K U = 1) (hW : finrank K W = 1)
    (ne : U ≠ W) : U ⊓ W = ⊥ := by
  have lt : U ⊓ W < U := lt_of_le_of_ne inf_le_left fun e =>
    ne (Submodule.eq_of_le_of_finrank_eq (inf_eq_left.1 e) (hU.trans hW.symm))
  have := Submodule.finrank_lt_finrank_of_lt lt
  exact Submodule.finrank_eq_zero.1 (by omega)

/-- Step 1. The formula for three predicts `3`, and the dimension is `2`. -/
theorem three_lines (hV : finrank K V = 2) {U₁ U₂ U₃ : Submodule K V} (h₁ : finrank K U₁ = 1)
    (h₂ : finrank K U₂ = 1) (h₃ : finrank K U₃ = 1) (h₁₂ : U₁ ≠ U₂) (h₁₃ : U₁ ≠ U₃) (h₂₃ : U₂ ≠ U₃) :
    (finrank K U₁ + finrank K U₂ + finrank K U₃ - finrank K ↥(U₁ ⊓ U₂) - finrank K ↥(U₁ ⊓ U₃)
      - finrank K ↥(U₂ ⊓ U₃) + finrank K ↥(U₁ ⊓ U₂ ⊓ U₃) : ℝ) = 3 ∧
    finrank K ↥(U₁ ⊔ U₂ ⊔ U₃) = 2 ∧
    ¬ ∀ X Y Z : Submodule K V, X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z := by
  have p : (finrank K U₁ + finrank K U₂ + finrank K U₃ - finrank K ↥(U₁ ⊓ U₂) - finrank K ↥(U₁ ⊓ U₃)
      - finrank K ↥(U₂ ⊓ U₃) + finrank K ↥(U₁ ⊓ U₂ ⊓ U₃) : ℝ) = 3 := by
    rw [lines_meet h₁ h₂ h₁₂, lines_meet h₁ h₃ h₁₃, lines_meet h₂ h₃ h₂₃, bot_inf_eq, finrank_bot,
      h₁, h₂, h₃]
    norm_num
  have q : finrank K ↥(U₁ ⊔ U₂ ⊔ U₃) = 2 := by
    refine le_antisymm (hV ▸ Submodule.finrank_le _) ?_
    have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    rw [lines_meet h₁ h₂ h₁₂, finrank_bot, h₁, h₂] at this
    have := Submodule.finrank_mono (le_sup_left : U₁ ⊔ U₂ ≤ U₁ ⊔ U₂ ⊔ U₃)
    omega
  refine ⟨p, q, fun h => ?_⟩
  have := ((count _ (dimension (K := K) (V := V)).strict dimension.two).2.1 h U₁ U₂ U₃).trans p
  rw [q] at this
  norm_num at this

omit [FiniteDimensional K V] in
/-- Every plane has three different lines. -/
theorem exist_lines (hV : finrank K V = 2) : ∃ U₁ U₂ U₃ : Submodule K V, finrank K U₁ = 1 ∧
    finrank K U₂ = 1 ∧ finrank K U₃ = 1 ∧ U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₂ ≠ U₃ := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq K V hV
  have li : ∀ s t : K, s • b 0 + t • b 1 = 0 → s = 0 ∧ t = 0 := by
    refine LinearIndependent.pair_iff.1 ?_
    have := b.linearIndependent
    rwa [show (b : Fin 2 → V) = ![b 0, b 1] by ext i; fin_cases i <;> rfl] at this
  have n0 : b 0 ≠ 0 := b.ne_zero 0
  have n1 : b 1 ≠ 0 := b.ne_zero 1
  have n2 : b 0 + b 1 ≠ 0 := fun h => one_ne_zero (li 1 1 (by simpa using h)).1
  refine ⟨K ∙ b 0, K ∙ b 1, K ∙ (b 0 + b 1), finrank_span_singleton n0, finrank_span_singleton n1,
    finrank_span_singleton n2, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have : b 0 ∈ K ∙ b 1 := e ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact one_ne_zero (li 1 (-c) (by rw [← hc]; module)).1
  · have : b 0 + b 1 ∈ K ∙ b 0 := e ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact one_ne_zero (li (1 - c) 1 (by rw [sub_smul, hc]; module)).2
  · have : b 0 + b 1 ∈ K ∙ b 1 := e ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact one_ne_zero (li 1 (1 - c) (by rw [sub_smul, hc]; module)).1

end Plane

section Multiples

open DistributiveLattices (DivNat)

/-- The positive whole numbers, ordered by divisibility. -/
def Pos : Sublattice DivNat where
  carrier := {n | @Ne ℕ n 0}
  supClosed' _ h _ k := Nat.lcm_ne_zero h k
  infClosed' a h b _ := (Nat.gcd_pos_of_pos_left (m := a) b (Nat.pos_of_ne_zero h)).ne'

/-- A member of `Pos` as a number. -/
def num (n : Pos) : ℕ := n.1

theorem num_pos (n : Pos) : 0 < num n := Nat.pos_of_ne_zero n.2

/-- Step 2. `d(n) = log n` satisfies the two conditions. -/
theorem logarithm : Counting fun n : Pos => Real.log (num n) where
  strict m n h := by
    refine Real.log_lt_log (Nat.cast_pos.2 (num_pos m)) (Nat.cast_lt.2 (lt_of_le_of_ne ?_ ?_))
    · exact Nat.le_of_dvd (num_pos n) (h.le : num m ∣ num n)
    · exact fun e => h.ne (Subtype.ext e)
  two m n := by
    have h (k : Pos) : (num k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (num_pos k).ne'
    rw [← Real.log_mul (h m) (h n), ← Real.log_mul (h _) (h _), ← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg (fun k : ℕ => Real.log k) (Nat.gcd_mul_lcm (num m) (num n)).symm

/-- Step 2. The formula for three is the logarithm of the equation in the answer. -/
theorem lcm_three {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((a.lcm b).lcm c : ℝ) =
      a * b * c * ((a.gcd b).gcd c) / (a.gcd b * a.gcd c * b.gcd c) := by
  let x : Pos := ⟨a, ha.ne'⟩
  let y : Pos := ⟨b, hb.ne'⟩
  let z : Pos := ⟨c, hc.ne'⟩
  have dist : ∀ x y z : Pos, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := fun x y z =>
    Subtype.ext (DistributiveLattices.gcd_lcm (num x) (num y) (num z))
  have h := (count _ logarithm.strict logarithm.two).2.1 dist x y z
  change Real.log ((a.lcm b).lcm c : ℕ) = Real.log (a : ℕ) + Real.log (b : ℕ) + Real.log (c : ℕ)
    - Real.log (a.gcd b : ℕ) - Real.log (a.gcd c : ℕ) - Real.log (b.gcd c : ℕ)
    + Real.log ((a.gcd b).gcd c : ℕ) at h
  have pa : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have pb : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have pc : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have pab : (0 : ℝ) < a.gcd b := Nat.cast_pos.2 (Nat.gcd_pos_of_pos_left _ ha)
  have pac : (0 : ℝ) < a.gcd c := Nat.cast_pos.2 (Nat.gcd_pos_of_pos_left _ ha)
  have pbc : (0 : ℝ) < b.gcd c := Nat.cast_pos.2 (Nat.gcd_pos_of_pos_left _ hb)
  have pabc : (0 : ℝ) < (a.gcd b).gcd c := Nat.cast_pos.2 (Nat.gcd_pos_of_pos_right _ hc)
  have pl : (0 : ℝ) < (a.lcm b).lcm c :=
    Nat.cast_pos.2 (Nat.lcm_pos (Nat.lcm_pos ha hb) hc)
  refine Real.log_injOn_pos pl (Set.mem_Ioi.2 (by positivity)) ?_
  rw [h, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) pabc.ne',
    Real.log_mul (by positivity) pc.ne', Real.log_mul pa.ne' pb.ne',
    Real.log_mul (by positivity) pbc.ne', Real.log_mul pab.ne' pac.ne']
  ring

end Multiples

section Square

open DihedralGroup Subgroup

/-- The group of the eight symmetries of a square. -/
abbrev D4 := DihedralGroup 4

theorem order_D4 : Nat.card D4 = 2 ^ 3 := by rw [DihedralGroup.nat_card]; rfl

theorem order_sub (H : Subgroup D4) : ∃ k ≤ 3, Nat.card H = 2 ^ k :=
  (Nat.dvd_prime_pow Nat.prime_two).1 (order_D4 ▸ card_subgroup_dvd_card H)

/-- Every maximal chain of subgroups has three steps: between `H < K` there is a subgroup in which `H`
has the index `2`. -/
theorem chains_D4 (C : Set (Subgroup D4)) (hC : IsMaxChain (· ≤ ·) C) : C.ncard = 3 + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have lg {H : Subgroup D4} {k : ℕ} (h : Nat.card H = 2 ^ k) : Nat.log 2 (Nat.card H) = k := by
    rw [h, Nat.log_pow (by decide)]
  have mono : StrictMono fun H : Subgroup D4 => Nat.log 2 (Nat.card H) := by
    intro H K h
    obtain ⟨k, -, hk⟩ := order_sub H
    obtain ⟨l, -, hl⟩ := order_sub K
    change Nat.log 2 (Nat.card H) < Nat.log 2 (Nat.card K)
    rw [lg hk, lg hl]
    have le := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le h.le)
    have ne : Nat.card H ≠ Nat.card K := fun e => h.ne (eq_of_le_of_card_ge h.le e.ge)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (hk ▸ hl ▸ lt_of_le_of_ne le ne)
  have := Counts.maximal_chain (fun H : Subgroup D4 => Nat.log 2 (Nat.card H)) mono
    (o := ⊥) (t := ⊤) (fun _ => bot_le) (fun _ => le_top) (by simp) ?_ hC
  · rwa [show Nat.log 2 (Nat.card (⊤ : Subgroup D4)) = 3 from lg (by rw [card_top, order_D4])] at this
  · intro H K h
    obtain ⟨k, -, hk⟩ := order_sub H
    obtain ⟨l, -, hl⟩ := order_sub K
    have hkl := mono h
    change Nat.log 2 (Nat.card H) < Nat.log 2 (Nat.card K) at hkl
    rw [lg hk, lg hl] at hkl
    have cs : Nat.card (H.subgroupOf K) = 2 ^ k := by
      rw [Nat.card_congr (subgroupOfEquivOfLe h.le).toEquiv, hk]
    obtain ⟨M, hM, le⟩ := Sylow.exists_subgroup_card_pow_succ (p := 2) (n := k)
      (by rw [hl]; exact pow_dvd_pow 2 hkl) cs
    have cM : Nat.card (M.map K.subtype) = 2 ^ (k + 1) := by
      rw [card_map_of_injective K.subtype_injective, hM]
    have HM : H ≤ M.map K.subtype := by
      have := map_mono (f := K.subtype) le
      rwa [subgroupOf_map_subtype, inf_eq_left.2 h.le] at this
    refine ⟨M.map K.subtype, lt_of_le_of_ne HM fun e => ?_, map_subtype_le M, ?_⟩
    · rw [← e, hk] at cM
      exact absurd (Nat.pow_right_injective le_rfl cM) (by omega)
    · rw [lg cM, lg hk]

/-- `A = {e, s}` with `s = sr 0`. -/
def A : Subgroup D4 where
  carrier := {g | g = 1 ∨ g = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl) <;> decide

/-- `C = {e, s, r², s r²}`. -/
def C : Subgroup D4 where
  carrier := {g | g = 1 ∨ g = sr 0 ∨ g = r 1 ^ 2 ∨ g = sr 0 * r 1 ^ 2}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl | rfl | rfl) <;> decide

/-- `B = {e, r s}`. -/
def B : Subgroup D4 where
  carrier := {g | g = 1 ∨ g = r 1 * sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl) <;> decide

/-- Step 3. `{e}, A, C, B, D` are a pentagon: `r s` is not in `C`, and `s` and `r s` generate `D`. -/
theorem pentagon_D4 : A < C ∧ A ⊓ B = ⊥ ∧ C ⊓ B = ⊥ ∧ A ⊔ B = ⊤ ∧ C ⊔ B = ⊤ := by
  have AC : A < C := by
    refine lt_of_le_of_ne ?_ fun e => ?_
    · rintro g (h | h)
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · have : r 1 ^ 2 ∈ A := e ▸ (Or.inr (Or.inr (Or.inl rfl)) : r 1 ^ 2 ∈ C)
      rcases this with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  have CB : C ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hC, hB⟩
    rcases hB with rfl | rfl
    · exact one_mem _
    · rcases hC with h | h | h | h <;> exact absurd h (by decide)
  have AB : A ⊔ B = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hs : sr 0 ∈ A ⊔ B := (le_sup_left : A ≤ A ⊔ B) (Or.inr rfl)
    have hrs : r 1 * sr 0 ∈ A ⊔ B := (le_sup_right : B ≤ A ⊔ B) (Or.inr rfl)
    have hr : r 1 ∈ A ⊔ B := by
      have := (A ⊔ B).mul_mem hrs hs
      rwa [show r 1 * sr 0 * sr 0 = (r 1 : D4) by decide] at this
    obtain ⟨i, j, rfl⟩ := (show ∀ g : D4, ∃ i : Fin 4, ∃ j : Fin 2,
      g = r 1 ^ (i : ℕ) * sr 0 ^ (j : ℕ) by decide +kernel) g
    exact (A ⊔ B).mul_mem ((A ⊔ B).pow_mem hr _) ((A ⊔ B).pow_mem hs _)
  exact ⟨AC, eq_bot_iff.2 (CB ▸ inf_le_inf_right B AC.le), CB, AB,
    top_unique (AB ▸ sup_le_sup_right AC.le B)⟩

theorem no_counting_D4 : ¬ ∃ d : Subgroup D4 → ℝ, Counting d := by
  rintro ⟨d, hd⟩
  obtain ⟨AC, h1, h2, h3, h4⟩ := pentagon_D4
  obtain ⟨-, S, -, e, -⟩ := Pictures.pentagon AC h1 h2 h3 h4
  have no : ¬ ∃ S : Sublattice (Subgroup D4), Nonempty (N5 ≃o S) :=
    ((failing_triple_spans_a_pentagon (L := Subgroup D4)).2.1.out 1 3).1
      (count d hd.strict hd.two).1
  exact no ⟨S, ⟨e⟩⟩

end Square

open Module in
/-- `x.alg.points.count.solution`. (a) For three different lines in a plane over any field the formula
for three predicts `3`, and their sum has the dimension `2`; every plane has three different lines, so
the lattice of its subspaces is not distributive. (b) On the positive whole numbers with divisibility
`log` satisfies the two conditions, and `lcm(a, b, c)` is the quotient in the answer. (c) Every maximal
chain of subgroups of the group of the square has three steps, the subgroups `{e}, A, C, B, D` form a
pentagon, and there is no `d` that satisfies the two conditions. -/
theorem solution :
    (∀ (K : Type u) (V : Type u) [Field K] [AddCommGroup V] [Module K V], finrank K V = 2 →
      (∀ U₁ U₂ U₃ : Submodule K V, finrank K U₁ = 1 → finrank K U₂ = 1 → finrank K U₃ = 1 →
        U₁ ≠ U₂ → U₁ ≠ U₃ → U₂ ≠ U₃ →
        (finrank K U₁ + finrank K U₂ + finrank K U₃ - finrank K ↥(U₁ ⊓ U₂) - finrank K ↥(U₁ ⊓ U₃)
          - finrank K ↥(U₂ ⊓ U₃) + finrank K ↥(U₁ ⊓ U₂ ⊓ U₃) : ℝ) = 3 ∧
        finrank K ↥(U₁ ⊔ U₂ ⊔ U₃) = 2) ∧
      ¬ ∀ X Y Z : Submodule K V, X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z) ∧
    (Counting (fun n : Pos => Real.log (num n)) ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ((a.lcm b).lcm c : ℝ) =
        a * b * c * ((a.gcd b).gcd c) / (a.gcd b * a.gcd c * b.gcd c)) ∧
    (∀ C : Set (Subgroup D4), IsMaxChain (· ≤ ·) C → C.ncard = 3 + 1) ∧
    (A < C ∧ A ⊓ B = ⊥ ∧ C ⊓ B = ⊥ ∧ A ⊔ B = ⊤ ∧ C ⊔ B = ⊤) ∧
    ¬ ∃ d : Subgroup D4 → ℝ, Counting d := by
  refine ⟨fun K V _ _ _ hV => ?_, ⟨logarithm, fun a b c => lcm_three⟩, chains_D4, pentagon_D4,
    no_counting_D4⟩
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  refine ⟨fun U₁ U₂ U₃ h₁ h₂ h₃ a b c => ?_, ?_⟩
  · obtain ⟨p, q, -⟩ := three_lines hV h₁ h₂ h₃ a b c
    exact ⟨p, q⟩
  · obtain ⟨U₁, U₂, U₃, h₁, h₂, h₃, a, b, c⟩ := exist_lines hV
    exact (three_lines hV h₁ h₂ h₃ a b c).2.2

end Arche.Lessons.Next.N9Points.Measure
