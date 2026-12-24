import Arche.Lessons.Undecidable.Shared
import Arche.Lessons.Undecidable.FreeSubgroups
import Arche.Lessons.Trees.AmalgamNormalForm

/-! Steps 1 to 4 of grp.undecidable.adian-rabin.proof: the group `D_w` is trivial if `w = 1` in `C`,
and otherwise it contains `C`. -/
namespace Arche.Lessons.Undecidable.Collapse
open Monoid CoprodI Shared FreeSubgroups
open scoped Classical

section powers
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Powers of a cyclically reduced sequence are not trivial. -/
lemma pow_ne_one (L : List (Σ i, G i)) (h1 : ∀ l ∈ L, l.2 ≠ 1) (hc : Chain (L ++ L)) (hn : L ≠ [])
    (k : ℤ) (hk : k ≠ 0) : (L.map fun l => of l.2).prod ^ k ≠ 1 := by
  have key (n : ℕ) : ∃ t, Chain (L ++ t) ∧ (∀ l ∈ L ++ t, l.2 ≠ 1) ∧
      ((L ++ t).map fun l => of l.2).prod = (L.map fun l => of l.2).prod ^ (n + 1) := by
    induction n with
    | zero => exact ⟨[], by simpa using hc.left_of_append, by simpa using h1, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, h, e⟩ := ih
      refine ⟨L ++ t, by simpa using hc.append_overlap ht hn, ?_, ?_⟩
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact h1 l hl
        · exact h l hl
      · rw [List.map_append, List.prod_append, e, ← pow_succ']
  have nat (n : ℕ) (hn0 : n ≠ 0) : (L.map fun l => of l.2).prod ^ n ≠ 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    obtain ⟨t, ht, h, e⟩ := key m
    intro he
    have := red_prod _ h ht
    rw [e, he, red_one] at this
    exact hn (List.append_eq_nil_iff.mp this.symm).1
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using nat n (by simpa using hk)
  · simpa using nat n (by simpa using hk)

/-- If an element is a product of elements of other factors, its reduced sequence has no term of the
factor `a`. -/
lemma avoid (a : ι) {x : CoprodI G}
    (hx : x ∈ Subgroup.closure {y | ∃ i, i ≠ a ∧ ∃ g : G i, of g = y}) : ∀ l ∈ red x, l.1 ≠ a := by
  have step (i : ι) (h : i ≠ a) (g : G i) (y : CoprodI G) (hy : ∀ l ∈ red y, l.1 ≠ a) :
      ∀ l ∈ red (of g * y), l.1 ≠ a := by
    rintro ⟨j, m⟩ hl rfl
    have e : red (of g * y) = (of g • Word.equiv y).toList := by
      simp only [red, Word.equiv, Equiv.coe_fn_mk, mul_smul]
    rw [e, Word.mem_smul_iff_of_ne h.symm] at hl
    exact hy _ hl rfl
  induction hx using Subgroup.closure_induction_left with
  | one => simp
  | mul_left x hx y _ ih => obtain ⟨i, h, g, rfl⟩ := hx; exact step i h g y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, h, g, rfl⟩ := hx
    rw [← map_inv]; exact step i h g⁻¹ y ih

omit [∀ i, Group (G i)] in
lemma chain_around {a : ι} (x : G a) {A B : List (Σ i, G i)} (hA : Chain A) (hB : Chain B)
    (h : ∀ l ∈ A.getLast?, l.1 ≠ a) (h' : ∀ l ∈ B.head?, l.1 ≠ a) :
    Chain (A ++ [⟨a, x⟩] ++ B) := by
  rw [List.append_assoc, List.singleton_append]
  refine List.isChain_append.mpr ⟨hA, List.isChain_cons.mpr ⟨?_, hB⟩, ?_⟩
  · intro y hy; exact (h' y hy).symm
  · intro y hy z hz
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
    subst hz
    exact h y hy
end powers

/-! ### Step 1: a free subgroup in the first group -/
section first
variable (C : Type) [Group C]

/-- The factors of `P = C * ⟨a⟩ * ⟨b⟩`: `C` for `none`, `⟨a⟩` for `some false`, `⟨b⟩` for
`some true`. -/
abbrev Fac : Option Bool → Type
  | none => C
  | some _ => Multiplicative ℤ

instance : ∀ i, Group (Fac C i)
  | none => inferInstanceAs (Group C)
  | some _ => inferInstanceAs (Group (Multiplicative ℤ))

abbrev P := CoprodI (Fac C)

variable {C}
def c (x : C) : P C := of (i := none) x
/-- The power of a letter: `a` for `false` and `b` for `true`. -/
def l (s : Bool) (k : ℤ) : P C := of (i := some s) (Multiplicative.ofAdd k)

lemma l_add (s : Bool) (j k : ℤ) : (l s j * l s k : P C) = l s (j + k) := by
  simp only [l, ← map_mul]; rfl
lemma l_zero (s : Bool) : (l s 0 : P C) = 1 := map_one _
lemma l_inv (s : Bool) (k : ℤ) : (l s k : P C)⁻¹ = l s (-k) := by
  simp only [l, ← map_inv]; rfl
lemma l_zpow (s : Bool) (j k : ℤ) : (l s j : P C) ^ k = l s (j * k) := by
  simp only [l, ← map_zpow]
  congr 1
  rw [mul_comm]
  exact (ofAdd_zsmul k j).symm

abbrev lt (s : Bool) (k : ℤ) : Σ i, Fac C i := ⟨some s, Multiplicative.ofAdd k⟩

lemma ofAdd_ne {k : ℤ} (h : k ≠ 0) : Multiplicative.ofAdd k ≠ 1 :=
  fun e => h (Multiplicative.ofAdd.injective e)

variable (w : C) (x : ℕ → C)

/-- The elements `z` of the pairs `(z, g)`, numbered by the power of `a` in `g`. -/
def z : ℕ → P C
  | 0 => l true 1
  | 1 => l true 1
  | 2 => l false 1
  | 3 => c w * l true 1 * (c w)⁻¹ * (l true 1)⁻¹
  | i + 4 => c (x i) * l true 1

def g (j : ℕ) : P C := if j = 2 then l true 1 * l false 2 else l false j

variable {w}

lemma z_ne (hw : w ≠ 1) (j : ℕ) (k : ℤ) (hk : k ≠ 0) : z w x j ^ k ≠ 1 := by
  have one (s : Bool) : (l s 1 : P C) ^ k ≠ 1 := by
    rw [l_zpow, one_mul, l, ← map_one (of (M := Fac C) (i := some s)), (of_injective _).ne_iff]
    exact fun h => hk (Multiplicative.ofAdd.injective h)
  match j with
  | 0 => exact one true
  | 1 => exact one true
  | 2 => exact one false
  | 3 =>
    have := pow_ne_one [⟨none, w⟩, lt true 1, ⟨none, w⁻¹⟩, lt true (-1)] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hw, ofAdd_ne one_ne_zero, inv_ne_one.mpr hw, ofAdd_ne (by simp)⟩) (by simp) (by simp) k hk
    convert! this using 2
  | i + 4 =>
    by_cases hx : x i = 1
    · have : z w x (i + 4) = l true 1 := by simp [z, hx, c]
      rw [this]; exact one true
    · have := pow_ne_one [⟨none, x i⟩, lt true 1] (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hx, ofAdd_ne one_ne_zero⟩) (by simp) (by simp) k hk
      convert! this using 2

/-- The reduced sequence of a power of `z` contains only elements of `C` and powers of `b`. -/
lemma z_avoid (j : ℕ) (hj : j ≠ 2) (k : ℤ) : ∀ l ∈ red (z w x j ^ k), l.1 ≠ some false := by
  apply avoid
  apply Subgroup.zpow_mem
  have hc (y : C) : c y ∈ Subgroup.closure
      {y : P C | ∃ i, i ≠ some false ∧ ∃ g : Fac C i, of g = y} :=
    Subgroup.subset_closure ⟨none, by simp, y, rfl⟩
  have hb : l true 1 ∈ Subgroup.closure
      {y : P C | ∃ i, i ≠ some false ∧ ∃ g : Fac C i, of g = y} :=
    Subgroup.subset_closure ⟨some true, by simp, _, rfl⟩
  match j with
  | 0 => exact hb
  | 1 => exact hb
  | 2 => exact absurd rfl hj
  | 3 => exact mul_mem (mul_mem (mul_mem (hc w) hb) (inv_mem (hc w))) (inv_mem hb)
  | i + 4 => exact mul_mem (hc _) hb

lemma last_avoid (j : ℕ) (hj : j ≠ 2) (k : ℤ) :
    ∀ l ∈ (red (z w x j ^ k)).getLast?, l.1 ≠ some false :=
  fun l hl => z_avoid x j hj k l (List.mem_of_mem_getLast? hl)

lemma head_avoid (j : ℕ) (hj : j ≠ 2) (k : ℤ) :
    ∀ l ∈ (red (z w x j ^ k)).head?, l.1 ≠ some false :=
  fun l hl => z_avoid x j hj k l (List.mem_of_mem_head? hl)

lemma red_l (s : Bool) {k : ℤ} (hk : k ≠ 0) : red (l s k : P C) = [lt s k] :=
  red_of fun h => hk (Multiplicative.ofAdd.injective h)

lemma red_ll {s t : Bool} (h : s ≠ t) {j k : ℤ} (hj : j ≠ 0) (hk : k ≠ 0) :
    red (l s j * l t k : P C) = [lt s j, lt t k] :=
  red_two (fun h => hj (Multiplicative.ofAdd.injective h))
    (fun h => hk (Multiplicative.ofAdd.injective h)) (by simpa using h)

lemma fits (hw : w ≠ 1) (n : ℕ) :
    Fits (fun j : Fin n => z w x j) (fun j : Fin n => (g j : P C)) := by
  intro j m hjm k k' hk hk'
  have hjm : (j : ℤ) ≠ m := by exact_mod_cast Fin.val_ne_of_ne hjm
  refine ⟨red_ne_nil (z_ne x hw _ _ hk), ?_, red_ne_nil (z_ne x hw _ _ hk'), ?_⟩ <;>
  by_cases h2 : (j : ℕ) = 2 <;> by_cases h2' : (m : ℕ) = 2
  · omega
  · have : (g j * (g m)⁻¹ : P C) = l true 1 * l false (2 - m) := by
      simp only [g, h2, h2', ite_true, ite_false, l_inv, mul_assoc, l_add]; rfl
    rw [this, red_ll (by simp) one_ne_zero (by omega)]; simp
  · have : (g j * (g m)⁻¹ : P C) = l false (j - 2) * l true (-1) := by
      simp only [g, h2, h2', ite_true, ite_false, mul_inv_rev, l_inv, ← mul_assoc, l_add]; rfl
    rw [this, red_ll (by simp) (by omega) (by simp)]; simp
  · have : (g j * (g m)⁻¹ : P C) = l false (j - m) := by
      simp only [g, h2, h2', ite_false, l_inv, l_add]; rfl
    rw [this, red_l _ (by omega)]; simp
  · omega
  · have : (g j * (g m)⁻¹ : P C) = l true 1 * l false (2 - m) := by
      simp only [g, h2, h2', ite_true, ite_false, l_inv, mul_assoc, l_add]; rfl
    have e : (z w x j : P C) ^ k = l false k := by
      simp only [h2, z, l_zpow, one_mul]
    rw [this, e, red_ll (by simp) one_ne_zero (by omega), red_l _ hk]
    exact chain_around (a := some false) _ (A := [lt false k, lt true 1]) (by simp) (red_chain _)
      (by simp) (head_avoid x _ h2' _)
  · have : (g j * (g m)⁻¹ : P C) = l false (j - 2) * l true (-1) := by
      simp only [g, h2, h2', ite_true, ite_false, mul_inv_rev, l_inv, ← mul_assoc, l_add]; rfl
    have e : (z w x m : P C) ^ k' = l false k' := by
      simp only [h2', z, l_zpow, one_mul]
    rw [this, e, red_ll (by simp) (by omega) (by simp), red_l _ hk']
    have := chain_around (a := some false) (Multiplicative.ofAdd (j - 2 : ℤ))
      (B := [lt true (-1), lt false k']) (red_chain (z w x j ^ k)) (by simp) (last_avoid x _ h2 _)
      (by simp)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  · have : (g j * (g m)⁻¹ : P C) = l false (j - m) := by
      simp only [g, h2, h2', ite_false, l_inv, l_add]; rfl
    rw [this, red_l _ (by omega)]
    exact chain_around _ (red_chain _) (red_chain _) (last_avoid x _ h2 _) (head_avoid x _ h2' _)

/-- Step 1. If `w ≠ 1`, then `b` and the left sides of the relations are a basis of a free
subgroup of `P = C * ⟨a⟩ * ⟨b⟩`. -/
theorem firstFree (hw : w ≠ 1) (n : ℕ) : Function.Injective
    (FreeGroup.lift fun j : Fin (n + 4) => (g j : P C)⁻¹ * z w x j * g j) :=
  test (fits x hw (n + 4))
end first

/-! ### Step 2: a free subgroup in the second group -/
section second

/-- The free product `Q` of `⟨b⟩` (for `false`) and `⟨c⟩` (for `true`). -/
abbrev Q := CoprodI fun _ : Bool => Multiplicative ℤ

def m (s : Bool) (k : ℤ) : Q := of (i := s) (Multiplicative.ofAdd k)

lemma m_add (s : Bool) (j k : ℤ) : m s j * m s k = m s (j + k) := by
  simp only [m, ← map_mul]; rfl
lemma m_inv (s : Bool) (k : ℤ) : (m s k)⁻¹ = m s (-k) := by
  simp only [m, ← map_inv]; rfl
lemma m_zpow (s : Bool) (j k : ℤ) : m s j ^ k = m s (j * k) := by
  simp only [m, ← map_zpow]
  congr 1
  rw [mul_comm]
  exact (ofAdd_zsmul k j).symm

/-- The numbers of the relations in which `c` is conjugated. -/
def Mid (j : ℕ) : Prop := j = 1 ∨ j = 2

noncomputable def y (j : ℕ) : Q := m (if Mid j then true else false) 1
noncomputable def h (j : ℕ) : Q := if Mid j then m false 1 * m true j else m true j

abbrev mt (s : Bool) (k : ℤ) : Σ _ : Bool, Multiplicative ℤ := ⟨s, Multiplicative.ofAdd k⟩

lemma red_prods (L : List (Bool × ℤ)) (h1 : ∀ p ∈ L, p.2 ≠ 0)
    (hc : L.IsChain fun p q => p.1 ≠ q.1) :
    red (L.map fun p => m p.1 p.2).prod = L.map fun p => mt p.1 p.2 := by
  have := red_prod (L.map fun p => mt p.1 p.2) (by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    exact ofAdd_ne (h1 p hp)) ((List.isChain_map _).mpr hc)
  rw [List.map_map] at this
  exact this

lemma fits' (n : ℕ) : Fits (fun j : Fin n => y j) (fun j : Fin n => h j) := by
  intro j i hij k k' hk hk'
  have hij : (j : ℤ) ≠ i := by exact_mod_cast Fin.val_ne_of_ne hij
  have ey (i : ℕ) (k : ℤ) (hk : k ≠ 0) :
      red (y i ^ k) = [mt (if Mid i then true else false) k] := by
    rw [y, m_zpow, one_mul]
    simpa using red_prods [(if Mid i then true else false, k)] (by simpa using hk) (by simp)
  rw [ey _ _ hk, ey _ _ hk']
  refine ⟨by simp, ?_, by simp, ?_⟩ <;> by_cases h2 : Mid j <;> by_cases h2' : Mid i
  all_goals
    simp only [h, h2, h2', ite_true, ite_false, mul_inv_rev, m_inv]
    first
    | rw [show m false 1 * m true j * (m true (-i) * m false (-1)) =
        ([(false, 1), (true, (j - i : ℤ)), (false, -1)].map fun p => m p.1 p.2).prod by
          simp [mul_assoc, ← m_add, sub_eq_add_neg],
        red_prods _ (by simp; omega) (by simp)]
    | rw [show m false 1 * m true j * m true (-i) =
        ([(false, 1), (true, (j - i : ℤ))].map fun p => m p.1 p.2).prod by
          simp [mul_assoc, ← m_add, sub_eq_add_neg],
        red_prods _ (by simp; omega) (by simp)]
    | rw [show m true j * (m true (-i) * m false (-1)) =
        ([(true, (j - i : ℤ)), (false, -1)].map fun p => m p.1 p.2).prod by
          simp [mul_assoc, ← m_add, sub_eq_add_neg],
        red_prods _ (by simp; omega) (by simp)]
    | rw [show m true j * m true (-i) = ([(true, (j - i : ℤ))].map fun p => m p.1 p.2).prod by
          simp [← m_add, sub_eq_add_neg],
        red_prods _ (by simp; omega) (by simp)]
    simp

/-- Step 2. `b` and the right sides of the relations are a basis of a free subgroup of `Q`. -/
theorem secondFree (n : ℕ) : Function.Injective
    (FreeGroup.lift fun j : Fin (n + 4) => (h j)⁻¹ * y j * h j) :=
  test (fits' (n + 4))
end second
end Arche.Lessons.Undecidable.Collapse
