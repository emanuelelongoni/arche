import Arche.Lessons.HyperbolicGroups.Free
import Arche.Lessons.HyperbolicGroups.NorthSouth

/-! `x.grp.hyperbolic.shift`: the element `g = aba⁻¹` of the free group with the basis `a, b`, its
two limits as infinite reduced words, and the least number of steps from pole to pole. -/

namespace Arche.Lessons.HyperbolicGroups.Shift

open Arche.Lessons.HyperbolicGroups Boundary BoundaryTopology NorthSouth
open Arche.Lessons.HyperbolicGroups.Free

/-- The free group with the basis `a, b` and the word metric of this basis. -/
abbrev F := WordSpace (basis (Fin 2))

def a : F := FreeGroup.of (0 : Fin 2)
def b : F := FreeGroup.of (1 : Fin 2)
def g : F := a * b * a⁻¹

/-- The point of the boundary that belongs to an infinite reduced word. -/
noncomputable abbrev pt (s : Free.Infinite (Fin 2)) : Bdry zero_hyperbolic (1 : F) :=
  end_ zero_hyperbolic s

/-- The beginning with `i` letters, as an element of `F`. -/
def first (s : Free.Infinite (Fin 2)) (i : ℕ) : F := start s.1 i

lemma rep_pt (s : Free.Infinite (Fin 2)) : Rep (pt s) (first s) := ⟨_, rfl⟩

/-- The infinite word `a b^{±1} b^{±1} …`. -/
def pole (ε : Bool) : Free.Infinite (Fin 2) :=
  ⟨fun k => if k = 0 then (0, true) else (1, ε), fun k => by
    rcases k with _ | k <;> simp⟩

/-- The infinite word that begins with `a`, has then `n` letters `b^{±1}`, and then only letters
`a` or only letters `a⁻¹`. -/
def word (ε τ : Bool) (n : ℕ) (h : τ = true ∨ 1 ≤ n) : Free.Infinite (Fin 2) :=
  ⟨fun k => if k = 0 then (0, true) else if k ≤ n then (1, ε) else (0, τ), fun k => by
    rcases k with _ | k
    · by_cases n0 : 1 ≤ n
      · simp [n0]
      · simp [n0, h.resolve_right n0]
    · by_cases h1 : k + 1 + 1 ≤ n
      · simp [h1, show k + 1 ≤ n by omega]
      · by_cases h2 : k + 1 ≤ n <;> simp [h1, h2]⟩

/-- A letter as an element of `F`. -/
def letter (x : Fin 2 × Bool) : F := FreeGroup.mk [x]

lemma letter_a : letter (0, true) = a := rfl
lemma letter_a' : letter (0, false) = a⁻¹ := rfl
lemma letter_b : letter (1, true) = b := rfl
lemma letter_b' : letter (1, false) = b⁻¹ := rfl

lemma first_zero (s : Free.Infinite (Fin 2)) : first s 0 = 1 := rfl

lemma first_succ (s : Free.Infinite (Fin 2)) (i : ℕ) :
    first s (i + 1) = first s i * letter (s.1 i) := by
  have e : (List.range (i + 1)).map s.1 = (List.range i).map s.1 ++ [s.1 i] := by
    rw [List.range_succ, List.map_append]; rfl
  exact (congrArg FreeGroup.mk e).trans FreeGroup.mul_mk.symm

/-- The beginnings of `word` as products. -/
lemma first_word (ε τ : Bool) (n : ℕ) (h : τ = true ∨ 1 ≤ n) (j : ℕ) :
    first (word ε τ n h) (n + 1 + j) = a * letter (1, ε) ^ n * letter (0, τ) ^ j := by
  induction j with
  | zero =>
    have (m : ℕ) (hm : m ≤ n) : first (word ε τ n h) (m + 1) = a * letter (1, ε) ^ m := by
      induction m with
      | zero => rw [first_succ, first_zero, one_mul, pow_zero, mul_one]; rfl
      | succ m ih =>
        rw [first_succ, ih (by omega), pow_succ, ← mul_assoc]
        simp [word, hm]
    rw [Nat.add_zero, this n le_rfl, pow_zero, mul_one]
  | succ j ih =>
    rw [← Nat.add_assoc, first_succ, ih, pow_succ, ← mul_assoc]
    simp [word, show ¬ n + 1 + j ≤ n by omega]

lemma g_pow (n : ℕ) : g ^ n = a * b ^ n * a⁻¹ := conj_pow

lemma g_inv_pow (n : ℕ) : g⁻¹ ^ n = a * b⁻¹ ^ n * a⁻¹ := by
  rw [show g⁻¹ = a * b⁻¹ * a⁻¹ by unfold g; group, conj_pow]

/-- Step 1: for `n ≥ 1` the reduced word of `g ^ n` is `a b … b a⁻¹`. -/
lemma g_word {n : ℕ} (hn : 1 ≤ n) : g ^ n = first (word true false n (Or.inr hn)) (n + 2) := by
  rw [show n + 2 = n + 1 + 1 from rfl, first_word, g_pow, pow_one, letter_b, letter_a']

lemma g_inv_word {n : ℕ} (hn : 1 ≤ n) :
    g⁻¹ ^ n = first (word false false n (Or.inr hn)) (n + 2) := by
  rw [show n + 2 = n + 1 + 1 from rfl, first_word, g_inv_pow, pow_one, letter_b', letter_a']

/-- `|g ^ n| = n + 2`. -/
lemma g_length {n : ℕ} (hn : 1 ≤ n) : dist 1 (g ^ n) = n + 2 := by
  have e : dist (1 : F) (g ^ n) = (basis (Fin 2)).wordLength (g ^ n : F) :=
    Shared.length_eq (basis (Fin 2)) (g ^ n : F)
  rw [e, g_word hn]
  have : (basis (Fin 2)).wordLength (first (word true false n (Or.inr hn)) (n + 2)) = n + 2 :=
    (Free.length_eq (start _ (n + 2))).trans (by rw [start_word]; simp)
  rw [this]; push_cast; ring

/-- Step 1: products of beginnings that agree in `m` letters. -/
lemma gp_ge {s t : Free.Infinite (Fin 2)} {m i j : ℕ} (e : ∀ k < m, s.1 k = t.1 k) (hi : m ≤ i)
    (hj : m ≤ j) : (m : ℝ) ≤ gp (first s i) (first t j) 1 := by
  refine le_of_le_of_eq (Nat.cast_le.mpr ?_) (product (start s.1 i) (start t.1 j)).symm
  exact le_common.mpr fun k hk =>
    ⟨s.1 k, start_letter s (by omega), by rw [e k hk]; exact start_letter t (by omega)⟩

/-- Step 1: the product of long beginnings is the length of the common beginning. -/
lemma gp_eq {s t : Free.Infinite (Fin 2)} {m i j : ℕ} (e : ∀ k < m, s.1 k = t.1 k)
    (ne : s.1 m ≠ t.1 m) (hi : m < i) (hj : m < j) : gp (first s i) (first t j) 1 = m := by
  refine le_antisymm (le_of_eq_of_le (product (start s.1 i) (start t.1 j)) ?_)
    (gp_ge e hi.le hj.le)
  refine Nat.cast_le.mpr (not_lt.mp fun lt => ?_)
  obtain ⟨c, h1, h2⟩ := le_common.mp (Nat.succ_le_of_lt lt) m (Nat.lt_succ_self m)
  rw [start_letter s hi] at h1
  rw [start_letter t hj] at h2
  exact ne (Option.some_injective _ (h1.trans h2.symm))

/-- As `δ = 0`, any sequences bound the product from below without a loss. -/
lemma le_product {ξ η : Bdry zero_hyperbolic (1 : F)} {x y : ℕ → F} (hx : Rep ξ x) (hy : Rep η y)
    {r : ℝ} (k : ∀ n, ∃ i ≥ n, ∃ j ≥ n, r ≤ gp (x i) (y j) 1) : (r : EReal) ≤ gpInf 1 ξ η := by
  simpa using le_gpInf hx hy k

/-- Step 1: `(ξ|η)` is the length of the longest common beginning. -/
lemma product_eq {s t : Free.Infinite (Fin 2)} {m : ℕ} (e : ∀ k < m, s.1 k = t.1 k)
    (ne : s.1 m ≠ t.1 m) : gpInf 1 (pt s) (pt t) = (m : ℝ) := by
  have large (n : ℕ) : m < max n (m + 1) := by omega
  apply le_antisymm
  · refine not_lt.mp fun lt => ?_
    obtain ⟨n, hn⟩ := of_lt_gpInf (rep_pt s) (rep_pt t) lt
    have := hn (max n (m + 1)) (le_max_left _ _) (max n (m + 1)) (le_max_left _ _)
    rw [gp_eq e ne (large _) (large _)] at this
    exact lt_irrefl _ this
  · exact le_product (rep_pt s) (rep_pt t) fun n => ⟨max n (m + 1), le_max_left _ _,
      max n (m + 1), le_max_left _ _, (gp_eq e ne (large _) (large _)).ge⟩

/-- The words `a b^{±1} … b^{±1} a^{±1} …` and `a b^{±1} b^{±1} …` have `n + 1` common letters. -/
lemma word_pole {ε τ : Bool} {n : ℕ} {h : τ = true ∨ 1 ≤ n} {k : ℕ} (hk : k < n + 1) :
    (word ε τ n h).1 k = (pole ε).1 k := by
  simp [word, pole, show k ≤ n by omega]

lemma word_pole_ne {ε τ : Bool} {n : ℕ} {h : τ = true ∨ 1 ≤ n} :
    (word ε τ n h).1 (n + 1) ≠ (pole ε).1 (n + 1) := by
  simp [word, pole]

/-- Step 1: a sequence of words that begin like `pole ε` belongs to this point. -/
lemma rep_pole (ε : Bool) {x : ℕ → F}
    (hx : ∀ n (hn : 1 ≤ n), x n = first (word ε false n (Or.inr hn)) (n + 2)) :
    Rep (pt (pole ε)) x := by
  refine rep_of_same (rep_pt _) (fun r => ⟨⌈r⌉₊ + 1, fun i hi j hj => ?_⟩)
    fun r => ⟨⌈r⌉₊ + 1, fun i hi => ?_⟩
  · rw [hx i (by omega), hx j (by omega)]
    exact (Nat.le_ceil r).trans (gp_ge (fun k hk => (word_pole (by omega)).trans
      (word_pole (by omega)).symm) (by omega) (by omega))
  · rw [hx i (by omega)]
    exact (Nat.le_ceil r).trans (gp_ge (fun k hk => (word_pole (by omega)).symm) (by omega)
      (by omega))

/-- Step 1: `g⁺ = abbb…`. -/
lemma rep_plus : Rep (pt (pole true)) fun n : ℕ => g ^ n := rep_pole true fun _ => g_word

/-- Step 1: `g⁻ = ab⁻¹b⁻¹b⁻¹…`. -/
lemma rep_minus : Rep (pt (pole false)) fun n : ℕ => g⁻¹ ^ n := rep_pole false fun _ => g_inv_word

/-- Step 2: `2r - 2` steps are enough. -/
lemma enough {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * r - 2 ≤ n) (ξ : Bdry zero_hyperbolic (1 : F))
    (le : gpInf 1 ξ (pt (pole false)) ≤ (r : ℝ)) :
    ((r : ℝ) : EReal) ≤ gpInf 1 (g ^ n • ξ) (pt (pole true)) := by
  obtain ⟨x, rfl⟩ : ∃ x, pt x = ξ := (end_bijective zero_hyperbolic).2 ξ
  -- the length `s` of the common beginning
  have ex : ∃ k, x.1 k ≠ (pole false).1 k := by
    by_contra! all
    have : x = pole false := Subtype.ext (funext all)
    rw [this, gpInf_top.mpr rfl] at le
    exact absurd le (not_le.mpr (EReal.coe_lt_top _))
  classical
  obtain ⟨s, ne, agree⟩ : ∃ s, x.1 s ≠ (pole false).1 s ∧ ∀ k < s, x.1 k = (pole false).1 k :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => not_not.mp (Nat.find_min ex hk)⟩
  rw [product_eq agree ne, EReal.coe_le_coe_iff, Nat.cast_le] at le
  have n1 : 1 ≤ n := by omega
  have back (i : ℕ) (hi : s < i) : gp (first x i) (g⁻¹ ^ n) 1 = s := by
    rw [g_inv_word n1]
    exact gp_eq (fun k hk => (agree k hk).trans (word_pole (by omega)).symm)
      (by rw [word_pole (by omega)]; exact ne) hi (by omega)
  refine le_product (rep_smul (g ^ n) (rep_pt x)) rep_plus fun m =>
    ⟨max m (s + 1), le_max_left _ _, max m (n + 1), le_max_left _ _, ?_⟩
  have u : (r : ℝ) ≤ gp (g ^ n * first x (max m (s + 1))) (g ^ n) 1 := by
    rw [moved (wordLike _), g_length n1, back _ (by omega)]
    have : (r : ℝ) + s ≤ n + 2 := by exact_mod_cast (by omega : r + s ≤ n + 2)
    linarith
  have v : (r : ℝ) ≤ gp (g ^ n) (g ^ max m (n + 1)) 1 := by
    rw [g_word n1, g_word (n1.trans ((Nat.le_succ n).trans (le_max_right m (n + 1))))]
    exact gp_ge (fun k hk => (word_pole (by omega)).trans (word_pole (by
      have := le_max_right m (n + 1); omega)).symm) (by omega)
      (by have := le_max_right m (n + 1); omega)
  have := (zero_hyperbolic (α := Fin 2)).2 (g ^ n * first x (max m (s + 1)))
    (g ^ max m (n + 1)) (g ^ n) 1
  rw [sub_zero] at this
  exact (le_min u v).trans this

/-- Step 3: `ξ = a b^{-(r-1)} a a a …`. -/
def start_ (r : ℕ) : Free.Infinite (Fin 2) := word false true (r - 1) (Or.inl rfl)

/-- Step 3: `2r - 3` steps move this point to `a b^{r-2} a a a …`. -/
lemma image {r : ℕ} (hr : 2 ≤ r) :
    g ^ (2 * r - 3) • pt (start_ r) = pt (word true true (r - 2) (Or.inl rfl)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have e (j : ℕ) : g ^ (2 * (q + 2) - 3) * first (start_ (q + 2)) (q + 1 + 1 + j) =
      first (word true true q (Or.inl rfl)) (q + 1 + j) := by
    change _ * first (word false true (q + 1) (Or.inl rfl)) _ = _
    rw [first_word, first_word, g_pow, letter_b,
      letter_b', letter_a, show 2 * (q + 2) - 3 = q + (q + 1) by omega, pow_add, inv_pow]
    group
  have l := rep_sub (rep_smul (g ^ (2 * (q + 2) - 3)) (rep_pt (start_ (q + 2))))
    (f := fun j => q + 1 + 1 + j) fun _ _ k => Nat.add_lt_add_left k _
  have m := rep_sub (rep_pt (word true true q (Or.inl rfl))) (f := fun j => q + 1 + j)
    fun _ _ k => Nat.add_lt_add_left k _
  refine rep_unique l ?_
  rw [show ((fun i => g ^ (2 * (q + 2) - 3) • first (start_ (q + 2)) i) ∘
    fun j => q + 1 + 1 + j) = first (word true true q (Or.inl rfl)) ∘ fun j => q + 1 + j from
    funext e]
  exact m

/-- Step 3: one step less is not enough. -/
lemma less {r : ℕ} (hr : 2 ≤ r) : gpInf 1 (pt (start_ r)) (pt (pole false)) = (r : ℝ) ∧
    gpInf 1 (g ^ (2 * r - 3) • pt (start_ r)) (pt (pole true)) = ((r - 1 : ℕ) : ℝ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact ⟨product_eq (m := q + 2) (fun k hk => word_pole hk) word_pole_ne,
    image hr ▸ product_eq (m := q + 1) (fun k hk => word_pole hk) word_pole_ne⟩

/-- `x.grp.hyperbolic.shift.solution` -/
theorem certificate :
    -- (a) the words `g⁺ = abbb…` and `g⁻ = ab⁻¹b⁻¹b⁻¹…`, and the product of two infinite words
    ((∀ k, (pole true).1 k = if k = 0 then (0, true) else (1, true)) ∧
      (∀ k, (pole false).1 k = if k = 0 then (0, true) else (1, false)) ∧
      Rep (pt (pole true)) (fun n : ℕ => g ^ n) ∧ Rep (pt (pole false)) (fun n : ℕ => g⁻¹ ^ n) ∧
      ∀ s t : Free.Infinite (Fin 2), (s = t → gpInf 1 (pt s) (pt t) = ⊤) ∧
        ∀ m : ℕ, (∀ k < m, s.1 k = t.1 k) → s.1 m ≠ t.1 m →
          gpInf 1 (pt s) (pt t) = (m : ℝ)) ∧
    -- (b)
    ∀ r : ℕ, 2 ≤ r → IsLeast {N : ℕ | ∀ n ≥ N, ∀ ξ : Bdry zero_hyperbolic (1 : F),
      gpInf 1 ξ (pt (pole false)) ≤ (r : ℝ) →
        ((r : ℝ) : EReal) ≤ gpInf 1 (g ^ n • ξ) (pt (pole true))} (2 * r - 2) := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, rep_plus, rep_minus,
    fun s t => ⟨fun e => gpInf_top.mpr (e ▸ rfl), fun m => product_eq⟩⟩,
    fun r hr => ⟨fun n hn => enough hr hn, fun N hN => ?_⟩⟩
  by_contra! lt
  obtain ⟨u, v⟩ := less hr
  have := hN (2 * r - 3) (by omega) _ u.le
  rw [v, EReal.coe_le_coe_iff, Nat.cast_le] at this
  omega

end Arche.Lessons.HyperbolicGroups.Shift
