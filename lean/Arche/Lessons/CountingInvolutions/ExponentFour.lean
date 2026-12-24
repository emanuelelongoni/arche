import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
Sanov's theorem for the exponent four. An expression `h₀ x h₁ x ⋯ x hₘ` is a function `h : ℕ → H`
together with the number `m` of the factors `x`, so the inner positions are `1, …, m - 1`.
-/

namespace Arche.Lessons.CountingInvolutions.ExponentFour

variable {G : Type*} [Group G] {H : Subgroup G} {x : G}

/-- The element `h₀ x h₁ x ⋯ x hₘ`. -/
def V (x : G) (h : ℕ → H) : ℕ → G
  | 0 => h 0
  | m + 1 => V x h m * x * h (m + 1)

/-- The expression has as few factors `x` as possible for its element. -/
def Shortest (x : G) (h : ℕ → H) (m : ℕ) : Prop :=
  ∀ (h' : ℕ → H) (m' : ℕ), V x h' m' = V x h m → m ≤ m'

lemma V_congr {h h' : ℕ → H} : ∀ {m}, (∀ i ≤ m, h' i = h i) → V x h' m = V x h m
  | 0, e => by simp [V, e 0 le_rfl]
  | m + 1, e => by
    rw [V, V, e _ le_rfl, V_congr fun i hi => e i (by omega)]

/-- A change of the last element. -/
lemma V_last {h h' : ℕ → H} {m} {a : H} (e : ∀ i < m, h' i = h i) (l : h' m = h m * a) :
    V x h' m = V x h m * a := by
  cases m with
  | zero => simp [V, l]
  | succ m =>
    rw [V, V, l, V_congr fun i hi => e i (by omega)]
    simp [mul_assoc]

/-- Equal tails after equal beginnings. -/
lemma V_tail {h h' : ℕ → H} {m n} (e : V x h' m = V x h n) :
    ∀ k, (∀ i, 1 ≤ i → i ≤ k → h' (m + i) = h (n + i)) → V x h' (m + k) = V x h (n + k)
  | 0, _ => e
  | k + 1, t => by
    rw [← add_assoc, ← add_assoc, V, V, V_tail e k fun i h1 h2 => t i h1 (by omega)]
    have := t (k + 1) (by omega) le_rfl
    rw [← add_assoc, ← add_assoc] at this
    rw [this]

/-- In a shortest expression the inner elements are not trivial. -/
lemma inner_ne_one (hx : x ^ 2 ∈ H) {h : ℕ → H} {m} (s : Shortest x h m) {i : ℕ}
    (hi : i + 2 ≤ m) : h (i + 1) ≠ 1 := by
  intro one
  let a : H := ⟨x ^ 2, hx⟩ * h (i + 2)
  let h' : ℕ → H := fun j => if j < i then h j else if j = i then h i * a else h (j + 2)
  have start : V x h' i = V x h (i + 2) := by
    rw [V_last (h := h) (a := a) (fun j hj => by simp [h', hj]) (by simp [h'])]
    simp [V, one, a, pow_two, mul_assoc]
  have := s h' (i + (m - (i + 2))) (by
    rw [V_tail start (m - (i + 2)) fun j h1 _ => by
      simp only [h', show ¬ i + j < i by omega, show ¬ i + j = i by omega, ite_false]
      congr 1; omega]
    congr 1; omega)
  omega

/-- Step 1. The rewriting rule for the inner position `i + 1`. -/
lemma rewriting (four : ∀ g : G, g ^ 4 = 1) (hx : x ^ 2 ∈ H) (h : ℕ → H) {m i : ℕ}
    (hi : i + 2 ≤ m) : ∃ h' : ℕ → H, V x h' m = V x h m ∧ h' i = h i * (h (i + 1))⁻¹ ∧
      ∀ j, j < i ∨ i + 2 < j → h' j = h j := by
  let y : H := ⟨x ^ 2, hx⟩
  let b := h (i + 1)
  let h' : ℕ → H := fun j => if j = i then h i * b⁻¹ else
    if j = i + 1 then y⁻¹ * b⁻¹ * y⁻¹ else if j = i + 2 then b⁻¹ * h (i + 2) else h j
  -- the consequence of `(xh)⁴ = 1`
  have rule : x * (b : G) * x =
      (b : G)⁻¹ * x * ((x ^ 2)⁻¹ * (b : G)⁻¹ * (x ^ 2)⁻¹) * x * (b : G)⁻¹ := by
    have e : (x * (b : G) * x) * (b * x * b * x * b) = 1 := by
      rw [← four (x * b)]; simp [pow_succ, mul_assoc]
    rw [eq_inv_of_mul_eq_one_left e]
    group
  have start : V x h' (i + 2) = V x h (i + 2) := by
    have l : V x h' i = V x h i * (b⁻¹ : H) :=
      V_last (fun j hj => by simp [h', show j ≠ i by omega, show j ≠ i + 1 by omega,
        show j ≠ i + 2 by omega]) (by simp [h'])
    have e1 : h' (i + 1) = y⁻¹ * b⁻¹ * y⁻¹ := by simp [h']
    have e2 : h' (i + 2) = b⁻¹ * h (i + 2) := by simp [h']
    calc V x h' (i + 2)
        = V x h i * ((b : G)⁻¹ * x * ((x ^ 2)⁻¹ * (b : G)⁻¹ * (x ^ 2)⁻¹) * x * (b : G)⁻¹)
            * h (i + 2) := by
          rw [V, V, l, e1, e2]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, y, mul_assoc]
      _ = V x h i * (x * (b : G) * x) * h (i + 2) := by rw [← rule]
      _ = _ := by rw [V, V]; simp only [b, mul_assoc]
  have far : ∀ j, j < i ∨ i + 2 < j → h' j = h j := fun j hj => by
    simp [h', show j ≠ i by omega, show j ≠ i + 1 by omega, show j ≠ i + 2 by omega]
  refine ⟨h', ?_, by simp [h', b], far⟩
  have := V_tail start (m - (i + 2)) fun j h1 _ => far _ (by omega)
  rwa [show i + 2 + (m - (i + 2)) = m by omega] at this

/-- `Q h j d` is the element `Q_{j,j+d}`. -/
def Q (h : ℕ → H) : ℕ → ℕ → H
  | j, 0 => h j
  | j, d + 1 => h j * (Q h (j + 1) d)⁻¹

/-- Step 2. Every `Q_{j,k}` stands in the position `j` of an expression of the same length,
with the old elements before it. -/
lemma many (four : ∀ g : G, g ^ 4 = 1) (hx : x ^ 2 ∈ H) (h : ℕ → H) {m : ℕ} :
    ∀ d j, 1 ≤ j → j + d < m →
      ∃ h' : ℕ → H, V x h' m = V x h m ∧ h' j = Q h j d ∧ ∀ i < j, h' i = h i
  | 0, _, _, _ => ⟨h, rfl, rfl, fun _ _ => rfl⟩
  | d + 1, j, hj, hd => by
    obtain ⟨h₁, v₁, q₁, old₁⟩ := many four hx h (m := m) d (j + 1) (by omega) (by omega)
    obtain ⟨h₂, v₂, q₂, old₂⟩ := rewriting four hx h₁ (m := m) (i := j) (by omega)
    refine ⟨h₂, v₂.trans v₁, ?_, fun i hi => (old₂ i (.inl hi)).trans (old₁ i (by omega))⟩
    rw [q₂, q₁, old₁ j (by omega), Q]

/-- Step 2, the last remark. -/
lemma Q_ne_one (four : ∀ g : G, g ^ 4 = 1) (hx : x ^ 2 ∈ H) {h : ℕ → H} {m : ℕ}
    (s : Shortest x h m) {d j : ℕ} (hj : 1 ≤ j) (hd : j + d < m) : Q h j d ≠ 1 := by
  obtain ⟨h', v, q, -⟩ := many four hx h (m := m) d j hj hd
  have s' : Shortest x h' m := fun h'' m'' e => s h'' m'' (e.trans v)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← q]
  exact inner_ne_one hx s' (by omega)

/-- Step 3. Cancelling from the left: the `Q_{j,k}` with fixed `j` are different. -/
lemma Q_different (four : ∀ g : G, g ^ 4 = 1) (hx : x ^ 2 ∈ H) {h : ℕ → H} {m : ℕ}
    (s : Shortest x h m) : ∀ d e j, 1 ≤ j → d < e → j + e < m → Q h j d ≠ Q h j e
  | 0, e + 1, j, hj, _, he => fun eq => by
    rw [Q, Q] at eq
    exact Q_ne_one four hx s (j := j + 1) (d := e) (by omega) (by omega)
      (by simpa using eq)
  | d + 1, e + 1, j, hj, lt, he => fun eq => by
    rw [Q, Q] at eq
    exact Q_different four hx s d e (j + 1) (by omega) (by omega) (by omega)
      (inv_injective (mul_left_cancel eq))

/-- Step 3. A shortest expression has at most `|H| + 1` elements of `H`. -/
lemma short [Finite H] (four : ∀ g : G, g ^ 4 = 1) (hx : x ^ 2 ∈ H) {h : ℕ → H} {m : ℕ}
    (s : Shortest x h m) : m + 1 ≤ Nat.card H + 1 := by
  classical
  have := Fintype.ofFinite H
  have pos : 0 < Nat.card H := Nat.card_pos
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · omega
  have inj : Set.InjOn (fun d => Q h 1 d) (Finset.range (m - 1) : Set ℕ) := by
    intro d hd e he eq
    have hd' : d < m - 1 := by simpa using hd
    have he' : e < m - 1 := by simpa using he
    rcases lt_trichotomy d e with lt | rfl | lt
    · exact absurd eq (Q_different four hx s d e 1 le_rfl lt (by omega))
    · rfl
    · exact absurd eq.symm (Q_different four hx s e d 1 le_rfl lt (by omega))
  have maps : Set.MapsTo (fun d => Q h 1 d) (Finset.range (m - 1) : Set ℕ)
      ((Finset.univ.erase (1 : H) : Finset H) : Set H) := by
    intro d hd
    have hd' : d < m - 1 := by simpa using hd
    simpa using Q_ne_one four hx s (j := 1) (d := d) le_rfl (by omega)
  have := Finset.card_le_card_of_injOn _ maps inj
  rw [Finset.card_range, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card] at this
  omega

/-- Every element of `⟨H, x⟩` has an expression. -/
lemma exists_expr (hx : x ^ 2 ∈ H) {S : Set G} (hS : S ⊆ H) {g : G}
    (hg : g ∈ Subgroup.closure (insert x S)) : ∃ (h : ℕ → H) (m : ℕ), V x h m = g := by
  have addH {g : G} (a : H) : (∃ (h : ℕ → H) (m : ℕ), V x h m = g) →
      ∃ (h : ℕ → H) (m : ℕ), V x h m = g * a := by
    rintro ⟨h, m, rfl⟩
    exact ⟨fun j => if j = m then h m * a else h j, m,
      V_last (fun i hi => by simp [show i ≠ m by omega]) (by simp)⟩
  have addx {g : G} : (∃ (h : ℕ → H) (m : ℕ), V x h m = g) →
      ∃ (h : ℕ → H) (m : ℕ), V x h m = g * x := by
    rintro ⟨h, m, rfl⟩
    refine ⟨fun j => if j ≤ m then h j else 1, m + 1, ?_⟩
    rw [V, V_congr (h := h) fun i hi => by simp [hi]]
    simp
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨fun _ => 1, 0, by simp [V]⟩
  | mul_right g _ y hy ih =>
    rcases hy with rfl | hy
    · exact addx ih
    · exact addH ⟨y, hS hy⟩ ih
  | mul_inv_cancel g _ y hy ih =>
    rcases hy with rfl | hy
    · have := addH (⟨y ^ 2, hx⟩ : H)⁻¹ (addx ih)
      simpa [pow_two, mul_assoc] using this
    · exact addH (⟨y, hS hy⟩ : H)⁻¹ ih

/-- Step 3. The group `⟨H, x⟩` is finite. -/
lemma finite_step (four : ∀ g : G, g ^ 4 = 1) (hx : x ^ 2 ∈ H) (fin : (H : Set G).Finite)
    {S : Set G} (hS : S ⊆ H) : (Subgroup.closure (insert x S) : Set G).Finite := by
  classical
  have : Finite H := fin
  let ext (m : ℕ) (f : Fin (m + 1) → H) : ℕ → H := fun j => if l : j < m + 1 then f ⟨j, l⟩ else 1
  have cover : (Subgroup.closure (insert x S) : Set G) ⊆
      ⋃ m ∈ Set.Iic (Nat.card H), Set.range fun f : Fin (m + 1) → H => V x (ext m f) m := by
    intro g hg
    have ex : ∃ m, ∃ h : ℕ → H, V x h m = g := by
      obtain ⟨h, m, e⟩ := exists_expr hx hS hg
      exact ⟨m, h, e⟩
    obtain ⟨h, e⟩ := Nat.find_spec ex
    have s : Shortest x h (Nat.find ex) := fun h' m' e' => Nat.find_min' ex ⟨h', e'.trans e⟩
    have le := short four hx s
    refine Set.mem_biUnion (show Nat.find ex ∈ Set.Iic (Nat.card H) by simp only [Set.mem_Iic]; omega)
      ⟨fun j => h j, ?_⟩
    exact (V_congr fun i hi => dite_eq_left (Nat.lt_succ_of_le hi)).trans e
  exact ((Set.finite_Iic _).biUnion fun m _ => Set.finite_range _).subset cover

/-- grp.geometric.exponent-four.proof. Sanov's theorem: each generator is added in two halves,
first its square and then the generator itself. -/
theorem sanov (fg : Group.FG G) (four : ∀ g : G, g ^ 4 = 1) : Finite G := by
  classical
  obtain ⟨_, s, _, hs⟩ := Group.fg_iff'.mp fg
  have fin (t : Finset G) : (Subgroup.closure (t : Set G) : Set G).Finite := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert x t _ ih =>
      rw [Finset.coe_insert]
      -- `K = ⟨H, y⟩` with `y = x²` and `y² = 1`
      have y2 : (x ^ 2) ^ 2 ∈ Subgroup.closure (t : Set G) := by
        rw [← pow_mul, four x]; exact one_mem _
      have K := finite_step four y2 ih Subgroup.subset_closure
      exact finite_step four (Subgroup.subset_closure (Set.mem_insert _ _)) K
        ((Set.subset_insert _ _).trans Subgroup.subset_closure)
  have := fin s
  rw [hs] at this
  exact Set.finite_univ_iff.mp this

end Arche.Lessons.CountingInvolutions.ExponentFour
