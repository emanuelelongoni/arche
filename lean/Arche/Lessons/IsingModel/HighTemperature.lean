import Arche.Lessons.IsingModel.Paths
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! `prob.ising.high-temperature.proof`: paths carry the correlation. -/

noncomputable section
namespace Arche.Lessons.IsingModel.HighTemperature
open Finset Arche.Lessons.IsingModel.Paths

/-- The power `θ ^ n`, with `θ ^ ∞ = 0`. -/
def pw (θ : ℝ) (n : ℕ∞) : ℝ := if n = ⊤ then 0 else θ ^ n.toNat

@[simp] lemma pw_nat (θ : ℝ) (n : ℕ) : pw θ n = θ ^ n := by simp [pw]
@[simp] lemma pw_top (θ : ℝ) : pw θ ⊤ = 0 := by simp [pw]

lemma pw_succ (θ : ℝ) (n : ℕ∞) : pw θ (n + 1) = θ * pw θ n := by
  cases n with
  | top => simp
  | coe n => rw [show (n : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) by simp, pw_nat, pw_nat, pow_succ']

lemma pw_nonneg {θ : ℝ} (h : 0 ≤ θ) (n : ℕ∞) : 0 ≤ pw θ n := by
  unfold pw; split_ifs <;> positivity

lemma pw_anti {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {m n : ℕ∞} (le : m ≤ n) : pw θ n ≤ pw θ m := by
  cases n with
  | top => rw [pw_top]; exact pw_nonneg h0 m
  | coe n =>
    lift m to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top n) le
    rw [pw_nat, pw_nat]
    exact pow_le_pow_of_le_one h0 h1 (by exact_mod_cast le)

section general
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of the products of `t` along all sequences of at most `N` steps from `x` to `y` that
reach `y` only at the end, distinguished by the first step. -/
def W (t : V → V → ℝ) (y : V) : ℕ → V → ℝ
  | 0, x => if x = y then 1 else 0
  | N + 1, x => if x = y then 1 else ∑ z ∈ univ.erase x, t x z * W t y N z

lemma W_nonneg {t : V → V → ℝ} (ht : ∀ x y, 0 ≤ t x y) (y : V) (N : ℕ) (x : V) :
    0 ≤ W t y N x := by
  induction N generalizing x with
  | zero => unfold W; split_ifs <;> norm_num
  | succ N ih =>
    unfold W
    split_ifs
    · norm_num
    · exact sum_nonneg fun z _ => mul_nonneg (ht x z) (ih z)

/-- The first step of a walk between different points, and the rest. -/
def first {y : V} : {x : V} → (p : Way x y) → x ≠ y → Σ z, Way z y
  | _, .nil, h => absurd rfl h
  | _, .cons (v := z) _ q, _ => ⟨z, q⟩

/-- Each path is such a sequence. -/
lemma paths_le {t : V → V → ℝ} (ht : ∀ x y, 0 ≤ t x y) (y : V) (N : ℕ) (x : V) :
    ∑ p ∈ paths x y with p.length ≤ N, along t p ≤ W t y N x := by
  have same (N : ℕ) : ∑ p ∈ paths y y with p.length ≤ N, along t p ≤ 1 := by
    have : (paths y y).filter (fun p => p.length ≤ N) = {SimpleGraph.Walk.nil} := by
      ext p
      rw [mem_filter, mem_paths, mem_singleton]
      constructor
      · exact fun h => (SimpleGraph.Walk.isPath_iff_nil.mp h.1).eq_nil
      · rintro rfl; simp
    rw [this, sum_singleton, along]
  induction N generalizing x with
  | zero =>
    unfold W
    split_ifs with h
    · subst h; exact same 0
    · rw [sum_eq_zero]
      intro p hp
      exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero
        (Nat.le_zero.mp (mem_filter.mp hp).2)) h
  | succ N ih =>
    unfold W
    split_ifs with h
    · subst h; exact same _
    calc ∑ p ∈ paths x y with p.length ≤ N + 1, along t p
        = ∑ p ∈ paths x y with p.length ≤ N + 1, t x (first p h).1 * along t (first p h).2 := by
          refine sum_congr rfl fun p _ => ?_
          cases p with
          | nil => exact absurd rfl h
          | cons a q => rfl
      _ = ∑ q ∈ ((paths x y).filter fun p => p.length ≤ N + 1).image (first · h),
            t x q.1 * along t q.2 := by
          rw [sum_image]
          intro p _ q _ e
          cases p with
          | nil => exact absurd rfl h
          | cons a p =>
            cases q with
            | nil => exact absurd rfl h
            | cons b q => simp only [first, Sigma.mk.injEq] at e; obtain ⟨rfl, e⟩ := e; cases e; rfl
      _ ≤ ∑ q ∈ (univ.erase x).sigma fun z => (paths z y).filter fun p => p.length ≤ N,
            t x q.1 * along t q.2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
            mul_nonneg (ht _ _) (along_nonneg ht _)
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          rw [mem_filter, mem_paths] at hp
          rw [mem_sigma, mem_filter, mem_paths]
          cases p with
          | nil => exact absurd rfl h
          | cons a p =>
            exact ⟨mem_erase.mpr ⟨a.ne.symm, mem_univ _⟩, hp.1.of_cons,
              Nat.le_of_succ_le_succ hp.2⟩
      _ = ∑ z ∈ univ.erase x, t x z * ∑ p ∈ paths z y with p.length ≤ N, along t p := by
          rw [sum_sigma]; exact sum_congr rfl fun z _ => by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (ht x z)

/-- Steps go between two points with a positive coupling. -/
def coupled (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) : SimpleGraph V where
  Adj u v := u ≠ v ∧ 0 < K u v
  symm := ⟨fun u v h => ⟨h.1.symm, sym u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma tanh_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ Real.tanh a := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le

/-- The induction in step 2. -/
lemma W_le {K : V → V → ℝ} (sym : ∀ x y, K x y = K y x) (nonneg : ∀ x y, 0 ≤ K x y) (y : V)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (row : ∀ x, x ≠ y → ∑ z ∈ univ.erase x, Real.tanh (K x z) ≤ θ) (N : ℕ) (x : V) :
    W (fun u v => Real.tanh (K u v)) y N x ≤ pw θ ((coupled K sym).edist x y) := by
  induction N generalizing x with
  | zero =>
    unfold W
    split_ifs with h
    · subst h; simp [pw]
    · exact pw_nonneg h0 _
  | succ N ih =>
    unfold W
    split_ifs with h
    · subst h; simp [pw]
    obtain ⟨m, hm⟩ : ∃ m, (coupled K sym).edist x y = m + 1 :=
      ⟨_, (tsub_add_cancel_of_le (Order.one_le_iff_pos.mpr <| pos_iff_ne_zero.mpr
        fun e => h (SimpleGraph.edist_eq_zero_iff.mp e))).symm⟩
    rw [hm, pw_succ]
    calc ∑ z ∈ univ.erase x, Real.tanh (K x z) * W (fun u v => Real.tanh (K u v)) y N z
        ≤ ∑ z ∈ univ.erase x, Real.tanh (K x z) * pw θ m := by
          refine sum_le_sum fun z hz => ?_
          rcases (nonneg x z).eq_or_lt with e | pos
          · rw [← e]; simp
          refine mul_le_mul_of_nonneg_left ((ih z).trans (pw_anti h0 h1 ?_))
            (tanh_nonneg (nonneg x z))
          have adj : (coupled K sym).Adj x z := ⟨(ne_of_mem_erase hz).symm, pos⟩
          have tri := (coupled K sym).edist_triangle (u := x) (v := z) (w := y)
          rw [hm, SimpleGraph.edist_eq_one_iff_adj.mpr adj, add_comm 1] at tri
          exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp tri
      _ = (∑ z ∈ univ.erase x, Real.tanh (K x z)) * pw θ m := by rw [sum_mul]
      _ ≤ θ * pw θ m := mul_le_mul_of_nonneg_right (row x h) (pw_nonneg h0 m)

/-- Part (a). -/
lemma parta (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x) (nonneg : ∀ x y, 0 ≤ K x y) (y : V)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (row : ∀ x, x ≠ y → ∑ z ∈ univ.erase x, Real.tanh (K x z) ≤ θ) (x : V) :
    0 ≤ avg (ising K fun _ => 0) (fun σ => sp (σ x) * sp (σ y)) ∧
    avg (ising K fun _ => 0) (fun σ => sp (σ x) * sp (σ y)) ≤
      pw θ ((coupled K sym).edist x y) := by
  by_cases h : x = y
  · subst h
    have : avg (ising K fun _ => 0) (fun σ => sp (σ x) * sp (σ x)) = 1 := by
      simp only [avg, sp_mul_self, one_mul]
      exact div_self (part_pos _).ne'
    rw [this]; simp [pw]
  obtain ⟨lo, hi⟩ := Paths.step1 K sym nonneg h
  refine ⟨lo, hi.trans (le_trans ?_ (W_le sym nonneg y h0 h1 row (Fintype.card V) x))⟩
  refine le_trans (le_of_eq ?_)
    (paths_le (fun u v => tanh_nonneg (nonneg u v)) y (Fintype.card V) x)
  rw [filter_true_of_mem fun p hp => (mem_paths.mp hp).length_lt.le]

end general

/-! ### Step 3: the boundary as one more point -/

lemma tanh_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.tanh (a + b) ≤ Real.tanh a + Real.tanh b := by
  have ca := Real.cosh_pos a
  have cb := Real.cosh_pos b
  have ta := tanh_nonneg ha
  have tb := tanh_nonneg hb
  have formula : Real.tanh (a + b) =
      (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
    have : 1 + Real.tanh a * Real.tanh b ≠ 0 := by positivity
    rw [eq_div_iff this]
    have cab := Real.cosh_pos (a + b)
    rw [Real.cosh_add] at cab
    simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
    field_simp
  rw [formula]
  exact div_le_self (by positivity) (by nlinarith [mul_nonneg ta tb])

lemma tanh_mul_le {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) : Real.tanh (β * k) ≤ k * Real.tanh β := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [mul_add, mul_one, add_mul, one_mul]
    exact (tanh_add_le (by positivity) hβ).trans (by linarith)

variable {d : ℕ}

/-- A point of the grid has at most (in fact exactly) `2 d` neighbours. -/
lemma card_nbs (x : Fin d → ℤ) : #(nbs x) ≤ 2 * d := by
  have sub : nbs x ⊆ (univ : Finset (Fin d × Bool)).image
      fun p => Function.update x p.1 (x p.1 + if p.2 then 1 else -1) := by
    intro y hy
    rw [mem_nbs, Nb] at hy
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, |x i - y i| ≠ 0 := exists_ne_zero_of_sum_ne_zero (by omega)
    rw [← add_sum_erase _ _ (mem_univ i)] at hy
    have rest := sum_nonneg (s := univ.erase i) (f := fun j => |x j - y j|) fun _ _ => abs_nonneg _
    have pos := abs_nonneg (x i - y i)
    have zero : ∀ j ∈ univ.erase i, |x j - y j| = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp (by omega)
    have one : |x i - y i| = 1 := by omega
    have other (j : Fin d) (h : j ≠ i) : y j = x j := by
      have := abs_eq_zero.mp (zero j (mem_erase.mpr ⟨h, mem_univ j⟩)); omega
    rw [mem_image]
    rcases (abs_eq (by norm_num)).mp one with e | e
    · refine ⟨(i, false), mem_univ _, ?_⟩
      ext j
      by_cases h : j = i
      · subst h; simp; omega
      · simp [h, other j h]
    · refine ⟨(i, true), mem_univ _, ?_⟩
      ext j
      by_cases h : j = i
      · subst h; simp; omega
      · simp [h, other j h]
  exact (card_le_card sub).trans (card_image_le.trans (by simp [mul_comm]))

/-- The grid as a graph. -/
def grid (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj := Nb
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

variable (Λ : Finset (Fin d → ℤ)) (β : ℝ)

/-- The number of the neighbours outside `Λ`. -/
def outer (x : Fin d → ℤ) : ℕ := #((nbs x).filter (· ∉ Λ))

/-- The couplings with the additional point `g = none`. -/
def ghost : Option Λ → Option Λ → ℝ
  | some x, some y => if Nb x.1 y.1 then β else 0
  | some x, none => β * outer Λ x.1
  | none, some x => β * outer Λ x.1
  | none, none => 0

lemma ghost_symm (a b : Option Λ) : ghost Λ β a b = ghost Λ β b a := by
  cases a <;> cases b <;> simp [ghost, nb_comm]

lemma ghost_self (a : Option Λ) : ghost Λ β a a = 0 := by
  cases a with
  | none => rfl
  | some x => exact ite_eq_right fun h => h.ne rfl

/-- Configurations with the additional spin are pairs of this spin and `σ' = σ σ_g`. -/
def pairing : Bool × (Λ → Bool) ≃ (Option Λ → Bool) where
  toFun p a := a.elim p.1 fun x => p.2 x == p.1
  invFun σ := (σ none, fun x => σ (some x) == σ none)
  left_inv p := by
    ext x
    · rfl
    · cases h : p.1 <;> cases k : p.2 x <;> simp [h, k]
  right_inv σ := by
    ext a
    cases a with
    | none => rfl
    | some x => cases h : σ none <;> cases k : σ (some x) <;> simp [h, k]

lemma weight_pairing (p : Bool × (Λ → Bool)) :
    weight (ising (ghost Λ β) fun _ => 0) (pairing Λ p) = weight (bc Λ β plus) p.2 := by
  have g := sp_mul_self p.1
  have er (f : Option Λ → ℝ) (a : Option Λ) (h : f a = 0) : ∑ b ∈ univ.erase a, f b = ∑ b, f b :=
    sum_erase _ h
  rw [bc, weight_ising, weight_ising]
  congr 1
  have l (a : Option Λ) : ∑ b ∈ univ.erase a,
      ghost Λ β a b * sp (pairing Λ p a) * sp (pairing Λ p b) =
      ∑ b, ghost Λ β a b * sp (pairing Λ p a) * sp (pairing Λ p b) :=
    er _ a (by rw [ghost_self]; ring)
  have r (x : Λ) : ∑ y ∈ univ.erase x, (if Nb x.1 y.1 then β else 0) * sp (p.2 x) * sp (p.2 y) =
      ∑ y : Λ, (if Nb x.1 y.1 then β else 0) * sp (p.2 x) * sp (p.2 y) :=
    sum_erase _ (by rw [ite_eq_right fun h => h.ne rfl]; ring)
  have out (x : Λ) : sp (pairing Λ p (some x)) * sp (pairing Λ p none) = sp (p.2 x) := by
    change sp (p.2 x == p.1) * sp p.1 = _
    rw [sp_beq, mul_assoc, g, mul_one]
  have inn (x y : Λ) : sp (pairing Λ p (some x)) * sp (pairing Λ p (some y)) =
      sp (p.2 x) * sp (p.2 y) := by
    change sp (p.2 x == p.1) * sp (p.2 y == p.1) = _
    rw [sp_beq, sp_beq]; linear_combination (sp (p.2 x) * sp (p.2 y)) * g
  simp_rw [l, r, Fintype.sum_option, mul_assoc, out, inn, mul_comm (sp (pairing Λ p none)), out]
  simp only [ghost, zero_mul, sum_const_zero, add_zero, zero_add, sum_add_distrib, plus, sp_true,
    sum_const, nsmul_eq_mul, mul_one, outer]
  ring_nf

/-- The mean spin with plus boundary conditions is a correlation with the additional spin. -/
lemma mean_ghost (x : Λ) : avg (bc Λ β plus) (fun σ => sp (σ x)) =
    avg (ising (ghost Λ β) fun _ => 0) (fun σ => sp (σ (some x)) * sp (σ none)) := by
  have g (p : Bool × (Λ → Bool)) :
      sp (pairing Λ p (some x)) * sp (pairing Λ p none) = sp (p.2 x) := by
    change sp (p.2 x == p.1) * sp p.1 = _
    rw [sp_beq, mul_assoc, sp_mul_self, mul_one]
  rw [avg, avg, part, part, ← (pairing Λ).sum_comp, ← (pairing Λ).sum_comp]
  simp_rw [g, weight_pairing, Fintype.sum_prod_type, Fintype.sum_bool, ← two_mul]
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- The sum of the numbers `t` at a point of `Λ`. -/
lemma row_ghost (hβ : 0 ≤ β) (x : Λ) :
    ∑ b ∈ univ.erase (some x), Real.tanh (ghost Λ β (some x) b) ≤ 2 * d * Real.tanh β := by
  rw [sum_erase _ (by rw [ghost_self]; simp), Fintype.sum_option]
  have inner : ∑ y : Λ, Real.tanh (ghost Λ β (some x) (some y)) =
      #((nbs x.1).filter (· ∈ Λ)) * Real.tanh β := by
    have (y : Λ) : Real.tanh (ghost Λ β (some x) (some y)) =
        if Nb x.1 y.1 then Real.tanh β else 0 := by
      rw [ghost]; split_ifs <;> simp
    simp_rw [this]
    rw [sum_coe_sort Λ (fun y => if Nb x.1 y then Real.tanh β else 0), ← sum_filter, sum_const,
      nsmul_eq_mul]
    congr 3
    ext y; simp [and_comm]
  have outer' : Real.tanh (ghost Λ β (some x) none) ≤ outer Λ x.1 * Real.tanh β :=
    tanh_mul_le hβ _
  have total : (#((nbs x.1).filter (· ∈ Λ)) : ℝ) + outer Λ x.1 ≤ 2 * d := by
    have := card_filter_add_card_filter_not (s := nbs x.1) (· ∈ Λ)
    have := card_nbs x.1
    rw [outer]; exact_mod_cast (by omega)
  rw [inner]
  nlinarith [tanh_nonneg hβ]

/-- A way to the additional point gives a way out of `Λ` that is not longer. -/
lemma way_out {a b : Option Λ} (w : (coupled (ghost Λ β) (ghost_symm Λ β)).Walk a b)
    (hb : b = none) (x : Λ) (ha : a = some x) :
    ∃ z ∉ Λ, ∃ p : (grid d).Walk x.1 z, p.length ≤ w.length := by
  induction w generalizing x with
  | nil => rw [ha] at hb; cases hb
  | @cons a c b h w ih =>
    subst ha
    cases c with
    | some y =>
      have nb : Nb x.1 y.1 := by
        by_contra no
        have := h.2
        rw [ghost, ite_eq_right no] at this
        exact lt_irrefl _ this
      obtain ⟨z, hz, p, hp⟩ := ih hb y rfl
      exact ⟨z, hz, .cons (show (grid d).Adj x.1 y.1 from nb) p, by simpa using hp⟩
    | none =>
      have pos : 0 < outer Λ x.1 := by
        by_contra no
        have := h.2
        rw [ghost, Nat.eq_zero_of_not_pos no] at this
        simp at this
      obtain ⟨z, hz⟩ := card_pos.mp pos
      rw [mem_filter, mem_nbs] at hz
      exact ⟨z, hz.2, .cons (show (grid d).Adj x.1 z from hz.1) .nil, by simp⟩

/-- `prob.ising.high-temperature.proof`: (a) for finite `V`, with the distance `edist` in the graph
of the positive couplings and `θ ^ ∞ = 0`; (b) for plus boundary conditions on the grid. -/
theorem certificate :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (K : V → V → ℝ) (sym : ∀ x y, K x y = K y x)
      (_ : ∀ x y, 0 ≤ K x y) (y : V) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      (∀ x, x ≠ y → ∑ z ∈ univ.erase x, Real.tanh (K x z) ≤ θ) → ∀ x,
        0 ≤ avg (ising K fun _ => 0) (fun σ => sp (σ x) * sp (σ y)) ∧
        avg (ising K fun _ => 0) (fun σ => sp (σ x) * sp (σ y)) ≤
          pw θ ((coupled K sym).edist x y)) ∧
    ∀ (d : ℕ) (β : ℝ), 1 ≤ d → 0 ≤ β → 2 * d * Real.tanh β ≤ 1 →
      ∀ (Λ : Finset (Fin d → ℤ)) (x : Λ) (n : ℕ),
        (∀ z, (∃ p : (grid d).Walk x.1 z, p.length < n) → z ∈ Λ) →
        0 ≤ avg (bc Λ β plus) (fun σ => sp (σ x)) ∧
        avg (bc Λ β plus) (fun σ => sp (σ x)) ≤ (2 * d * Real.tanh β) ^ n := by
  refine ⟨fun V _ _ K sym nonneg y θ h0 h1 row x => parta K sym nonneg y θ h0 h1 row x, ?_⟩
  intro d β _ hβ h1 Λ x n reach
  have h0 : 0 ≤ 2 * d * Real.tanh β := mul_nonneg (by positivity) (tanh_nonneg hβ)
  have pos (a b : Option Λ) : 0 ≤ ghost Λ β a b := by
    cases a <;> cases b <;> simp only [ghost] <;> positivity
  have row (a : Option Λ) (ha : a ≠ none) :
      ∑ b ∈ univ.erase a, Real.tanh (ghost Λ β a b) ≤ 2 * d * Real.tanh β := by
    cases a with
    | none => exact absurd rfl ha
    | some x => exact row_ghost Λ β hβ x
  obtain ⟨lo, hi⟩ := parta (ghost Λ β) (ghost_symm Λ β) pos none _ h0 h1 row (some x)
  rw [mean_ghost]
  refine ⟨lo, hi.trans ?_⟩
  rw [← pw_nat]
  refine pw_anti h0 h1 ?_
  by_contra lt
  rw [not_le] at lt
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt lt)
  obtain ⟨z, hz, p, hp⟩ := way_out Λ β w rfl x rfl
  rw [← hw] at lt
  exact hz (reach z ⟨p, lt_of_le_of_lt hp (by exact_mod_cast lt)⟩)

end Arche.Lessons.IsingModel.HighTemperature
