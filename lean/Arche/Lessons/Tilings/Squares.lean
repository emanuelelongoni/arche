import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-!
# Rectangles made of squares (Dehn)

Lengths are measured by a function that is linear over the rationals. All rectangles have
their sides parallel to the axes.
-/

namespace Arche.Lessons.Tilings.Squares

open Set

/-- The rectangles `[x i, x' i] × [y i, y' i]` divide the rectangle `[u, u'] × [v, v']`:
they have positive sides, their union is the whole, and their interiors are disjoint. -/
structure Division {ι : Type*} (u u' v v' : ℝ) (x x' y y' : ι → ℝ) : Prop where
  posx : ∀ i, x i < x' i
  posy : ∀ i, y i < y' i
  union : ⋃ i, Icc (x i) (x' i) ×ˢ Icc (y i) (y' i) = Icc u u' ×ˢ Icc v v'
  disj : ∀ i j, i ≠ j →
    Disjoint (Ioo (x i) (x' i) ×ˢ Ioo (y i) (y' i)) (Ioo (x j) (x' j) ×ˢ Ioo (y j) (y' j))

/-! ### Step 1: extend all sides to lines -/

/-- The lines in one direction, in increasing order. -/
theorem enumerate (X : Finset ℝ) : ∃ (t : ℕ → ℝ) (N : ℕ),
    (∀ i j, i < j → j < N → t i < t j) ∧ ∀ x ∈ X, ∃ i < N, t i = x := by
  refine ⟨fun k => if h : k < X.card then X.orderEmbOfFin rfl ⟨k, h⟩ else 0, X.card, ?_, ?_⟩
  · intro i j hij hj
    simp only [hj, hij.trans hj, dite_eq_left]
    exact (X.orderEmbOfFin rfl).strictMono hij
  · intro x hx
    have : x ∈ range (X.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, i.2, by simp⟩

/-- The middle of the `k`-th interval between two neighbouring lines. -/
noncomputable def mid (t : ℕ → ℝ) (k : ℕ) : ℝ := (t k + t (k + 1)) / 2

theorem mid_mem {t : ℕ → ℝ} {N : ℕ} (ht : ∀ i j, i < j → j < N → t i < t j) {i j k : ℕ}
    (hi : i < N) (hj : j < N) (hk : k + 1 < N) :
    (k ∈ Finset.Ico i j → mid t k ∈ Ioo (t i) (t j)) ∧
      (mid t k ∈ Icc (t i) (t j) → k ∈ Finset.Ico i j) := by
  have hm : ∀ a b, a ≤ b → b < N → t a ≤ t b := fun a b hab hb => by
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (ht a b h hb).le
  have h0 := ht k (k + 1) (by omega) hk
  unfold mid
  constructor
  · intro h
    rw [Finset.mem_Ico] at h
    have h1 := hm i k h.1 (by omega)
    have h2 := hm (k + 1) j h.2 hj
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [Finset.mem_Ico]
    constructor
    · by_contra h
      have := hm (k + 1) i (by omega) hi
      linarith
    · by_contra h
      have := hm j k (by omega) (by omega)
      linarith

/-- For a grid, the value of a rectangle is the sum over the small rectangles in it. -/
theorem grid_sum (g h : ℝ → ℚ) (t s : ℕ → ℝ) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    (g (t i') - g (t i)) * (h (s j') - h (s j)) =
      ∑ k ∈ Finset.Ico i i', ∑ l ∈ Finset.Ico j j',
        (g (t (k + 1)) - g (t k)) * (h (s (l + 1)) - h (s l)) := by
  have tel : ∀ (F : ℕ → ℚ) {a b : ℕ}, a ≤ b →
      ∑ k ∈ Finset.Ico a b, (F (k + 1) - F k) = F b - F a := by
    intro F a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring
  rw [← tel (fun k => g (t k)) hi, ← tel (fun k => h (s k)) hj, Finset.sum_mul_sum]

/-- The value of the whole is the sum of the values of the parts. -/
theorem additive {ι : Type*} [Fintype ι] {u u' v v' : ℝ} {x x' y y' : ι → ℝ} (hu : u < u')
    (hv : v < v') (D : Division u u' v v' x x' y y') (g h : ℝ → ℚ) :
    (g u' - g u) * (h v' - h v) = ∑ i, (g (x' i) - g (x i)) * (h (y' i) - h (y i)) := by
  classical
  obtain ⟨t, N, ht, hX⟩ := enumerate ({u, u'} ∪ Finset.univ.image x ∪ Finset.univ.image x')
  obtain ⟨s, M, hs, hY⟩ := enumerate ({v, v'} ∪ Finset.univ.image y ∪ Finset.univ.image y')
  obtain ⟨p, hp, rfl⟩ := hX u (by simp)
  obtain ⟨p', hp', rfl⟩ := hX u' (by simp)
  obtain ⟨q, hq, rfl⟩ := hY v (by simp)
  obtain ⟨q', hq', rfl⟩ := hY v' (by simp)
  choose a ha hxa using fun i => hX (x i) (by simp)
  choose a' ha' hxa' using fun i => hX (x' i) (by simp)
  choose b hb hyb using fun i => hY (y i) (by simp)
  choose b' hb' hyb' using fun i => hY (y' i) (by simp)
  obtain rfl : (fun i => t (a i)) = x := funext hxa
  obtain rfl : (fun i => t (a' i)) = x' := funext hxa'
  obtain rfl : (fun i => s (b i)) = y := funext hyb
  obtain rfl : (fun i => s (b' i)) = y' := funext hyb'
  have le_of : ∀ {t : ℕ → ℝ} {N : ℕ}, (∀ i j, i < j → j < N → t i < t j) → ∀ {i j : ℕ},
      i < N → t i < t j → i ≤ j := by
    intro t N ht i j hi h
    by_contra hc
    exact absurd (ht j i (by omega) hi) (by linarith)
  set w : ℕ × ℕ → ℚ := fun c =>
    (g (t (c.1 + 1)) - g (t c.1)) * (h (s (c.2 + 1)) - h (s c.2)) with hw
  -- all small rectangles of the grid
  set P := Finset.range (N - 1) ×ˢ Finset.range (M - 1) with hP
  have expand : ∀ {i i' j j' : ℕ}, i < N → i' < N → j < M → j' < M → t i < t i' → s j < s j' →
      (g (t i') - g (t i)) * (h (s j') - h (s j)) =
        ∑ c ∈ P, if c ∈ Finset.Ico i i' ×ˢ Finset.Ico j j' then w c else 0 := by
    intro i i' j j' hi hi' hj hj' h1 h2
    rw [grid_sum g h t s (le_of ht hi h1) (le_of hs hj h2), ← Finset.sum_product',
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    omega
  rw [expand hp hp' hq hq' hu hv,
    Finset.sum_congr rfl fun i _ => expand (ha i) (ha' i) (hb i) (hb' i) (D.posx i) (D.posy i),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [hP, Finset.mem_product, Finset.mem_range] at hc
  have hk : c.1 + 1 < N := by omega
  have hl : c.2 + 1 < M := by omega
  -- the middle of a small rectangle lies in the interior of exactly one part
  have inn : ∀ i, c ∈ Finset.Ico (a i) (a' i) ×ˢ Finset.Ico (b i) (b' i) →
      (mid t c.1, mid s c.2) ∈ Ioo (t (a i)) (t (a' i)) ×ˢ Ioo (s (b i)) (s (b' i)) := by
    intro i hi
    rw [Finset.mem_product] at hi
    exact ⟨(mid_mem ht (ha i) (ha' i) hk).1 hi.1, (mid_mem hs (hb i) (hb' i) hl).1 hi.2⟩
  by_cases hcw : c ∈ Finset.Ico p p' ×ˢ Finset.Ico q q'
  · rw [ite_eq_left hcw]
    rw [Finset.mem_product] at hcw
    have h1 : (mid t c.1, mid s c.2) ∈ Icc (t p) (t p') ×ˢ Icc (s q) (s q') :=
      ⟨Ioo_subset_Icc_self ((mid_mem ht hp hp' hk).1 hcw.1),
        Ioo_subset_Icc_self ((mid_mem hs hq hq' hl).1 hcw.2)⟩
    rw [← D.union, mem_iUnion] at h1
    obtain ⟨i, hi⟩ := h1
    have hci : c ∈ Finset.Ico (a i) (a' i) ×ˢ Finset.Ico (b i) (b' i) :=
      Finset.mem_product.2 ⟨(mid_mem ht (ha i) (ha' i) hk).2 hi.1,
        (mid_mem hs (hb i) (hb' i) hl).2 hi.2⟩
    rw [Finset.sum_eq_single i, ite_eq_left hci]
    · intro j _ hji
      rw [ite_eq_right]
      exact fun hj => Set.disjoint_left.1 (D.disj j i hji) (inn j hj) (inn i hci)
    · simp
  · rw [ite_eq_right hcw, Finset.sum_eq_zero]
    intro i _
    rw [ite_eq_right]
    intro hi
    have h1 : (mid t c.1, mid s c.2) ∈ Icc (t p) (t p') ×ˢ Icc (s q) (s q') := by
      rw [← D.union, mem_iUnion]
      exact ⟨i, Ioo_subset_Icc_self (inn i hi).1, Ioo_subset_Icc_self (inn i hi).2⟩
    exact hcw (Finset.mem_product.2 ⟨(mid_mem ht hp hp' hk).2 h1.1, (mid_mem hs hq hq' hl).2 h1.2⟩)

/-- Step 1. Let `V` be a rational subspace of the reals with all coordinates of the corners, and
`f : V → ℚ` linear. Then `f(c) f(d)`, for the sides `c, d`, is additive. -/
theorem strange_area {ι : Type*} [Fintype ι] {u u' v v' : ℝ} {x x' y y' : ι → ℝ} (hu : u < u')
    (hv : v < v') (D : Division u u' v v' x x' y y') (V : Submodule ℚ ℝ) (f : V →ₗ[ℚ] ℚ)
    (mu : u ∈ V) (mu' : u' ∈ V) (mv : v ∈ V) (mv' : v' ∈ V) (mx : ∀ i, x i ∈ V)
    (mx' : ∀ i, x' i ∈ V) (my : ∀ i, y i ∈ V) (my' : ∀ i, y' i ∈ V) :
    f ⟨u' - u, V.sub_mem mu' mu⟩ * f ⟨v' - v, V.sub_mem mv' mv⟩ =
      ∑ i, f ⟨x' i - x i, V.sub_mem (mx' i) (mx i)⟩ * f ⟨y' i - y i, V.sub_mem (my' i) (my i)⟩ := by
  classical
  have key : ∀ {c d : ℝ} (hc : c ∈ V) (hd : d ∈ V), f ⟨d - c, V.sub_mem hd hc⟩ =
      (if h : d ∈ V then f ⟨d, h⟩ else 0) - (if h : c ∈ V then f ⟨c, h⟩ else 0) := by
    intro c d hc hd
    rw [dite_eq_left hc, dite_eq_left hd, ← map_sub]
    rfl
  rw [key mu mu', key mv mv']
  simp_rw [key (mx _) (mx' _), key (my _) (my' _)]
  exact additive hu hv D (fun r => if h : r ∈ V then f ⟨r, h⟩ else 0)
    (fun r => if h : r ∈ V then f ⟨r, h⟩ else 0)

/-! ### Step 2 -/

/-- If `a / b` is irrational, a space that contains `a` and `b` has a linear function with the
values `1` at `a` and `-1` at `b`. -/
theorem exists_functional {a b : ℝ} (hb : 0 < b) (hab : ¬ ∃ r : ℚ, a / b = r)
    (V : Submodule ℚ ℝ) (ma : a ∈ V) (mb : b ∈ V) :
    ∃ f : V →ₗ[ℚ] ℚ, f ⟨a, ma⟩ = 1 ∧ f ⟨b, mb⟩ = -1 := by
  classical
  have hli : LinearIndependent ℚ ![(⟨a, ma⟩ : V), ⟨b, mb⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h : (s : ℝ) * a + t * b = 0 := by
      have := congrArg (Subtype.val) hst
      simpa [Rat.smul_def] using this
    have hs : s = 0 := by
      by_contra hs
      have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
      refine hab ⟨-t / s, ?_⟩
      push_cast
      field_simp
      linarith
    subst hs
    simp only [Rat.cast_zero, zero_mul, zero_add, mul_eq_zero, hb.ne', or_false] at h
    exact ⟨rfl, by exact_mod_cast h⟩
  have hne : (⟨b, mb⟩ : V) ≠ ⟨a, ma⟩ := by
    intro h
    have := hli.injective (a₁ := 1) (a₂ := 0) (by simpa using h)
    simp at this
  -- a basis of `V` that contains `a` and `b`
  let B := Module.Basis.extend hli.linearIndepOn_id
  have hsub := hli.linearIndepOn_id.subset_extend (subset_univ _)
  have h1 : (⟨a, ma⟩ : V) ∈ hli.linearIndepOn_id.extend (subset_univ _) := hsub ⟨0, rfl⟩
  have h2 : (⟨b, mb⟩ : V) ∈ hli.linearIndepOn_id.extend (subset_univ _) := hsub ⟨1, rfl⟩
  let φ : hli.linearIndepOn_id.extend (subset_univ _) → ℚ :=
    fun e => if e.1 = ⟨a, ma⟩ then 1 else if e.1 = ⟨b, mb⟩ then -1 else 0
  refine ⟨B.constr ℚ φ, ?_, ?_⟩
  · have := B.constr_basis ℚ φ ⟨_, h1⟩
    rw [Module.Basis.extend_apply_self] at this
    simpa [φ] using this
  · have := B.constr_basis ℚ φ ⟨_, h2⟩
    rw [Module.Basis.extend_apply_self] at this
    simpa [φ, hne] using this

/-- The squares with the lower left corners `(x i, y i)` and the sides `s i` divide the
rectangle with the lower left corner `(u, v)` and the sides `a` and `b`. -/
def DividedIntoSquares {ι : Type*} (u v a b : ℝ) (x y s : ι → ℝ) : Prop :=
  Division u (u + a) v (v + b) x (fun i => x i + s i) y (fun i => y i + s i)

theorem rational_of_division {ι : Type*} [Fintype ι] {u v a b : ℝ} {x y s : ι → ℝ} (ha : 0 < a)
    (hb : 0 < b) (D : DividedIntoSquares u v a b x y s) : ∃ r : ℚ, a / b = r := by
  by_contra hab
  let V : Submodule ℚ ℝ :=
    Submodule.span ℚ ({u, u + a, v, v + b} ∪ range x ∪ range (fun i => x i + s i) ∪ range y ∪
      range (fun i => y i + s i))
  have mem : ∀ {r}, r ∈ ({u, u + a, v, v + b} ∪ range x ∪ range (fun i => x i + s i) ∪ range y ∪
      range (fun i => y i + s i) : Set ℝ) → r ∈ V := fun h => Submodule.subset_span h
  have mu : u ∈ V := mem (by simp)
  have mu' : u + a ∈ V := mem (by simp)
  have mv : v ∈ V := mem (by simp)
  have mv' : v + b ∈ V := mem (by simp)
  have ma : a ∈ V := by simpa using V.sub_mem mu' mu
  have mb : b ∈ V := by simpa using V.sub_mem mv' mv
  obtain ⟨f, hfa, hfb⟩ := exists_functional hb hab V ma mb
  have := strange_area (by linarith) (by linarith) D V f mu mu' mv mv' (fun i => mem (by simp))
    (fun i => mem (by simp)) (fun i => mem (by simp)) (fun i => mem (by simp))
  simp only [add_sub_cancel_left] at this
  rw [hfa, hfb] at this
  have h0 := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg
    (f ⟨s i, by simpa using V.sub_mem (mem (r := x i + s i) (by simp)) (mem (r := x i) (by simp))⟩)
  linarith

theorem cover_line {s : ℝ} (u : ℝ) {p : ℕ} (hp : 0 < p) {r : ℝ}
    (hr : r ∈ Icc u (u + p * s)) : ∃ i : Fin p, r ∈ Icc (u + i * s) (u + i * s + s) := by
  induction p, hp using Nat.le_induction with
  | base => exact ⟨0, by simpa using hr⟩
  | succ p hp ih =>
    by_cases h : r ≤ u + p * s
    · obtain ⟨i, hi⟩ := ih ⟨hr.1, h⟩
      exact ⟨i.castSucc, by simpa using hi⟩
    · refine ⟨Fin.last p, ?_⟩
      have := hr.2
      push_cast at this
      constructor <;> simp only [Fin.val_last] <;> linarith

theorem disjoint_line {s : ℝ} (hs : 0 < s) (u : ℝ) {i j : ℕ} (hij : i ≠ j) {r : ℝ}
    (hi : r ∈ Ioo (u + i * s) (u + i * s + s)) (hj : r ∈ Ioo (u + j * s) (u + j * s + s)) :
    False := by
  wlog h : i < j generalizing i j
  · exact this hij.symm hj hi (by omega)
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right this hs.le
  linarith [hi.2, hj.1]

/-- If `a / b = p / q`, then `p q` squares with the side `a / p = b / q` fill the rectangle. -/
theorem division_of_ratio (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) (h : a / b = p / q) :
    DividedIntoSquares u v a b (fun c : Fin p × Fin q => u + c.1 * (a / p))
      (fun c => v + c.2 * (a / p)) (fun _ => a / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < a / p := div_pos ha hp'
  have hpa : p * (a / p) = a := by field_simp
  have hqb : q * (a / p) = b := by field_simp at h ⊢; linarith
  refine ⟨fun _ => by simpa using hs, fun _ => by simpa using hs, ?_, ?_⟩
  · have up : ∀ {n : ℕ} (i : Fin n), (i : ℝ) * (a / p) + a / p ≤ n * (a / p) := by
      intro n i
      have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      nlinarith
    ext ⟨r, r'⟩
    simp only [mem_iUnion, mem_prod]
    constructor
    · rintro ⟨⟨i, j⟩, h1, h2⟩
      have hi := up i
      have hj := up j
      have hi0 : 0 ≤ (i : ℝ) * (a / p) := by positivity
      have hj0 : 0 ≤ (j : ℝ) * (a / p) := by positivity
      rw [hpa] at hi
      rw [hqb] at hj
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := cover_line u hp (r := r) (by rwa [hpa])
      obtain ⟨j, hj⟩ := cover_line v hq (r := r') (by rwa [hqb])
      exact ⟨(i, j), hi, hj⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    rw [Set.disjoint_left]
    rintro ⟨r, r'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    by_cases hi : i = i'
    · have hj : j ≠ j' := fun hj => hne (by rw [hi, hj])
      exact disjoint_line hs v (fun h => hj (Fin.ext h)) h2 h2'
    · exact disjoint_line hs u (fun h => hi (Fin.ext h)) h1 h1'

/-- `comb.tilings.squares.proof` (Dehn): a rectangle with the sides `a` and `b` can be divided
into finitely many squares exactly if `a / b` is rational. -/
theorem dehn (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ (ι : Type) (_ : Fintype ι) (x y s : ι → ℝ), DividedIntoSquares u v a b x y s) ↔
      ∃ r : ℚ, a / b = r := by
  constructor
  · rintro ⟨ι, _, x, y, s, D⟩
    exact rational_of_division ha hb D
  · rintro ⟨r, hr⟩
    have h0 : (0 : ℝ) < r := hr ▸ div_pos ha hb
    have h1 : 0 < r := by exact_mod_cast h0
    have hn : 0 < r.num := Rat.num_pos.2 h1
    refine ⟨_, inferInstance, _, _, _, division_of_ratio u v ha hb (p := r.num.toNat) (q := r.den)
      (by omega) r.den_pos ?_⟩
    rw [hr]
    have : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [this]
    exact_mod_cast (Rat.num_div_den r).symm

end Arche.Lessons.Tilings.Squares
