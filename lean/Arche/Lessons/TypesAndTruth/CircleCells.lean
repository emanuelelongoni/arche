import Arche.Lessons.TypesAndTruth.Semialgebraic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# The cells of a circle

`logic.real.eg-circle-cells`. A point of the plane is `z = (y, x)` with `y = z 0` and `x = z 1`.
-/

namespace Arche.Lessons.TypesAndTruth.CircleCells
open Set TauCeti Function Semialgebraic

variable {n m m' : ℕ}

/-- If the graphs of one decomposition of a cylinder occur in another one, then each piece of the
first one is a union of pieces of the second one. -/
lemma refine_piece {C : Set (Fin n → ℝ)} {ξ : Fin m → (Fin n → ℝ) → ℝ}
    {ξ' : Fin m' → (Fin n → ℝ) → ℝ} (mono : ∀ y ∈ C, StrictMono fun j => ξ j y)
    (mono' : ∀ y ∈ C, StrictMono fun j => ξ' j y) (f : Fin m → Fin m')
    (hf : ∀ j, ξ j = ξ' (f j)) (s) :
    piece C ξ s = ⋃₀ {E | E ∈ range (piece C ξ') ∧ E ⊆ piece C ξ s} := by
  refine Subset.antisymm (fun z hz => ?_) (sUnion_subset fun E h => h.2)
  have h := (mem_piece mono _ _).1 hz
  obtain ⟨s', hs'⟩ := exists_pos (mono' _ h.1) (top z)
  refine mem_sUnion.2 ⟨_, ⟨⟨s', rfl⟩, fun w hw => ?_⟩, (mem_piece mono' _ _).2 ⟨h.1, hs'⟩⟩
  have hw := (mem_piece mono' _ _).1 hw
  exact (mem_piece mono _ _).2 ⟨hw.1, fun i => by
    rw [← h.2 i, hf, hw.2, ← hs']⟩

lemma good_of {C : Set (Fin n → ℝ)} {ξ : (Fin n → ℝ) → ℝ} (hC : IsSemialgebraic C)
    (c : ContinuousOn ξ C) {S : Set (Fin (n + 1) → ℝ)} (hS : IsSemialgebraic S)
    (h : ∀ z, base z ∈ C → (top z = ξ (base z) ↔ z ∈ S)) : Good C ξ := by
  refine ⟨c, semialgebraic_iff.2 ?_⟩
  convert (hC.preimage_comp Fin.castSucc).inter hS using 1
  ext z; exact and_congr_right (h z)

/-! ### The parameter line -/

/-- The five cells of the line. -/
def L : Fin 5 → Set (Fin 1 → ℝ) :=
  ![{y | y 0 < -1}, {y | y 0 = -1}, {y | -1 < y 0 ∧ y 0 < 1}, {y | y 0 = 1}, {y | 1 < y 0}]

lemma line : IsDecomp 1 (range L) ∧ Injective L := by
  let ξ : Unit → Fin 2 → (Fin 0 → ℝ) → ℝ := fun _ j _ => ![-1, 1] j
  have g : ∀ i j, Good (univ : Set (Fin 0 → ℝ)) (ξ i j) := fun _ j => by
    refine good_of (S := {z | z 0 = ![-1, 1] j}) isSemialgebraic_univ continuousOn_const ?_
      fun z _ => Iff.rfl
    simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using isSemialgebraic_eval_eq (R := ℝ)
      (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C (![-1, 1] j))
  have h := decomp_succ (D := fun _ : Unit => (univ : Set (Fin 0 → ℝ))) (injective_of_subsingleton _)
    (by rw [range_const]; exact part_zero) (m := fun _ => 2) (ξ := ξ) g
    (fun _ y _ => by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [ξ])
  let f : Fin 5 → Σ _ : Unit, Fin 2 ⊕ Fin 3 :=
    ![⟨(), .inr 0⟩, ⟨(), .inl 0⟩, ⟨(), .inr 1⟩, ⟨(), .inl 1⟩, ⟨(), .inr 2⟩]
  have hf : Bijective f := by decide
  have e : L = total (fun _ : Unit => (univ : Set (Fin 0 → ℝ))) ξ ∘ f := by
    funext i
    ext y
    fin_cases i <;> simp [L, f, total, piece, Semialgebraic.graph, Semialgebraic.strip, lo, hi, ξ, top]
  rw [e]
  exact ⟨by rw [hf.surjective.range_comp]; exact h.1, h.2.comp hf.injective⟩

/-! ### The cells of the plane -/

/-- `√(1 - y²)` -/
noncomputable def r (y : Fin 1 → ℝ) : ℝ := √(1 - y 0 ^ 2)

/-- The roots of `p(y, ·)` over the cells of the line. -/
noncomputable def ξ : ∀ i : Fin 5, Fin (![0, 1, 2, 1, 0] i) → (Fin 1 → ℝ) → ℝ
  | 0 => Fin.elim0
  | 1 => ![fun _ => 0]
  | 2 => ![fun y => -r y, r]
  | 3 => ![fun _ => 0]
  | 4 => Fin.elim0
/-- The roots of `p(y, ·)` and of its derivative `2x`. -/
noncomputable def ξ' : ∀ i : Fin 5, Fin (![1, 1, 3, 1, 1] i) → (Fin 1 → ℝ) → ℝ
  | 0 => ![fun _ => 0]
  | 1 => ![fun _ => 0]
  | 2 => ![fun y => -r y, fun _ => 0, r]
  | 3 => ![fun _ => 0]
  | 4 => ![fun _ => 0]

/-- The thirteen cells of the plane. -/
noncomputable def P : Fin 13 → Set (Fin 2 → ℝ) := ![
  {z | z 0 < -1},
  {z | z 0 = -1 ∧ z 1 < 0}, {z | z 0 = -1 ∧ z 1 = 0}, {z | z 0 = -1 ∧ 0 < z 1},
  {z | (-1 < z 0 ∧ z 0 < 1) ∧ z 1 < -√(1 - z 0 ^ 2)},
  {z | (-1 < z 0 ∧ z 0 < 1) ∧ z 1 = -√(1 - z 0 ^ 2)},
  {z | (-1 < z 0 ∧ z 0 < 1) ∧ -√(1 - z 0 ^ 2) < z 1 ∧ z 1 < √(1 - z 0 ^ 2)},
  {z | (-1 < z 0 ∧ z 0 < 1) ∧ z 1 = √(1 - z 0 ^ 2)},
  {z | (-1 < z 0 ∧ z 0 < 1) ∧ √(1 - z 0 ^ 2) < z 1},
  {z | z 0 = 1 ∧ z 1 < 0}, {z | z 0 = 1 ∧ z 1 = 0}, {z | z 0 = 1 ∧ 0 < z 1},
  {z | 1 < z 0}]

lemma r_pos {y : Fin 1 → ℝ} (h : y ∈ L 2) : 0 < r y := by
  have h : -1 < y 0 ∧ y 0 < 1 := h
  exact Real.sqrt_pos.2 (by nlinarith)

lemma semi (i : Fin 5) : IsSemialgebraic (L i) := (line.1.toPart.cell _ ⟨i, rfl⟩).semialgebraic

lemma good0 (i : Fin 5) : Good (L i) fun _ => 0 :=
  good_of (S := {z | z 1 = 0}) (semi i) continuousOn_const
    (by simpa using isSemialgebraic_eval_eq_zero (R := ℝ) (MvPolynomial.X (1 : Fin 2)))
    fun z _ => Iff.rfl

lemma r_cont : Continuous r := by unfold r; fun_prop

lemma sq_eq : IsSemialgebraic {z : Fin 2 → ℝ | z 1 ^ 2 + z 0 ^ 2 = 1} := by
  convert isSemialgebraic_eval_eq (R := ℝ)
    (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X 0 ^ 2) (MvPolynomial.C 1) using 1
  ext z
  simp only [mem_ofPred_eq, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]

lemma good1 : Good (L 2) r := by
  refine good_of (S := {z | z 1 ^ 2 + z 0 ^ 2 = 1} ∩ {z | 0 ≤ z 1}) (semi 2) r_cont.continuousOn
    (sq_eq.inter (by simpa using isSemialgebraic_eval_nonneg (R := ℝ) (MvPolynomial.X (1 : Fin 2))))
    fun z hz => ?_
  have hz : -1 < z 0 ∧ z 0 < 1 := hz
  change z 1 = √(1 - z 0 ^ 2) ↔ z 1 ^ 2 + z 0 ^ 2 = 1 ∧ 0 ≤ z 1
  constructor
  · intro h; rw [h, Real.sq_sqrt (by nlinarith)]; exact ⟨by ring, Real.sqrt_nonneg _⟩
  · rintro ⟨h, h0⟩; rw [← Real.sqrt_sq h0]; congr 1; linarith

lemma good2 : Good (L 2) fun y => -r y := by
  refine good_of (S := {z | z 1 ^ 2 + z 0 ^ 2 = 1} ∩ {z | z 1 ≤ 0}) (semi 2)
    r_cont.neg.continuousOn
    (sq_eq.inter (by simpa using isSemialgebraic_eval_nonpos (R := ℝ) (MvPolynomial.X (1 : Fin 2))))
    fun z hz => ?_
  have hz : -1 < z 0 ∧ z 0 < 1 := hz
  change z 1 = -√(1 - z 0 ^ 2) ↔ z 1 ^ 2 + z 0 ^ 2 = 1 ∧ z 1 ≤ 0
  constructor
  · intro h; rw [h, neg_sq, Real.sq_sqrt (by nlinarith)]
    exact ⟨by ring, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  · rintro ⟨h, h0⟩
    rw [← neg_eq_iff_eq_neg, ← Real.sqrt_sq (neg_nonneg.2 h0), neg_sq]; congr 1; linarith

lemma mono (i) : ∀ y ∈ L i, StrictMono fun j => ξ i j y := by
  intro y hy
  match i, hy with
  | 0, _ => exact fun a => a.elim0
  | 1, _ => exact Subsingleton.strictMono (α := Fin 1) _
  | 3, _ => exact Subsingleton.strictMono (α := Fin 1) _
  | 4, _ => exact fun a => a.elim0
  | 2, hy =>
    have := r_pos hy
    refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
    fin_cases j
    change -r y < r y; linarith

lemma mono' (i) : ∀ y ∈ L i, StrictMono fun j => ξ' i j y := by
  intro y hy
  have one : ∀ c : (Fin 1 → ℝ) → ℝ, StrictMono fun j : Fin 1 => (![c] j) y :=
    fun c => Subsingleton.strictMono _
  match i, hy with
  | 0, _ => exact one _
  | 1, _ => exact one _
  | 3, _ => exact one _
  | 4, _ => exact one _
  | 2, hy =>
    have := r_pos hy
    refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
    fin_cases j
    · change -r y < 0; linarith
    · change 0 < r y; exact this

lemma good (i j) : Good (L i) (ξ i j) := by
  match i, j with
  | 0, j => exact j.elim0
  | 1, j => exact (Fin.forall_fin_one (p := fun j => Good (L 1) (ξ 1 j))).2 (good0 1) j
  | 2, j => exact (Fin.forall_fin_two (p := fun j => Good (L 2) (ξ 2 j))).2 ⟨good2, good1⟩ j
  | 3, j => exact (Fin.forall_fin_one (p := fun j => Good (L 3) (ξ 3 j))).2 (good0 3) j
  | 4, j => exact j.elim0

lemma good' (i j) : Good (L i) (ξ' i j) := by
  match i, j with
  | 0, j => exact (Fin.forall_fin_one (p := fun j => Good (L 0) (ξ' 0 j))).2 (good0 0) j
  | 1, j => exact (Fin.forall_fin_one (p := fun j => Good (L 1) (ξ' 1 j))).2 (good0 1) j
  | 2, j =>
    have h := (Fin.forall_fin_succ (P := fun j => Good (L 2) (ξ' 2 j))).2
    exact h ⟨good2, Fin.forall_fin_two.2 ⟨good0 2, good1⟩⟩ j
  | 3, j => exact (Fin.forall_fin_one (p := fun j => Good (L 3) (ξ' 3 j))).2 (good0 3) j
  | 4, j => exact (Fin.forall_fin_one (p := fun j => Good (L 4) (ξ' 4 j))).2 (good0 4) j

/-- The names of the thirteen pieces. -/
def g : Fin 13 → Σ i : Fin 5, Fin (![0, 1, 2, 1, 0] i) ⊕ Fin (![0, 1, 2, 1, 0] i + 1) := ![
  ⟨0, .inr (0 : Fin 1)⟩,
  ⟨1, .inr (0 : Fin 2)⟩, ⟨1, .inl (0 : Fin 1)⟩, ⟨1, .inr (1 : Fin 2)⟩,
  ⟨2, .inr (0 : Fin 3)⟩, ⟨2, .inl (0 : Fin 2)⟩, ⟨2, .inr (1 : Fin 3)⟩, ⟨2, .inl (1 : Fin 2)⟩,
  ⟨2, .inr (2 : Fin 3)⟩,
  ⟨3, .inr (0 : Fin 2)⟩, ⟨3, .inl (0 : Fin 1)⟩, ⟨3, .inr (1 : Fin 2)⟩,
  ⟨4, .inr (0 : Fin 1)⟩]

lemma g_bij : Bijective g := by decide
lemma g_card : ∀ i, (Finset.univ.filter fun k => (g k).1 = i).card = ![1, 3, 5, 3, 1] i := by decide

lemma P_eq : P = total L ξ ∘ g := by
  funext i
  ext z
  fin_cases i <;> simp [P, g, total, piece, Semialgebraic.graph, Semialgebraic.strip, lo, hi, ξ, top, base, L, r]

lemma f_ex : ∀ i : Fin 5, ∃ f : Fin (![0, 1, 2, 1, 0] i) → Fin (![1, 1, 3, 1, 1] i),
    ∀ j, ξ i j = ξ' i (f j)
  | 0 => ⟨fun j => j.elim0, fun j => j.elim0⟩
  | 1 => ⟨fun j => j, fun _ => rfl⟩
  | 2 => ⟨(![0, 2] : Fin 2 → Fin 3), Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩
  | 3 => ⟨fun j => j, fun _ => rfl⟩
  | 4 => ⟨fun j => j.elim0, fun j => j.elim0⟩

/-- `logic.real.eg-circle-cells`: the roots of `x² + y² - 1` for fixed `y`; the five cells of the
line; the thirteen cells `P 0, …, P 12` of the plane, with `1 + 3 + 5 + 3 + 1` of them over the
cells of the line; the circle is the union of two points and two arcs, and the disc is one cell.
If the root of the derivative `2x` is used too, one gets nineteen cells, among them the three parts
of the line `x = 0` over the open cells of the line, and the thirteen cells are unions of them. -/
theorem circleCells :
    (∀ y x : ℝ, (1 < |y| → x ^ 2 + y ^ 2 ≠ 1) ∧ (|y| = 1 → (x ^ 2 + y ^ 2 = 1 ↔ x = 0)) ∧
      (|y| < 1 → (x ^ 2 + y ^ 2 = 1 ↔ x = √(1 - y ^ 2) ∨ x = -√(1 - y ^ 2)) ∧
        -√(1 - y ^ 2) < √(1 - y ^ 2))) ∧
    (IsDecomp 1 (range L) ∧ Injective L) ∧
    (IsDecomp 2 (range P) ∧ Injective P ∧ (range P).ncard = 13 ∧
      ∀ i, {k | base '' P k = L i}.ncard = ![1, 3, 5, 3, 1] i) ∧
    ({z : Fin 2 → ℝ | z 1 ^ 2 + z 0 ^ 2 = 1} = P 2 ∪ P 10 ∪ P 5 ∪ P 7 ∧
      {z : Fin 2 → ℝ | z 1 ^ 2 + z 0 ^ 2 < 1} = P 6) ∧
    ∃ 𝒞, IsDecomp 2 𝒞 ∧ 𝒞.ncard = 19 ∧
      {z : Fin 2 → ℝ | (-1 < z 0 ∧ z 0 < 1) ∧ z 1 = 0} ∈ 𝒞 ∧
      {z : Fin 2 → ℝ | z 0 < -1 ∧ z 1 = 0} ∈ 𝒞 ∧ {z : Fin 2 → ℝ | 1 < z 0 ∧ z 1 = 0} ∈ 𝒞 ∧
      ∀ k, ∃ 𝒰 ⊆ 𝒞, P k = ⋃₀ 𝒰 := by
  have D := decomp_succ line.2 line.1 good mono
  have D' := decomp_succ line.2 line.1 good' mono'
  have root : ∀ y x : ℝ, |y| < 1 → (x ^ 2 + y ^ 2 = 1 ↔ x = √(1 - y ^ 2) ∨ x = -√(1 - y ^ 2)) := by
    intro y x h
    have h1 : 0 ≤ 1 - y ^ 2 := by have := (sq_lt_one_iff_abs_lt_one y).2 h; linarith
    rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt h1]
    constructor <;> intro h <;> linarith
  have Pinj : Injective P := P_eq ▸ D.2.comp g_bij.injective
  refine ⟨fun y x => ⟨fun h e => ?_, fun h => ?_, fun h => ⟨root y x h, ?_⟩⟩, line,
    ⟨by rw [P_eq, g_bij.surjective.range_comp]; exact D.1, Pinj, ?_, fun i => ?_⟩, ⟨?_, ?_⟩,
    _, D'.1, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · have := (one_lt_sq_iff_one_lt_abs y).2 h; nlinarith [sq_nonneg x]
  · have : y ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    rw [this]; simp
  · have : 0 < √(1 - y ^ 2) := Real.sqrt_pos.2 (by
      have := (sq_lt_one_iff_abs_lt_one y).2 h; linarith)
    linarith
  · rw [← image_univ, ncard_image_of_injective _ Pinj, ncard_univ]; simp
  · have e : ∀ k, base '' P k = L (g k).1 := fun k => by
      rw [P_eq]; exact base_piece (mono _) _
    have : {k | base '' P k = L i} = ((Finset.univ.filter fun k => (g k).1 = i : Finset _) : Set _) := by
      ext k; simp [e, line.2.eq_iff]
    rw [this, ncard_coe_finset]
    exact g_card i
  · ext z
    change _ ↔ (((z 0 = -1 ∧ z 1 = 0) ∨ (z 0 = 1 ∧ z 1 = 0)) ∨
      ((-1 < z 0 ∧ z 0 < 1) ∧ z 1 = -√(1 - z 0 ^ 2))) ∨
      ((-1 < z 0 ∧ z 0 < 1) ∧ z 1 = √(1 - z 0 ^ 2))
    constructor
    · intro h
      have h : z 1 ^ 2 + z 0 ^ 2 = 1 := h
      rcases (show |z 0| ≤ 1 from (sq_le_one_iff_abs_le_one _).1
        (by nlinarith [sq_nonneg (z 1)])).lt_or_eq with h' | h'
      · have := (root _ _ h').1 h
        have h' := abs_lt.1 h'
        tauto
      · have h0 : z 1 = 0 := by
          have : z 0 ^ 2 = 1 := by rw [← sq_abs, h', one_pow]
          exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
        rcases (abs_eq one_pos.le).1 h' with h' | h' <;> tauto
    · change _ → z 1 ^ 2 + z 0 ^ 2 = 1
      rintro (((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩)
      · rw [h, h']; norm_num
      · rw [h, h']; norm_num
      · exact (root _ _ (abs_lt.2 h)).2 (.inr h')
      · exact (root _ _ (abs_lt.2 h)).2 (.inl h')
  · ext z
    change z 1 ^ 2 + z 0 ^ 2 < 1 ↔ (-1 < z 0 ∧ z 0 < 1) ∧
      -√(1 - z 0 ^ 2) < z 1 ∧ z 1 < √(1 - z 0 ^ 2)
    rw [← abs_lt, ← abs_lt (a := z 1), ← sq_lt_one_iff_abs_lt_one, Real.lt_sqrt (abs_nonneg _),
      sq_abs]
    constructor
    · intro h; exact ⟨by nlinarith [sq_nonneg (z 1)], by linarith⟩
    · rintro ⟨_, h⟩; linarith
  · rw [← image_univ, ncard_image_of_injective _ D'.2, ncard_univ, Nat.card_eq_fintype_card]; rfl
  · refine ⟨⟨2, .inl (1 : Fin 3)⟩, ?_⟩
    ext z; simp [total, piece, Semialgebraic.graph, ξ', L, top, base]
  · refine ⟨⟨0, .inl (0 : Fin 1)⟩, ?_⟩
    ext z; simp [total, piece, Semialgebraic.graph, ξ', L, top, base]
  · refine ⟨⟨4, .inl (0 : Fin 1)⟩, ?_⟩
    ext z; simp [total, piece, Semialgebraic.graph, ξ', L, top, base]
  · obtain ⟨f, hf⟩ := f_ex (g k).1
    refine ⟨_, ?_, by
      rw [P_eq]; exact refine_piece (mono _) (mono' _) f hf (g k).2⟩
    rintro _ ⟨⟨s, rfl⟩, _⟩; exact ⟨⟨_, s⟩, rfl⟩

end Arche.Lessons.TypesAndTruth.CircleCells
