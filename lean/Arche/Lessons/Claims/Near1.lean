import Mathlib

/-!
Certificates for claims of the inquiry on nearness (batch Near1): small facts on distances,
and the theorem that a table is a tree exactly if it satisfies the four-point condition.
-/

namespace Arche.Lessons.Claims.Near1

open scoped RealInnerProductSpace

/-- A distance on a set, in the sense of the text. -/
structure IsDist {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- `midpoint-table`. -/
theorem midpoint_table {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o a b c : E) (ha : ‖o - a‖ = 3) (hb : ‖o - b‖ = 3) (hc : ‖o - c‖ = 3) :
    ¬ (‖a - b‖ = 6 ∧ ‖a - c‖ = 6 ∧ ‖b - c‖ = 6) := by
  rintro ⟨hab, hac, hbc⟩
  have key : ∀ q : E, ‖o - q‖ = 3 → ‖a - q‖ = 6 → q - o = o - a := by
    intro q hq haq
    have h := parallelogram_law_with_norm ℝ (o - a) (o - q)
    have e1 : (o - a) - (o - q) = q - a := by abel
    rw [e1, norm_sub_rev q a, ha, hq, haq] at h
    have h0 : ‖(o - a) + (o - q)‖ = 0 := by
      nlinarith [norm_nonneg ((o - a) + (o - q))]
    rw [norm_eq_zero, add_eq_zero_iff_eq_neg, neg_sub] at h0
    exact h0.symm
  have h1 := key b hb hab
  have h2 := key c hc hac
  have : b = c := by
    have h3 := h1.trans h2.symm
    exact sub_left_inj.mp h3
  rw [this, sub_self, norm_zero] at hbc
  norm_num at hbc

/-- `three-places`. -/
theorem three_places (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    ∃ P Q R : EuclideanSpace ℝ (Fin 2), dist Q R = a ∧ dist P R = b ∧ dist P Q = c := by
  set x := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c) with hx
  have hx2 : 2 * c * x = b ^ 2 + c ^ 2 - a ^ 2 := by
    rw [hx]; field_simp
  have hxb : x ^ 2 ≤ b ^ 2 := by
    have hu : x ≤ b := by
      have : 2 * c * x ≤ 2 * c * b := by
        rw [hx2]; nlinarith [mul_nonneg (by linarith : 0 ≤ a - b + c) (by linarith : 0 ≤ a + b - c)]
      exact le_of_mul_le_mul_left this (by linarith)
    have hl : -b ≤ x := by
      have : 2 * c * (-b) ≤ 2 * c * x := by
        rw [hx2]; nlinarith [mul_nonneg (by linarith : 0 ≤ b + c - a) (by linarith : 0 ≤ a + b + c)]
      exact le_of_mul_le_mul_left this (by linarith)
    exact sq_le_sq' hl hu
  set y := Real.sqrt (b ^ 2 - x ^ 2) with hy
  have hy2 : y ^ 2 = b ^ 2 - x ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨!₂[0, 0], !₂[c, 0], !₂[x, y], ?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) ha.le]
    linear_combination hy2 - hx2
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hb.le]
    linear_combination hy2
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hc.le]
    ring

/-- `new-distances`. -/
theorem new_distances.{u} :
    (∀ (X : Type u) (d d' : X → X → ℝ), IsDist d → IsDist d' →
      IsDist (fun x y => min (d x y) 1) ∧ IsDist (fun x y => Real.sqrt (d x y)) ∧
      IsDist (fun x y => d x y / 2) ∧ IsDist (fun x y => d x y + d' x y)) ∧
    IsDist (fun x y : Fin 3 => |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)|) ∧
    ¬ IsDist (fun x y : Fin 3 => |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X d d' h h'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact fun x y => le_min (h.nonneg x y) zero_le_one
    · intro x y
      rw [← h.eq_zero x y]
      constructor
      · intro hm
        rcases le_total (d x y) 1 with h1 | h1
        · rwa [min_eq_left h1] at hm
        · rw [min_eq_right h1] at hm; exact absurd hm one_ne_zero
      · intro h0; simp [h0]
    · intro x y; simp [h.symm x y]
    · intro x y z
      have t := h.triangle x y z
      have n1 := h.nonneg x y
      have n2 := h.nonneg y z
      simp only [min_def]
      split_ifs <;> linarith
    · exact fun x y => Real.sqrt_nonneg _
    · intro x y
      rw [Real.sqrt_eq_zero (h.nonneg x y)]; exact h.eq_zero x y
    · intro x y; simp [h.symm x y]
    · intro x y z
      have t := h.triangle x y z
      have n1 := h.nonneg x y
      have n2 := h.nonneg y z
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt n1, Real.sq_sqrt n2,
        mul_nonneg (Real.sqrt_nonneg (d x y)) (Real.sqrt_nonneg (d y z))]
    · exact fun x y => by have := h.nonneg x y; positivity
    · intro x y; rw [← h.eq_zero x y]; constructor <;> intro hh <;> linarith
    · intro x y; simp [h.symm x y]
    · intro x y z; have := h.triangle x y z; linarith
    · exact fun x y => add_nonneg (h.nonneg x y) (h'.nonneg x y)
    · intro x y
      rw [add_eq_zero_iff_of_nonneg (h.nonneg x y) (h'.nonneg x y), h.eq_zero, h'.eq_zero, and_self]
    · intro x y; simp [h.symm x y, h'.symm x y]
    · intro x y z; have := h.triangle x y z; have := h'.triangle x y z; linarith
  · refine ⟨fun x y => abs_nonneg _, ?_, fun x y => abs_sub_comm _ _,
      fun x y z => abs_sub_le _ _ _⟩
    intro x y
    rw [abs_eq_zero, sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  · intro h
    have := h.triangle 0 1 2
    norm_num at this

/-- `rows`. -/
theorem rows {X : Type*} [Finite X] [Nontrivial X] (d : X → X → ℝ) (h : IsDist d) (q x y : X) :
    IsGreatest (Set.range fun p => |d x p - d y p|) (d x y) ∧
      (x ≠ y → IsGreatest ((fun p => |d x p - d y p|) '' {p | p ≠ q}) (d x y)) := by
  have bound : ∀ p, |d x p - d y p| ≤ d x y := by
    intro p
    have t1 := h.triangle x y p
    have t2 := h.triangle y x p
    rw [h.symm y x] at t2
    rw [abs_le]; constructor <;> linarith
  have atY : |d x y - d y y| = d x y := by
    rw [(h.eq_zero y y).2 rfl, sub_zero, abs_of_nonneg (h.nonneg x y)]
  have atX : |d x x - d y x| = d x y := by
    rw [(h.eq_zero x x).2 rfl, zero_sub, abs_neg, h.symm y x, abs_of_nonneg (h.nonneg x y)]
  refine ⟨⟨⟨y, atY⟩, ?_⟩, fun hxy => ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩; exact bound p
  · by_cases hq : y = q
    · exact ⟨x, fun e => hxy (e.trans hq.symm), atX⟩
    · exact ⟨y, hq, atY⟩
  · rintro _ ⟨p, _, rfl⟩; exact bound p

/-- `king`. -/
theorem king :
    (∀ S : Finset (ℝ × ℝ), (∀ p ∈ S, dist p (0 : ℝ × ℝ) = 3) →
      (∀ p ∈ S, ∀ r ∈ S, p ≠ r → dist p r = 6) → S.card ≤ 4) ∧
    ∃ S : Finset (ℝ × ℝ), (∀ p ∈ S, dist p (0 : ℝ × ℝ) = 3) ∧
      (∀ p ∈ S, ∀ r ∈ S, p ≠ r → dist p r = 6) ∧ S.card = 4 := by
  have hd : ∀ p r : ℝ × ℝ, dist p r = max |p.1 - r.1| |p.2 - r.2| := by
    intro p r; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  constructor
  · intro S h0 h6
    let note : ℝ × ℝ → Bool × Bool := fun p => (decide (0 ≤ p.1), decide (0 ≤ p.2))
    have inj : Set.InjOn note S := by
      intro p hp r hr e
      by_contra ne
      have h := h6 p hp r hr ne
      have a := h0 p hp
      have b := h0 r hr
      rw [hd] at h a b
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at a b
      have key : ∀ s t : ℝ, |s| ≤ 3 → |t| ≤ 3 → decide (0 ≤ s) = decide (0 ≤ t) →
          |s - t| < 6 := by
        intro s t hs ht he
        rw [abs_le] at hs ht
        rw [decide_eq_decide] at he
        rw [abs_lt]
        by_cases c : 0 ≤ s
        · have := he.1 c
          constructor <;> linarith
        · have : ¬ 0 ≤ t := fun z => c (he.2 z)
          constructor <;> linarith
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have k1 := key p.1 r.1 (a ▸ le_max_left _ _) (b ▸ le_max_left _ _) e1
      have k2 := key p.2 r.2 (a ▸ le_max_right _ _) (b ▸ le_max_right _ _) e2
      exact absurd h (ne_of_lt (max_lt k1 k2))
    have := Finset.card_le_card_of_injOn note (t := Finset.univ) (fun _ _ => Finset.mem_univ _) inj
    simpa using this
  · refine ⟨{(3, 3), (3, -3), (-3, 3), (-3, -3)}, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rw [hd] <;> norm_num
    · intro p hp r hr ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl ne
          | (rw [hd]; norm_num)
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> norm_num [Prod.ext_iff]

/-- `witnesses`. -/
theorem witnesses.{u} :
    (∀ p₁ p₂ p₃ x y : EuclideanSpace ℝ (Fin 2), ¬ Collinear ℝ ({p₁, p₂, p₃} : Set _) →
      dist x p₁ = dist y p₁ → dist x p₂ = dist y p₂ → dist x p₃ = dist y p₃ → x = y) ∧
    (∀ p₁ p₂ : EuclideanSpace ℝ (Fin 2), ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧
      dist x p₁ = dist y p₁ ∧ dist x p₂ = dist y p₂) ∧
    (∀ (X : Type u) [Fintype X] [DecidableEq X] (d : X → X → ℝ), 2 ≤ Fintype.card X →
      (∀ x, d x x = 0) → (∀ x y, x ≠ y → d x y = 1) → ∀ P : Finset X,
      (∀ x y, (∀ p ∈ P, d x p = d y p) → x = y) ↔ Fintype.card X - 1 ≤ P.card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ p₃ x y hc h1 h2 h3
    have eq : ∀ p, dist x p = dist y p →
        ‖x‖ ^ 2 - ‖y‖ ^ 2 = 2 * ⟪x - y, p⟫ := by
      intro p hp
      rw [dist_eq_norm, dist_eq_norm] at hp
      have := congrArg (fun t => t ^ 2) hp
      simp only [norm_sub_sq_real] at this
      rw [inner_sub_left]
      linarith
    have o2 : ⟪x - y, p₂ - p₁⟫ = 0 := by
      rw [inner_sub_right]; linarith [eq p₁ h1, eq p₂ h2]
    have o3 : ⟪x - y, p₃ - p₁⟫ = 0 := by
      rw [inner_sub_right]; linarith [eq p₁ h1, eq p₃ h3]
    have ai := affineIndependent_iff_not_collinear_set.2 hc
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0] at ai
    have li : LinearIndependent ℝ ![p₂ - p₁, p₃ - p₁] := by
      let e : Fin 2 → {i : Fin 3 // i ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩]
      have inj : Function.Injective e := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [e]
      have := ai.comp e inj
      convert this using 1
      funext i
      fin_cases i <;> simp [e, vsub_eq_sub]
    have sp := li.span_eq_top_of_card_eq_finrank (by simp)
    have : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪x - y, v⟫ = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range ![p₂ - p₁, p₃ - p₁]) := by
        rw [sp]; trivial
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        fin_cases i
        · simpa using o2
        · simpa using o3
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
    have := this (x - y)
    rwa [inner_self_eq_zero, sub_eq_zero] at this
  · intro p₁ p₂
    obtain ⟨v, hv, ho⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ⟪v, p₂ - p₁⟫ = 0 := by
      set u := p₂ - p₁ with hu
      by_cases h : u = 0
      · refine ⟨!₂[1, 0], ?_, by rw [h, inner_zero_right]⟩
        intro e
        have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e
        simp at this
      · refine ⟨!₂[-u 1, u 0], ?_, ?_⟩
        · intro e
          apply h
          have a := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e
          have b := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) e
          simp at a b
          ext i
          fin_cases i
          · simpa using b
          · simpa using a
        · simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    refine ⟨p₁ + v, p₁ - v, ?_, ?_, ?_⟩
    · intro e
      apply hv
      have : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        have := sub_eq_zero.2 e
        rw [← this]; abel
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
        show p₁ - v - p₁ = -v by abel, norm_neg]
    · rw [dist_eq_norm, dist_eq_norm, show p₁ + v - p₂ = v - (p₂ - p₁) by abel,
        show p₁ - v - p₂ = -(v + (p₂ - p₁)) by abel, norm_neg,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real, ho]
      ring
  · intro X _ _ d hn h0 h1 P
    have compl : Pᶜ.card ≤ 1 ↔ Fintype.card X - 1 ≤ P.card := by
      rw [Finset.card_compl]
      have := P.card_le_univ
      omega
    rw [← compl, Finset.card_le_one]
    constructor
    · intro res a ha b hb
      rw [Finset.mem_compl] at ha hb
      apply res
      intro p hp
      rw [h1 a p (fun e => ha (e ▸ hp)), h1 b p (fun e => hb (e ▸ hp))]
    · intro hc x y hxy
      by_contra ne
      have hx : x ∉ P := by
        intro hx
        have := hxy x hx
        rw [h0, h1 y x (Ne.symm ne)] at this
        exact zero_ne_one this
      have hy : y ∉ P := by
        intro hy
        have := hxy y hy
        rw [h0, h1 x y ne] at this
        exact one_ne_zero this
      exact ne (hc x (Finset.mem_compl.2 hx) y (Finset.mem_compl.2 hy))

/-- `four-points`. -/
theorem four_points {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d : E) :
    ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - d‖ ^ 2 + ‖d - a‖ ^ 2 - ‖a - c‖ ^ 2 - ‖b - d‖ ^ 2
      = ‖a - b + c - d‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right]
  rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d, real_inner_comm b c,
    real_inner_comm b d, real_inner_comm c d]
  ring

/-! ### Trees -/

/-- The two largest of three numbers are equal: none is strictly larger than both others. -/
def TwoLargestEq (a b c : ℝ) : Prop := a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b

/-- The table `d` can be put on a finite tree with positive lengths of its edges. -/
def IsTreeTable.{u} {X : Type u} (d : X → X → ℝ) : Prop :=
  ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (φ : X → V),
    G.IsTree ∧ (∀ e ∈ G.edgeSet, 0 < ℓ e) ∧
      ∀ (x y : X) (p : G.Walk (φ x) (φ y)), p.IsPath → (p.edges.map ℓ).sum = d x y

section Forward

variable {V : Type*} {G : SimpleGraph V} {ℓ : Sym2 V → ℝ}

/-- Length of a walk. -/
def len (ℓ : Sym2 V → ℝ) {a b : V} (p : G.Walk a b) : ℝ := (p.edges.map ℓ).sum

lemma len_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    len ℓ (p.append q) = len ℓ p + len ℓ q := by
  simp [len, SimpleGraph.Walk.edges_append]

lemma len_reverse {a b : V} (p : G.Walk a b) : len ℓ p.reverse = len ℓ p := by
  simp [len, SimpleGraph.Walk.edges_reverse, List.sum_reverse]

lemma len_nonneg (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) {a b : V} (p : G.Walk a b) : 0 ≤ len ℓ p := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  exact (hℓ e (p.edges_subset_edgeSet he)).le

lemma eq_of_len_nonpos (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) {a b : V} (p : G.Walk a b)
    (h : len ℓ p ≤ 0) : a = b := by
  cases p with
  | nil => rfl
  | cons hadj q =>
    exfalso
    have h1 := hℓ _ (G.mem_edgeSet.2 hadj)
    have h2 := len_nonneg hℓ q
    simp only [len, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons] at h h2
    linarith

lemma tree_gromov [DecidableEq V] (hG : G.IsTree) (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) (o : V)
    (D : V → V → ℝ) (hD : ∀ a b (p : G.Walk a b), p.IsPath → len ℓ p = D a b) (a b c : V) :
    min ((D o a + D o b - D a b) / 2) ((D o b + D o c - D b c) / 2)
      ≤ (D o a + D o c - D a c) / 2 := by
  have ex : ∀ v, ∃ p : G.Walk o v, p.IsPath := fun v => (hG.existsUnique_path o v).exists
  choose P hP using ex
  have uniq : ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
    fun p q hp hq => (hG.existsUnique_path _ _).unique hp hq
  have take_eq : ∀ v u (hu : u ∈ (P v).support), (P v).takeUntil u hu = P u := fun v u hu =>
    uniq _ _ ((hP v).takeUntil hu) (hP u)
  have split : ∀ v u (hu : u ∈ (P v).support),
      D o v = D o u + len ℓ ((P v).dropUntil u hu) := by
    intro v u hu
    rw [← hD o v (P v) (hP v), ← hD o u (P u) (hP u), ← take_eq v u hu, ← len_append,
      SimpleGraph.Walk.take_spec]
  have branch : ∀ a b : V, ∃ m, m ∈ (P a).support ∧ m ∈ (P b).support ∧
      (D o a + D o b - D a b) / 2 = D o m ∧
      ∀ u, u ∈ (P a).support → u ∈ (P b).support → D o u ≤ D o m := by
    intro a b
    have ne : ((P a).support.toFinset.filter fun u => u ∈ (P b).support).Nonempty :=
      ⟨o, by simp⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun u => D o u) ne
    simp only [Finset.mem_filter, List.mem_toFinset] at hm hmax
    obtain ⟨ha, hb⟩ := hm
    have max' : ∀ u, u ∈ (P a).support → u ∈ (P b).support → D o u ≤ D o m :=
      fun u h1 h2 => hmax u ⟨h1, h2⟩
    refine ⟨m, ha, hb, ?_, max'⟩
    have above : ∀ v (hm : m ∈ (P v).support) u (hu : u ∈ ((P v).dropUntil m hm).support),
        u ∈ (P v).support ∧ D o u = D o m + len ℓ (((P v).dropUntil m hm).takeUntil u hu) := by
      intro v hm u hu
      have hpath : (((P v).takeUntil m hm).append
          (((P v).dropUntil m hm).takeUntil u hu)).IsPath := by
        have e : (((P v).takeUntil m hm).append (((P v).dropUntil m hm).takeUntil u hu)).append
            (((P v).dropUntil m hm).dropUntil u hu) = P v := by
          rw [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.take_spec,
            SimpleGraph.Walk.take_spec]
        have := hP v
        rw [← e] at this
        exact this.of_append_left
      refine ⟨(P v).support_dropUntil_subset_support hm hu, ?_⟩
      rw [← hD o u _ hpath, len_append, take_eq, hD o m (P m) (hP m)]
    have hpath : (((P a).dropUntil m ha).reverse.append ((P b).dropUntil m hb)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      have n1 := ((hP a).dropUntil ha).reverse.support_nodup
      have n2 := ((hP b).dropUntil hb).support_nodup
      refine ⟨n1, n2.tail, ?_⟩
      rintro u hu v hv rfl
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
      have hv' := List.mem_of_mem_tail hv
      obtain ⟨u1, e1⟩ := above a ha u hu
      obtain ⟨u2, _⟩ := above b hb u hv'
      have le := max' u u1 u2
      have : m = u := eq_of_len_nonpos hℓ (((P a).dropUntil m ha).takeUntil u hu) (by linarith)
      subst this
      rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at n2
      exact n2.1 hv
    have eab := hD a b _ hpath
    rw [len_append, len_reverse] at eab
    have sa := split a m ha
    have sb := split b m hb
    linarith
  obtain ⟨m1, x1, y1, e1, _⟩ := branch a b
  obtain ⟨m2, y2, z2, e2, _⟩ := branch b c
  obtain ⟨_, _, _, e3, max3⟩ := branch a c
  rw [e1, e2, e3]
  have along : ∀ v u u' (hu : u ∈ (P v).support), u' ∈ (P v).support → D o u' ≤ D o u →
      u' ∈ (P u).support := by
    intro v u u' hu hu' le
    rw [← take_eq v u hu]
    have e := (P v).take_spec hu
    rw [← e, SimpleGraph.Walk.mem_support_append_iff] at hu'
    rcases hu' with h | h
    · exact h
    have hpath : (((P v).takeUntil u hu).append
        (((P v).dropUntil u hu).takeUntil u' h)).IsPath := by
      have e : (((P v).takeUntil u hu).append (((P v).dropUntil u hu).takeUntil u' h)).append
          (((P v).dropUntil u hu).dropUntil u' h) = P v := by
        rw [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.take_spec,
          SimpleGraph.Walk.take_spec]
      have := hP v
      rw [← e] at this
      exact this.of_append_left
    have val := hD o u' _ hpath
    rw [len_append, take_eq, hD o u (P u) (hP u)] at val
    have : u = u' := eq_of_len_nonpos hℓ (((P v).dropUntil u hu).takeUntil u' h) (by linarith)
    subst this
    exact SimpleGraph.Walk.end_mem_support _
  have sub : ∀ v u (hu : u ∈ (P v).support), (P u).support ⊆ (P v).support := by
    intro v u hu w hw
    rw [← take_eq v u hu] at hw
    exact (P v).support_takeUntil_subset_support hu hw
  rcases le_total (D o m1) (D o m2) with le | le
  · have h := sub c m2 z2 (along b m2 m1 y2 y1 le)
    exact le_trans (min_le_left _ _) (max3 m1 x1 h)
  · have h := sub a m1 x1 (along b m1 m2 y1 y2 le)
    exact le_trans (min_le_right _ _) (max3 m2 h z2)

end Forward

/-! A finite order with a least element in which the elements below any one form a chain
is a tree. -/

section Order

variable {V : Type*} [PartialOrder V] [OrderBot V] [Finite V]

lemma exists_parent (chain : ∀ a b c : V, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (v : V) (hv : v ≠ ⊥) : ∃ u, u ⋖ v ∧ ∀ w, w < v → w ≤ u := by
  have ne : {w : V | w < v}.Nonempty := ⟨⊥, bot_lt_iff_ne_bot.2 hv⟩
  obtain ⟨u, hu⟩ := (Set.toFinite {w : V | w < v}).exists_maximal ne
  have top : ∀ w, w < v → w ≤ u := by
    intro w hw
    rcases chain w u v hw.le hu.prop.le with h | h
    · exact h
    · exact hu.le_of_ge hw h
  exact ⟨u, ⟨hu.prop, fun c h1 h2 => absurd (top c h2) (fun h => absurd (h1.trans_le h) (lt_irrefl _))⟩,
    top⟩

lemma tree_of_order (chain : ∀ a b c : V, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) :
    (SimpleGraph.hasse V).IsTree ∧ ∀ (h : V → ℝ), StrictMono h → ∀ x m : V, m ≤ x →
      ∃ p : (SimpleGraph.hasse V).Walk m x, p.IsPath ∧ (∀ u ∈ p.support, m ≤ u ∧ u ≤ x) ∧
        (p.edges.map (Sym2.lift ⟨fun a b => |h a - h b|, fun a b => abs_sub_comm _ _⟩)).sum
          = h x - h m := by
  classical
  have par : ∀ v : V, ∃ u, v ≠ ⊥ → u ⋖ v ∧ ∀ w, w < v → w ≤ u := by
    intro v
    by_cases hv : v = ⊥
    · exact ⟨⊥, fun h => absurd hv h⟩
    · obtain ⟨u, hu⟩ := exists_parent chain v hv
      exact ⟨u, fun _ => hu⟩
  choose par hpar using par
  have cov : ∀ u v : V, u ⋖ v → v ≠ ⊥ ∧ u = par v := by
    intro u v huv
    have hv : v ≠ ⊥ := fun e => not_lt_bot (e ▸ huv.lt)
    obtain ⟨c, top⟩ := hpar v hv
    refine ⟨hv, le_antisymm (top u huv.lt) ?_⟩
    by_contra hc
    exact huv.2 (lt_of_le_not_ge (top u huv.lt) hc) c.lt
  have walk : ∀ (h : V → ℝ), StrictMono h → ∀ x m : V, m ≤ x →
      ∃ p : (SimpleGraph.hasse V).Walk m x, p.IsPath ∧ (∀ u ∈ p.support, m ≤ u ∧ u ≤ x) ∧
        (p.edges.map (Sym2.lift ⟨fun a b => |h a - h b|, fun a b => abs_sub_comm _ _⟩)).sum
          = h x - h m := by
    intro h hh x m
    induction x using (wellFounded_lt (α := V)).induction with
    | h x ih =>
      intro hm
      rcases hm.eq_or_lt with rfl | lt
      · exact ⟨.nil, by simp, fun u hu => by simp at hu; simp [hu], by simp⟩
      have hx : x ≠ ⊥ := fun e => not_lt_bot (e ▸ lt)
      obtain ⟨c, top⟩ := hpar x hx
      obtain ⟨p, pp, ps, pl⟩ := ih (par x) c.lt (top m lt)
      have adj : (SimpleGraph.hasse V).Adj (par x) x := Or.inl c
      refine ⟨p.concat adj, ?_, ?_, ?_⟩
      · apply pp.concat
        intro hmem
        exact absurd (ps x hmem).2 c.lt.not_ge
      · intro u hu
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact ⟨(ps u hu).1, (ps u hu).2.trans c.lt.le⟩
        · exact ⟨hm, le_rfl⟩
      · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.map_append, List.sum_append, pl]
        have := hh c.lt
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Sym2.lift_mk]
        rw [abs_of_nonpos (by linarith)]
        ring
  refine ⟨?_, walk⟩
  have toBot : ∀ v : V, (SimpleGraph.hasse V).Reachable ⊥ v := by
    intro v
    induction v using (wellFounded_lt (α := V)).induction with
    | h v ih =>
      by_cases hv : v = ⊥
      · rw [hv]
      obtain ⟨c, _⟩ := hpar v hv
      exact (ih _ c.lt).trans (SimpleGraph.Adj.reachable (Or.inl c))
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b => (toBot a).symm.trans (toBot b)⟩, ?_⟩
  let f : {v : V // v ≠ ⊥} → (SimpleGraph.hasse V).edgeSet := fun v =>
    ⟨s(par v.1, v.1), Or.inl (hpar v.1 v.2).1⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
      have e' := congrArg Subtype.val e
      simp only [f, Sym2.eq_iff] at e'
      rcases e' with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h
      · exfalso
        have l1 := (hpar a ha).1.lt
        have l2 := (hpar b hb).1.lt
        rw [h1] at l1
        rw [← h2] at l2
        exact lt_asymm l1 l2
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | mk a b =>
        rcases (show a ⋖ b ∨ b ⋖ a from he) with h | h
        · obtain ⟨hb, e⟩ := cov a b h
          exact ⟨⟨b, hb⟩, Subtype.ext (by simp only [f]; rw [← e])⟩
        · obtain ⟨ha, e⟩ := cov b a h
          exact ⟨⟨a, ha⟩, Subtype.ext (by simp only [f]; rw [← e, Sym2.eq_swap])⟩
  rw [← Nat.card_eq_of_bijective f bij]
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨⊥⟩
  omega

end Order

/-! The construction of the tree from a table. -/

lemma tree_of_gromov.{u} {X : Type u} [Finite X] (d : X → X → ℝ) (h : IsDist d) (o : X)
    (g : X → X → ℝ) (hg : ∀ x y, g x y = (d o x + d o y - d x y) / 2)
    (um : ∀ x y z, min (g x y) (g y z) ≤ g x z) : IsTreeTable d := by
  have gs : ∀ x y, g x y = g y x := by
    intro x y; rw [hg, hg, h.symm x y]; ring
  have g0 : ∀ x y, 0 ≤ g x y := by
    intro x y
    have := h.triangle x o y
    rw [h.symm x o] at this
    rw [hg]; linarith
  have gle : ∀ x y, g x y ≤ d o x := by
    intro x y
    have := h.triangle o x y
    rw [hg]; linarith
  have gxx : ∀ x, g x x = d o x := by
    intro x; rw [hg, (h.eq_zero x x).2 rfl]; ring
  have gox : ∀ x, g o x = 0 := by
    intro x; rw [hg, (h.eq_zero o o).2 rfl]; ring
  have um' : ∀ t x y z, t ≤ g x y → t ≤ g y z → t ≤ g x z :=
    fun t x y z a b => le_trans (le_min a b) (um x y z)
  let S : Setoid (X × X) :=
    { r := fun p q => g p.1 p.2 = g q.1 q.2 ∧ g p.1 p.2 ≤ g p.1 q.1
      iseqv :=
        { refl := fun p => ⟨rfl, by rw [gxx]; exact gle _ _⟩
          symm := fun {p q} ⟨e, l⟩ => ⟨e.symm, by rw [← e, gs q.1]; exact l⟩
          trans := fun {p q r} ⟨e1, l1⟩ ⟨e2, l2⟩ =>
            ⟨e1.trans e2, um' _ _ _ _ l1 (e1 ▸ l2)⟩ } }
  let V := Quotient S
  let ht : V → ℝ := Quotient.lift (fun p : X × X => g p.1 p.2) (fun _ _ r => r.1)
  let x0 : V → X := fun v => v.out.1
  have htx : ∀ v : V, ht v ≤ d o (x0 v) := by
    intro v
    have : ht v = g v.out.1 v.out.2 := by
      conv_lhs => rw [← v.out_eq]
      rfl
    rw [this]; exact gle _ _
  have self : ∀ v : V, ht v ≤ g (x0 v) (x0 v) := fun v => by rw [gxx]; exact htx v
  have same : ∀ u v : V, ht u = ht v → ht u ≤ g (x0 u) (x0 v) → u = v := by
    intro u v e l
    have hu : ht u = g u.out.1 u.out.2 := by
      conv_lhs => rw [← u.out_eq]
      rfl
    have hv : ht v = g v.out.1 v.out.2 := by
      conv_lhs => rw [← v.out_eq]
      rfl
    rw [← u.out_eq, ← v.out_eq]
    exact Quotient.sound (show g u.out.1 u.out.2 = g v.out.1 v.out.2 ∧ _ from
      ⟨by rw [← hu, ← hv, e], by rw [← hu]; exact l⟩)
  let PO : PartialOrder V :=
    { le := fun u v => ht u ≤ ht v ∧ ht u ≤ g (x0 u) (x0 v)
      le_refl := fun u => ⟨le_rfl, self u⟩
      le_trans := fun u v w a b => ⟨a.1.trans b.1, um' _ _ _ _ a.2 (a.1.trans b.2)⟩
      le_antisymm := fun u v a b => same u v (le_antisymm a.1 b.1) a.2 }
  have ht0 : ∀ v : V, 0 ≤ ht v := by
    intro v
    induction v using Quotient.ind
    exact g0 _ _
  let r : V := Quotient.mk S (o, o)
  have htr : ht r = 0 := gox o
  have xr : ∀ v : V, ht r ≤ g (x0 r) (x0 v) := fun v => htr ▸ g0 _ _
  let OB : OrderBot V := { bot := r, bot_le := fun v => ⟨htr ▸ ht0 v, xr v⟩ }
  have chain : ∀ a b c : V, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a := by
    intro a b c ha hb
    rcases le_total (ht a) (ht b) with l | l
    · exact Or.inl ⟨l, um' _ _ _ _ ha.2 (by rw [gs]; exact l.trans hb.2)⟩
    · exact Or.inr ⟨l, um' _ _ _ _ hb.2 (by rw [gs]; exact l.trans ha.2)⟩
  have mono : StrictMono ht := by
    intro u v huv
    obtain ⟨a, b⟩ := huv.le
    refine lt_of_le_of_ne a (fun e => huv.ne ?_)
    exact same u v e b
  obtain ⟨tree, walk⟩ := tree_of_order chain
  let φ : X → V := fun x => Quotient.mk S (x, x)
  have htφ : ∀ x, ht (φ x) = d o x := gxx
  refine ⟨V, inferInstance, SimpleGraph.hasse V,
    Sym2.lift ⟨fun a b => |ht a - ht b|, fun a b => abs_sub_comm _ _⟩, φ, tree, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | mk a b =>
      rw [Sym2.lift_mk]
      rcases (show a ⋖ b ∨ b ⋖ a from he) with c | c
      · exact abs_pos.2 (sub_ne_zero.2 (mono c.lt).ne)
      · exact abs_pos.2 (sub_ne_zero.2 (mono c.lt).ne')
  · intro x y p hp
    -- the branch point of x and y
    let m : V := Quotient.mk S (x, y)
    have htm : ht m = g x y := rfl
    have rep : ∀ (v : V) (p : X × X), Quotient.mk S p = v → ∀ z,
        ht v ≤ g (x0 v) z ↔ ht v ≤ g p.1 z := by
      intro v p e z
      have r : S.r v.out p := Quotient.exact (v.out_eq.trans e.symm)
      have hv : ht v = g v.out.1 v.out.2 := by
        conv_lhs => rw [← v.out_eq]
        rfl
      have l : ht v ≤ g (x0 v) p.1 := hv ▸ r.2
      exact ⟨fun a => um' _ _ _ _ (by rw [gs]; exact l) a, fun a => um' _ _ _ _ l a⟩
    have leφ : ∀ (v : V) z, v ≤ φ z ↔ ht v ≤ d o z ∧ ht v ≤ g (x0 v) z := by
      intro v z
      have r : S.r (φ z).out (z, z) := Quotient.exact ((φ z).out_eq)
      have l : d o z ≤ g (x0 (φ z)) z := by
        have e : g (φ z).out.1 (φ z).out.2 = d o z := r.1.trans (gxx z)
        exact e ▸ r.2
      constructor
      · rintro ⟨a, b⟩
        rw [htφ] at a
        exact ⟨a, um' _ _ _ _ b (a.trans l)⟩
      · rintro ⟨a, b⟩
        exact ⟨(htφ z).symm ▸ a, um' _ _ _ _ b (by rw [gs]; exact a.trans l)⟩
    have mx' : ht m ≤ g (x0 m) x :=
      (rep m (x, y) rfl x).2 (by rw [htm, gxx]; exact gle _ _)
    have my' : ht m ≤ g (x0 m) y := (rep m (x, y) rfl y).2 le_rfl
    have mx : m ≤ φ x := (leφ m x).2 ⟨gle _ _, mx'⟩
    have my : m ≤ φ y := (leφ m y).2 ⟨by rw [htm, gs]; exact gle _ _, my'⟩
    have meet : ∀ u, u ≤ φ x → u ≤ φ y → u ≤ m := by
      intro u a b
      rw [leφ] at a b
      have l : ht u ≤ g x y := um' _ _ (x0 u) _ (by rw [gs]; exact a.2) b.2
      exact ⟨l, um' _ _ x _ a.2 (by rw [gs]; exact l.trans mx')⟩
    obtain ⟨p1, pp1, s1, l1⟩ := walk ht mono (φ x) m mx
    obtain ⟨p2, pp2, s2, l2⟩ := walk ht mono (φ y) m my
    have hq : (p1.reverse.append p2).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨pp1.reverse.support_nodup, pp2.support_nodup.tail, ?_⟩
      rintro u hu v hv rfl
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
      have hv' := List.mem_of_mem_tail hv
      have e : u = m := le_antisymm (meet u (s1 u hu).2 (s2 u hv').2) (s1 u hu).1
      subst e
      have n2 := pp2.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at n2
      exact n2.1 hv
    rw [(tree.existsUnique_path _ _).unique hp hq, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_reverse, List.map_append, List.sum_append, List.map_reverse,
      List.sum_reverse, l1, l2, htφ, htφ, htm, hg]
    ring

/-- The four-point condition with the fourth point fixed at `w`. -/
def FourPointAt {X : Type*} (d : X → X → ℝ) (w : X) : Prop :=
  ∀ x y z, TwoLargestEq (d x y + d z w) (d x z + d y w) (d x w + d y z)

lemma fourPointAt_iff {X : Type*} (d : X → X → ℝ) (h : IsDist d) (w : X)
    (g : X → X → ℝ) (hg : ∀ x y, g x y = (d w x + d w y - d x y) / 2) :
    FourPointAt d w ↔ ∀ x y z, min (g x y) (g y z) ≤ g x z := by
  have gs : ∀ x y, g x y = g y x := by
    intro x y; rw [hg, hg, h.symm x y]; ring
  have e : ∀ x y z,
      d x y + d z w = d w x + d w y + d w z - 2 * g x y ∧
      d x z + d y w = d w x + d w y + d w z - 2 * g x z ∧
      d x w + d y z = d w x + d w y + d w z - 2 * g y z := by
    intro x y z
    rw [hg, hg, hg, h.symm x w, h.symm y w, h.symm z w]
    refine ⟨by ring, by ring, by ring⟩
  have le : ∀ s a b c : ℝ, s - 2 * a ≤ max (s - 2 * b) (s - 2 * c) ↔ min b c ≤ a := by
    intro s a b c
    rw [le_max_iff, min_le_iff]
    constructor <;> rintro (k | k) <;> first | (left; linarith) | (right; linarith)
  constructor
  · intro f x y z
    have k := (f x z y).1
    rw [(e x z y).1, (e x z y).2.1, (e x z y).2.2, le] at k
    rw [gs y z]
    exact k
  · intro um x y z
    unfold TwoLargestEq
    rw [(e x y z).1, (e x y z).2.1, (e x y z).2.2, le, le, le]
    refine ⟨?_, ?_, ?_⟩
    · rw [gs y z]; exact um x z y
    · exact um x y z
    · rw [gs x y]; exact um y x z

lemma fourPointAt_of_tree {X : Type*} (d : X → X → ℝ) (h : IsDist d) (ht : IsTreeTable d)
    (w : X) : FourPointAt d w := by
  classical
  obtain ⟨V, _, G, ℓ, φ, hG, hℓ, hd⟩ := ht
  have ex : ∀ a b : V, ∃ p : G.Walk a b, p.IsPath := fun a b => (hG.existsUnique_path a b).exists
  choose P hP using ex
  let D : V → V → ℝ := fun a b => len ℓ (P a b)
  have hD : ∀ a b (p : G.Walk a b), p.IsPath → len ℓ p = D a b := by
    intro a b p hp
    rw [(hG.existsUnique_path a b).unique hp (hP a b)]
  have eq : ∀ x y, D (φ x) (φ y) = d x y := fun x y => hd x y _ (hP _ _)
  rw [fourPointAt_iff d h w (fun x y => (d w x + d w y - d x y) / 2) (fun _ _ => rfl)]
  intro x y z
  have := tree_gromov hG hℓ (φ w) D hD (φ x) (φ y) (φ z)
  simpa only [eq] using this

lemma tree_of_fourPointAt.{u} {X : Type u} [Finite X] (d : X → X → ℝ) (h : IsDist d) (w : X)
    (f : FourPointAt d w) : IsTreeTable d :=
  tree_of_gromov d h w (fun x y => (d w x + d w y - d x y) / 2) (fun _ _ => rfl)
    ((fourPointAt_iff d h w _ (fun _ _ => rfl)).1 f)

/-- `tree-table`. -/
theorem tree_table {X : Type*} [Finite X] [Nonempty X] (d : X → X → ℝ) (h : IsDist d) :
    (IsTreeTable d ↔
      ∀ x y z w, TwoLargestEq (d x y + d z w) (d x z + d y w) (d x w + d y z)) ∧
    ∀ w : X, (IsTreeTable d ↔
      ∀ x y z, TwoLargestEq (d x y + d z w) (d x z + d y w) (d x w + d y z)) := by
  have one : ∀ w : X, (IsTreeTable d ↔ FourPointAt d w) := fun w =>
    ⟨fun t => fourPointAt_of_tree d h t w, tree_of_fourPointAt d h w⟩
  refine ⟨⟨fun t x y z w => (one w).1 t x y z, fun f => ?_⟩, one⟩
  obtain ⟨w⟩ := ‹Nonempty X›
  exact (one w).2 fun x y z => f x y z w

/-- `equal-heights`. -/
theorem equal_heights {X : Type*} (d : X → X → ℝ) (h : IsDist d) (ht : IsTreeTable d)
    (o x y z : X) (hxy : d o x = d o y) (hxz : d o x = d o z) :
    TwoLargestEq (d x y) (d x z) (d y z) := by
  have k := fourPointAt_of_tree d h ht o x y z
  unfold TwoLargestEq at k ⊢
  have a : d z o = d o x := by rw [h.symm, hxz]
  have b : d y o = d o x := by rw [h.symm, hxy]
  have c : d x o = d o x := h.symm _ _
  rw [a, b, c, add_comm (d o x) (d y z), max_add_add_right, max_add_add_right,
    max_add_add_right] at k
  exact ⟨le_of_add_le_add_right k.1, le_of_add_le_add_right k.2.1, le_of_add_le_add_right k.2.2⟩

end Arche.Lessons.Claims.Near1
