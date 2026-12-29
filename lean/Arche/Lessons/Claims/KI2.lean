import Mathlib

/-!
Certificates for claims of the inquiry `library/inquiries/kill` (batch KI2): bars and bricks,
worlds and contradictions, colourings, and rules that lead to one end.
-/

namespace Arche.Lessons.Claims.KI2

open MvPolynomial

/-! ### Bars in a box -/

/-- The fields of the bar of `n` fields that begins at `(i, j)`; `true` means it lies across. -/
def barCells (n : ℕ) (bar : ℕ × ℕ × Bool) : Finset (ℕ × ℕ) :=
  (Finset.range n).image fun k =>
    if bar.2.2 then (bar.1 + k, bar.2.1) else (bar.1, bar.2.1 + k)

/-- A board of `a × b` fields can be covered, without overlap, by bars of `n` fields. -/
def BarCover (a b n : ℕ) : Prop :=
  ∃ B : Finset (ℕ × ℕ × Bool),
    (∀ bar ∈ B, barCells n bar ⊆ Finset.range a ×ˢ Finset.range b) ∧
    ∀ p ∈ Finset.range a ×ˢ Finset.range b, ∃! bar, bar ∈ B ∧ p ∈ barCells n bar

lemma barCover_of_dvd_left (a b n : ℕ) (hn : 1 ≤ n) (h : n ∣ a) : BarCover a b n := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨(Finset.range q ×ˢ Finset.range b).image fun p => (n * p.1, p.2, true), ?_, ?_⟩
  · intro bar hbar p hp
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hbar
    obtain ⟨⟨t, j⟩, ⟨ht, hj⟩, rfl⟩ := hbar
    simp only [barCells, ite_true, Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨?_, hj⟩
    have : n * (t + 1) ≤ n * q := Nat.mul_le_mul_left n ht
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    refine ⟨(n * (i / n), j, true), ⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨(i / n, j), ⟨Nat.div_lt_of_lt_mul hp.1, hp.2⟩, rfl⟩
    · simp only [barCells, ite_true, Finset.mem_image, Finset.mem_range]
      exact ⟨i % n, Nat.mod_lt _ hn, by rw [Nat.div_add_mod]⟩
    · rintro bar ⟨hbar, hmem⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hbar
      obtain ⟨⟨t, j'⟩, -, rfl⟩ := hbar
      simp only [barCells, ite_true, Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨k, hk, hkp⟩ := hmem
      simp only [Prod.mk.injEq] at hkp
      obtain ⟨h1, h2⟩ := hkp
      have : i / n = t := by
        rw [← h1, Nat.mul_add_div hn, Nat.div_eq_of_lt hk, Nat.add_zero]
      rw [this, h2]

/-- Turning a board and its bars. -/
lemma barCover_swap (a b n : ℕ) (h : BarCover a b n) : BarCover b a n := by
  obtain ⟨B, hsub, hex⟩ := h
  let f : ℕ × ℕ × Bool → ℕ × ℕ × Bool := fun bar => (bar.2.1, bar.1, !bar.2.2)
  have hf : ∀ bar, f (f bar) = bar := by
    rintro ⟨i, j, d⟩; simp [f]
  have hc : ∀ bar (p : ℕ × ℕ), p ∈ barCells n (f bar) ↔ p.swap ∈ barCells n bar := by
    rintro ⟨i, j, d⟩ ⟨x, y⟩
    cases d <;> simp [barCells, f, and_comm]
  refine ⟨B.image f, ?_, ?_⟩
  · intro bar hbar p hp
    obtain ⟨bar', hbar', rfl⟩ := Finset.mem_image.1 hbar
    have := hsub bar' hbar' ((hc _ _).1 hp)
    simp only [Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at this ⊢
    exact this.symm
  · intro p hp
    have hp' : p.swap ∈ Finset.range a ×ˢ Finset.range b := by
      simp only [Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp.symm
    obtain ⟨bar, ⟨hbar, hmem⟩, huniq⟩ := hex _ hp'
    refine ⟨f bar, ⟨Finset.mem_image_of_mem _ hbar, (hc _ _).2 hmem⟩, ?_⟩
    rintro bar' ⟨hbar', hmem'⟩
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hbar'
    rw [huniq b0 ⟨hb0, (hc _ _).1 hmem'⟩]

/-- A covering writes the board polynomial as a combination of the two bar polynomials. -/
lemma board_mem_of_barCover (a b n : ℕ) (h : BarCover a b n) :
    (∑ i ∈ Finset.range a, (X 0 : MvPolynomial (Fin 2) ℤ) ^ i) *
        (∑ j ∈ Finset.range b, (X 1 : MvPolynomial (Fin 2) ℤ) ^ j) ∈
      Ideal.span {∑ k ∈ Finset.range n, (X 0 : MvPolynomial (Fin 2) ℤ) ^ k,
        ∑ k ∈ Finset.range n, (X 1 : MvPolynomial (Fin 2) ℤ) ^ k} := by
  obtain ⟨B, hsub, hex⟩ := h
  let m : ℕ × ℕ → MvPolynomial (Fin 2) ℤ := fun p => X 0 ^ p.1 * X 1 ^ p.2
  have hboard : Finset.range a ×ˢ Finset.range b = B.biUnion (barCells n) := by
    ext p
    rw [Finset.mem_biUnion]
    constructor
    · intro hp
      obtain ⟨bar, hbar, -⟩ := hex p hp
      exact ⟨bar, hbar⟩
    · rintro ⟨bar, hbar, hp⟩
      exact hsub bar hbar hp
  have hdisj : (B : Set (ℕ × ℕ × Bool)).PairwiseDisjoint (barCells n) := by
    intro x hx y hy hne
    refine Finset.disjoint_left.2 fun c hc hc' => hne ?_
    exact (hex c (hsub x hx hc)).unique ⟨hx, hc⟩ ⟨hy, hc'⟩
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  change ∑ p ∈ Finset.range a ×ˢ Finset.range b, m p ∈ _
  rw [hboard, Finset.sum_biUnion hdisj]
  refine Ideal.sum_mem _ fun bar _ => ?_
  obtain ⟨i, j, d⟩ := bar
  cases d
  · have : ∑ p ∈ barCells n (i, j, false), m p
        = m (i, j) * ∑ k ∈ Finset.range n, (X 1 : MvPolynomial (Fin 2) ℤ) ^ k := by
      simp only [barCells, Bool.false_eq_true, ite_false]
      rw [Finset.sum_image (fun x _ y _ h => by simpa using h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [m, pow_add, mul_assoc]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · have : ∑ p ∈ barCells n (i, j, true), m p
        = m (i, j) * ∑ k ∈ Finset.range n, (X 0 : MvPolynomial (Fin 2) ℤ) ^ k := by
      simp only [barCells, ite_true]
      rw [Finset.sum_image (fun x _ y _ h => by simpa using h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [m, pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- `bars-with-debts` -/
theorem bars_with_debts (a b n : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hn : 1 ≤ n) :
    ((∑ i ∈ Finset.range a, (X 0 : MvPolynomial (Fin 2) ℤ) ^ i) *
          (∑ j ∈ Finset.range b, (X 1 : MvPolynomial (Fin 2) ℤ) ^ j) ∈
        Ideal.span {∑ k ∈ Finset.range n, (X 0 : MvPolynomial (Fin 2) ℤ) ^ k,
          ∑ k ∈ Finset.range n, (X 1 : MvPolynomial (Fin 2) ℤ) ^ k} →
        n ∣ a ∨ n ∣ b) ∧
      (n ∣ a ∨ n ∣ b → BarCover a b n) ∧
      (BarCover a b n →
        (∑ i ∈ Finset.range a, (X 0 : MvPolynomial (Fin 2) ℤ) ^ i) *
          (∑ j ∈ Finset.range b, (X 1 : MvPolynomial (Fin 2) ℤ) ^ j) ∈
        Ideal.span {∑ k ∈ Finset.range n, (X 0 : MvPolynomial (Fin 2) ℤ) ^ k,
          ∑ k ∈ Finset.range n, (X 1 : MvPolynomial (Fin 2) ℤ) ^ k}) ∧
      (BarCover a b n ↔ n ∣ a ∨ n ∣ b) := by
  have hdvd : (∑ i ∈ Finset.range a, (X 0 : MvPolynomial (Fin 2) ℤ) ^ i) *
        (∑ j ∈ Finset.range b, (X 1 : MvPolynomial (Fin 2) ℤ) ^ j) ∈
      Ideal.span {∑ k ∈ Finset.range n, (X 0 : MvPolynomial (Fin 2) ℤ) ^ k,
        ∑ k ∈ Finset.range n, (X 1 : MvPolynomial (Fin 2) ℤ) ^ k} →
      n ∣ a ∨ n ∣ b := by
    intro h
    rcases eq_or_lt_of_le hn with h1 | h2
    · exact Or.inl (h1 ▸ one_dvd a)
    have hζ := Complex.isPrimitiveRoot_exp n (by omega)
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    let φ : MvPolynomial (Fin 2) ℤ →+* ℂ := eval₂Hom (Int.castRingHom ℂ) fun _ => ζ
    have hφ : ∀ (i : Fin 2) (m : ℕ),
        φ (∑ k ∈ Finset.range m, X i ^ k) = ∑ k ∈ Finset.range m, ζ ^ k := by
      intro i m
      simp [φ]
    have hz : ∑ k ∈ Finset.range n, ζ ^ k = 0 := hζ.geom_sum_eq_zero h2
    have hker : Ideal.span {∑ k ∈ Finset.range n, (X 0 : MvPolynomial (Fin 2) ℤ) ^ k,
          ∑ k ∈ Finset.range n, (X 1 : MvPolynomial (Fin 2) ℤ) ^ k} ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> rw [SetLike.mem_coe, RingHom.mem_ker, hφ, hz]
    have h0 := RingHom.mem_ker.1 (hker h)
    rw [map_mul, hφ, hφ] at h0
    have key : ∀ m : ℕ, ∑ k ∈ Finset.range m, ζ ^ k = 0 → n ∣ m := by
      intro m hm
      rw [← hζ.pow_eq_one_iff_dvd]
      have := geom_sum_mul ζ m
      rw [hm, zero_mul] at this
      exact sub_eq_zero.1 this.symm
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact Or.inl (key a h')
    · exact Or.inr (key b h')
  have hcov : n ∣ a ∨ n ∣ b → BarCover a b n := by
    rintro (h | h)
    · exact barCover_of_dvd_left a b n hn h
    · exact barCover_swap _ _ _ (barCover_of_dvd_left b a n hn h)
  have hmem := board_mem_of_barCover a b n
  exact ⟨hdvd, hcov, hmem, fun h => hdvd (hmem h), hcov⟩

/-! ### Bricks -/

/-- The unit cubes of a brick of size `1 × 2 × 4` with lowest corner `p`; the permutation `σ`
says which side lies along which axis. -/
def brickCells (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun i => Finset.Ico (p i) (p i + ![1, 2, 4] (σ i))

/-- `bricks` -/
theorem bricks :
    ¬ ∃ B : Finset ((Fin 3 → ℕ) × Equiv.Perm (Fin 3)),
      (∀ b ∈ B, brickCells b.1 b.2 ⊆ Fintype.piFinset fun _ => Finset.range 6) ∧
      ∀ c ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range 6),
        ∃! b, b ∈ B ∧ c ∈ brickCells b.1 b.2 := by
  rintro ⟨B, hsub, hex⟩
  let w : (Fin 3 → ℕ) → ℂ := fun c => ∏ i, Complex.I ^ c i
  have hbox : (Fintype.piFinset fun _ : Fin 3 => Finset.range 6)
      = B.biUnion fun b => brickCells b.1 b.2 := by
    ext c
    rw [Finset.mem_biUnion]
    constructor
    · intro hc
      obtain ⟨b, hb, -⟩ := hex c hc
      exact ⟨b, hb⟩
    · rintro ⟨b, hb, hc⟩
      exact hsub b hb hc
  have hdisj : (B : Set ((Fin 3 → ℕ) × Equiv.Perm (Fin 3))).PairwiseDisjoint
      fun b => brickCells b.1 b.2 := by
    intro b hb b' hb' hne
    refine Finset.disjoint_left.2 fun c hc hc' => hne ?_
    exact (hex c (hsub b hb hc)).unique ⟨hb, hc⟩ ⟨hb', hc'⟩
  have hbrick : ∀ b : (Fin 3 → ℕ) × Equiv.Perm (Fin 3),
      ∑ c ∈ brickCells b.1 b.2, w c = 0 := by
    rintro ⟨p, σ⟩
    have := Finset.prod_univ_sum (fun i => Finset.Ico (p i) (p i + ![1, 2, 4] (σ i)))
      (fun _ k => Complex.I ^ k)
    rw [brickCells]
    simp only [w]
    rw [← this]
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm 2)) ?_
    simp only [Equiv.apply_symm_apply]
    show ∑ k ∈ Finset.Ico (p (σ.symm 2)) (p (σ.symm 2) + 4), Complex.I ^ k = 0
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have h4 : ∑ k ∈ Finset.range 4, Complex.I ^ k = 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Complex.I_sq, h3]
      ring
    simp only [pow_add]
    rw [← Finset.mul_sum, h4, mul_zero]
  have h1 : ∑ c ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range 6), w c = 0 := by
    rw [hbox, Finset.sum_biUnion hdisj]
    exact Finset.sum_eq_zero fun b _ => hbrick b
  have hside : ∑ k ∈ Finset.range 6, Complex.I ^ k = 1 + Complex.I := by
    have h4 : ∑ k ∈ Finset.range 4, Complex.I ^ k = 0 := by
      have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Complex.I_sq, h3]
      ring
    rw [show (6 : ℕ) = 4 + 2 from rfl, Finset.sum_range_add, h4]
    simp only [pow_add, Complex.I_pow_four, one_mul, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, pow_one, zero_add]
  have h2 : ∑ c ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range 6), w c
      = (1 + Complex.I) ^ 3 := by
    have e : ∑ c ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range 6), w c
        = ∏ _i : Fin 3, ∑ k ∈ Finset.range 6, Complex.I ^ k :=
      (Finset.prod_univ_sum (fun _ : Fin 3 => Finset.range 6) (fun _ k => Complex.I ^ k)).symm
    rw [e, hside, Fin.prod_const]
  rw [h2] at h1
  have h3 : (1 + Complex.I) = 0 := eq_zero_of_pow_eq_zero h1
  have := congrArg Complex.re h3
  simp at this

/-! ### A contradiction or a world -/

/-- `world-or-contradiction` -/
theorem world_or_contradiction.{u, v} {R : Type u} [CommRing R] (A : Set R) :
    ((∃ (n : ℕ) (r a : Fin n → R), (∀ i, a i ∈ A) ∧ ∑ i, r i * a i = 1) ∨
      (∃ (K : Type u) (_ : Field K) (φ : R →+* K), ∀ a ∈ A, φ a = 0)) ∧
    ¬ ((∃ (n : ℕ) (r a : Fin n → R), (∀ i, a i ∈ A) ∧ ∑ i, r i * a i = 1) ∧
      (∃ (K : Type v) (_ : Field K) (φ : R →+* K), ∀ a ∈ A, φ a = 0)) := by
  constructor
  · by_cases h : (1 : R) ∈ Ideal.span A
    · left
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 h
      exact ⟨n, f, fun i => (g i : R), fun i => (g i).2, by simpa using hfg⟩
    · right
      have hne : Ideal.span A ≠ ⊤ := fun ht => h (ht ▸ Submodule.mem_top)
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      refine ⟨R ⧸ M, Ideal.Quotient.field M, Ideal.Quotient.mk M, fun a ha => ?_⟩
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ha))
  · rintro ⟨⟨n, r, a, ha, hsum⟩, K, _, φ, hφ⟩
    have := congrArg φ hsum
    rw [map_sum, map_one] at this
    rw [Finset.sum_eq_zero (fun i _ => by rw [map_mul, hφ _ (ha i), mul_zero])] at this
    exact zero_ne_one this

/-! ### Three colours -/

/-- The equations of a net for three colours. -/
noncomputable def colourEquations {V : Type*} (G : SimpleGraph V) : Set (MvPolynomial V ℚ) :=
  Set.range (fun v => X v ^ 3 - 1) ∪
    {p | ∃ v w, G.Adj v w ∧ p = X v ^ 2 + X v * X w + X w ^ 2}

/-- `three-colours` -/
theorem three_colours {V : Type*} (G : SimpleGraph V) :
    (1 : MvPolynomial V ℚ) ∈ Ideal.span (colourEquations G) ↔ ¬ G.Colorable 3 := by
  constructor
  · rintro h ⟨C⟩
    have hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
    let φ : MvPolynomial V ℚ →+* ℂ :=
      eval₂Hom (algebraMap ℚ ℂ) fun v => ζ ^ (C v).val
    have hcube : ∀ v, (ζ ^ (C v).val) ^ 3 = 1 := by
      intro v
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hker : Ideal.span (colourEquations G) ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      rintro p (⟨v, rfl⟩ | ⟨v, w, hvw, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [φ, hcube v]
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [φ, map_add, map_mul, map_pow, eval₂Hom_X']
        have hne : ζ ^ (C v).val ≠ ζ ^ (C w).val := by
          intro he
          exact C.valid hvw (Fin.ext (hζ.pow_inj (C v).isLt (C w).isLt he))
        have h0 : (ζ ^ (C v).val - ζ ^ (C w).val) *
            ((ζ ^ (C v).val) ^ 2 + ζ ^ (C v).val * ζ ^ (C w).val + (ζ ^ (C w).val) ^ 2) = 0 := by
          linear_combination hcube v - hcube w
        exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    have := RingHom.mem_ker.1 (hker h)
    rw [map_one] at this
    exact one_ne_zero this
  · intro hcol
    by_contra h
    have hne : Ideal.span (colourEquations G) ≠ ⊤ := fun ht => h (ht ▸ Submodule.mem_top)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let _ : Field (MvPolynomial V ℚ ⧸ M) := Ideal.Quotient.field M
    let q : MvPolynomial V ℚ →+* MvPolynomial V ℚ ⧸ M := Ideal.Quotient.mk M
    have hq : ∀ p ∈ colourEquations G, q p = 0 := fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span hp))
    have hcube : ∀ v, q (X v) ^ 3 = 1 := by
      intro v
      have := hq _ (Or.inl ⟨v, rfl⟩)
      rwa [map_sub, map_pow, map_one, sub_eq_zero] at this
    have h3 : (3 : MvPolynomial V ℚ ⧸ M) ≠ 0 := by
      intro h3
      have h4 : q (C (1 / 3)) * 3 = 1 := by
        have : (C (1 / 3) : MvPolynomial V ℚ) * 3 = 1 := by
          rw [← map_ofNat (C : ℚ →+* MvPolynomial V ℚ) 3, ← map_mul]
          norm_num
        rw [← map_ofNat q 3, ← map_mul, this, map_one]
      rw [h3, mul_zero] at h4
      exact zero_ne_one h4
    classical
    let S : Finset (MvPolynomial V ℚ ⧸ M) := Polynomial.nthRootsFinset 3 1
    have hS : S.card ≤ 3 := by
      simp only [S, Polynomial.nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    have hmem : ∀ v, q (X v) ∈ S := fun v =>
      (Polynomial.mem_nthRootsFinset (by norm_num) _).2 (hcube v)
    have col : G.Coloring S := SimpleGraph.Coloring.mk (fun v => ⟨q (X v), hmem v⟩) (by
      intro v w hvw he
      have he' : q (X v) = q (X w) := congrArg Subtype.val he
      have := hq _ (Or.inr ⟨v, w, hvw, rfl⟩)
      rw [map_add, map_add, map_mul, map_pow, map_pow, ← he'] at this
      have h5 : (3 : MvPolynomial V ℚ ⧸ M) * q (X v) ^ 2 = 0 := by linear_combination this
      have h6 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 h5).resolve_left h3)
      have h7 := hcube v
      rw [h6] at h7
      exact zero_ne_one ((zero_pow three_ne_zero).symm.trans h7))
    have := col.colorable
    rw [Fintype.card_coe] at this
    exact hcol (this.mono hS)

/-! ### Triangles -/

/-- Two triangles of `G` that share an edge. -/
def Neighbours {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s t : Finset V) : Prop :=
  G.IsNClique 3 s ∧ G.IsNClique 3 t ∧ (s ∩ t).card = 2

lemma triangle_sum {K : Type*} [CommRing K] [Algebra ℚ K] (u v w : K)
    (hv : v ^ 3 = 1) (hw : w ^ 3 = 1) (huv : u ^ 2 + u * v + v ^ 2 = 0)
    (huw : u ^ 2 + u * w + w ^ 2 = 0) (hvw : v ^ 2 + v * w + w ^ 2 = 0) : u + v + w = 0 := by
  have h1 : (v - w) * (u + v + w) = 0 := by linear_combination huv - huw
  have h2 : 3 * (v * w) * (u + v + w) = 0 := by
    linear_combination (u + v + w) * hvw - (v - w) * h1
  have h3 : (3 : K) * algebraMap ℚ K (1 / 3) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 3, ← map_mul]
    norm_num
  linear_combination (v ^ 2 * w ^ 2 * algebraMap ℚ K (1 / 3)) * h2
    - (u + v + w) * (v ^ 3 * w ^ 3) * h3 - (u + v + w) * w ^ 3 * hv - (u + v + w) * hw

lemma fin3_third (a b c d : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  revert a b c d
  decide

lemma six_colourings {V : Type*} [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    (htri : ∀ v : V, ∃ s, G.IsNClique 3 s ∧ v ∈ s)
    (hchain : ∀ s t, G.IsNClique 3 s → G.IsNClique 3 t →
      Relation.ReflTransGen (Neighbours G) s t)
    (C0 : G.Coloring (Fin 3)) :
    (∀ C : G.Coloring (Fin 3), ∃ σ : Equiv.Perm (Fin 3), ∀ v, C v = σ (C0 v)) ∧
      Nat.card (G.Coloring (Fin 3)) = 6 := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨s0, hs0, -⟩ := htri v0
  have inj : ∀ (C : G.Coloring (Fin 3)) (s : Finset V), G.IsNClique 3 s →
      Set.InjOn C (s : Set V) := by
    intro C s hs x hx y hy he
    by_contra hne
    exact C.valid (hs.isClique hx hy hne) he
  have surj : ∀ (C : G.Coloring (Fin 3)) (c : Fin 3), ∃ x ∈ s0, C x = c := by
    intro C c
    have himg : s0.image C = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (inj C s0 hs0), hs0.card_eq, Fintype.card_fin]
    have : c ∈ s0.image C := himg ▸ Finset.mem_univ c
    exact Finset.mem_image.1 this
  let f : Equiv.Perm (Fin 3) → G.Coloring (Fin 3) := fun σ =>
    SimpleGraph.Coloring.mk (fun v => σ (C0 v)) fun h he => C0.valid h (σ.injective he)
  have hf : Function.Bijective f := by
    constructor
    · intro σ τ h
      refine Equiv.ext fun c => ?_
      obtain ⟨x, -, rfl⟩ := surj C0 c
      exact DFunLike.congr_fun h x
    · intro C
      choose g hg hgc using surj C0
      let σf : Fin 3 → Fin 3 := fun c => C (g c)
      have hσ : Function.Injective σf := by
        intro c d h
        have := inj C s0 hs0 (hg c) (hg d) h
        rw [← hgc c, ← hgc d, this]
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hσ)
      have h0 : ∀ x ∈ s0, σ (C0 x) = C x := by
        intro x hx
        have : g (C0 x) = x := inj C0 s0 hs0 (hg _) hx (hgc _)
        show C (g (C0 x)) = C x
        rw [this]
      have step : ∀ t, Relation.ReflTransGen (Neighbours G) s0 t → ∀ x ∈ t, σ (C0 x) = C x := by
        intro t ht
        induction ht with
        | refl => exact h0
        | @tail s t _ hst ih =>
          obtain ⟨hs, ht, hcard⟩ := hst
          intro x hx
          obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hcard
          have ha : a ∈ s ∩ t := by rw [he]; simp
          have hb : b ∈ s ∩ t := by rw [he]; simp
          rw [Finset.mem_inter] at ha hb
          by_cases hxa : x = a
          · subst hxa; exact ih x ha.1
          by_cases hxb : x = b
          · subst hxb; exact ih x hb.1
          have adja : G.Adj x a := ht.isClique hx ha.2 hxa
          have adjb : G.Adj x b := ht.isClique hx hb.2 hxb
          have adjab : G.Adj a b := ht.isClique ha.2 hb.2 hab
          refine fin3_third (C a) (C b) _ _ (C.valid adjab) ?_ ?_ (C.valid adja) (C.valid adjb)
          · rw [← ih a ha.1]
            exact fun h => C0.valid adja (σ.injective h)
          · rw [← ih b hb.1]
            exact fun h => C0.valid adjb (σ.injective h)
      refine ⟨σ, DFunLike.ext _ _ fun x => ?_⟩
      obtain ⟨t, ht, hx⟩ := htri x
      exact step t (hchain s0 t hs0 ht) x hx
  constructor
  · intro C
    obtain ⟨σ, hσ⟩ := hf.2 C
    exact ⟨σ, fun v => (DFunLike.congr_fun hσ v).symm⟩
  · rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
    rfl

/-- The wheel: a ring of the five points `0, …, 4` and the middle `5`. -/
def wheel : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b =>
    a = 5 ∨ (a.val < 5 ∧ b.val < 5 ∧ b.val = (a.val + 1) % 5)

instance : DecidableRel wheel.Adj := fun a b => by
  unfold wheel
  simp only [SimpleGraph.fromRel_adj]
  infer_instance

lemma four_not_colorable : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨C⟩
  have hinj : Function.Injective C := fun a b h => by
    by_contra hne
    exact C.valid (show (⊤ : SimpleGraph (Fin 4)).Adj a b from hne) h
  have := Fintype.card_le_of_injective C hinj
  simp at this

lemma wheel_not_colorable : ¬ wheel.Colorable 3 := by
  rintro ⟨C⟩
  have key : ∀ m a b c d e : Fin 3, ¬ (m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d ∧ m ≠ e ∧
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ a) := by decide
  exact key (C 5) (C 0) (C 1) (C 2) (C 3) (C 4)
    ⟨C.valid (by decide), C.valid (by decide), C.valid (by decide), C.valid (by decide),
      C.valid (by decide), C.valid (by decide), C.valid (by decide), C.valid (by decide),
      C.valid (by decide), C.valid (by decide)⟩

/-- `triangles` -/
theorem triangles.{u, v} :
    (∀ (K : Type u) [CommRing K] [Algebra ℚ K] (x y z : K),
      x ^ 3 = 1 → y ^ 3 = 1 → z ^ 3 = 1 → x ^ 2 + x * y + y ^ 2 = 0 →
      x ^ 2 + x * z + z ^ 2 = 0 → y ^ 2 + y * z + z ^ 2 = 0 → x + y + z = 0) ∧
    (∀ (V : Type v) [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      (∀ p : V, ∃ s, G.IsNClique 3 s ∧ p ∈ s) →
      (∀ s t, G.IsNClique 3 s → G.IsNClique 3 t →
        Relation.ReflTransGen (Neighbours G) s t) →
      G.Colorable 3 → Nat.card (G.Coloring (Fin 3)) = 6 ∧
        ∀ C C' : G.Coloring (Fin 3), ∃ σ : Equiv.Perm (Fin 3), ∀ v, C' v = σ (C v)) ∧
    (1 : MvPolynomial (Fin 4) ℚ) ∈ Ideal.span (colourEquations (⊤ : SimpleGraph (Fin 4))) ∧
    (1 : MvPolynomial (Fin 6) ℚ) ∈ Ideal.span (colourEquations wheel) := by
  refine ⟨fun _ _ _ x y z _ hy hz hxy hxz hyz => triangle_sum x y z hy hz hxy hxz hyz, ?_,
    (three_colours _).2 four_not_colorable, (three_colours _).2 wheel_not_colorable⟩
  intro _ _ _ G h1 h2 ⟨C0⟩
  exact ⟨(six_colourings G h1 h2 C0).2, fun C C' => (six_colourings G h1 h2 C).1 C'⟩

/-! ### Colouring without end -/

/-- `colouring-without-end` -/
theorem colouring_without_end {V : Type*} (G : SimpleGraph V) (k : ℕ) (_hk : 1 ≤ k)
    (h : ∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable k) : G.Colorable k :=
  SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom fun H hH => (h H hH).some

/-! ### One end -/

/-- `one-end` -/
theorem one_end {α : Type*} (step : α → α → Prop) (l : α → ℕ)
    (hl : ∀ P Q, step P Q → l Q < l P)
    (hc : ∀ P A B, step P A → step P B →
      ∃ C, Relation.ReflTransGen step A C ∧ Relation.ReflTransGen step B C) (P : α) :
    ∃! E, Relation.ReflTransGen step P E ∧ ∀ Q, ¬ step E Q := by
  have ex : ∀ P, ∃ E, Relation.ReflTransGen step P E ∧ ∀ Q, ¬ step E Q := by
    intro P
    induction hn : l P using Nat.strong_induction_on generalizing P with
    | _ n ih =>
      by_cases h : ∃ Q, step P Q
      · obtain ⟨Q, hQ⟩ := h
        obtain ⟨E, h1, h2⟩ := ih (l Q) (hn ▸ hl P Q hQ) Q rfl
        exact ⟨E, Relation.ReflTransGen.head hQ h1, h2⟩
      · exact ⟨P, .refl, fun Q hQ => h ⟨Q, hQ⟩⟩
  have uniq : ∀ P E F, Relation.ReflTransGen step P E → (∀ Q, ¬ step E Q) →
      Relation.ReflTransGen step P F → (∀ Q, ¬ step F Q) → E = F := by
    intro P
    induction hn : l P using Nat.strong_induction_on generalizing P with
    | _ n ih =>
      intro E F hE hE' hF hF'
      rcases Relation.ReflTransGen.cases_head hE with rfl | ⟨A, hA, hAE⟩
      · rcases Relation.ReflTransGen.cases_head hF with rfl | ⟨B, hB, -⟩
        · rfl
        · exact absurd hB (hE' B)
      rcases Relation.ReflTransGen.cases_head hF with rfl | ⟨B, hB, hBF⟩
      · exact absurd hA (hF' A)
      obtain ⟨C, hAC, hBC⟩ := hc P A B hA hB
      obtain ⟨G, hCG, hG⟩ := ex C
      have h1 : E = G := ih (l A) (hn ▸ hl P A hA) A rfl E G hAE hE' (hAC.trans hCG) hG
      have h2 : F = G := ih (l B) (hn ▸ hl P B hB) B rfl F G hBF hF' (hBC.trans hCG) hG
      rw [h1, h2]
  obtain ⟨E, h1, h2⟩ := ex P
  exact ⟨E, ⟨h1, h2⟩, fun F hF => uniq P F E hF.1 hF.2 h1 h2⟩

end Arche.Lessons.Claims.KI2
