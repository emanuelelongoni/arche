import Mathlib

/-!
Certificates for claims of the inquiry on the dual space (batch P3082B07).
-/

namespace Arche.Lessons.Claims.P3082B07

open Polynomial

/-- `hats`: if `M` is linear with `M (X ^ n) = n!`, then `M ((X - 1) ^ n)` is the number of
permutations of `n` things without a fixed point. -/
theorem hats (M : ℝ[X] →ₗ[ℝ] ℝ) (hM : ∀ n : ℕ, M (X ^ n) = (n.factorial : ℝ)) (n : ℕ) :
    M ((X - 1) ^ n) = (Fintype.card (derangements (Fin n)) : ℝ) := by
  rw [card_derangements_fin_eq_numDerangements]
  have h1 : M ((X - 1) ^ n) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (k.factorial : ℝ) := by
    rw [sub_eq_add_neg, add_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (X ^ k * (-1 : ℝ[X]) ^ (n - k) * (n.choose k : ℝ[X]))
        = ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) • X ^ k := by
      rw [smul_eq_C_mul]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [this, map_smul, hM, smul_eq_mul]
  have h2 : (numDerangements n : ℤ) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.factorial : ℤ) := by
    rw [numDerangements_sum, ← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have e1 : n + 1 - 1 - k = n - k := by omega
    have e2 : n - (n - k) = k := by omega
    rw [e1, e2, mul_assoc]
    congr 1
    have h3 := Nat.ascFactorial_eq_factorial_mul_choose (n - k) k
    rw [show n - k + k = n by omega] at h3
    rw [h3]
    push_cast
    ring
  rw [h1]
  have h13 := congrArg (fun z : ℤ => (z : ℝ)) h2
  push_cast at h13
  exact h13.symm

/-- `finite-looks`: finitely many functionals cannot tell an element of the second dual from a
vector. -/
theorem finite_looks {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Φ : Module.Dual K (Module.Dual K V)) {n : ℕ} (f : Fin n → Module.Dual K V) :
    ∃ v : V, ∀ i, f i v = Φ (f i) := by
  by_contra h
  set L : V →ₗ[K] (Fin n → K) := LinearMap.pi f with hL
  set u : Fin n → K := fun i => Φ (f i) with hu
  have hu' : u ∉ LinearMap.range L := by
    rintro ⟨v, hv⟩
    exact h ⟨v, fun i => congrFun hv i⟩
  obtain ⟨g, hg, hgr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  have hsum : ∀ y : Fin n → K, g y = ∑ i, y i * g (Pi.single i 1) := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp [map_sum]
  have hzero : ∑ i, g (Pi.single i 1) • f i = 0 := by
    ext v
    have : g (L v) = 0 := by
      have : g (L v) ∈ (LinearMap.range L).map g := ⟨L v, ⟨v, rfl⟩, rfl⟩
      rw [hgr] at this
      simpa using this
    rw [hsum] at this
    simpa [hL, mul_comm] using this
  apply hg
  rw [hsum]
  have := congrArg Φ hzero
  simpa [map_sum, hu, mul_comm] using this

/-- `adding-equations`: a linear system has no solution exactly if a linear combination of its
equations is `0 = 1`. -/
theorem adding_equations {K : Type*} [Field K] {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n)
    (A : Fin m → Fin n → K) (b : Fin m → K) :
    (¬ ∃ x : Fin n → K, ∀ i, ∑ j, A i j * x j = b i) ↔
      ∃ c : Fin m → K, (∀ j, ∑ i, c i * A i j = 0) ∧ ∑ i, c i * b i = 1 := by
  constructor
  · intro h
    set L : (Fin n → K) →ₗ[K] (Fin m → K) := Matrix.mulVecLin (Matrix.of A) with hL
    have hL' : ∀ x i, L x i = ∑ j, A i j * x j := fun x i => rfl
    have hb : b ∉ LinearMap.range L := by
      rintro ⟨x, hx⟩
      exact h ⟨x, fun i => by rw [← hL', hx]⟩
    obtain ⟨g, hg, hgr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
    have hsum : ∀ y : Fin m → K, g y = ∑ i, y i * g (Pi.single i 1) := by
      intro y
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [map_sum]
    refine ⟨fun i => (g b)⁻¹ * g (Pi.single i 1), fun j => ?_, ?_⟩
    · have : g (L (Pi.single j 1)) = 0 := by
        have : g (L (Pi.single j 1)) ∈ (LinearMap.range L).map g :=
          ⟨_, ⟨_, rfl⟩, rfl⟩
        rw [hgr] at this
        simpa using this
      rw [hsum] at this
      have e : ∀ i, L (Pi.single j 1) i = A i j := by
        intro i
        rw [hL']
        simp [Pi.single_apply]
      simp only [e] at this
      calc ∑ i, (g b)⁻¹ * g (Pi.single i 1) * A i j
          = (g b)⁻¹ * ∑ i, A i j * g (Pi.single i 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [this, mul_zero]
    · calc ∑ i, (g b)⁻¹ * g (Pi.single i 1) * b i
          = (g b)⁻¹ * ∑ i, b i * g (Pi.single i 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 1 := by rw [← hsum, inv_mul_cancel₀ hg]
  · rintro ⟨c, h0, h1⟩ ⟨x, hx⟩
    have : ∑ i, c i * b i = 0 := by
      calc ∑ i, c i * b i = ∑ i, ∑ j, c i * A i j * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hx i, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, (∑ i, c i * A i j) * x j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = 0 := by simp [h0]
    rw [this] at h1
    exact zero_ne_one h1

/-- `no-fair-average`: a translation invariant linear functional on real polynomials is `0`. -/
theorem no_fair_average (A : ℝ[X] →ₗ[ℝ] ℝ) (hA : ∀ p : ℝ[X], A (p.comp (X + 1)) = A p) :
    A = 0 := by
  have h : ∀ n : ℕ, A (X ^ n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have e := hA (X ^ (n + 1))
      rw [X_pow_comp, add_pow, map_sum] at e
      have e2 : ∀ k, A (X ^ k * 1 ^ (n + 1 - k) * ((n + 1).choose k : ℝ[X]))
          = ((n + 1).choose k : ℝ) * A (X ^ k) := by
        intro k
        have : (X ^ k * 1 ^ (n + 1 - k) * ((n + 1).choose k : ℝ[X]))
            = ((n + 1).choose k : ℝ) • X ^ k := by
          rw [smul_eq_C_mul, map_natCast]; ring
        rw [this, map_smul, smul_eq_mul]
      simp only [e2] at e
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
      have e3 : ∑ k ∈ Finset.range n, ((n + 1).choose k : ℝ) * A (X ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.1 hk), mul_zero]
      rw [e3, Nat.choose_self, Nat.choose_succ_self_right] at e
      push_cast at e
      have e4 : ((n : ℝ) + 1) * A (X ^ n) = 0 := by linarith
      have e5 : (n : ℝ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.1 e4).resolve_left e5
  refine LinearMap.ext fun p => ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]; simp
  | monomial n a =>
    rw [← smul_X_eq_monomial, map_smul, h]
    simp

/-! ### The prison -/

/-- A move of the clones. -/
def CloneMove (s t : Finset (ℕ × ℕ)) : Prop :=
  ∃ x y : ℕ, (x, y) ∈ s ∧ (x + 1, y) ∉ s ∧ (x, y + 1) ∉ s ∧
    t = insert (x + 1, y) (insert (x, y + 1) (s.erase (x, y)))

/-- `prison`: no finite sequence of moves empties the three cells of the prison. -/
theorem prison : ¬ ∃ t : Finset (ℕ × ℕ),
    Relation.ReflTransGen CloneMove {(0, 0), (1, 0), (0, 1)} t ∧
      (0, 0) ∉ t ∧ (1, 0) ∉ t ∧ (0, 1) ∉ t := by
  rintro ⟨t, ht, h0, h1, h2⟩
  set w : ℕ × ℕ → ℚ := fun c => (1/2) ^ c.1 * (1/2) ^ c.2 with hw
  have inv : ∑ c ∈ t, w c = 2 := by
    clear h0 h1 h2
    induction ht with
    | refl =>
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [hw]
    | @tail b c _ step ih =>
      obtain ⟨x, y, hmem, hr, hu, rfl⟩ := step
      have n1 : (x, y + 1) ∉ b.erase (x, y) := fun h => hu (Finset.mem_of_mem_erase h)
      have n2 : (x + 1, y) ∉ insert (x, y + 1) (b.erase (x, y)) := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · simp at h
        · exact hr (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert n2, Finset.sum_insert n1]
      have := Finset.sum_erase_add b w hmem
      have e : w (x + 1, y) + w (x, y + 1) = w (x, y) := by
        simp only [hw, pow_succ]; ring
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, t ⊆ Finset.range (N + 2) ×ˢ Finset.range (N + 2) := by
    refine ⟨t.sup fun c => c.1 + c.2, fun c hc => ?_⟩
    have := Finset.le_sup (f := fun c : ℕ × ℕ => c.1 + c.2) hc
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  set P : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)} with hP
  set S := Finset.range (N + 2) ×ˢ Finset.range (N + 2) with hS
  have hPS : P ⊆ S := by
    intro c hc
    simp only [hP, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [hS]
  have htS : t ⊆ S \ P := by
    intro c hc
    rw [Finset.mem_sdiff]
    refine ⟨hN hc, fun h => ?_⟩
    simp only [hP, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact h0 hc
    · exact h1 hc
    · exact h2 hc
  have hpos : ∀ c, 0 ≤ w c := fun c => by simp only [hw]; positivity
  have le1 : ∑ c ∈ t, w c ≤ ∑ c ∈ S \ P, w c :=
    Finset.sum_le_sum_of_subset_of_nonneg htS fun c _ _ => hpos c
  have e1 := Finset.sum_sdiff (f := w) hPS
  have eP : ∑ c ∈ P, w c = 2 := by
    rw [hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [hw]
  have eS : ∑ c ∈ S, w c = (∑ i ∈ Finset.range (N + 2), (1/2 : ℚ) ^ i) ^ 2 := by
    rw [hS, Finset.sum_product, pow_two, Finset.sum_mul_sum]
  have g : ∑ i ∈ Finset.range (N + 2), (1/2 : ℚ) ^ i = 2 - 2 * (1/2) ^ (N + 2) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have q0 : (0 : ℚ) < (1/2) ^ (N + 2) := by positivity
  have q1 : ((1 : ℚ)/2) ^ (N + 2) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have lt4 : ∑ c ∈ S, w c < 4 := by
    rw [eS, g]; nlinarith
  linarith

/-! ### The hole -/

/-- A bar of three cells, lying or standing. -/
def IsBar (b : Finset (ℕ × ℕ)) : Prop :=
  ∃ i j : ℕ, b = {(i, j), (i, j + 1), (i, j + 2)} ∨ b = {(i, j), (i + 1, j), (i + 2, j)}

/-- The board with eight rows and columns. -/
def board : Finset (ℕ × ℕ) := Finset.range 8 ×ˢ Finset.range 8

/-- `s` can be covered with bars without overlapping. -/
def Covered (s : Finset (ℕ × ℕ)) : Prop :=
  ∃ T : Finset (Finset (ℕ × ℕ)), (∀ b ∈ T, IsBar b) ∧
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint a b) ∧ T.biUnion id = s

def mkBar (p : ℕ × ℕ × Bool) : Finset (ℕ × ℕ) :=
  if p.2.2 then {(p.1, p.2.1), (p.1 + 1, p.2.1), (p.1 + 2, p.2.1)}
  else {(p.1, p.2.1), (p.1, p.2.1 + 1), (p.1, p.2.1 + 2)}

lemma isBar_mkBar (p : ℕ × ℕ × Bool) : IsBar (mkBar p) := by
  refine ⟨p.1, p.2.1, ?_⟩
  unfold mkBar
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma covered_of_list (l : List (ℕ × ℕ × Bool)) (s : Finset (ℕ × ℕ))
    (h1 : ∀ a ∈ (l.map mkBar).toFinset, ∀ b ∈ (l.map mkBar).toFinset, a ≠ b → Disjoint a b)
    (h2 : (l.map mkBar).toFinset.biUnion id = s) : Covered s := by
  refine ⟨_, fun b hb => ?_, h1, h2⟩
  rw [List.mem_toFinset, List.mem_map] at hb
  obtain ⟨p, _, rfl⟩ := hb
  exact isBar_mkBar p

def tiling : List (ℕ × ℕ × Bool) :=
  [(0,5,false), (1,5,false), (2,5,false), (3,5,false), (4,5,false), (5,5,false), (6,5,false),
   (7,5,false), (5,0,true), (5,1,true), (5,2,true), (5,3,true), (5,4,true), (0,0,false),
   (1,0,false), (0,3,true), (0,4,true), (3,2,false), (4,2,false), (2,0,true), (2,1,true)]

def mirrorCol (p : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (p.1, if p.2.2 then 7 - p.2.1 else 5 - p.2.1, p.2.2)

def mirrorRow (p : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (if p.2.2 then 5 - p.1 else 7 - p.1, p.2.1, p.2.2)

lemma card_bar (f : ℕ × ℕ → ℕ) (b : Finset (ℕ × ℕ)) (hb : IsBar b) (hs : b ⊆ board)
    (hf : (∀ x y, f (x, y) = x + y) ∨ (∀ x y, f (x, y) = x + (7 - y))) (k : ℕ) (hk : k < 3) :
    (b.filter fun c => f c % 3 = k).card = 1 := by
  obtain ⟨i, j, rfl | rfl⟩ := hb
  · have hj : j + 2 < 8 := by
      have := hs (show (i, j + 2) ∈ ({(i, j), (i, j + 1), (i, j + 2)} : Finset (ℕ × ℕ)) by simp)
      simp [board] at this
      omega
    rw [Finset.card_filter, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    rcases hf with hf | hf <;> simp only [hf] <;> split_ifs <;> omega
  · rw [Finset.card_filter, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    rcases hf with hf | hf <;> simp only [hf] <;> split_ifs <;> omega

lemma count_eq (s : Finset (ℕ × ℕ)) (hs : s ⊆ board) (hc : Covered s) (f : ℕ × ℕ → ℕ)
    (hf : (∀ x y, f (x, y) = x + y) ∨ (∀ x y, f (x, y) = x + (7 - y))) (k l : ℕ)
    (hk : k < 3) (hl : l < 3) :
    (s.filter fun c => f c % 3 = k).card = (s.filter fun c => f c % 3 = l).card := by
  obtain ⟨T, hbar, hdis, rfl⟩ := hc
  have key : ∀ k < 3, ((T.biUnion id).filter fun c => f c % 3 = k).card = T.card := by
    intro k hk
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun b hb => ?_
      exact card_bar f b (hbar b hb)
        (fun c hc => hs (Finset.mem_biUnion.2 ⟨b, hb, hc⟩)) hf k hk
    · intro a ha b hb hab
      exact Finset.disjoint_filter_filter (hdis a ha b hb hab)
  rw [key k hk, key l hl]

/-- `hole`: the board with one cell cut out can be covered with bars of three cells exactly if the
row and the column of the hole are `2` or `5`. -/
theorem hole (r c : ℕ) (hr : r ≤ 7) (hc : c ≤ 7) :
    Covered (board.erase (r, c)) ↔ (r = 2 ∨ r = 5) ∧ (c = 2 ∨ c = 5) := by
  constructor
  · intro h
    have hmem : (r, c) ∈ board := by simp [board]; omega
    have key : ∀ f : ℕ × ℕ → ℕ, (∀ x y, f (x, y) = x + y) ∨ (∀ x y, f (x, y) = x + (7 - y)) →
        (board.filter fun c => f c % 3 = 0).card = 21 →
        (board.filter fun c => f c % 3 = 1).card = 22 →
        (board.filter fun c => f c % 3 = 2).card = 21 → f (r, c) % 3 = 1 := by
      intro f hf n0 n1 n2
      have e : ∀ k, ((board.erase (r, c)).filter fun d => f d % 3 = k).card
          = (board.filter fun d => f d % 3 = k).card - (if f (r, c) % 3 = k then 1 else 0) := by
        intro k
        rw [Finset.filter_erase]
        split_ifs with h
        · exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hmem, h⟩)
        · rw [Finset.erase_eq_of_notMem (s := board.filter fun d => f d % 3 = k) (a := (r, c))
            (by simp [h])]
          simp
      have a := count_eq _ (Finset.erase_subset _ _) h f hf 0 1 (by omega) (by omega)
      have b := count_eq _ (Finset.erase_subset _ _) h f hf 2 1 (by omega) (by omega)
      rw [e, e, n0, n1] at a
      rw [e, e, n2, n1] at b
      split_ifs at a b <;> omega
    have k1 := key (fun d => d.1 + d.2) (Or.inl fun _ _ => rfl)
      (by decide) (by decide) (by decide)
    have k2 := key (fun d => d.1 + (7 - d.2)) (Or.inr fun _ _ => rfl)
      (by decide) (by decide) (by decide)
    simp only at k1 k2
    omega
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact covered_of_list tiling _ (by decide +kernel) (by decide +kernel)
    · exact covered_of_list (tiling.map mirrorCol) _ (by decide +kernel) (by decide +kernel)
    · exact covered_of_list (tiling.map mirrorRow) _ (by decide +kernel) (by decide +kernel)
    · exact covered_of_list ((tiling.map mirrorCol).map mirrorRow) _
        (by decide +kernel) (by decide +kernel)

/-! ### Numbers on a circle -/

/-- A move adds `1` to two neighbours on the circle. -/
def CircleMove {n : ℕ} [NeZero n] (a b : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, b = a + Pi.single i 1 + Pi.single (i + 1) 1

lemma reach_add {n : ℕ} [NeZero n] (a : Fin n → ℤ) (m : Fin n → ℕ) :
    Relation.ReflTransGen CircleMove a
      (a + ∑ i, m i • (Pi.single i 1 + Pi.single (i + 1) 1 : Fin n → ℤ)) := by
  have one : ∀ (i : Fin n) (k : ℕ) (b : Fin n → ℤ), Relation.ReflTransGen CircleMove b
      (b + k • (Pi.single i 1 + Pi.single (i + 1) 1 : Fin n → ℤ)) := by
    intro i k b
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ⟨i, ?_⟩
      rw [succ_nsmul]; abel
  have all : ∀ (s : Finset (Fin n)) (b : Fin n → ℤ), Relation.ReflTransGen CircleMove b
      (b + ∑ i ∈ s, m i • (Pi.single i 1 + Pi.single (i + 1) 1 : Fin n → ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro b; simpa using Relation.ReflTransGen.refl
    | insert i s hi ih =>
      intro b
      rw [Finset.sum_insert hi, ← add_assoc]
      exact (one i (m i) b).trans (ih _)
  exact all _ a

lemma reach_of_int {n : ℕ} [NeZero n] (a : Fin n → ℤ) (m : Fin n → ℤ) (c : ℤ)
    (h : ∀ i, a i + m i + m (i - 1) = c) :
    ∃ b, Relation.ReflTransGen CircleMove a b ∧ ∀ i j, b i = b j := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, 0 ≤ m i + N := by
    refine ⟨∑ i, (m i).natAbs, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  refine ⟨_, reach_add a (fun i => (m i + N).toNat), ?_⟩
  have key : ∀ j, (a + ∑ i, (m i + N).toNat • (Pi.single i 1 + Pi.single (i + 1) 1 : Fin n → ℤ)) j
      = c + 2 * N := by
    intro j
    have e : ∀ i : Fin n,
        ((m i + N).toNat • (Pi.single i 1 + Pi.single (i + 1) 1 : Fin n → ℤ)) j
        = (if j = i then m i + N else 0) + (if j - 1 = i then m i + N else 0) := by
      intro i
      have hi : (j = i + 1) ↔ (j - 1 = i) := by
        rw [sub_eq_iff_eq_add]
      rw [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, Int.toNat_of_nonneg (hN i)]
      simp only [Pi.single_apply, hi]
      split_ifs <;> ring
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have := h j
    omega
  intro i j
  rw [key, key]

lemma alt_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i = if Even n then 0 else 1 := neg_one_geom_sum

lemma solve {n : ℕ} [NeZero n] (a : Fin n → ℤ) (c : ℤ)
    (h : ∀ A : ℕ → ℤ, (∀ i : Fin n, A i.val = a i) →
      (-1 : ℤ) ^ (n - 1) * ∑ i ∈ Finset.range (n - 1), (-1) ^ (i + 1) * (c - A (i + 1))
        = c - A 0) :
    ∃ m : Fin n → ℤ, ∀ i, a i + m i + m (i - 1) = c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  set A : ℕ → ℤ := fun j => if hj : j < k + 1 then a ⟨j, hj⟩ else 0 with hA
  have hAa : ∀ i : Fin (k + 1), A i.val = a i := by
    intro i; simp only [hA, dite_eq_left i.isLt, Fin.eta]
  set M : ℕ → ℤ := fun j =>
    (-1) ^ j * ∑ i ∈ Finset.range j, (-1) ^ (i + 1) * (c - A (i + 1)) with hM
  have step : ∀ j, M (j + 1) + M j = c - A (j + 1) := by
    intro j
    have sq : ((-1 : ℤ) ^ j) * ((-1) ^ j) = 1 := by
      rw [← mul_pow]; simp
    simp only [hM, Finset.sum_range_succ, pow_succ]
    linear_combination (c - A (j + 1)) * sq
  refine ⟨fun i => M i.val, fun i => ?_⟩
  rw [← hAa i]
  cases i using Fin.cases with
  | zero =>
    have e : ((0 : Fin (k + 1)) - 1).val = k := by
      rw [zero_sub, Fin.coe_neg_one]
    have m0 : M 0 = 0 := by simp [hM]
    have := h A hAa
    simp only [Nat.add_sub_cancel] at this
    simp only [Fin.val_zero, e, m0]
    have mk : M k = c - A 0 := this
    omega
  | succ j =>
    have e : (j.succ - 1 : Fin (k + 1)).val = j.val := by
      rw [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero j)]
      simp
    simp only [e, Fin.val_succ]
    have := step j.val
    omega

/-- `numbers-on-a-circle`: for odd `n` all numbers can always be made equal; for even `n` exactly if
the alternating sum vanishes. -/
theorem numbers_on_a_circle (n : ℕ) [NeZero n] (_hn : 3 ≤ n) (a : Fin n → ℤ) :
    (Odd n → ∃ b, Relation.ReflTransGen CircleMove a b ∧ ∀ i j, b i = b j) ∧
    (Even n → ((∃ b, Relation.ReflTransGen CircleMove a b ∧ ∀ i j, b i = b j) ↔
      ∑ i : Fin n, (-1 : ℤ) ^ i.val * a i = 0)) := by
  have split : ∀ A : ℕ → ℤ, (∀ i : Fin n, A i.val = a i) →
      ∑ i : Fin n, (-1 : ℤ) ^ i.val * a i
        = A 0 + ∑ i ∈ Finset.range (n - 1), (-1) ^ (i + 1) * A (i + 1) := by
    intro A hA
    simp only [← hA]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i * A i)]
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    subst hk
    rw [Finset.sum_range_succ', Nat.add_sub_cancel]
    simp [add_comm]
  have sgn : ∑ i ∈ Finset.range (n - 1), (-1 : ℤ) ^ (i + 1) = (if Even n then 0 else 1) - 1 := by
    rw [← alt_sum]
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    subst hk
    rw [Finset.sum_range_succ' (fun i => (-1 : ℤ) ^ i), Nat.add_sub_cancel]
    simp
  have expand : ∀ (c : ℤ) (A : ℕ → ℤ),
      ∑ i ∈ Finset.range (n - 1), (-1 : ℤ) ^ (i + 1) * (c - A (i + 1))
        = c * ((if Even n then 0 else 1) - 1)
          - ∑ i ∈ Finset.range (n - 1), (-1) ^ (i + 1) * A (i + 1) := by
    intro c A
    rw [← sgn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hodd
    have hne : ¬ Even n := Nat.not_even_iff_odd.2 hodd
    have hev : Even (n - 1) := by
      obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    set A : ℕ → ℤ := fun j => if hj : j < n then a ⟨j, hj⟩ else 0 with hA
    have hAa : ∀ i : Fin n, A i.val = a i := by
      intro i; simp only [hA, dite_eq_left i.isLt, Fin.eta]
    set c : ℤ := A 0 - ∑ i ∈ Finset.range (n - 1), (-1) ^ (i + 1) * A (i + 1) with hc
    obtain ⟨m, hm⟩ := solve a c (by
      intro B hB
      have hS : B 0 = A 0 ∧ ∑ i ∈ Finset.range (n - 1), (-1 : ℤ) ^ (i + 1) * B (i + 1)
          = ∑ i ∈ Finset.range (n - 1), (-1 : ℤ) ^ (i + 1) * A (i + 1) := by
        have same : ∀ j < n, B j = A j := fun j hj => by
          rw [hB ⟨j, hj⟩, hAa ⟨j, hj⟩]
        refine ⟨same 0 (by omega), Finset.sum_congr rfl fun i hi => ?_⟩
        rw [Finset.mem_range] at hi
        rw [same (i + 1) (by omega)]
      rw [expand, ite_eq_right hne, hev.neg_one_pow, hS.1, hS.2, hc]
      ring)
    exact reach_of_int a m c hm
  · intro heven
    have hod : Odd (n - 1) := by
      obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
    have inv : ∀ b, Relation.ReflTransGen CircleMove a b →
        ∑ i : Fin n, (-1 : ℤ) ^ i.val * b i = ∑ i : Fin n, (-1 : ℤ) ^ i.val * a i := by
      intro b hb
      induction hb with
      | refl => rfl
      | @tail b d _ step ih =>
        obtain ⟨j, rfl⟩ := step
        rw [← ih]
        have s1 : ∀ j : Fin n, ∑ i : Fin n, (-1 : ℤ) ^ i.val * (Pi.single j 1 : Fin n → ℤ) i
            = (-1) ^ j.val := by
          intro j
          simp [Pi.single_apply]
        have s2 : (-1 : ℤ) ^ (j + 1).val = - (-1) ^ j.val := by
          have h2 : (2 : ℕ) ∣ n := even_iff_two_dvd.1 heven
          have e : (j + 1).val % 2 = (j.val + 1) % 2 := by
            rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_mod_of_dvd _ h2]
          rw [neg_one_pow_eq_pow_mod_two, e, ← neg_one_pow_eq_pow_mod_two, pow_succ]
          ring
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, s1, s2]
        ring
    constructor
    · rintro ⟨b, hb, heq⟩
      rw [← inv b hb]
      have : ∀ i : Fin n, b i = b 0 := fun i => heq i 0
      simp only [this]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), alt_sum,
        ite_eq_left heven, zero_mul]
    · intro h0
      obtain ⟨m, hm⟩ := solve a 0 (by
        intro B hB
        have hs := split B hB
        rw [h0] at hs
        rw [expand, ite_eq_left heven, hod.neg_one_pow]
        linarith)
      exact reach_of_int a m 0 hm

/-! ### Whole measurements of endless lists -/

lemma map_single (f : (ℕ → ℤ) →+ ℤ) (i : ℕ) (z : ℤ) :
    f (Pi.single i z) = z * f (Pi.single i 1) := by
  have : (Pi.single i z : ℕ → ℤ) = z • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_zsmul, smul_eq_mul]

lemma eq_zero_of_forall_pow_dvd (q : ℕ) (hq : 1 < q) (z : ℤ) (h : ∀ n : ℕ, (q : ℤ) ^ n ∣ z) :
    z = 0 := by
  by_contra hz
  have h1 := Int.natAbs_dvd_natAbs.2 (h z.natAbs)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hz) h1
  have h3 := Nat.lt_pow_self (n := z.natAbs) hq
  omega

lemma vanish_pow (f : (ℕ → ℤ) →+ ℤ) (hf : ∀ i, f (Pi.single i 1) = 0) (q : ℕ) (hq : 1 < q)
    (a : ℕ → ℤ) : f (fun i => (q : ℤ) ^ i * a i) = 0 := by
  apply eq_zero_of_forall_pow_dvd q hq
  intro n
  have dec : (fun i => (q : ℤ) ^ i * a i)
      = (∑ j ∈ Finset.range n, Pi.single j ((q : ℤ) ^ j * a j))
        + (q : ℤ) ^ n • (fun i => if i < n then 0 else (q : ℤ) ^ (i - n) * a i) := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_pi_single, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mem_range]
    split_ifs with h
    · simp
    · rw [zero_add, ← mul_assoc, ← pow_add]
      congr 2
      rw [show n + (i - n) = i by omega]
  rw [dec, map_add, map_sum, map_zsmul, smul_eq_mul]
  have : ∑ j ∈ Finset.range n, f (Pi.single j ((q : ℤ) ^ j * a j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [map_single, hf, mul_zero]
  rw [this, zero_add]
  exact dvd_mul_right _ _

lemma eq_zero_of_single (f : (ℕ → ℤ) →+ ℤ) (hf : ∀ i, f (Pi.single i 1) = 0) (a : ℕ → ℤ) :
    f a = 0 := by
  have bez : ∀ i : ℕ, ∃ u v : ℤ, a i = (2 : ℤ) ^ i * u + 3 ^ i * v := by
    intro i
    have h : IsCoprime ((2 : ℤ) ^ i) (3 ^ i) :=
      IsCoprime.pow ⟨-1, 1, by norm_num⟩
    obtain ⟨s, t, hst⟩ := h
    exact ⟨s * a i, t * a i, by linear_combination -(a i) * hst⟩
  choose u v huv using bez
  have : a = (fun i => ((2 : ℕ) : ℤ) ^ i * u i) + (fun i => ((3 : ℕ) : ℤ) ^ i * v i) := by
    funext i
    simpa using huv i
  rw [this, map_add, vanish_pow f hf 2 (by norm_num), vanish_pow f hf 3 (by norm_num), add_zero]

lemma finitely_many (f : (ℕ → ℤ) →+ ℤ) : {i : ℕ | f (Pi.single i 1) ≠ 0}.Finite := by
  classical
  by_contra hinf
  set P : ℕ → Prop := fun i => f (Pi.single i 1) ≠ 0 with hP
  have hinf' : (Set.ofPred P).Infinite := hinf
  set p : ℕ → ℕ := Nat.nth P with hp
  have pinj : Function.Injective p := (Nat.nth_strictMono hinf').injective
  have pne : ∀ k, f (Pi.single (p k) 1) ≠ 0 := fun k => Nat.nth_mem_of_infinite hinf' k
  set n : ℕ → ℕ := fun k =>
    Nat.rec 0 (fun j nj => nj + (f (Pi.single (p j) 1)).natAbs + 1) k with hn
  have nsucc : ∀ j, n (j + 1) = n j + (f (Pi.single (p j) 1)).natAbs + 1 := fun j => rfl
  have nmono : Monotone n := monotone_nat_of_le_succ fun j => by rw [nsucc]; omega
  let x : Set ℕ → ℕ → ℤ := fun S =>
    Function.extend p (fun k => if k ∈ S then 2 ^ n k else 0) 0
  obtain ⟨S, T, hST, hne⟩ : ∃ S T : Set ℕ, f (x S) = f (x T) ∧ S ≠ T := by
    have := Function.cantor_injective (fun S : Set ℕ => Encodable.encode (f (x S)))
    rw [Function.not_injective_iff] at this
    obtain ⟨S, T, h, hne⟩ := this
    exact ⟨S, T, Encodable.encode_injective h, hne⟩
  have hex : ∃ k, ¬ (k ∈ S ↔ k ∈ T) := by
    by_contra h
    push Not at h
    exact hne (Set.ext h)
  set j := Nat.find hex with hj
  have hjd : ¬ (j ∈ S ↔ j ∈ T) := Nat.find_spec hex
  have hjlt : ∀ k < j, (k ∈ S ↔ k ∈ T) := fun k hk => by
    have := Nat.find_min hex hk
    exact not_not.1 this
  set e : ℕ → ℤ := fun k => (if k ∈ S then 1 else 0) - (if k ∈ T then 1 else 0) with he
  have ej : e j = 1 ∨ e j = -1 := by
    simp only [he]
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;> simp_all
  have elt : ∀ k < j, e k = 0 := fun k hk => by
    simp only [he, hjlt k hk, sub_self]
  set d' : ℕ → ℤ :=
    Function.extend p (fun k => if j < k then e k * 2 ^ (n k - n (j + 1)) else 0) 0 with hd'
  have dec : x S - x T = Pi.single (p j) (e j * 2 ^ n j) + (2 : ℤ) ^ n (j + 1) • d' := by
    funext i
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : ∃ k, p k = i
    · obtain ⟨k, rfl⟩ := hi
      simp only [x, hd', pinj.extend_apply]
      have lhs : ((if k ∈ S then (2 : ℤ) ^ n k else 0) - (if k ∈ T then 2 ^ n k else 0))
          = e k * 2 ^ n k := by
        simp only [he]; split_ifs <;> ring
      rw [lhs]
      rcases lt_trichotomy k j with h | h | h
      · rw [elt k h, Pi.single_eq_of_ne (pinj.ne h.ne), ite_eq_right (by omega)]
        ring
      · rw [h, Pi.single_eq_same, ite_eq_right (lt_irrefl _)]
        ring
      · rw [Pi.single_eq_of_ne (pinj.ne h.ne'), ite_eq_left h, zero_add]
        have : n (j + 1) ≤ n k := nmono h
        rw [mul_left_comm, ← pow_add, show n (j + 1) + (n k - n (j + 1)) = n k by omega]
    · have h0 : i ≠ p j := fun h => hi ⟨j, h.symm⟩
      simp only [x, hd']
      rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
        Function.extend_apply' _ _ _ hi, Pi.single_eq_of_ne h0]
      simp
  have eq0 : e j * 2 ^ n j * f (Pi.single (p j) 1) + 2 ^ n (j + 1) * f d' = 0 := by
    have := congrArg f dec
    rw [map_sub, hST, sub_self, map_add, map_zsmul, smul_eq_mul, map_single] at this
    exact this.symm
  set z := f (Pi.single (p j) 1) with hz
  set m := z.natAbs + 1 with hm
  have nj : n (j + 1) = n j + m := by rw [nsucc]; omega
  rw [nj, pow_add] at eq0
  have eq1 : e j * z + 2 ^ m * f d' = 0 := by
    have h2 : (2 : ℤ) ^ n j ≠ 0 := pow_ne_zero _ (by norm_num)
    have : (2 : ℤ) ^ n j * (e j * z + 2 ^ m * f d') = 0 := by
      linear_combination eq0
    exact (mul_eq_zero.1 this).resolve_left h2
  have dvd : (2 : ℤ) ^ m ∣ z := by
    rcases ej with h | h
    · rw [h] at eq1
      exact ⟨-(f d'), by linear_combination eq1⟩
    · rw [h] at eq1
      exact ⟨f d', by linear_combination -eq1⟩
  have h1 := Int.natAbs_dvd_natAbs.2 dvd
  rw [Int.natAbs_pow] at h1
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (pne j)) h1
  have h3 : m < 2 ^ m := Nat.lt_two_pow_self
  change 2 ^ m ≤ z.natAbs at h2
  omega

/-- `endless-whole-lists` (Specker): every homomorphism from the group of all integer sequences to
the integers reads only finitely many places. -/
theorem endless_whole_lists (f : (ℕ → ℤ) →+ ℤ) :
    ∃ (n : ℕ) (c : ℕ → ℤ), ∀ a : ℕ → ℤ, f a = ∑ i ∈ Finset.range (n + 1), c i * a i := by
  obtain ⟨n, hn⟩ := (finitely_many f).bddAbove
  refine ⟨n, fun i => f (Pi.single i 1), fun a => ?_⟩
  set g : (ℕ → ℤ) →+ ℤ := f - ∑ i ∈ Finset.range (n + 1),
    (f (Pi.single i 1)) • Pi.evalAddMonoidHom (fun _ : ℕ => ℤ) i with hg
  have gapp : ∀ b : ℕ → ℤ, g b = f b - ∑ i ∈ Finset.range (n + 1), f (Pi.single i 1) * b i := by
    intro b
    simp [hg, AddMonoidHom.finsetSum_apply]
  have g0 : ∀ j, g (Pi.single j 1) = 0 := by
    intro j
    rw [gapp]
    have : ∑ i ∈ Finset.range (n + 1), f (Pi.single i 1) * (Pi.single j 1 : ℕ → ℤ) i
        = if j ∈ Finset.range (n + 1) then f (Pi.single j 1) else 0 := by
      simp [Pi.single_apply]
    rw [this]
    split_ifs with h
    · rw [sub_self]
    · rw [sub_zero]
      by_contra hne
      have := hn hne
      rw [Finset.mem_range] at h
      omega
  have := eq_zero_of_single g g0 a
  rw [gapp] at this
  simp only
  omega

/-! ### The ring of thermometers -/

open Complex in
noncomputable def E (k : ℤ) : ℝ → ℂ := fun t => Complex.exp (k * t * Complex.I)

noncomputable def Trig (d : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (E '' {k : ℤ | k.natAbs ≤ d})

lemma E_mem {k : ℤ} {d : ℕ} (h : k.natAbs ≤ d) : E k ∈ Trig d :=
  Submodule.subset_span ⟨k, h, rfl⟩

lemma Trig_mono {d e : ℕ} (h : d ≤ e) : Trig d ≤ Trig e :=
  Submodule.span_mono (Set.image_mono fun _ hk => le_trans hk h)

lemma Trig_mul {d e : ℕ} {f g : ℝ → ℂ} (hf : f ∈ Trig d) (hg : g ∈ Trig e) :
    f * g ∈ Trig (d + e) := by
  have := Submodule.mul_mem_mul hf hg
  rw [Trig, Trig, Submodule.span_mul_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  have : E k * E l = E (k + l) := by
    funext t
    simp only [E, Pi.mul_apply, ← Complex.exp_add]
    congr 1
    push_cast; ring
  show E k * E l ∈ Trig (d + e)
  rw [this]
  refine E_mem ?_
  have hk' : k.natAbs ≤ d := hk
  have hl' : l.natAbs ≤ e := hl
  omega

lemma Trig_one : (1 : ℝ → ℂ) ∈ Trig 0 := by
  have : E 0 = 1 := by funext t; simp [E]
  rw [← this]; exact E_mem (by simp)

lemma Trig_pow {f : ℝ → ℂ} (hf : f ∈ Trig 1) (m : ℕ) : f ^ m ∈ Trig m := by
  induction m with
  | zero => simpa using Trig_one
  | succ m ih => rw [pow_succ]; exact Trig_mul ih hf

lemma average_E (n : ℕ) (k : ℤ) (hk : k.natAbs < n) (α : ℝ) :
    (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, E k (α + 2 * Real.pi * j / n)
      = (1 / (2 * Real.pi : ℂ)) * ∫ t in (0 : ℝ)..(2 * Real.pi), E k t := by
  have hn : n ≠ 0 := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases h0 : k = 0
  · subst h0
    have : E 0 = fun _ => 1 := by funext t; simp [E]
    simp only [this]
    rw [Finset.sum_const, Finset.card_range, intervalIntegral.integral_const]
    simp only [sub_zero, nsmul_eq_mul, mul_one, Complex.real_smul]
    push_cast
    field_simp
  · have int : ∫ t in (0 : ℝ)..(2 * Real.pi), E k t = 0 := by
      have hc : (k : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast h0) Complex.I_ne_zero
      have : E k = fun t : ℝ => Complex.exp ((k * Complex.I) * t) := by
        funext t; simp only [E]; congr 1; ring
      rw [this, integral_exp_mul_complex hc]
      have h1 : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)
            = k * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this]; exact Complex.exp_int_mul_two_pi_mul_I k
      rw [h1]; simp
    have prim := Complex.isPrimitiveRoot_exp n hn
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
    have hω : ζ ^ k ≠ 1 := by
      intro h
      rw [prim.zpow_eq_one_iff_dvd] at h
      have h2 := Int.natAbs_dvd_natAbs.2 h
      rw [Int.natAbs_natCast] at h2
      have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) h2
      omega
    have hωn : (ζ ^ k) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, prim.pow_eq_one,
        one_zpow]
    have term : ∀ j : ℕ, E k (α + 2 * Real.pi * j / n) = E k α * (ζ ^ k) ^ j := by
      intro j
      rw [hζ, ← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul]
      simp only [E, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [int, mul_zero]
    simp only [term, ← Finset.mul_sum]
    rw [geom_sum_eq hω, hωn]
    simp

lemma average_Trig (n d : ℕ) (hd : d < n) (α : ℝ) (f : ℝ → ℂ) (hf : f ∈ Trig d) :
    Continuous f ∧ (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, f (α + 2 * Real.pi * j / n)
      = (1 / (2 * Real.pi : ℂ)) * ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨by unfold E; fun_prop, average_E n k (lt_of_le_of_lt hk hd) α⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.1.add hy.1, ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [intervalIntegral.integral_add (hx.1.intervalIntegrable _ _)
      (hy.1.intervalIntegrable _ _), mul_add, mul_add, hx.2, hy.2]
  | smul c x _ hx =>
    refine ⟨hx.1.const_smul c, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum, mul_left_comm, hx.2,
      mul_left_comm]

/-- `ring-of-thermometers`: for a real polynomial in two variables of degree less than `n ≥ 3`, the
average over the corners of a regular `n`-gon is the average over its circumscribed circle. -/
theorem ring_of_thermometers (n : ℕ) (_hn : 3 ≤ n) (g : MvPolynomial (Fin 2) ℝ)
    (hg : g.totalDegree < n) (a b R α : ℝ) :
    let P : ℝ → ℝ := fun t => MvPolynomial.eval ![a + R * Real.cos t, b + R * Real.sin t] g;
    (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, P (α + 2 * Real.pi * j / n)
      = (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), P t := by
  intro P
  set X : ℝ → ℂ := fun t => ((a + R * Real.cos t : ℝ) : ℂ) with hX
  set Y : ℝ → ℂ := fun t => ((b + R * Real.sin t : ℝ) : ℂ) with hY
  have h1 : (1 : ℝ → ℂ) ∈ Trig 1 := Trig_mono (Nat.zero_le 1) Trig_one
  have p1 : E 1 ∈ Trig 1 := E_mem (by simp)
  have m1 : E (-1) ∈ Trig 1 := E_mem (by simp)
  have hXm : X ∈ Trig 1 := by
    have : X = (a : ℂ) • (1 : ℝ → ℂ) + ((R : ℂ) / 2) • (E 1 + E (-1)) := by
      funext t
      simp only [hX, E, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      push_cast
      rw [Complex.cos]
      simp only [one_mul, neg_mul]
      ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ (add_mem p1 m1))
  have hYm : Y ∈ Trig 1 := by
    have : Y = (b : ℂ) • (1 : ℝ → ℂ) + ((R : ℂ) * Complex.I / 2) • (E (-1) - E 1) := by
      funext t
      simp only [hY, E, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      push_cast
      rw [Complex.sin]
      simp only [one_mul, neg_mul]
      ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ (sub_mem m1 p1))
  have hPm : (fun t => (P t : ℂ)) ∈ Trig g.totalDegree := by
    have : (fun t => (P t : ℂ))
        = ∑ d ∈ g.support, ((g.coeff d : ℝ) : ℂ) • (X ^ (d 0) * Y ^ (d 1)) := by
      funext t
      simp only [P, MvPolynomial.eval_eq', Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
        Pi.pow_apply, smul_eq_mul, Fin.prod_univ_two, hX, hY, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      push_cast
      rfl
    rw [this]
    refine sum_mem fun d hd => Submodule.smul_mem _ _ ?_
    refine Trig_mono ?_ (Trig_mul (Trig_pow hXm (d 0)) (Trig_pow hYm (d 1)))
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have key := (average_Trig n _ hg α _ hPm).2
  rw [intervalIntegral.integral_ofReal] at key
  apply Complex.ofReal_injective
  push_cast
  exact key

end Arche.Lessons.Claims.P3082B07
