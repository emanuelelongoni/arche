import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Arche.Lessons.Symbolic.MorseHedlund

namespace Arche.Lessons.Symbolic.Sturmian

open Arche.Lessons.Symbolic.Words Set

/-- The sequence `x_n = ⌊(n+1)α + β⌋ - ⌊nα + β⌋`. -/
noncomputable def rot (α β : ℝ) (n : ℕ) : ℤ := ⌊(n + 1) * α + β⌋ - ⌊n * α + β⌋

variable {α β : ℝ}

/-- Step 1, for `n = 1`: the letters are `0` and `1`. -/
lemma rot_mem (h0 : 0 < α) (h1 : α < 1) (n : ℕ) : rot α β n = 0 ∨ rot α β n = 1 := by
  have a := Int.floor_le ((n + 1) * α + β)
  have b := Int.lt_floor_add_one ((n + 1) * α + β)
  have c := Int.floor_le (n * α + β)
  have d := Int.lt_floor_add_one (n * α + β)
  have lo : -1 < rot α β n := by
    have : (-1 : ℝ) < (rot α β n : ℝ) := by rw [rot]; push_cast; linarith
    exact_mod_cast this
  have hi : rot α β n < 2 := by
    have : (rot α β n : ℝ) < 2 := by rw [rot]; push_cast; linarith
    exact_mod_cast this
  omega

/-- Step 1: `s(k,n) = ⌊(k+n)α + β⌋ - ⌊kα + β⌋`. -/
lemma count_ones (h0 : 0 < α) (h1 : α < 1) (k n : ℕ) :
    ((word (rot α β) k n).count 1 : ℤ) = ⌊((k + n : ℕ) : ℝ) * α + β⌋ - ⌊(k : ℝ) * α + β⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((List.count 1 [rot α β (k + n)] : ℕ) : ℤ) = rot α β (k + n) := by
      rcases rot_mem (β := β) h0 h1 (k + n) with h | h <;> rw [h] <;> simp
    rw [word_succ, List.count_append, Nat.cast_add, ih, Nat.cast_id, e, rot, ← add_assoc k n 1]
    push_cast
    ring

/-- Step 1: `|s(k,n) - nα| < 1`, by the difference of two integer parts. -/
lemma count_near (h0 : 0 < α) (h1 : α < 1) (k n : ℕ) :
    |((word (rot α β) k n).count 1 : ℝ) - n * α| < 1 := by
  have e : ((word (rot α β) k n).count 1 : ℝ) =
      ⌊((k + n : ℕ) : ℝ) * α + β⌋ - ⌊(k : ℝ) * α + β⌋ := by
    exact_mod_cast count_ones h0 h1 k n
  have a := Int.floor_le (((k + n : ℕ) : ℝ) * α + β)
  have b := Int.lt_floor_add_one (((k + n : ℕ) : ℝ) * α + β)
  have c := Int.floor_le ((k : ℝ) * α + β)
  have d := Int.lt_floor_add_one ((k : ℝ) * α + β)
  have f : ((k + n : ℕ) : ℝ) * α = k * α + n * α := by push_cast; ring
  rw [e, abs_lt]
  constructor <;> linarith

/-- The word `w(θ)` of Step 2. -/
noncomputable def w (α : ℝ) (n : ℕ) (θ : ℝ) : List ℤ := word (rot α θ) 0 n

/-- The point `c_i = 1 - {iα}`. -/
noncomputable def c (α : ℝ) (i : ℕ) : ℝ := 1 - Int.fract (i * α)

/-- Step 2: `⌊iα + θ⌋` jumps at `c_i`. -/
lemma floor_jump {θ : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) (i : ℕ) :
    ⌊i * α + θ⌋ = ⌊i * α⌋ + if c α i ≤ θ then 1 else 0 := by
  have a := Int.fract_nonneg (i * α)
  have b := Int.fract_lt_one (i * α)
  have e := Int.floor_add_fract (i * α)
  have h0 := h.1
  have h1 := h.2
  rw [Int.floor_eq_iff, c]
  split_ifs with hc <;> push_cast <;> constructor <;> linarith

/-- Step 2: the word determines the integer parts and is determined by them. So it depends on the
points `c_1, …, c_n` that lie on the left of `θ`. -/
lemma w_eq_iff {θ θ' : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) (h' : θ' ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    w α n θ = w α n θ' ↔ ∀ i ∈ Finset.Icc 1 n, (c α i ≤ θ ↔ c α i ≤ θ') := by
  have floors : w α n θ = w α n θ' ↔ ∀ i ≤ n, ⌊i * α + θ⌋ = ⌊i * α + θ'⌋ := by
    rw [w, w, word_eq_iff]
    simp only [Nat.cast_id, zero_add, rot]
    constructor
    · intro e i
      induction i with
      | zero =>
        intro _
        simp [Int.floor_eq_zero_iff.mpr h, Int.floor_eq_zero_iff.mpr h']
      | succ i ih =>
        intro hi
        have := e i (by omega)
        have := ih (by omega)
        push_cast
        omega
    · intro e i hi
      have a := e i hi.le
      have b := e (i + 1) hi
      push_cast at b
      rw [a, b]
  rw [floors]
  constructor
  · intro e i hi
    have := e i (Finset.mem_Icc.mp hi).2
    rw [floor_jump h, floor_jump h'] at this
    by_cases p : c α i ≤ θ <;> by_cases q : c α i ≤ θ' <;> simp [p, q] at this ⊢
  · intro e i hi
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · simp [Int.floor_eq_zero_iff.mpr h, Int.floor_eq_zero_iff.mpr h']
    · rw [floor_jump h, floor_jump h']
      simp only [e i (Finset.mem_Icc.mpr ⟨pos, hi⟩)]

lemma c_mem (irr : Irrational α) {i : ℕ} (hi : 1 ≤ i) : c α i ∈ Ioo (0 : ℝ) 1 := by
  have ne : Int.fract (i * α) ≠ 0 := by
    intro e
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp e
    exact (irr.natCast_mul (m := i) (by omega)).ne_int z hz.symm
  have pos := (Int.fract_nonneg (i * α)).lt_of_ne' ne
  have := Int.fract_lt_one (i * α)
  rw [c]
  constructor <;> linarith

lemma c_injective (irr : Irrational α) : Function.Injective (c α) := by
  intro i j e
  by_contra ne
  have e' : Int.fract (i * α) = Int.fract (j * α) := by unfold c at e; linarith
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp e'
  have nz : (i : ℤ) - j ≠ 0 := by omega
  exact (irr.intCast_mul nz).ne_int z (by rw [← hz]; push_cast; ring)

/-- Step 2: `0` and the points `c_1, …, c_n` are `n + 1` left ends `d` of intervals `[d, d')` with
`d < d'` that fill `[0,1)`. On each one `w` is constant, and different intervals have different
words. -/
lemma intervals (irr : Irrational α) (n : ℕ) :
    ∃ D : Finset ℝ, D.card = n + 1 ∧ (∀ d ∈ D, d ∈ Ico (0 : ℝ) 1) ∧ InjOn (w α n) D ∧
      (∀ θ ∈ Ico (0 : ℝ) 1, ∃ d ∈ D, w α n θ = w α n d) ∧
      ∀ d ∈ D, ∃ d' ≤ 1, d < d' ∧
        ∀ θ ∈ Ico (0 : ℝ) 1, w α n θ = w α n d ↔ θ ∈ Ico d d' := by
  classical
  let C := (Finset.Icc 1 n).image (c α)
  have memC {t : ℝ} (ht : t ∈ C) : t ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact c_mem irr (Finset.mem_Icc.mp hi).1
  have memD {d : ℝ} (hd : d ∈ insert 0 C) : d ∈ Ico (0 : ℝ) 1 := by
    rcases Finset.mem_insert.mp hd with rfl | hd
    · simp
    · exact Ioo_subset_Ico_self (memC hd)
  -- the word depends on the members of `C` on the left
  have key {θ θ' : ℝ} (h : θ ∈ Ico (0 : ℝ) 1) (h' : θ' ∈ Ico (0 : ℝ) 1) :
      w α n θ = w α n θ' ↔ ∀ t ∈ C, (t ≤ θ ↔ t ≤ θ') := by
    rw [w_eq_iff h h']
    simp only [C, Finset.forall_mem_image]
  -- for two different left ends the larger one lies between them
  have between {d e : ℝ} (hd : d ∈ insert 0 C) (he : e ∈ insert 0 C) (lt : d < e) :
      w α n d ≠ w α n e := by
    intro h
    have eC : e ∈ C := by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact absurd (memD hd).1 (not_le.mpr lt)
      · exact he
    exact not_le.mpr lt (((key (memD hd) (memD he)).mp h e eC).mpr le_rfl)
  refine ⟨insert 0 C, ?_, fun d hd => memD hd, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (memC h).1),
      Finset.card_image_of_injective _ (c_injective irr), Nat.card_Icc]
    omega
  · intro d hd e he h
    rcases lt_trichotomy d e with lt | eq | gt
    · exact absurd h (between hd he lt)
    · exact eq
    · exact absurd h.symm (between he hd gt)
  · intro θ hθ
    let L := (insert 0 C).filter (· ≤ θ)
    have ne : L.Nonempty := ⟨0, by simp [L, hθ.1]⟩
    obtain ⟨hd, le⟩ := Finset.mem_filter.mp (L.max'_mem ne)
    refine ⟨L.max' ne, hd, (key hθ (memD hd)).mpr fun t ht => ⟨fun h => ?_, fun h => h.trans le⟩⟩
    exact L.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ht, h⟩)
  · intro d hd
    let R := (insert 1 C).filter (d < ·)
    have one : (1 : ℝ) ∈ R := by simp [R, (memD hd).2]
    obtain ⟨hr, lt⟩ := Finset.mem_filter.mp (R.min'_mem ⟨1, one⟩)
    refine ⟨R.min' ⟨1, one⟩, R.min'_le 1 one, lt, fun θ hθ => ?_⟩
    rw [key hθ (memD hd)]
    constructor
    · intro h
      constructor
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hθ.1
        · exact (h d hd).mpr le_rfl
      · rcases Finset.mem_insert.mp hr with e | hr
        · rw [e]; exact hθ.2
        · by_contra! le
          exact not_le.mpr lt ((h _ hr).mp le)
    · intro h t ht
      refine ⟨fun le => ?_, fun le => le.trans h.1⟩
      by_contra! gt
      exact not_le.mpr h.2
        ((R.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ht, gt⟩)).trans le)

/-- The points `{kα + β}` with `k ≥ 0` are dense: they meet each interval in `[0,1)`. -/
lemma visit (irr : Irrational α) {s t : ℝ} (hs : 0 ≤ s) (lt : s < t) (ht : t ≤ 1) :
    ∃ k : ℕ, Int.fract (k * α + β) ∈ Ioo s t := by
  have dense : DenseRange (fun k : ℕ => k • (α : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp
      (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irr))
  have op : IsOpen ((fun y : ℝ => (y : AddCircle (1 : ℝ))) '' Ioo (s - β) (t - β)) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨k, y, hy, e⟩ := dense.exists_mem_open op
    ⟨_, (s + t) / 2 - β, ⟨by linarith, by linarith⟩, rfl⟩
  refine ⟨k, ?_⟩
  have e' : ((y - k * α : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    refine e.trans ?_
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).mp e'
  rw [zsmul_eq_mul, mul_one] at hz
  have h1 := hy.1
  have h2 := hy.2
  rw [show (k : ℝ) * α + β = (y + β) - (z : ℝ) by linarith, Int.fract_sub_intCast,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  constructor <;> linarith

/-- Step 3: the word at the place `k` is `w({kα + β})`. -/
lemma word_eq_w (k n : ℕ) : word (rot α β) k n = w α n (Int.fract (k * α + β)) := by
  refine word_eq_iff.mpr fun i _ => ?_
  simp only [Nat.cast_id, zero_add, rot]
  have e := Int.floor_add_fract (k * α + β)
  rw [show ((k + i : ℕ) + 1 : ℝ) * α + β = ((i : ℝ) + 1) * α + Int.fract (k * α + β)
      + (⌊k * α + β⌋ : ℤ) by push_cast; linarith,
    show ((k + i : ℕ) : ℝ) * α + β = (i : ℝ) * α + Int.fract (k * α + β)
      + (⌊k * α + β⌋ : ℤ) by push_cast; linarith, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

/-- Step 3: the complexity is `n + 1`. -/
lemma complexity_rot (irr : Irrational α) (n : ℕ) : complexity (rot α β) n = n + 1 := by
  obtain ⟨D, card, mem, inj, all, int⟩ := intervals irr n
  have e : (range fun k => word (rot α β) k n) = w α n '' D := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨d, hd, h⟩ := all (Int.fract (k * α + β)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      exact ⟨d, hd, by rw [← h, ← word_eq_w]⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d', le, lt, h⟩ := int d hd
      obtain ⟨k, hk⟩ := visit (β := β) irr (mem d hd).1 lt le
      refine ⟨k, ?_⟩
      simp only
      rw [word_eq_w]
      exact (h _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).mpr (Ioo_subset_Ico_self hk)
  rw [complexity, e, inj.ncard_image, ncard_coe_finset, card]

/-- `top.symbolic.sturmian.proof`: for irrational `0 < α < 1` and real `β`, (a) the letters `0`
and `1` and the complexity `n + 1`; (b) balance, `|s(k,n) - nα| < 1`, and the uniform frequency
`α` of the ones; (c) `x` is not periodic from any place on, and no sequence over a finite set with
this property has a lower complexity for any `n`. -/
theorem sturmian (h0 : 0 < α) (h1 : α < 1) (irr : Irrational α) (β : ℝ) :
    ((∀ n, rot α β n = 0 ∨ rot α β n = 1) ∧ ∀ n, complexity (rot α β) n = n + 1) ∧
    ((∀ k l n, |((word (rot α β) k n).count 1 : ℤ) - (word (rot α β) l n).count 1| ≤ 1) ∧
      (∀ k n, |((word (rot α β) k n).count 1 : ℝ) - n * α| < 1) ∧
      HasFreq (rot α β) 1 α) ∧
    ((¬ ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, rot α β (k + q) = rot α β k) ∧
      ∀ (B : Type*) [Finite B] (z : ℕ → B),
        (¬ ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, z (k + q) = z k) →
          ∀ n, complexity (rot α β) n ≤ complexity z n) := by
  refine ⟨⟨rot_mem h0 h1, complexity_rot irr⟩, ⟨fun k l n => ?_, count_near h0 h1, ?_⟩, ?_, ?_⟩
  · -- two integers in an open interval of length 2
    have a := abs_lt.mp (count_near (β := β) h0 h1 k n)
    have b := abs_lt.mp (count_near (β := β) h0 h1 l n)
    have : |(((word (rot α β) k n).count 1 : ℤ) - (word (rot α β) l n).count 1 : ℝ)| < 2 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    have : |((word (rot α β) k n).count 1 : ℤ) - (word (rot α β) l n).count 1| < 2 := by
      exact_mod_cast this
    omega
  · intro ε hε
    obtain ⟨n₀, hn⟩ := exists_nat_ge (1 / ε)
    refine ⟨n₀, fun n h k => (count_near h0 h1 k n).le.trans ?_⟩
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast h
    rw [div_le_iff₀ hε] at hn
    nlinarith
  · -- `p_x` is not bounded; read `x` as a sequence over the finite set `{0,1}`
    intro per
    let y : ℕ → ({0, 1} : Set ℤ) := fun n => ⟨rot α β n, by simpa using rot_mem h0 h1 n⟩
    have py : ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, y (k + q) = y k := by
      obtain ⟨q, hq, k₀, h⟩ := per
      exact ⟨q, hq, k₀, fun k hk => Subtype.ext (h k hk)⟩
    obtain ⟨C, hC⟩ := ((MorseHedlund.morse_hedlund.2.1 y).out 3 1).mp py
    have := hC C
    rw [← complexity_comp Subtype.val_injective y C] at this
    change complexity (rot α β) C ≤ C at this
    rw [complexity_rot irr] at this
    omega
  · intro B _ z hz n
    rw [complexity_rot irr]
    exact MorseHedlund.morse_hedlund.2.2.2 z hz n

end Arche.Lessons.Symbolic.Sturmian
