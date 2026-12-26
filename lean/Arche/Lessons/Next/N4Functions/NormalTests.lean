import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

/-!
Four descriptions of normal spaces. The function that separates two closed sets is the height that
belongs to a scale of open sets, one for each fraction with a power of two below the line.
-/

namespace Arche.Lessons.Next.N4Functions.NormalTests
open Set Topology

universe u

/-- (a) Disjoint closed sets have disjoint open neighbourhoods. -/
def TestA (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- (b) Between a closed set and an open set there is room for one more open set. -/
def TestB (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A U : Set X, IsClosed A → IsOpen U → A ⊆ U →
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U

/-- (c) Continuous functions to `[0,1]` tell disjoint closed sets apart. -/
def TestC (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, f x = 0) ∧ ∀ x ∈ B, f x = 1

/-- (d) Continuous real functions extend from closed subsets. -/
def TestD (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsClosed A → ∀ f : A → ℝ, Continuous f →
    ∃ g : X → ℝ, Continuous g ∧ ∀ a : A, g a = f a

variable {X : Type u} [TopologicalSpace X]

/-- Step 1. (a) implies (b). -/
theorem a_b (h : TestA X) : TestB X := by
  intro A U hA hU hAU
  obtain ⟨V, W, oV, oW, hV, hW, dis⟩ := h A Uᶜ hA hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hAU)
  have h1 : V ⊆ Wᶜ := fun x hx hw => disjoint_left.1 dis hx hw
  exact ⟨V, oV, hV, (closure_minimal h1 oW.isClosed_compl).trans (compl_subset_comm.1 hW)⟩

/-! ### Step 2: the scale -/

/-- The fractions `k / 2 ^ n` between 0 and 1. -/
def Frac : Set ℝ := {r | ∃ n k : ℕ, k ≤ 2 ^ n ∧ r = k / 2 ^ n}

/-- The sets for the fractions with the denominator `2 ^ n`. The set number `k` belongs to
`k / 2 ^ n`, and `g C U` is a set between `C` and `U`. -/
def level (g : Set X → Set X → Set X) (A B : Set X) : ℕ → ℕ → Set X
  | 0, k => if k = 0 then g A Bᶜ else Bᶜ
  | n + 1, k => if k % 2 = 0 then level g A B n (k / 2)
      else g (closure (level g A B n (k / 2))) (level g A B n (k / 2 + 1))

section
variable {g : Set X → Set X → Set X} {A B : Set X}

lemma level_even (n k : ℕ) : level g A B (n + 1) (2 * k) = level g A B n k := by
  simp [level]

lemma level_odd (n k : ℕ) : level g A B (n + 1) (2 * k + 1) =
    g (closure (level g A B n k)) (level g A B n (k + 1)) := by
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  simp [level, h1, h2]

/-- The condition for neighbours passes from the denominator `2 ^ n` to `2 ^ (n + 1)`. -/
lemma neighbours (hg : ∀ C U, IsClosed C → IsOpen U → C ⊆ U →
      IsOpen (g C U) ∧ C ⊆ g C U ∧ closure (g C U) ⊆ U)
    (hA : IsClosed A) (hB : IsClosed B) (dis : Disjoint A B) (n : ℕ) :
    (∀ k ≤ 2 ^ n, IsOpen (level g A B n k)) ∧
      ∀ k < 2 ^ n, closure (level g A B n k) ⊆ level g A B n (k + 1) := by
  induction n with
  | zero =>
    have h := hg A Bᶜ hA hB.isOpen_compl (subset_compl_iff_disjoint_right.2 dis)
    refine ⟨fun k _ => ?_, fun k hk => ?_⟩
    · by_cases h0 : k = 0
      · simpa [level, h0] using h.1
      · simpa [level, h0] using hB
    · have h0 : k = 0 := by simpa using hk
      simpa [level, h0] using h.2.2
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    have new (k : ℕ) (hk : k < 2 ^ n) :=
      hg _ _ isClosed_closure (i1 (k + 1) hk) (i2 k hk)
    rw [pow_succ]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
      · rw [level_even]; exact i1 m (by omega)
      · rw [level_odd]; exact (new m (by omega)).1
    · obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
      · rw [level_even, level_odd]; exact (new m (by omega)).2.1
      · rw [level_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, level_even]
        exact (new m (by omega)).2.2

/-- Finitely many steps from neighbour to neighbour. -/
lemma steps {L : ℕ → Set X} {N : ℕ} (h : ∀ k < N, closure (L k) ⊆ L (k + 1)) {k l : ℕ}
    (hkl : k < l) (hl : l ≤ N) : closure (L k) ⊆ L l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h k hl
  | succ l hkl ih => exact (ih (by omega)).trans (subset_closure.trans (h l hl))

/-- A larger denominator gives the same set. -/
lemma expand (n k m : ℕ) : level g A B (n + m) (2 ^ m * k) = level g A B n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, ← level_even (n + m), ← mul_assoc, ← pow_succ']; rfl

/-- The set that belongs to the number `r`. -/
def scaleSet (g : Set X → Set X → Set X) (A B : Set X) (r : ℝ) : Set X :=
  {x | ∃ n k : ℕ, r = k / 2 ^ n ∧ x ∈ level g A B n k}

/-- The set of a fraction does not depend on the way to write the fraction. -/
lemma scaleSet_eq (n k : ℕ) : scaleSet g A B (k / 2 ^ n) = level g A B n k := by
  refine Subset.antisymm ?_ fun x hx => ⟨n, k, rfl, hx⟩
  rintro x ⟨m, l, h, hx⟩
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : 2 ^ m * k = 2 ^ n * l := by
    have : k * 2 ^ m = l * 2 ^ n := by exact_mod_cast h
    linarith
  rwa [← expand n k m, h', add_comm n m, expand m l n]
end

/-- Step 2. One open set for each fraction, with closures nested in the next sets. -/
theorem scale (h : TestB X) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (dis : Disjoint A B) : ∃ U : ℝ → Set X, (∀ r ∈ Frac, IsOpen (U r)) ∧ A ⊆ U 0 ∧ U 1 = Bᶜ ∧
      ∀ r ∈ Frac, ∀ s ∈ Frac, r < s → closure (U r) ⊆ U s := by
  choose! g hg using h
  have hn := neighbours hg hA hB dis
  refine ⟨scaleSet g A B, ?_, ?_, ?_, ?_⟩
  · rintro r ⟨n, k, hk, rfl⟩
    rw [scaleSet_eq]; exact (hn n).1 k hk
  · have := scaleSet_eq (g := g) (A := A) (B := B) 0 0
    simp only [Nat.cast_zero, zero_div] at this
    rw [this]
    simpa [level] using (hg A Bᶜ hA hB.isOpen_compl (subset_compl_iff_disjoint_right.2 dis)).2.1
  · have := scaleSet_eq (g := g) (A := A) (B := B) 0 1
    simpa [level] using this
  · rintro r ⟨n, k, hk, rfl⟩ s ⟨m, l, hl, rfl⟩ hrs
    rw [scaleSet_eq, scaleSet_eq, ← expand n k m, ← expand m l n, add_comm m n]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hrs
    refine steps (hn (n + m)).2 ?_ ?_
    · have : k * 2 ^ m < l * 2 ^ n := by exact_mod_cast hrs
      linarith
    · rw [pow_add]; exact Nat.mul_le_mul_left _ hl

/-! ### Step 3: the height -/

/-- The greatest lower bound of the set of `1` and all fractions `r` with `x ∈ U r`. -/
noncomputable def height (U : ℝ → Set X) (x : X) : ℝ := sInf (insert 1 {r | r ∈ Frac ∧ x ∈ U r})

lemma frac_mem {r : ℝ} (h : r ∈ Frac) : r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨n, k, hk, rfl⟩ := h
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hk)⟩

lemma zero_frac : (0 : ℝ) ∈ Frac := ⟨0, 0, by simp, by simp⟩
lemma one_frac : (1 : ℝ) ∈ Frac := ⟨0, 1, by simp, by simp⟩

/-- Between two numbers of `[0,1]` there is a fraction. -/
lemma between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ r ∈ Frac, a < r ∧ r < b := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hab) (by norm_num : (1 / 2 : ℝ) < 1)
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Nat.lt_floor_add_one (a * 2 ^ n)
  have h2 := Nat.floor_le (mul_nonneg ha p.le)
  have h3 : 1 < (b - a) * 2 ^ n := by
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ p] at hn
    linarith
  have h4 : ((⌊a * 2 ^ n⌋₊ + 1 : ℕ) : ℝ) < b * 2 ^ n := by push_cast; nlinarith
  refine ⟨_, ⟨n, ⌊a * 2 ^ n⌋₊ + 1, ?_, rfl⟩, ?_, (div_lt_iff₀ p).2 h4⟩
  · have : ((⌊a * 2 ^ n⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by push_cast at *; nlinarith
    exact_mod_cast this
  · rw [lt_div_iff₀ p]; push_cast; exact h1

variable (U : ℝ → Set X)

omit [TopologicalSpace X] in
lemma low (x : X) : ∀ r ∈ insert 1 {r | r ∈ Frac ∧ x ∈ U r}, (0 : ℝ) ≤ r := by
  rintro r (rfl | h)
  · exact zero_le_one
  · exact (frac_mem h.1).1

omit [TopologicalSpace X] in
lemma height_nonneg (x : X) : 0 ≤ height U x := le_csInf ⟨1, .inl rfl⟩ (low U x)
omit [TopologicalSpace X] in
lemma height_le_one (x : X) : height U x ≤ 1 := csInf_le ⟨0, low U x⟩ (.inl rfl)
omit [TopologicalSpace X] in
lemma height_le {x : X} {r : ℝ} (hr : r ∈ Frac) (hx : x ∈ U r) : height U x ≤ r :=
  csInf_le ⟨0, low U x⟩ (.inr ⟨hr, hx⟩)

omit [TopologicalSpace X] in
/-- The first equation of Step 3. It holds for every family of sets. -/
lemma below {t : ℝ} (ht : t ≤ 1) : {x | height U x < t} = ⋃ r ∈ {r | r ∈ Frac ∧ r < t}, U r := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro h
    obtain ⟨r, rfl | hr, hrt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
    · exact absurd hrt ht.not_gt
    · exact ⟨r, ⟨hr.1, hrt⟩, hr.2⟩
  · rintro ⟨r, ⟨hr, hrt⟩, hx⟩
    exact (height_le U hr hx).trans_lt hrt

variable {U}

/-- The second equation of Step 3. Here the closures are used. -/
lemma above (hU : ∀ r ∈ Frac, ∀ s ∈ Frac, r < s → closure (U r) ⊆ U s) {t : ℝ} (ht : 0 ≤ t) :
    {x | t < height U x} = ⋃ r ∈ {r | r ∈ Frac ∧ t < r}, (closure (U r))ᶜ := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro h
    obtain ⟨r, hr, h1, h2⟩ := between ht h (height_le_one U x)
    obtain ⟨s, hs, h3, h4⟩ := between (ht.trans h1.le) h2 (height_le_one U x)
    have hx : x ∉ U s := fun hx => (height_le U hs hx).not_gt h4
    exact ⟨r, ⟨hr, h1⟩, fun hc => hx (hU r hr s hs h3 hc)⟩
  · rintro ⟨r, ⟨hr, h1⟩, hx⟩
    refine h1.trans_le (le_csInf ⟨1, .inl rfl⟩ ?_)
    rintro q (rfl | ⟨hq, hxq⟩)
    · exact (frac_mem hr).2
    · by_contra hlt
      exact hx (closure_mono (subset_closure.trans (hU q hq r hr (not_le.1 hlt)))
        (subset_closure hxq))

/-- Step 3. The height of a scale is continuous. -/
theorem height_continuous (oU : ∀ r ∈ Frac, IsOpen (U r))
    (hU : ∀ r ∈ Frac, ∀ s ∈ Frac, r < s → closure (U r) ⊆ U s) : Continuous (height U) := by
  refine OrderTopology.continuous_iff.2 fun t => ⟨?_, ?_⟩
  · change IsOpen {x | t < height U x}
    rcases lt_or_ge t 0 with ht | ht
    · rw [show {x | t < height U x} = univ from
        eq_univ_of_forall fun x => ht.trans_le (height_nonneg U x)]
      exact isOpen_univ
    · rw [above hU ht]
      exact isOpen_biUnion fun r _ => isClosed_closure.isOpen_compl
  · change IsOpen {x | height U x < t}
    rcases le_or_gt t 1 with ht | ht
    · rw [below U ht]
      exact isOpen_biUnion fun r hr => oU r hr.1
    · rw [show {x | height U x < t} = univ from
        eq_univ_of_forall fun x => (height_le_one U x).trans_lt ht]
      exact isOpen_univ

/-- Step 3. (b) implies (c). -/
theorem b_c (h : TestB X) : TestC X := by
  intro A B hA hB dis
  obtain ⟨U, oU, h0, h1, hU⟩ := scale h hA hB dis
  refine ⟨height U, height_continuous oU hU, fun x => ⟨height_nonneg U x, height_le_one U x⟩,
    fun x hx => (height_le U zero_frac (h0 hx)).antisymm (height_nonneg U x),
    fun x hx => (height_le_one U x).antisymm (le_csInf ⟨1, .inl rfl⟩ ?_)⟩
  have hx1 : x ∉ U 1 := by rw [h1]; exact not_not_intro hx
  rintro r (rfl | ⟨hr, hxr⟩)
  · exact le_rfl
  · rcases (frac_mem hr).2.eq_or_lt with rfl | hlt
    · exact absurd hxr hx1
    · exact absurd (hU r hr 1 one_frac hlt (subset_closure hxr)) hx1

/-- Step 4. (c) implies (a). -/
theorem c_a (h : TestC X) : TestA X := by
  intro A B hA hB dis
  obtain ⟨f, hf, -, h0, h1⟩ := h A B hA hB dis
  refine ⟨{x | f x < 1 / 2}, {x | 1 / 2 < f x}, isOpen_lt hf continuous_const,
    isOpen_lt continuous_const hf, fun x hx => ?_, fun x hx => ?_,
    disjoint_left.2 fun x (h2 : f x < 1 / 2) (h3 : 1 / 2 < f x) => lt_asymm h2 h3⟩
  · change f x < 1 / 2; rw [h0 x hx]; norm_num
  · change 1 / 2 < f x; rw [h1 x hx]; norm_num

/-- (a) is the definition of a normal space in Mathlib. -/
theorem testA_iff : TestA X ↔ NormalSpace X :=
  ⟨fun h => ⟨fun A B hA hB d => h A B hA hB d⟩, fun h A B hA hB d => h.normal A B hA hB d⟩

/-- Step 5. (a) implies (d), which is Tietze's theorem. -/
theorem a_d (h : TestA X) : TestD X := by
  intro A hA f hf
  have := testA_iff.1 h
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA ⟨f, hf⟩
  exact ⟨g, g.continuous, fun a => congrArg (fun k : C(A, ℝ) => k a) hg⟩

open Classical in
/-- Step 5. (d) implies (c). -/
theorem d_c (h : TestD X) : TestC X := by
  intro A B hA hB dis
  let e : ↥(A ∪ B) → ℝ := fun x => if x.1 ∈ A then 0 else 1
  have onB (x : ↥(A ∪ B)) (hx : x.1 ∉ A) : x.1 ∈ B := x.2.resolve_left hx
  -- `A` and `B` are both open in `A ∪ B`
  have oA : IsOpen {x : ↥(A ∪ B) | x.1 ∈ A} := by
    convert (hB.preimage (continuous_subtypeVal (p := (· ∈ A ∪ B)))).isOpen_compl using 1
    ext x
    exact ⟨fun ha hb => disjoint_left.1 dis ha hb, fun hb => by_contra fun ha => hb (onB x ha)⟩
  have oB : IsOpen {x : ↥(A ∪ B) | x.1 ∉ A} :=
    (hA.preimage (continuous_subtypeVal (p := (· ∈ A ∪ B)))).isOpen_compl
  have he : Continuous e := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x.1 ∈ A
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [oA.mem_nhds hx] with y hy
      exact (ite_eq_left hy).symm
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [oB.mem_nhds hx] with y hy
      exact (ite_eq_right hy).symm
  obtain ⟨g, hg, hge⟩ := h (A ∪ B) (hA.union hB) e he
  refine ⟨fun x => max 0 (min 1 (g x)), by fun_prop,
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have : g x = 0 := (hge ⟨x, .inl hx⟩).trans (ite_eq_left hx)
    simp [this]
  · have : g x = 1 := (hge ⟨x, .inr hx⟩).trans (ite_eq_right (disjoint_right.1 dis hx))
    simp [this]

/-- `top.functions.normal-tests.proof`. The four conditions are equivalent. -/
theorem tests (X : Type u) [TopologicalSpace X] :
    List.TFAE [TestA X, TestB X, TestC X, TestD X] := by
  tfae_have 1 → 2 := a_b
  tfae_have 2 → 3 := b_c
  tfae_have 3 → 1 := c_a
  tfae_have 1 → 4 := a_d
  tfae_have 4 → 3 := d_c
  tfae_finish

/-- A normal space has functions that tell closed sets apart, part (c). -/
theorem functions [h : NormalSpace X] : TestC X := ((tests X).out 1 3).1 (testA_iff.2 h)

/-- In a normal space functions extend from closed subsets, part (d). -/
theorem extends_ [h : NormalSpace X] : TestD X := ((tests X).out 1 4).1 (testA_iff.2 h)

end Arche.Lessons.Next.N4Functions.NormalTests
