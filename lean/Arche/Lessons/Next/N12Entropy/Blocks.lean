import Arche.Lessons.FiniteChance.SourceCoding
import Mathlib.Probability.IdentDistrib

/-!
# One rounding for many letters

The letters `X 0, X 1, …` are random variables on any probability space, with values in a finite set.
They are numbered from `0`, so `X 0` is the first one. Prefix codes, and the entropy of a list of
chances, are those of `FiniteChance`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.Blocks
open Finset MeasureTheory ProbabilityTheory Filter
open Arche.Lessons.FiniteChance.Space (Law E)
open Arche.Lessons.FiniteChance.Entropy (info H mass pair C joint same group)
open Arche.Lessons.FiniteChance.SourceCoding (Word code coding)
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- The entropy of a variable with finitely many values. Values with the chance `0` contribute `0`. -/
def entropy {T : Type} [Fintype T] (Z : Ω → T) : ℝ :=
  ∑ t, info (P.real (Z ⁻¹' {t})) * P.real (Z ⁻¹' {t})

variable {S : Type}

/-- The row of the first `n` letters. -/
def row (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Fin n → S := fun i => X i ω

/-- The rows of `n` values that occur with a positive chance. -/
abbrev Occurring (X : ℕ → Ω → S) (n : ℕ) := {x : Fin n → S // 0 < P.real (row X n ⁻¹' {x})}

/-- The average lengths of the prefix codes for these rows. -/
def averages [Fintype S] (X : ℕ → Ω → S) (n : ℕ) : Set ℝ :=
  {L | ∃ (l : Occurring P X n → ℕ) (w : Occurring P X n → Word), code univ l w ∧
    L = ∑ x, (l x : ℝ) * P.real (row X n ⁻¹' {x.1})}

section
variable [IsProbabilityMeasure P] {T : Type} [Fintype T] [MeasurableSpace T]
  [MeasurableSingletonClass T] {Z : Ω → T} (hZ : Measurable Z)

/-- The distribution of a variable. -/
def law : Law T where
  w t := P.real (Z ⁻¹' {t})
  pos _ := measureReal_nonneg
  total := by
    rw [sum_measureReal_preimage_singleton _ fun t _ => hZ (measurableSet_singleton t)]
    simp

lemma mass_law {U : Type} (g : T → U) (u : U) :
    mass (law P hZ) g u = P.real ((fun ω => g (Z ω)) ⁻¹' {u}) := by
  rw [mass, ← sum_filter]
  change ∑ t ∈ _, P.real (Z ⁻¹' {t}) = _
  rw [sum_measureReal_preimage_singleton _ fun t _ => hZ (measurableSet_singleton t)]
  congr 1; ext ω; simp

lemma H_law {U : Type} [Fintype U] (g : T → U) :
    H (law P hZ) g = entropy P fun ω => g (Z ω) := by
  rw [H, ← group (law P hZ) g fun u => info (mass (law P hZ) g u)]
  simp_rw [mass_law]; rfl
end

variable {P} [IsProbabilityMeasure P] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {X : ℕ → Ω → S}

/-- The letters are independent and have the same distribution. -/
structure Letters (P : Measure Ω) (X : ℕ → Ω → S) : Prop where
  measurable : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  same : ∀ i, IdentDistrib (X i) (X 0) P P

omit [IsProbabilityMeasure P] [Fintype S] [MeasurableSingletonClass S] in
lemma row_measurable (h : Letters P X) (n : ℕ) : Measurable (row X n) :=
  Measurable.of_eval fun i => h.measurable i.val

omit [IsProbabilityMeasure P] [Fintype S] in
/-- The chance of a row is the product of the chances of its letters. -/
lemma chance_row (h : Letters P X) (n : ℕ) (x : Fin n → S) :
    P.real (row X n ⁻¹' {x}) = ∏ i : Fin n, P.real (X i ⁻¹' {x i}) := by
  have e : row X n ⁻¹' {x} = ⋂ i ∈ (univ : Finset (Fin n)), X i ⁻¹' {x i} := by
    ext ω; simp [row, funext_iff]
  have k := (h.indep.precomp Fin.val_injective).measure_inter_preimage_eq_mul univ
    (sets := fun i : Fin n => {x i}) fun i _ => measurableSet_singleton _
  rw [e, measureReal_def]
  refine (congrArg ENNReal.toReal k).trans ?_
  rw [ENNReal.toReal_prod]; rfl

omit [IsProbabilityMeasure P] in
lemma entropy_letter (h : Letters P X) (n : ℕ) : entropy P (X n) = entropy P (X 0) := by
  have (t : S) : P.real (X n ⁻¹' {t}) = P.real (X 0 ⁻¹' {t}) :=
    congrArg ENNReal.toReal ((h.same n).measure_mem_eq (measurableSet_singleton t))
  simp only [entropy, this]

/-- Step 1, for one more letter: `H(X₁, …, Xₙ₊₁) = H(X₁, …, Xₙ) + H(Xₙ₊₁)`, since the last letter and
the row before it are independent. -/
lemma entropy_succ (h : Letters P X) (n : ℕ) :
    entropy P (row X (n + 1)) = entropy P (row X n) + entropy P (X n) := by
  let q := law P (row_measurable h (n + 1))
  let A : (Fin (n + 1) → S) → Fin n → S := Fin.init
  let B : (Fin (n + 1) → S) → S := fun x => x (Fin.last n)
  have ind : ∀ a b, mass q (pair A B) (a, b) = mass q A a * mass q B b := by
    intro a b
    rw [mass_law, mass_law, mass_law]
    have e : (fun ω => pair A B (row X (n + 1) ω)) ⁻¹' {(a, b)} =
        row X (n + 1) ⁻¹' {Fin.snoc a b} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, pair, Prod.mk.injEq, A, B]
      constructor
      · rintro ⟨rfl, rfl⟩; exact (Fin.snoc_init_self _).symm
      · intro e; rw [e]; exact ⟨Fin.init_snoc _ _, Fin.snoc_last _ _⟩
    rw [e, chance_row h, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← chance_row h]
    rfl
  have c := (joint q A B).2.2.mpr ind
  have s : H q (pair A B) = H q id := same q _ _ fun x y => by
    simp only [pair, Prod.mk.injEq, id, A, B]
    refine ⟨fun e => ?_, fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩
    rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, e.1, e.2]
  rw [C, s, sub_eq_iff_eq_add, H_law, H_law, H_law] at c
  exact c

/-- Step 1: `H(X₁, …, Xₙ) = n H(X₁)`. -/
lemma entropy_row (h : Letters P X) {n : ℕ} (hn : 1 ≤ n) :
    entropy P (row X n) = n * entropy P (X 0) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have z : entropy P (row X 0) = 0 := by
      rw [entropy, univ_unique, sum_singleton]
      have : row X 0 ⁻¹' {default} = Set.univ := by ext; simp [eq_iff_true_of_subsingleton]
      simp [this, info]
    rw [entropy_succ h 0, z]; simp
  | succ n _ ih =>
    rw [entropy_succ h n, ih, entropy_letter h n]; push_cast; ring

/-- Step 2: for positive chances there is a least average length, since below a bound only finitely
many lists of word lengths are possible. -/
lemma least {I : Type} [Fintype I] (p : Law I) (pos : ∀ i, 0 < p.w i) :
    ∃ m, IsLeast {L | ∃ (l : I → ℕ) (w : I → Word), code univ l w ∧ L = E p fun i => l i} m := by
  obtain ⟨l₀, w₀, c₀, -⟩ := (coding p pos).2
  let M := E p fun i => (l₀ i : ℝ)
  let A : Set (I → ℕ) := {l | (∃ w, code univ l w) ∧ (E p fun i => (l i : ℝ)) ≤ M}
  have fin : A.Finite := by
    refine (Set.finite_Icc (0 : I → ℕ) fun i => ⌊M / p.w i⌋₊).subset ?_
    rintro l ⟨-, hl⟩
    refine ⟨fun i => Nat.zero_le _, fun i => Nat.le_floor ?_⟩
    rw [le_div_iff₀ (pos i)]
    exact (single_le_sum (f := fun i => (l i : ℝ) * p.w i)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (p.pos j)) (mem_univ i)).trans hl
  obtain ⟨l, ⟨⟨w, c⟩, hl⟩, min⟩ := Set.exists_min_image A (fun l => E p fun i => (l i : ℝ)) fin
    ⟨l₀, ⟨w₀, c₀⟩, le_rfl⟩
  refine ⟨_, ⟨l, w, c, rfl⟩, ?_⟩
  rintro _ ⟨l', w', c', rfl⟩
  rcases le_total (E p fun i => (l' i : ℝ)) M with a | a
  · exact min l' ⟨⟨w', c'⟩, a⟩
  · exact hl.trans a

omit [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- A sum over the rows that occur. -/
lemma sum_occurring (n : ℕ) (f : (Fin n → S) → ℝ) :
    ∑ x : Occurring P X n, f x.1 * P.real (row X n ⁻¹' {x.1}) =
      ∑ x, f x * P.real (row X n ⁻¹' {x}) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < P.real (row X n ⁻¹' {x}))]
  refine (add_eq_left.mpr (sum_eq_zero fun x _ => ?_)).symm
  rw [le_antisymm (not_lt.mp x.2) measureReal_nonneg, mul_zero]

/-- The chances of the rows that occur. -/
def occurring (h : Letters P X) (n : ℕ) : Law (Occurring P X n) where
  w x := P.real (row X n ⁻¹' {x.1})
  pos _ := measureReal_nonneg
  total := by
    have := sum_occurring (P := P) (X := X) n fun _ => 1
    simp only [one_mul] at this
    exact this.trans (law P (row_measurable h n)).total

/-- Step 2: the bounds for the least average length. -/
lemma bounds (h : Letters P X) {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : IsLeast (averages P X n) m) :
    n * entropy P (X 0) ≤ m ∧ m < n * entropy P (X 0) + 1 := by
  obtain ⟨low, l, w, c, up⟩ := coding (occurring h n) fun x => x.2
  have e : E (occurring h n) (fun x => info ((occurring h n).w x)) = n * entropy P (X 0) := by
    rw [← entropy_row h hn]
    exact sum_occurring n fun x => info (P.real (row X n ⁻¹' {x}))
  rw [e] at low up
  constructor
  · obtain ⟨l', w', c', rfl⟩ := hm.1
    exact low l' w' c'
  · exact (hm.2 ⟨l, w, c, rfl⟩).trans_lt up

/-- prob.entropy.blocks.proof. Let `X 0, X 1, …` be independent random variables with the same
distribution on a finite set. For `n ≥ 1` there is a least average length `L n` of a prefix code for the
rows of `n` letters that occur, `n H(X₁) ≤ L n < n H(X₁) + 1`, no `L n / n` is less than `H(X₁)`, and
`L n / n` tends to `H(X₁)`. -/
theorem blocks (h : Letters P X) :
    (∀ n, 1 ≤ n → ∃ m, IsLeast (averages P X n) m) ∧
    ∀ L : ℕ → ℝ, (∀ n, 1 ≤ n → IsLeast (averages P X n) (L n)) →
      (∀ n : ℕ, 1 ≤ n → n * entropy P (X 0) ≤ L n ∧ L n < n * entropy P (X 0) + 1) ∧
      (∀ n : ℕ, 1 ≤ n → entropy P (X 0) ≤ L n / n) ∧
      Tendsto (fun n : ℕ => L n / n) atTop (𝓝 (entropy P (X 0))) := by
  refine ⟨fun n _ => least (occurring h n) fun x => x.2, fun L hL => ?_⟩
  have b (n : ℕ) (hn : 1 ≤ n) := bounds h hn (hL n hn)
  have r (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn
  have low (n : ℕ) (hn : 1 ≤ n) : entropy P (X 0) ≤ L n / n := by
    rw [le_div_iff₀ (r n hn), mul_comm]; exact (b n hn).1
  refine ⟨b, low, ?_⟩
  have lim : Tendsto (fun n : ℕ => entropy P (X 0) + 1 / (n : ℝ)) atTop (𝓝 (entropy P (X 0))) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add (entropy P (X 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using low n hn
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := r n hn
    rw [div_le_iff₀ this, add_mul, one_div_mul_cancel this.ne', mul_comm]
    exact (b n hn).2.le

end Arche.Lessons.Next.N12Entropy.Blocks
