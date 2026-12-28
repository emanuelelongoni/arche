import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-!
How many functions are there, up to one fifth? Eleven rounded values nearly fix a function whose
slope is at most one; without the bound for the slope no finite list of notes is enough.
-/

namespace Arche.Lessons.Next.N4Mapping.Notes
open Set Filter unitInterval

/-- The set `L`: functions `[0,1] → [0,1]` with `|f x - f y| ≤ |x - y|`. -/
def L : Set (I → I) := {f | ∀ x y, |(f x : ℝ) - f y| ≤ |(x : ℝ) - y|}

/-- The place `i / 10`. -/
noncomputable def place (i : Fin 11) : I :=
  ⟨(i : ℝ) / 10, by positivity, by
    have : ((i : ℕ) : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ i.2
    linarith⟩

/-- The notes `a_i = ⌊10 f(i/10)⌋`. -/
noncomputable def notes (f : I → I) (i : Fin 11) : ℤ := ⌊10 * (f (place i) : ℝ)⌋

theorem notes_mem (f : I → I) (i : Fin 11) : 0 ≤ notes f i ∧ notes f i ≤ 10 := by
  have h0 := (f (place i)).2.1
  have h1 := (f (place i)).2.2
  refine ⟨Int.floor_nonneg.mpr (by positivity), ?_⟩
  have : notes f i < 11 := Int.floor_lt.mpr (by push_cast; linarith)
  omega

/-- Neighbouring numbers `10 f(i/10)` differ by at most `1`. -/
theorem values_step {f : I → I} (hf : f ∈ L) (i : Fin 10) :
    |10 * (f (place i.succ) : ℝ) - 10 * f (place i.castSucc)| ≤ 1 := by
  have h := hf (place i.succ) (place i.castSucc)
  have e : (place i.succ : ℝ) - place i.castSucc = 1 / 10 := by
    simp only [place, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at h
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

/-- So neighbouring notes differ by at most `1`. -/
theorem notes_step {f : I → I} (hf : f ∈ L) (i : Fin 10) :
    |notes f i.succ - notes f i.castSucc| ≤ 1 := by
  have h := abs_le.mp (values_step hf i)
  have a1 := Int.floor_le (10 * (f (place i.succ) : ℝ))
  have a2 := Int.lt_floor_add_one (10 * (f (place i.succ) : ℝ))
  have b1 := Int.floor_le (10 * (f (place i.castSucc) : ℝ))
  have b2 := Int.lt_floor_add_one (10 * (f (place i.castSucc) : ℝ))
  have c1 : (notes f i.succ : ℝ) < notes f i.castSucc + 2 := by unfold notes; linarith
  have c2 : (notes f i.castSucc : ℝ) < notes f i.succ + 2 := by unfold notes; linarith
  have d1 : notes f i.succ < notes f i.castSucc + 2 := by exact_mod_cast c1
  have d2 : notes f i.castSucc < notes f i.succ + 2 := by exact_mod_cast c2
  rw [abs_le]; omega

/-- The possible lists: numbers from `0` to `10`, neighbours differ by at most `1`. -/
def Lists : Set (Fin 11 → ℤ) :=
  {a | (∀ i, 0 ≤ a i ∧ a i ≤ 10) ∧ ∀ i : Fin 10, |a i.succ - a i.castSucc| ≤ 1}

/-- The first note and the ten steps, each one of `-1, 0, 1`. -/
def code (a : Fin 11 → ℤ) : ℤ × (Fin 10 → ℤ) := (a 0, fun i => a i.succ - a i.castSucc)

theorem code_injective : Function.Injective code := by
  intro a b h
  funext i
  induction i using Fin.induction with
  | zero => exact congrArg Prod.fst h
  | succ i ih =>
    have := congrFun (congrArg Prod.snd h) i
    simp only [code] at this
    omega

/-- The possible codes: eleven first notes, and three steps for each of ten places. -/
def codes : Finset (ℤ × (Fin 10 → ℤ)) :=
  Finset.Icc 0 10 ×ˢ Fintype.piFinset fun _ => Finset.Icc (-1) 1

theorem codes_card : codes.card = 11 * 3 ^ 10 := by
  rw [codes, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc,
    Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem code_mem {a : Fin 11 → ℤ} (ha : a ∈ Lists) : code a ∈ (codes : Set _) := by
  rw [Finset.mem_coe, codes, Finset.mem_product, Fintype.mem_piFinset]
  exact ⟨Finset.mem_Icc.mpr (ha.1 0), fun i => Finset.mem_Icc.mpr (abs_le.mp (ha.2 i))⟩

/-- There are at most `11 · 3 ^ 10` lists. -/
theorem lists_card : Lists.Finite ∧ Lists.ncard ≤ 11 * 3 ^ 10 := by
  refine ⟨Finite.of_injOn (fun _ => code_mem) code_injective.injOn codes.finite_toSet, ?_⟩
  rw [← codes_card, ← ncard_coe_finset]
  exact ncard_le_ncard_of_injOn code (fun _ => code_mem) code_injective.injOn codes.finite_toSet

/-- Each place is at most `1/20` away from some `i / 10`. -/
theorem near_place (x : I) : ∃ i, |(x : ℝ) - place i| ≤ 1 / 20 := by
  have h0 := x.2.1
  have h1 := x.2.2
  have hn : (0 : ℝ) ≤ 10 * x + 1 / 2 := by linarith
  have a := Nat.floor_le hn
  have b := Nat.lt_floor_add_one (10 * (x : ℝ) + 1 / 2)
  have c : ⌊10 * (x : ℝ) + 1 / 2⌋₊ < 11 := (Nat.floor_lt hn).mpr (by push_cast; linarith)
  refine ⟨⟨_, c⟩, ?_⟩
  simp only [place]
  rw [abs_le]; constructor <;> linarith

/-- The list nearly fixes the function. -/
theorem nearly_fixed {f g : I → I} (hf : f ∈ L) (hg : g ∈ L) (h : notes f = notes g) :
    (∀ i, |(f (place i) : ℝ) - g (place i)| < 1 / 10) ∧ ∀ x, |(f x : ℝ) - g x| < 1 / 5 := by
  have at_places : ∀ i, |(f (place i) : ℝ) - g (place i)| < 1 / 10 := by
    intro i
    have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at this
    linarith
  refine ⟨at_places, fun x => ?_⟩
  obtain ⟨i, hi⟩ := near_place x
  have h1 := abs_le.mp ((hf x (place i)).trans hi)
  have h2 := abs_lt.mp (at_places i)
  have h3 := abs_le.mp ((hg x (place i)).trans hi)
  rw [abs_lt]; constructor <;> linarith

/-- The functions `h_j(x) = (1 + sin(2^j π x)) / 2`. -/
noncomputable def wave (j : ℕ) : C(I, I) where
  toFun x := ⟨1 / 2 * (1 + Real.sin (2 ^ j * Real.pi * x)), by
    have := Real.neg_one_le_sin (2 ^ j * Real.pi * x); linarith, by
    have := Real.sin_le_one (2 ^ j * Real.pi * x); linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The place `2 ^ (-(i + 1))`. -/
noncomputable def peak (i : ℕ) : I :=
  ⟨1 / 2 ^ (i + 1), by positivity, by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)⟩

theorem wave_peak (i : ℕ) : (wave i (peak i) : ℝ) = 1 := by
  have e : 2 ^ i * Real.pi * (1 / 2 ^ (i + 1)) = Real.pi / 2 := by
    rw [pow_succ]; field_simp
  change 1 / 2 * (1 + Real.sin (2 ^ i * Real.pi * (1 / 2 ^ (i + 1)))) = 1
  rw [e, Real.sin_pi_div_two]; norm_num

theorem wave_flat {i j : ℕ} (h : i < j) : (wave j (peak i) : ℝ) = 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have e : 2 ^ (i + k + 1) * Real.pi * (1 / 2 ^ (i + 1)) = (2 ^ k : ℕ) * Real.pi := by
    push_cast; rw [pow_succ, pow_succ, pow_add]; field_simp
  change 1 / 2 * (1 + Real.sin (2 ^ (i + k + 1) * Real.pi * (1 / 2 ^ (i + 1)))) = 1 / 2
  rw [e, Real.sin_nat_mul_pi]; norm_num

/-- Any two of the functions differ by `1/2` somewhere. -/
theorem waves_apart {i j : ℕ} (h : i ≠ j) : ∃ x, |(wave i x : ℝ) - wave j x| = 1 / 2 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨peak i, by rw [wave_peak, wave_flat h]; norm_num⟩
  · exact ⟨peak j, by rw [wave_peak, wave_flat h]; norm_num⟩

/-- No finite list of notes fixes all continuous functions up to `1/5`. -/
theorem no_finite_notes (N : Type*) [Finite N] (ν : C(I, I) → N) :
    ∃ f g, ν f = ν g ∧ ¬ ∀ x, |(f x : ℝ) - g x| < 1 / 5 := by
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun j => ν (wave j)
  obtain ⟨x, hx⟩ := waves_apart ne
  exact ⟨_, _, e, fun h => by have := h x; rw [hx] at this; norm_num at this⟩

/-- No subsequence of the waves converges uniformly. -/
theorem no_subsequence (φ : ℕ → ℕ) (hφ : StrictMono φ) (g : I → I) :
    ¬ TendstoUniformly (fun k x => wave (φ k) x) g atTop := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp h (1 / 4) (by norm_num))
  obtain ⟨x, hx⟩ := waves_apart (hφ.injective.ne (Nat.lt_succ_self N).ne)
  have a := hN N le_rfl x
  have b := hN (N + 1) N.le_succ x
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at a b
  have : |(wave (φ N) x : ℝ) - wave (φ (N + 1)) x| < 1 / 2 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

/-- Certifies `top.mapping.eg-notes`. -/
theorem how_many :
    (∀ f : I → I, ∀ i, 0 ≤ notes f i ∧ notes f i ≤ 10) ∧
    (∀ f ∈ L, ∀ i : Fin 10, |10 * (f (place i.succ) : ℝ) - 10 * f (place i.castSucc)| ≤ 1 ∧
      |notes f i.succ - notes f i.castSucc| ≤ 1) ∧
    ((notes '' L).Finite ∧ (notes '' L).ncard ≤ 11 * 3 ^ 10 ∧ 11 * 3 ^ 10 = 649539) ∧
    (∀ f ∈ L, ∀ g ∈ L, notes f = notes g →
      (∀ i, |(f (place i) : ℝ) - g (place i)| < 1 / 10) ∧ ∀ x, |(f x : ℝ) - g x| < 1 / 5) ∧
    (∀ i j, i < j → (wave i (peak i) : ℝ) = 1 ∧ (wave j (peak i) : ℝ) = 1 / 2) ∧
    (∀ (N : Type*) [Finite N] (ν : C(I, I) → N),
      ∃ f g, ν f = ν g ∧ ¬ ∀ x, |(f x : ℝ) - g x| < 1 / 5) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ g : I → I,
      TendstoUniformly (fun k x => wave (φ k) x) g atTop := by
  have sub : notes '' L ⊆ Lists := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨notes_mem f, notes_step hf⟩
  exact ⟨notes_mem, fun f hf i => ⟨values_step hf i, notes_step hf i⟩,
    ⟨lists_card.1.subset sub, (ncard_le_ncard sub lists_card.1).trans lists_card.2, by norm_num⟩,
    fun _ hf _ hg => nearly_fixed hf hg, fun i _ h => ⟨wave_peak i, wave_flat h⟩,
    fun N _ => no_finite_notes N, fun φ hφ ⟨g, hg⟩ => no_subsequence φ hφ g hg⟩

end Arche.Lessons.Next.N4Mapping.Notes
