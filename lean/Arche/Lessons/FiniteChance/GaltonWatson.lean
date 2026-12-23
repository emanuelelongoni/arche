import Mathlib
import Arche.Lessons.FiniteChance.Space
noncomputable section
namespace Arche.Lessons.FiniteChance.GaltonWatson
open Finset Space Filter Topology
open scoped Classical

structure Generation where
  Ω : Type
  [fin : Fintype Ω]
  law : Law Ω
  size : Ω → ℕ
attribute [instance] Generation.fin

def extinct (G : Generation) := ∑ x, if G.size x = 0 then G.law.w x else 0

variable {I : Type} [Fintype I] (p : Law I) (n : I → ℕ)
lemma copies (G : Generation) (k : ℕ) (u : G.Ω → ℝ) :
    (∑ x : Fin k → G.Ω, ∏ i, u (x i)) = (∑ y, u y)^k := by
  simpa using (Fintype.prod_sum (fun (_ : Fin k) (y : G.Ω) => u y)).symm

def step (G : Generation) : Generation where
  Ω := Σ i, Fin (n i) → G.Ω
  law := {
    w := fun z => p.w z.1 * ∏ j, G.law.w (z.2 j)
    pos := fun z => mul_nonneg (p.pos _) (prod_nonneg fun j _ => G.law.pos _)
    total := by
      rw [Fintype.sum_sigma]
      simp only [← mul_sum, copies G, G.law.total, one_pow, mul_one, p.total] }
  size := fun z => ∑ j, G.size (z.2 j)

def gen : ℕ → Generation
  | 0 => { Ω := Unit, law := uniform Unit, size := fun _ => 1 }
  | t+1 => step p n (gen t)

def q (t) := extinct (gen p n t)
def f (s : ℝ) := ∑ i, p.w i * s ^ n i
def g (s : ℝ) := ∑ i, p.w i * ∑ j ∈ range (n i), s ^ j
def mean := ∑ i, p.w i * (n i : ℝ)

lemma zero : q p n 0 = 0 := by simp [q, gen, extinct]

lemma families (G : Generation) (k : ℕ) :
    (∑ x : Fin k → G.Ω, if ∑ i, G.size (x i) = 0 then ∏ i, G.law.w (x i) else 0) =
    extinct G ^ k := by
  rw [extinct, ← copies G]
  apply sum_congr rfl
  intro x _
  by_cases a : ∀ i, G.size (x i) = 0
  · simp [a]
  · push Not at a
    obtain ⟨i,hi⟩ := a
    have h : ∑ j, G.size (x j) ≠ 0 := by simp; grind
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

/-- prob.finite.galton-watson.proof step 1, total probability over the offspring. -/
theorem recursion (t) : q p n (t+1) = f p n (q p n t) := by
  let G := gen p n t
  change (∑ z : Σ i, Fin (n i) → G.Ω, if ∑ j, G.size (z.2 j) = 0 then
    p.w z.1 * ∏ j, G.law.w (z.2 j) else 0) = _
  rw [Fintype.sum_sigma, f]
  apply sum_congr rfl
  intro i _
  change _ = p.w i * extinct G ^ n i
  rw [← families, mul_sum]
  simp [mul_ite]

lemma monoF {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) : f p n x ≤ f p n y :=
  sum_le_sum fun _i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b _) (p.pos _)
lemma one : f p n 1 = 1 := by simp [f,p.total]

/-- prob.finite.galton-watson.proof (a), increasing convergence to the least fixed point. -/
theorem limit : q p n 0 = 0 ∧ Monotone (q p n) ∧
    ∃ r, Tendsto (q p n) atTop (𝓝 r) ∧
      IsLeast {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ f p n x = x} r := by
  have pos (t) : 0 ≤ q p n t := by
    induction t with
    | zero => rw [zero]
    | succ t ih =>
      rw [recursion, f]
      exact sum_nonneg fun i _ => mul_nonneg (p.pos _) (pow_nonneg ih _)
  have inc : Monotone (q p n) := by
    apply monotone_nat_of_le_succ
    intro t
    induction t with
    | zero => rw [zero]; exact pos _
    | succ t ih => rw [recursion p n (t+1), recursion p n t]; rw [recursion] at ih; exact monoF p n (pos t) ih
  have bound (x : ℝ) (hx : 0 ≤ x) (e : f p n x = x) (t) : q p n t ≤ x := by
    induction t with
    | zero => rwa [zero]
    | succ t ih => rw [recursion]; exact (monoF p n (pos _) ih).trans_eq e
  have b := bound 1 zero_le_one (one p n)
  have l := tendsto_atTop_ciSup inc (show BddAbove (Set.range (q p n)) from
    ⟨1,by rintro _ ⟨t,rfl⟩; exact b t⟩)
  have cont : Continuous (f p n) := by unfold f; fun_prop
  have fix := (cont.tendsto _).comp l
  refine ⟨zero p n,inc,_,l,⟨⟨ge_of_tendsto l (Eventually.of_forall pos),
    le_of_tendsto l (Eventually.of_forall b)⟩,?_⟩,?_⟩
  · apply tendsto_nhds_unique fix
    simpa [Function.comp_def, recursion] using l.comp (tendsto_add_atTop_nat 1)
  · intro x hx
    exact le_of_tendsto l (Eventually.of_forall (bound x hx.1.1 hx.2))

lemma identity (x : ℝ) : g p n x * (x-1) = f p n x - 1 := by
  calc
    _ = ∑ i, (p.w i * x ^ n i - p.w i) := by
      rw [g, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc, geom_sum_mul]
      ring
    _ = _ := by rw [sum_sub_distrib, p.total, f]

lemma fixed {x : ℝ} (h : x < 1) : f p n x = x ↔ g p n x = 1 := by
  have a := identity p n x
  constructor
  · intro e
    apply mul_right_cancel₀ (sub_ne_zero.mpr h.ne)
    rw [a,e,one_mul]
  · intro e
    rw [e,one_mul] at a
    linarith

lemma gOne : g p n 1 = mean p n := by simp [g, mean]

lemma below (h : (∑ i, if n i = 1 then p.w i else 0) ≠ 1)
    (m : mean p n ≤ 1) {x : ℝ} (a : 0 ≤ x) (b : x < 1) : g p n x < 1 := by
  by_cases k : ∃ i, 0 < p.w i ∧ 2 ≤ n i
  · obtain ⟨i,hi,ni⟩ := k
    refine lt_of_lt_of_le ?_ m
    rw [← gOne, g, g]
    have weak (j : ℕ) : x ^ j ≤ (1:ℝ)^j := pow_le_pow_left₀ a b.le _
    apply sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => weak r) (p.pos j))
    refine ⟨i,mem_univ _,mul_lt_mul_of_pos_left ?_ hi⟩
    exact sum_lt_sum (fun r _ => weak r) ⟨1,mem_range.mpr ni,by simpa using b⟩
  · have c (z : ℝ) : g p n z = ∑ i, if n i = 1 then p.w i else 0 := by
      apply sum_congr rfl
      intro i _
      rcases (p.pos i).eq_or_lt with e|e
      · simp [← e]
      have r : n i < 2 := lt_of_not_ge fun t => k ⟨i,e,t⟩
      rcases (by omega : n i = 0 ∨ n i = 1) with u|u <;> simp [u]
    rw [c]
    rw [← gOne, c] at m
    exact m.lt_of_ne h

/-- prob.finite.galton-watson.proof (b), geometric sums and the diagonal crossing. -/
theorem threshold (h : (∑ i, if n i = 1 then p.w i else 0) ≠ 1) :
    ∃ r, Tendsto (q p n) atTop (𝓝 r) ∧ (r = 1 ↔ mean p n ≤ 1) := by
  obtain ⟨_,_,r,l,least⟩ := limit p n
  refine ⟨r,l,?_⟩
  constructor
  · intro e
    by_contra! m
    have low : g p n 0 ≤ 1 := by
      have z := identity p n 0
      have u : 0 ≤ f p n 0 := sum_nonneg fun i _ =>
        mul_nonneg (p.pos i) (pow_nonneg le_rfl _)
      linarith
    have cont : Continuous (g p n) := by unfold g; fun_prop
    rw [← gOne] at m
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
      (show (1:ℝ) ∈ Set.Icc (g p n 0) (g p n 1) from ⟨low,m.le⟩)
    have lt := hx.2.lt_of_ne (by intro eq; subst x; exact m.ne ex.symm)
    exact lt.not_ge (e.symm.trans_le (least.2 (show x ∈ _ from ⟨hx,(fixed p n lt).mpr ex⟩)))
  · intro m
    exact least.1.1.2.eq_or_lt.resolve_right fun lt =>
      (below p n h m least.1.1.1 lt).ne ((fixed p n lt).mp least.1.2)
end Arche.Lessons.FiniteChance.GaltonWatson
