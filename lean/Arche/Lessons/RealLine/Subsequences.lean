import Mathlib
import Arche.Lessons.RealLine.Sequences

namespace Arche.Lessons.RealLine.Subsequences
open Filter Set Topology Bounds Sequences

def Often (P : ℕ → Prop) := ∀ N, ∃ n > N, P n

lemma selectTerms (P : ℕ → ℕ → Prop) (h : ∀ k, Often (P k)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, P k (f k) := by
  unfold Often at h
  choose g hg using h
  let f : ℕ → ℕ := Nat.rec (g 0 0) (fun k i => g (k+1) i)
  refine ⟨f, strictMono_nat_of_lt_succ (fun k => (hg (k+1) (f k)).1), ?_⟩
  rintro (_|k)
  · exact (hg 0 0).2
  · exact (hg (k+1) (f k)).2

variable {a b : ℝ} (x : ℕ → ℝ)

def Conclusion (a b : ℝ) :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ s ∈ Icc a b, Tendsto (x ∘ f) atTop (𝓝 s)

/-- ana.line.bolzano-weierstrass.proof-by-a-supremum — levels exceeded infinitely often. -/
theorem levels (h : ∀ n, x n ∈ Icc a b) : Conclusion x a b := by
  let S := {t : ℝ | Often (fun n => t < x n)}
  have low (t : ℝ) (ht : t < a) : t ∈ S :=
    fun N => ⟨N+1, Nat.lt_succ_self _, ht.trans_le (h _).1⟩
  have high : b ∈ upperBounds S := by
    intro t ht
    obtain ⟨n,_,hn⟩ := ht 0
    exact hn.le.trans (h n).2
  let s := sSup S
  have hs : IsLUB S s := isLUB_csSup ⟨a-1,low _ (by linarith)⟩ ⟨b,high⟩
  have loc : s ∈ Icc a b := by
    refine ⟨?_, hs.2 high⟩
    by_contra! bad
    linarith [hs.1 (low ((s+a)/2) (by linarith))]
  have near (e : ℝ) (he : 0 < e) : Often (fun n => |x n-s| < e) := by
    obtain ⟨t,ht,lo,_⟩ := hs.exists_between (sub_lt_self _ he)
    have out : ¬ Often (fun n => s+e/2 < x n) := by
      intro hin
      have := hs.1 (show s+e/2 ∈ S from hin)
      linarith
    unfold Often at out
    push Not at out
    obtain ⟨M,hM⟩ := out
    intro N
    obtain ⟨n,hn,gt⟩ := ht (max M N)
    have up := hM n ((le_max_left M N).trans_lt hn)
    exact ⟨n,(le_max_right M N).trans_lt hn,abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨f,hf,close⟩ := selectTerms (fun k n => |x n-s| < 1 / ((k : ℝ)+1))
    (fun k => near _ (by positivity))
  refine ⟨f,hf,s,loc,Metric.tendsto_atTop.2 ?_⟩
  intro e he
  obtain ⟨N,hN,small⟩ := arch.2 e he
  refine ⟨N,fun k hk => ?_⟩
  rw [Real.dist_eq, Function.comp_apply]
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have le : (N : ℝ) ≤ k := by exact_mod_cast hk
  exact (close k).trans ((one_div_lt_one_div_of_lt p (by linarith : (N : ℝ) < k+1)).trans small)

lemma peakChoice : ∃ f : ℕ → ℕ, StrictMono f ∧
    (Antitone (x ∘ f) ∨ Monotone (x ∘ f)) := by
  let peak := fun n => ∀ m > n, x m ≤ x n
  by_cases inf : Often peak
  · obtain ⟨f,hf,hp⟩ := selectTerms (fun _ => peak) (fun _ => inf)
    exact ⟨f,hf,Or.inl (antitone_nat_of_succ_le fun i => hp i _ (hf (Nat.lt_succ_self _)))⟩
  · unfold Often peak at inf
    push Not at inf
    obtain ⟨N,hN⟩ := inf
    choose g hg using hN
    let F : ℕ → {n : ℕ // N < n} := Nat.rec ⟨N+1,by omega⟩
      (fun _ i => ⟨g i.val i.property, i.property.trans (hg i.val i.property).1⟩)
    let f := fun k => (F k).val
    have step (k : ℕ) : f k < f (k+1) ∧ x (f k) < x (f (k+1)) :=
      hg _ (F k).property
    exact ⟨f,strictMono_nat_of_lt_succ fun k => (step k).1,
      Or.inr (monotone_nat_of_le_succ fun k => (step k).2.le)⟩

/-- ana.line.bolzano-weierstrass.proof-by-peaks — descend from peaks or climb past them. -/
theorem peaks (h : ∀ n, x n ∈ Icc a b) : Conclusion x a b := by
  obtain ⟨f,hf,m⟩ := peakChoice x
  let y := x ∘ f
  have lo : a ∈ lowerBounds (range y) := by rintro _ ⟨n,rfl⟩; exact (h _).1
  have hi : b ∈ upperBounds (range y) := by rintro _ ⟨n,rfl⟩; exact (h _).2
  refine ⟨f,hf,?_⟩
  rcases m with down|up
  · have hs := isGLB_csInf (range_nonempty y) ⟨a,lo⟩
    exact ⟨_,⟨hs.2 lo,(hs.1 (mem_range_self 0)).trans (h (f 0)).2⟩,
      (monotoneLimits y).2 down ⟨a,lo⟩⟩
  · have hs := isLUB_csSup (range_nonempty y) ⟨b,hi⟩
    exact ⟨_,⟨(h (f 0)).1.trans (hs.1 (mem_range_self 0)),hs.2 hi⟩,
      (monotoneLimits y).1 up ⟨b,hi⟩⟩

def Rich := {p : ℝ × ℝ // Often (fun n => x n ∈ Icc p.1 p.2)}

lemma halve (p : Rich x) : ∃ q : Rich x,
    (q.val = (p.val.1,(p.val.1+p.val.2)/2) ∨
     q.val = ((p.val.1+p.val.2)/2,p.val.2)) := by
  let c := (p.val.1+p.val.2)/2
  by_cases left : Often (fun n => x n ∈ Icc p.val.1 c)
  · exact ⟨⟨(p.val.1,c),left⟩,Or.inl rfl⟩
  have right : Often (fun n => x n ∈ Icc c p.val.2) := by
    unfold Often at left
    push Not at left
    obtain ⟨M,hM⟩ := left
    intro N
    obtain ⟨n,hn,mem⟩ := p.property (max M N)
    refine ⟨n,(le_max_right M N).trans_lt hn,?_,mem.2⟩
    by_contra! lt
    exact hM n ((le_max_left M N).trans_lt hn) ⟨mem.1,lt.le⟩
  exact ⟨⟨(c,p.val.2),right⟩,Or.inr rfl⟩

/-- ana.line.bolzano-weierstrass.proof-by-bisection — iterate a rich closed half. -/
theorem bisection (h : ∀ n, x n ∈ Icc a b) : Conclusion x a b := by
  choose half spec using halve x
  let first : Rich x := ⟨(a,b),fun N => ⟨N+1,by omega,h _⟩⟩
  let I : ℕ → Rich x := Nat.rec first (fun _ p => half p)
  let l := fun k => (I k).val.1
  let r := fun k => (I k).val.2
  have many (k : ℕ) : Often (fun n => x n ∈ Icc (l k) (r k)) := (I k).property
  have ne (k : ℕ) : l k ≤ r k := by
    obtain ⟨_,_,u,v⟩ := many k 0
    exact u.trans v
  have step (k : ℕ) : l k ≤ l (k+1) ∧ r (k+1) ≤ r k ∧
      r (k+1)-l (k+1) = (r k-l k)/2 := by
    have le : (I k).val.1 ≤ (I k).val.2 := ne k
    change (I k).val.1 ≤ (half (I k)).val.1 ∧ (half (I k)).val.2 ≤ (I k).val.2 ∧
      (half (I k)).val.2 - (half (I k)).val.1 = ((I k).val.2 - (I k).val.1)/2
    rcases spec (I k) with e|e <;> rw [e] <;> dsimp <;> constructor
      <;> first | linarith | constructor <;> linarith
  have nest (k : ℕ) : Icc (l (k+1)) (r (k+1)) ⊆ Icc (l k) (r k) :=
    fun _ ht => ⟨(step k).1.trans ht.1,ht.2.trans (step k).2.1⟩
  obtain ⟨s,hs,_⟩ := nested l r ne nest
  obtain ⟨f,hf,inside⟩ := selectTerms (fun k n => x n ∈ Icc (l (k+1)) (r (k+1)))
    (fun k => many (k+1))
  have width (k : ℕ) : r k-l k = (b-a)/2^k := by
    induction k with
    | zero => change b-a = (b-a)/(2:ℝ)^0; simp
    | succ k ih => rw [(step k).2.2,ih,pow_succ, div_mul_eq_div_div]
  have err (k : ℕ) : |x (f k)-s| ≤ (b-a)/2^(k+1) := by
    rw [← width,abs_le]
    constructor <;> linarith [(inside k).1,(inside k).2,(hs (k+1)).1,(hs (k+1)).2]
  refine ⟨f,hf,s,hs 0,Metric.tendsto_atTop.2 ?_⟩
  intro e he
  obtain ⟨N,hN⟩ := arch.1 ((b-a)/e)
  refine ⟨N,fun k hk => ?_⟩
  rw [Real.dist_eq,Function.comp_apply]
  have big : (N : ℝ) < 2^(k+1) := by
    exact_mod_cast lt_trans (Nat.lt_succ_of_le hk) (Nat.lt_two_pow_self (n := k+1))
  exact (err k).trans_lt ((div_lt_iff₀ (by positivity)).2
    (by linarith [(div_lt_iff₀ he).1 (hN.trans big)]))

/-- ana.line.cauchy.proof — a bounded tail, a finite prefix and a convergent subsequence. -/
theorem criterion : (∃ s, Tendsto x atTop (𝓝 s)) ↔
    ∀ e : ℝ, 0 < e → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < e := by
  constructor
  · rintro ⟨s,lim⟩ e he
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 lim (e/2) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [← Real.dist_eq]
    linarith [dist_triangle_right (x m) (x n) s,hN m hm,hN n hn]
  intro c
  have bounded : ∃ B, ∀ n, x n ∈ Icc (-B) B := by
    obtain ⟨N,hN⟩ := c 1 one_pos
    have tail (n : ℕ) (hn : N ≤ n) : |x n| ≤ |x N|+1 := by
      linarith [abs_sub_abs_le_abs_sub (x n) (x N),hN n hn N le_rfl]
    obtain ⟨C,hC⟩ := ((finite_Iio N).image (fun n => |x n|)).bddAbove
    refine ⟨max C (|x N|+1),fun n => abs_le.mp ?_⟩
    rcases lt_or_ge n N with hn|hn
    · exact le_max_of_le_left (hC (mem_image_of_mem _ hn))
    · exact le_max_of_le_right (tail n hn)
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨f,hf,s,_,lim⟩ := peaks x hB
  refine ⟨s,Metric.tendsto_atTop.2 ?_⟩
  intro e he
  obtain ⟨N,hN⟩ := c (e/2) (by positivity)
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.1 lim (e/2) (by positivity)
  let k := max N K
  have large : N ≤ f k := (le_max_left N K).trans (hf.id_le k)
  have close : dist (x (f k)) s < e/2 := hK k (le_max_right _ _)
  refine ⟨N,fun n hn => ?_⟩
  have near := hN n hn (f k) large
  rw [← Real.dist_eq] at near
  linarith [dist_triangle (x n) (x (f k)) s]

end Arche.Lessons.RealLine.Subsequences
