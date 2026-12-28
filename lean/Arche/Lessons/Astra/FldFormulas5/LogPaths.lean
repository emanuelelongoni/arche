import Arche.Lessons.Astra.FldFormulas5.LogSheets
import Arche.Lessons.Approximation.Kronecker

/-! Independent integer increments of the logarithms along paths. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas5.LogPaths
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas5.Shared

open Arche.Lessons.Astra.FldFormulas5.LogSheets

variable {a b c : ℂ} {p : Path a b} {q : Path b c}
    {W Z : Branch} {A B C : Vals} {m : Turns} {s : Set ℂ}

def plus (B : Vals) (m : Turns) : Vals := fun j => B j + m j

/-- A path in the four exponential coverings, with prescribed endpoints. -/
def Trip (p : Path a b) (A B : Vals) :=
  ∀ j, ∃ l : Path (A j) (B j), ∀ t, E (l t) = arg j (p t)

lemma Trip.trans (h : Trip p A B) (k : Trip q B C) : Trip (p.trans q) A C := by
  intro j
  obtain ⟨l, hl⟩ := h j
  obtain ⟨r, hr⟩ := k j
  refine ⟨l.trans r, fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hl _
  · exact hr _

lemma Trip.translate (h : Trip p A B) (m : Turns) : Trip p (plus A m) (plus B m) := by
  intro j
  obtain ⟨l, hl⟩ := h j
  exact ⟨⟨⟨fun t => l t + m j, by fun_prop⟩, by simp [plus], by simp [plus]⟩,
    fun t => (E_add _ _).trans (hl t)⟩

lemma trip_of_change (h : ∀ j, E (A j) = arg j a) {d : Vals}
    (c : ∀ j, Change p (pole j) (d j)) :
    Trip p A (fun j => A j + d j / period) := by
  intro j
  obtain ⟨_, v, e⟩ := c j
  refine ⟨⟨⟨fun t => A j + v t / period, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  change Complex.exp (period * (A j + v t / period)) = _
  rw [mul_add, mul_div_cancel₀ _ period_ne, Complex.exp_add, show
    Complex.exp (period * A j) = arg j a from h j]
  have n := pole_ne j
  unfold arg
  field_simp
  linear_combination -(e t)

lemma lift_path (h : ∀ j, E (A j) = arg j a) (ok : Misses p poles) :
    ∃ B, Trip p A B := by
  choose d hd using fun j => Change.exists_of_ne (p := p) (x := pole j) (fun t => off (ok t) j)
  exact ⟨_, trip_of_change h hd⟩

lemma lift_loop {l : Path a a} (h : ∀ j, E (A j) = arg j a)
    (w : ∀ j, Winds l (pole j) (m j)) : Trip l A (plus A m) := by
  have t := trip_of_change h (p := l) (d := fun j => m j * period) w
  unfold plus
  simpa only [mul_div_cancel_right₀ _ period_ne] using t

lemma within_branch (p : Path a b) (h : ∀ t, Sheets W (p t)) :
    Trip p (values W a) (values W b) := by
  intro j
  have cont : Continuous (W j ∘ p) := continuous_iff_continuousAt.mpr fun t =>
    (h t j).1.continuousAt.comp p.continuous.continuousAt
  exact ⟨⟨⟨_, cont⟩, by simp [values], by simp [values]⟩, fun t => (h t j).val⟩

structure Along (p : Path a b) (W : Branch) (G : I → Branch) : Prop where
  live : ∀ j, Live p (fun t => G t j)
  steps : ∀ t, Sheets (G t) (p t)
  start : ∀ j, G 0 j =ᶠ[𝓝 a] W j

lemma Trip.realize (h : Trip p (values W a) B) (ha : Sheets W a) :
    ∃ G, Along p W G ∧ values (G 1) b = B := by
  choose l hl using h
  choose V hv val ev using fun j => (Live.fixed p (fun t => darg j (p t))).lift
    (F := E) (l j).continuous (hl j) (fun t => reg _)
  let G : I → Branch := fun t j => V j t
  have k (t) : Sheets (G t) (p t) := fun j => ⟨(hv j).an t, ev j t⟩
  refine ⟨G, ⟨hv, k, fun j => ?_⟩, ?_⟩
  · have st := k 0 j
    have e := val j 0
    rw [p.source] at st e
    exact st.germ (ha j) (e.trans (l j).source)
  · funext j
    have e := val j 1
    rw [p.target] at e
    exact e.trans (l j).target

lemma Along.sum {G : I → Branch} (h : Along p W G) : Live p (fun t => Y (G t)) :=
  (((h.live 0).add ((Live.const _ _).mul (h.live 1))).add
    ((Live.const _ _).mul (h.live 2))).add ((Live.const _ _).mul (h.live 3))

lemma Trip.carries (h : Trip p (values W a) (values Z b)) (ha : Sheets W a) (hb : Sheets Z b) :
    (∀ j, Carries p (W j) (Z j)) ∧ Carries p (Y W) (Y Z) := by
  obtain ⟨G, along, eq⟩ := h.realize ha
  have endp (j) : G 1 j =ᶠ[𝓝 b] Z j := by
    have e := along.steps 1 j
    rw [p.target] at e
    exact e.germ (hb j) (congrFun eq j)
  exact ⟨fun j => (along.live j).use (along.start j) (endp j),
    along.sum.use (y_germ along.start) (y_germ endp)⟩

lemma loop_action {l : Path a a} (h : Sheets W a) (w : ∀ j, Winds l (pole j) (m j)) :
    (∀ j, Carries l (W j) (fun z => W j z + m j)) ∧
    Carries l (Y W) (fun z => Y W z + shift m) := by
  have t : Trip l (values W a) (values (shifted W m) a) := lift_loop (fun j => (h j).val) w
  have c := t.carries h (h.translate m)
  rwa [show Y (shifted W m) = (fun z => Y W z + shift m) from funext (Y_shift W m)] at c

lemma connect (hs : s.Countable) (ha : a ∉ s) (hb : b ∉ s) : ∃ p : Path a b, Misses p s := by
  have conn := hs.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have joined := conn.joinedIn a ha b hb
  exact ⟨joined.somePath, joined.somePath_mem⟩

def turn (i : J) (k : ℤ) : Turns := fun j => if i = j then k else 0

/-- Choose a radius outside a countable set of distances, then attach a
stem in the complement. This works even if the set is dense. -/
lemma single (hs : s.Countable) (ha : a ∉ s ∪ poles) (i : J) (k : ℤ) :
    ∃ p : Path a a, Misses p (s ∪ poles) ∧ ∀ j, Winds p (pole j) (turn i k j) := by
  have ct := hs.union poles_fin.countable
  obtain ⟨r, nr, h, h'⟩ := ((ct.image fun z => dist z (pole i)).dense_compl ℝ).exists_mem_open
    (U := Ioo 0 1) isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  have safe : Misses (circle (pole i) r k) (s ∪ poles) :=
    fun t e => nr ⟨_, e, circle_dist k h t⟩
  have endp : pole i + r ∉ s ∪ poles := by simpa using safe 0
  obtain ⟨p, hp⟩ := connect ct ha endp
  refine ⟨_, (hp.trans safe).trans hp.rev, fun j => Winds.stem
    (fun t => off (fun e => hp t (.inr e)) j) ?_⟩
  by_cases eq : i = j
  · subst j
    simpa [turn] using around (pole i) h k
  · simpa [turn, eq] using no_turn h k (h'.trans_le (apart eq))

lemma loops (hs : s.Countable) (ha : a ∉ s ∪ poles) (m : Turns) :
    ∃ p : Path a a, Misses p (s ∪ poles) ∧ ∀ j, Winds p (pole j) (m j) := by
  choose p safe w using fun i => single hs ha i (m i)
  refine ⟨_, (((safe 0).trans (safe 1)).trans (safe 2)).trans (safe 3), fun j => ?_⟩
  have t := (((w 0 j).trans (w 1 j)).trans (w 2 j)).trans (w 3 j)
  fin_cases j <;> simpa [turn] using t

lemma one_turn {l : Path a a} (h : Sheets W a) (i : J) (w : ∀ j, Winds l (pole j) (turn i 1 j)) :
    Carries l (W i) (fun z => W i z + 1) ∧ ∀ j, j ≠ i → Carries l (W j) (W j) := by
  have c := (loop_action h w).1
  constructor
  · simpa [turn] using c i
  · intro j ne
    simpa [turn, ne.symm] using c j

lemma independent (h : Sheets W a) (hs : s.Countable) (ha : a ∉ s) (m : Turns) :
    ∃ p : Path a a, Misses p (s ∪ poles) ∧ (∀ j, Winds p (pole j) (m j)) ∧
      (∀ j, Carries p (W j) (fun z => W j z + m j)) ∧
      Carries p (Y W) (fun z => Y W z + shift m) := by
  obtain ⟨p, safe, w⟩ := loops hs (a := a) (by simp [ha, h.out]) m
  exact ⟨p, safe, w, loop_action h w⟩

lemma close_component {x u ε : ℝ} (hu : Irrational u) (hp : 0 < ε) :
    ∃ a b : ℤ, |(a : ℝ) + u*b - x| < ε := by
  obtain ⟨b, m, _, lo, hi⟩ :=
    Arche.Lessons.Approximation.Kronecker.subgroups hu (show x-ε < x+ε by linarith)
  refine ⟨-m, b, ?_⟩
  rw [Int.cast_neg, abs_lt]
  constructor <;> linarith

lemma dense_sums : Dense sums := by
  apply Metric.dense_iff.mpr
  intro z ε he
  have h3 : Irrational (Real.sqrt 3) := by
    simpa using (by decide : Nat.Prime 3).irrational_sqrt
  obtain ⟨a, b, hr⟩ := close_component (x := z.re) irrational_sqrt_two (half_pos he)
  obtain ⟨c, d, hi⟩ := close_component (x := z.im) h3 (half_pos he)
  let m : Turns := ![a,b,c,d]
  refine ⟨shift m, ?_, m, rfl⟩
  rw [mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  have h : |(a : ℝ) + Real.sqrt 2*b - z.re| + |(c : ℝ) + Real.sqrt 3*d - z.im| < ε :=
    by linarith
  simpa [shift, m] using h

lemma negative (m : Turns) : shift (-m) = -shift m := by
  simp only [shift, Pi.neg_apply, Int.cast_neg]
  ring

end Arche.Lessons.Astra.FldFormulas5.LogPaths
