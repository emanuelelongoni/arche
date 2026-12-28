import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Local

/-! Count the possible local functions, allowing every choice at each occurrence
of a logarithm or root. At a zero radicand only the value zero must be represented. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Values

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Local
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Branches (zeros small disc_convex disc_open)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines (good)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Formula (impossible)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs (power exponential)
open Arche.Lessons.ComplexDynamics.Koenigs (inverse)
open Set Filter Topology TopologicalSpace Complex

/-- All numerical values at t. Occurrences of the same expression can make
different choices. Cancellation does not license a division by zero. -/
inductive Value (t : ℂ) : ℂ → Prop
  | rat (q : ℚ) : Value t q
  | var : Value t t
  | add {a b} : Value t a → Value t b → Value t (a+b)
  | sub {a b} : Value t a → Value t b → Value t (a-b)
  | mul {a b} : Value t a → Value t b → Value t (a*b)
  | div {a b} : Value t a → Value t b → b ≠ 0 → Value t (a/b)
  | root {a v : ℂ} (m : ℕ) : 0 < m → Value t a → v^m = a → Value t v
  | log {a v : ℂ} : Value t a → exp v = a → Value t v
  | exponential {a} : Value t a → Value t (exp a)

abbrev Fn := ℂ → ℂ

def Covers (K : Set Fn) (P : Fn) :=
  ∀ v, P v ≠ 0 → ∃ k ∈ K, k (P v) = v ∧ AnalyticAt ℂ k (P v) ∧
    ∀ᶠ z in 𝓝 (P v), P (k z) = z

/-- Use a countable subcover in the plane of the *chosen value*. -/
lemma chartCount {P : Fn} (h : Regular P) : ∃ K : Set Fn, K.Countable ∧ Covers K P := by
  let S := {v | P v ≠ 0}
  let U (k : Fn) := {v | k (P v) = v ∧ AnalyticAt ℂ k (P v) ∧ ∀ᶠ z in 𝓝 (P v), P (k z) = z}
  have localChart (v : S) : ∃ k : Fn, U k ∈ 𝓝 v.val := by
    obtain ⟨a, d⟩ := h v v.2
    obtain ⟨k, ak, _, _, l, r⟩ := inverse a d
    exact ⟨k, l.and (a.continuousAt.eventually
      (ak.eventually_analyticAt.and (eventually_eventually_nhds.mpr r)))⟩
  choose k hk using localChart
  obtain ⟨T, ht, cov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover'
    (fun z hz => U (k ⟨z,hz⟩)) (fun z hz => hk ⟨z,hz⟩)
  refine ⟨k '' T, ht.image k, fun v hv => ?_⟩
  obtain ⟨i, hi, h'⟩ := mem_iUnion₂.mp (cov hv)
  exact ⟨k i, mem_image_of_mem k hi, h'⟩

lemma allCharts :
    ∃ K : Set Fn, K.Countable ∧ Covers K exp ∧ ∀ m : ℕ, 0 < m → Covers K (· ^ m) := by
  obtain ⟨A, ha, e⟩ := chartCount exponential
  choose B hb b using fun m : ℕ => chartCount (power (Nat.succ_pos m))
  refine ⟨A ∪ ⋃ m, B m, ha.union (countable_iUnion hb), ?_, ?_⟩
  · intro v hv
    obtain ⟨k, hk, h⟩ := e v hv
    exact ⟨k, Or.inl hk, h⟩
  · rintro (_|m) hm v hv
    · exact (lt_irrefl _ hm).elim
    obtain ⟨k, hk, h⟩ := b m v hv
    exact ⟨k, Or.inr (mem_iUnion.mpr ⟨m,hk⟩), h⟩

/-- A countable library of raw functions, with no universal domain
assumption. The predicate Here certifies a disc of use at the given point. -/
noncomputable def stage (K : Set Fn) : ℕ → Set Fn
  | 0 => insert id (range (fun q : ℚ => fun _ : ℂ => (q : ℂ)))
  | n+1 =>
    let A := stage K n
    A ∪ (image2 (fun f g z => f z + g z) A A ∪
      image2 (fun f g z => f z - g z) A A ∪
      image2 (fun f g z => f z * g z) A A ∪
      image2 (fun f g z => f z / g z) A A ∪
      (fun f => exp ∘ f) '' A ∪ image2 (fun k f => k ∘ f) K A)

noncomputable def library (K : Set Fn) := ⋃ n, stage K n

variable {K : Set Fn} {f g P : Fn} {t v : ℂ}

lemma count (hk : K.Countable) : (library K).Countable := by
  refine countable_iUnion fun n => ?_
  induction n with
  | zero => exact (countable_range _).insert _
  | succ n ih =>
    exact ih.union (((((ih.image2 ih _).union (ih.image2 ih _)).union (ih.image2 ih _)).union
      (ih.image2 ih _)).union (ih.image _ ) |>.union (hk.image2 ih _))

lemma mono : Monotone (stage K) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

lemma same (hf : f ∈ library K) (hg : g ∈ library K) :
    ∃ n, f ∈ stage K n ∧ g ∈ stage K n := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hf
  obtain ⟨m, hm⟩ := mem_iUnion.mp hg
  exact ⟨max n m, mono (le_max_left _ _) hn, mono (le_max_right _ _) hm⟩

def Represented (K : Set Fn) (t v : ℂ) := ∃ f ∈ library K, Here t f ∧ f t = v

lemma chooseBranch (c : Covers K P) (nz : P v ≠ 0) (h : Represented K t (P v))
    (step : ∀ {D n f g}, Line D n f → AnalyticOnNhd ℂ g D →
      (∀ z ∈ D, P (g z) = f z) → Line D (n+1) g) : Represented K t v := by
  obtain ⟨f, hf, a, e⟩ := h
  obtain ⟨n, hn⟩ := mem_iUnion.mp hf
  obtain ⟨k, hk, kv, ak, r⟩ := c v nz
  rw [← e] at kv ak r
  have sh : Sheet P f t v (k ∘ f) := ⟨ak.comp a.an, kv, a.an.continuousAt.eventually r⟩
  exact ⟨_, mem_iUnion.mpr ⟨n+1, Or.inr (Or.inr (mem_image2.mpr ⟨k,hk,f,hn,rfl⟩))⟩,
    a.sheet sh step, kv⟩

lemma rational (K : Set Fn) (t : ℂ) (q : ℚ) : Represented K t q :=
  ⟨_, mem_iUnion.mpr ⟨0, Or.inr ⟨q,rfl⟩⟩, Here.num _, rfl⟩

lemma realize (ce : Covers K exp) (cp : ∀ m : ℕ, 0 < m → Covers K (· ^ m))
    (h : Value t v) : Represented K t v := by
  induction h with
  | rat q => exact rational _ _ q
  | var => exact ⟨id, mem_iUnion.mpr ⟨0, Or.inl rfl⟩, Here.var, rfl⟩
  | add _ _ u w =>
    obtain ⟨f, hf, a, rfl⟩ := u
    obtain ⟨g, hg, b, rfl⟩ := w
    obtain ⟨n, hn, hm⟩ := same hf hg
    refine ⟨_, mem_iUnion.mpr ⟨n+1, ?_⟩, a.add b, rfl⟩
    exact Or.inr (.inl (.inl (.inl (.inl (.inl (mem_image2.mpr ⟨f,hn,g,hm,rfl⟩))))))
  | sub _ _ u w =>
    obtain ⟨f, hf, a, rfl⟩ := u
    obtain ⟨g, hg, b, rfl⟩ := w
    obtain ⟨n, hn, hm⟩ := same hf hg
    refine ⟨_, mem_iUnion.mpr ⟨n+1, ?_⟩, a.sub b, rfl⟩
    exact Or.inr (.inl (.inl (.inl (.inl (.inr (mem_image2.mpr ⟨f,hn,g,hm,rfl⟩))))))
  | mul _ _ u w =>
    obtain ⟨f, hf, a, rfl⟩ := u
    obtain ⟨g, hg, b, rfl⟩ := w
    obtain ⟨n, hn, hm⟩ := same hf hg
    refine ⟨_, mem_iUnion.mpr ⟨n+1, ?_⟩, a.mul b, rfl⟩
    exact Or.inr (.inl (.inl (.inl (.inr (mem_image2.mpr ⟨f,hn,g,hm,rfl⟩)))))
  | div _ _ nz u w =>
    obtain ⟨f, hf, a, rfl⟩ := u
    obtain ⟨g, hg, b, rfl⟩ := w
    obtain ⟨n, hn, hm⟩ := same hf hg
    refine ⟨_, mem_iUnion.mpr ⟨n+1, ?_⟩, a.div b nz, rfl⟩
    exact Or.inr (.inl (.inl (.inr (mem_image2.mpr ⟨f,hn,g,hm,rfl⟩))))
  | exponential _ u =>
    obtain ⟨f, hf, a, rfl⟩ := u
    obtain ⟨n, hn⟩ := mem_iUnion.mp hf
    exact ⟨_, mem_iUnion.mpr ⟨n+1, Or.inr (.inl (.inr ⟨f,hn,rfl⟩))⟩,
      a.entire differentiable_exp, rfl⟩
  | log _ e u =>
    rw [← e] at u
    exact chooseBranch ce (exp_ne_zero _) u Line.log
  | @root a v m hm _ e u =>
    by_cases hz : v = 0
    · rw [hz]
      simpa using rational K t 0
    rw [← e] at u
    exact chooseBranch (cp m hm) (pow_ne_zero _ hz) u (Line.root m hm)


def Hit (f : Fn) (d : Disc) := {z ∈ disc d | (∃ n, Line (disc d) n f) ∧
  f z ^ 5 - 5 * f z + z = 0}

lemma hits (f : Fn) (d : Disc) : (Hit f d).Countable := by
  rcases (Hit f d).eq_empty_or_nonempty with h | ⟨x, hx, ⟨n, hf⟩, _⟩
  · rw [h]; exact countable_empty
  have ne : (disc d).Nonempty := ⟨x,hx⟩
  have a := (good (disc_open d) (disc_convex d) ne hf).1
  let F := fun z => f z ^ 5 - 5 * f z + z
  have ha : AnalyticOnNhd ℂ F (disc d) := fun z hz =>
    (((a z hz).pow 5).sub (analyticAt_const.mul (a z hz))).add analyticAt_id
  have hn : ¬ EqOn F 0 (disc d) :=
    fun e => impossible (disc_open d) (disc_convex d) ne hf (fun _ hz => e hz)
  refine (Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Branches.zeros (disc_convex d).isPreconnected ha hn).mono ?_
  intro z hz
  exact ⟨hz.2.2, hz.1⟩

theorem almostEvery : {t : ℂ | ∃ v, Value t v ∧ v^5 - 5*v + t = 0}.Countable := by
  obtain ⟨K, hk, ce, cp⟩ := allCharts
  have h : (⋃ f ∈ library K, ⋃ d, Hit f d).Countable :=
    (count hk).biUnion fun f _ => countable_iUnion (hits f)
  refine h.mono ?_
  rintro t ⟨v, hv, e⟩
  obtain ⟨f, hf, ⟨D, hd, n, u⟩, rfl⟩ := realize ce cp hv
  obtain ⟨d, ht, s⟩ := small hd
  exact mem_iUnion₂.mpr ⟨f, hf, mem_iUnion.mpr ⟨d, ht, ⟨n, restrict u s⟩, e⟩⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Values
