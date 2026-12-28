import Arche.Lessons.Next.N3Radicals.Star
import Arche.Lessons.MissingAlgebra.Parameters.NoFormula

/-! Continuation of the quintic roots. Products of permutations act from right to left,
while concatenation of paths is in chronological order. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared

open Set Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm cyc)

noncomputable section

def Acts (γ : Path (0 : ℂ) 0) (σ : Equiv.Perm ℂ) : Prop :=
  (∀ s, γ s ∈ B 5) ∧ ∀ x, (fam 5 0).IsRoot x → Moves 5 γ x (σ x)

variable {α β : Path (0 : ℂ) 0} {σ τ : Equiv.Perm ℂ}

lemma Acts.dest (h : Acts α σ) {x : ℂ} (hx : (fam 5 0).IsRoot x) (y : ℂ) :
    Moves 5 α x y ↔ y = σ x :=
  ⟨fun m => moves_unique (by decide) h.1 m (h.2 x hx), fun e => e.symm ▸ h.2 x hx⟩

lemma Acts.trans (h : Acts α σ) (k : Acts β τ) : Acts (α.trans β) (τ * σ) := by
  refine ⟨trans_mem h.1 k.1, fun x hx => ?_⟩
  have hm := h.2 x hx
  obtain ⟨p, _, hp, hf⟩ := hm
  have hy : (fam 5 0).IsRoot (σ x) := by simpa [hp] using hf 1
  exact moves_trans id (h.2 x hx) (k.2 _ hy)

lemma Acts.symm (h : Acts α σ) : Acts α.symm σ⁻¹ := by
  have hv : ∀ s, α.symm s ∈ B 5 := fun s => h.1 _
  refine ⟨hv, fun y hy => ?_⟩
  obtain ⟨x, m, hx⟩ := moves_exists (by decide) hv hy
  have r : Moves 5 α.symm.symm x y := moves_symm id (α := α.symm) m
  rw [Path.symm_symm] at r
  have e := (h.dest hx _).mp r
  rw [show σ⁻¹ y = x by simp [e]]
  exact m

lemma Acts.comm (h : Acts α σ) (k : Acts β τ) :
    Acts (comm α β) (τ⁻¹ * (σ⁻¹ * (τ * σ))) :=
  ((h.trans k).trans h.symm).trans k.symm

lemma swap_comm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : Acts α (Equiv.swap 0 a)) (k : Acts β (Equiv.swap 0 b)) :
    Acts (comm α β) (cyc 0 b a) := by
  have e : (Equiv.swap (0 : ℂ) b)⁻¹ * ((Equiv.swap (0 : ℂ) a)⁻¹ *
      (Equiv.swap 0 b * Equiv.swap 0 a)) = cyc 0 b a := by
    ext x
    by_cases h0 : x = 0
    · simp [cyc, h0, ha, ha.symm, hb.symm, hab, Equiv.swap_apply_def]
    by_cases h1 : x = a
    · simp [cyc, h1, hb, hab.symm, Equiv.swap_apply_def]
    by_cases h2 : x = b
    · simp [cyc, h2, ha, hb, hab, hab.symm, Equiv.swap_apply_def]
    simp [cyc, Equiv.swap_apply_def, h0, h1, h2]
  rw [← e]
  exact h.comm k

/-- All the stated exchanges hold on a common interval of radii. -/
lemma exchanges : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ ω : ℂ, ω^4 = 1 →
    Acts (loop 5 ω ε) (Equiv.swap 0 (ω * rad 5)) := by
  obtain ⟨d, hd, H⟩ := exchange (n := 5) (by decide)
  refine ⟨d, hd, fun ε he he' ω hw => ?_⟩
  obtain ⟨ok, p, q, r⟩ := H ε he he' ω hw
  refine ⟨ok, fun x hx => ?_⟩
  by_cases h : x = 0
  · rw [h, Equiv.swap_apply_left]; exact p
  by_cases k : x = ω * rad 5
  · rw [k, Equiv.swap_apply_right]; exact q
  rw [Equiv.swap_apply_of_ne_of_ne h k]
  exact r x hx h k

lemma rad_ne : (rad 5 : ℂ) ≠ 0 := by
  exact_mod_cast (zero_lt_one.trans (one_lt_rad (n := 5) (by decide))).ne'

/-! A logarithmic increment is measured by a continuous lift through exp.
In particular it need not be the difference of the two principal logarithms. -/

open Complex
local notation "J" => unitInterval

local instance : ContractibleSpace J :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

local instance : LocallyPathConnectedSpace J :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

def Inc (f : J → ℂ) (d : ℂ) : Prop :=
  ∃ l : C(J, ℂ), (∀ s, exp (l s) = f s) ∧ l 1 - l 0 = d

/-- A path in the nonzero part of the range, lifted through P. -/
def Lift {a b : ℂ} (P : ℂ → ℂ) (f : J → ℂ) (u : Path a b) : Prop :=
  ∀ s, P (u s) = f s ∧ f s ≠ 0

/-- Simultaneous continuation of u² = F(t), H(v) = G(u). We keep the paths, not
just the algebraic relations at their endpoints. H is the square or exponential. -/
def Travel {x y : ℂ} (F G H : ℂ → ℂ) (γ : Path x y) (a v b w : ℂ) : Prop :=
  ∃ u : Path a b, ∃ l : Path v w,
    Lift (· ^ 2) (F ∘ γ) u ∧ Lift H (G ∘ u) l

section
variable {f g : J → ℂ} {d e : ℂ}

lemma Inc.any (hf : Continuous f) (hn : ∀ s, f s ≠ 0) : ∃ d, Inc f d := by
  obtain ⟨l, ⟨_, hl⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (a₀ := 0) (e₀ := log (f 0)) (exp_log (hn 0)) hn
  exact ⟨_, l, fun s => congrFun hl s, rfl⟩

lemma Inc.nz (h : Inc f d) (s : J) : f s ≠ 0 := by
  obtain ⟨l, hl, _⟩ := h
  rw [← hl s]
  exact exp_ne_zero _

lemma Inc.mul (hf : Inc f d) (hg : Inc g e) : Inc (fun s => f s * g s) (d + e) := by
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨v, hv, rfl⟩ := hg
  refine ⟨u + v, fun s => ?_, ?_⟩
  · rw [add_apply, exp_add, hu, hv]
  · simp only [add_apply]; ring

lemma Inc.div (hf : Inc f d) (hg : Inc g e) : Inc (fun s => f s / g s) (d - e) := by
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨v, hv, rfl⟩ := hg
  refine ⟨u - v, fun s => ?_, ?_⟩
  · rw [sub_apply, exp_sub, hu, hv]
  · simp only [sub_apply]; ring

lemma Inc.const {z : ℂ} (hz : z ≠ 0) : Inc (fun _ => z) 0 :=
  ⟨ContinuousMap.const J (log z), fun _ => exp_log hz, sub_self _⟩

lemma Inc.right (hf : Continuous f) (h : ∀ s, 0 < (f s).re) :
    Inc f (log (f 1) - log (f 0)) := by
  have hc : Continuous (log ∘ f) := continuous_iff_continuousAt.2 fun s =>
    (continuousAt_clog (Or.inl (h s))).comp hf.continuousAt
  exact ⟨⟨_, hc⟩, fun s => exp_log (by
    intro hz; have := h s; rw [hz, zero_re] at this; exact lt_irrefl _ this), rfl⟩

lemma Inc.closed (hf : Continuous f) (h : ∀ s, 0 < (f s).re) (he : f 1 = f 0) :
    Inc f 0 := by simpa [he] using Inc.right hf h

lemma pos_ne {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ h

lemma posSqrt {z : ℂ} (h : 0 < z.re) : 0 < z.sqrt.re := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp <;> positivity

lemma uniquePos {u v : ℂ} (h : u^2 = v^2) (hu : 0 < u.re) (hv : 0 < v.re) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
  · exact e
  · rw [e, neg_re] at hu
    linarith

lemma rightRoot {a : ℂ} (hf : Continuous f) (h : ∀ s, 0 < (f s).re)
    (ha : 0 < a.re) (h₀ : a^2 = f 0) (h₁ : a^2 = f 1) :
    ∃ u : Path a a, Lift (· ^ 2) f u ∧ ∀ s, 0 < (u s).re := by
  have hc : Continuous (Complex.sqrt ∘ f) := continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_sqrt (Or.inl (h s).le)).comp hf.continuousAt
  have hs (s : J) : (f s).sqrt ^ 2 = f s := by simp [Complex.sqrt]
  refine ⟨⟨⟨_, hc⟩, uniquePos ((hs 0).trans h₀.symm) (posSqrt (h 0)) ha,
      uniquePos ((hs 1).trans h₁.symm) (posSqrt (h 1)) ha⟩, fun s =>
        ⟨hs s, pos_ne (h s)⟩, fun s => posSqrt (h s)⟩

lemma Inc.linear (z : ℂ) : Inc (fun s => exp (z * s.val)) z :=
  ⟨⟨fun s => z*s.val, by fun_prop⟩, fun _ => rfl, by simp⟩

lemma Inc.logPath (h : Inc f d) {v w : ℂ} (hv : exp v = f 0) (hw : v + d = w) :
    ∃ l : Path v w, Lift exp f l := by
  have hn := h.nz
  obtain ⟨u, hu, rfl⟩ := h
  let L : C(J, ℂ) := ⟨fun s => v + (u s - u 0), by fun_prop⟩
  refine ⟨⟨L, by simp [L], hw⟩, fun s => ⟨?_, hn s⟩⟩
  change exp (v + (u s - u 0)) = _
  rw [exp_add, exp_sub, hu, hu, hv, mul_div_cancel₀ _ (hn 0)]

lemma Inc.rootPath (h : Inc f d) {v w : ℂ} (hv : v^2 = f 0) (hw : v * exp (d/2) = w) :
    ∃ u : Path v w, Lift (· ^ 2) f u := by
  have hn := h.nz
  obtain ⟨l, hl, rfl⟩ := h
  let u : C(J, ℂ) := ⟨fun s => v * exp ((l s - l 0)/2), by fun_prop⟩
  refine ⟨⟨u, by simp [u], hw⟩, fun s => ⟨?_, hn s⟩⟩
  change (v * exp ((l s - l 0)/2))^2 = _
  rw [mul_pow, hv, ← exp_ofNat_mul, mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
    exp_sub, hl, hl, mul_div_cancel₀ _ (hn 0)]

lemma Inc.turn {c : ℂ} (hc : c ≠ 0) :
    Inc (fun s => c * exp (2 * Real.pi * s.val * I)) (2 * Real.pi * I) := by
  have h := (Inc.const hc).mul (Inc.linear (2 * Real.pi * I))
  rw [zero_add] at h
  convert h using 1
  funext s
  rw [mul_right_comm (2 * Real.pi : ℂ)]

end

section
variable {x y z a b c v w r : ℂ} {F G H : ℂ → ℂ} {γ : Path x y} {δ : Path y z}

lemma Lift.endpoints {f : J → ℂ} {u : Path a b} (h : Lift H f u) :
    H a = f 0 ∧ H b = f 1 := ⟨by simpa using (h 0).1, by simpa using (h 1).1⟩

lemma Lift.unique {f : J → ℂ} {u : Path a b} {p : Path a c}
    (cov : IsCoveringMapOn H {0}ᶜ) (h : Lift H f u) (k : Lift H f p) :
    (u : J → ℂ) = p := by
  have hc : Continuous f := by
    have e : f = H ∘ u := funext fun s => (h s).1.symm
    rw [e]
    exact cov.continuousOn.comp_continuous u.continuous fun s =>
      show H (u s) ≠ 0 by rw [(h s).1]; exact (h s).2
  have m := cov.existsUnique_continuousMap_lifts ⟨f, hc⟩ (a₀ := 0) (e₀ := a)
    h.endpoints.1 (fun s => (h s).2)
  have he := m.unique (y₁ := u.toContinuousMap) (y₂ := p.toContinuousMap)
    ⟨u.source, funext fun s => (h s).1⟩ ⟨p.source, funext fun s => (k s).1⟩
  exact congrArg DFunLike.coe he

lemma Travel.unique {b' w' : ℂ} (cov : IsCoveringMapOn H {0}ᶜ)
    (h : Travel F G H γ a v b w) (k : Travel F G H γ a v b' w') :
    b = b' ∧ w = w' := by
  obtain ⟨u, l, hu, hl⟩ := h
  obtain ⟨p, q, hp, hq⟩ := k
  have e := hu.unique (isCoveringMapOn_npow 2 (by norm_num)) hp
  rw [← e] at hq
  have ee := hl.unique cov hq
  exact ⟨by simpa using congrFun e 1, by simpa using congrFun ee 1⟩

lemma Travel.trans (h : Travel F G H γ a v b w) (k : Travel F G H δ b w c r) :
    Travel F G H (γ.trans δ) a v c r := by
  obtain ⟨u, l, hu, hl⟩ := h
  obtain ⟨p, q, hp, hq⟩ := k
  refine ⟨u.trans p, l.trans q, fun s => ?_, fun s => ?_⟩
  · simp only [Function.comp_apply, Path.trans_apply]
    split_ifs
    exacts [hu _, hp _]
  · simp only [Function.comp_apply, Path.trans_apply]
    split_ifs
    exacts [hl _, hq _]

lemma Travel.symm (h : Travel F G H γ a v b w) :
    Travel F G H γ.symm b w a v := by
  obtain ⟨u, l, hu, hl⟩ := h
  exact ⟨u.symm, l.symm, fun s => hu _, fun s => hl _⟩

lemma Travel.neg (h : Travel F G (· ^ 2) γ a v b w) :
    Travel F G (· ^ 2) γ a (-v) b (-w) := by
  obtain ⟨u, l, hu, hl⟩ := h
  refine ⟨u, ⟨⟨fun s => -l s, by fun_prop⟩, by simp, by simp⟩, hu, fun s => ?_⟩
  change (-l s)^2 = _ ∧ _
  rw [neg_sq]
  exact hl s

lemma Travel.add (h : Travel F G exp γ a v b w) (hr : exp r = 1) :
    Travel F G exp γ a (v+r) b (w+r) := by
  obtain ⟨u, l, hu, hl⟩ := h
  refine ⟨u, ⟨⟨fun s => l s + r, by fun_prop⟩, by simp, by simp⟩, hu, fun s => ?_⟩
  change exp (l s + r) = _ ∧ _
  rw [exp_add, hr, mul_one]
  exact hl s

/-- Out and back along the same stem cancel, whatever increment the stem has. -/
lemma Inc.stem {β : Path y y} {d : ℂ} (hc : Continuous (F ∘ γ))
    (hn : ∀ s, F (γ s) ≠ 0) (h : Inc (F ∘ β) d) :
    Inc (F ∘ ((γ.trans β).trans γ.symm)) d := by
  obtain ⟨e, he⟩ := Inc.any hc hn
  let r := log (F x)
  obtain ⟨p, hp⟩ := he.logPath (v := r) (w := r+e)
    (by simpa [r] using exp_log (show F x ≠ 0 by simpa using hn 0)) rfl
  have hj : exp (r+e) = F y := by simpa using hp.endpoints.2
  obtain ⟨q, hq⟩ := h.logPath (v := r+e) (w := r+e+d) (by simpa using hj) rfl
  have hD : exp d = 1 := by
    have h' : exp (r+e+d) = F y := by simpa using hq.endpoints.2
    rw [exp_add, ← hj] at h'
    exact (mul_left_cancel₀ (exp_ne_zero _) (h'.trans (mul_one _).symm))
  let p' : Path (r+e+d) (r+d) :=
    ⟨⟨fun s => p.symm s + d, by fun_prop⟩, by simp, by simp⟩
  let l := (p.trans q).trans p'
  refine ⟨l.toContinuousMap, fun s => ?_, ?_⟩
  · change exp (((p.trans q).trans p') s) = F (((γ.trans β).trans γ.symm) s)
    simp only [Path.trans_apply]
    split_ifs
    · exact (hp _).1
    · exact (hq _).1
    · change exp (p.symm _ + d) = _
      rw [exp_add, hD, mul_one]
      exact (hp _).1
  · change l 1 - l 0 = _
    rw [l.target, l.source, add_sub_cancel_left]

end

/-! Holomorphic germs are represented by functions modulo equality on a neighbourhood. -/

open Filter Topology

structure Along (γ : J → ℂ) (U : J → ℂ → ℂ) : Prop where
  an : ∀ s, AnalyticAt ℂ (U s) (γ s)
  near : ∀ s, ∀ᶠ t in 𝓝 s, U t =ᶠ[𝓝 (γ t)] U s

def Follows {x y : ℂ} (γ : Path x y) (f g : ℂ → ℂ) : Prop :=
  ∃ U, Along γ U ∧ U 0 =ᶠ[𝓝 x] f ∧ U 1 =ᶠ[𝓝 y] g

def Regular (P : ℂ → ℂ) : Prop :=
  ∀ z, P z ≠ 0 → AnalyticAt ℂ P z ∧ deriv P z ≠ 0

def Sheet (P F : ℂ → ℂ) (x v : ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f x ∧ f x = v ∧ P ∘ f =ᶠ[𝓝 x] F

def Pair (F G H : ℂ → ℂ) (x a v : ℂ) (f g : ℂ → ℂ) : Prop :=
  Sheet (· ^ 2) F x a f ∧ Sheet H (G ∘ f) x v g

section Cycles

variable {X : Type*} [DecidableEq X] {p q r s t : X}

lemma rev_cycle (hpq : p ≠ q) (hpr : p ≠ r) : (cyc p q r)⁻¹ = cyc p r q := by
  rw [cyc, cyc, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  apply mul_right_cancel (b := Equiv.swap q r)
  rw [Equiv.swap_mul_swap_mul_swap hpq hpr, Equiv.swap_comm r p,
    Equiv.swap_comm r q, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- First (p s r), then (p t q), then the two inverse trips in that same order. -/
lemma chronological (h : [p,q,r,s,t].Nodup) :
    (cyc p t q)⁻¹ * ((cyc p s r)⁻¹ * (cyc p t q * cyc p s r)) = cyc p q r := by
  have hh : [p,q,r,t,s].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    grind
  have h' := Arche.Lessons.MissingAlgebra.Parameters.NoFormula.three_cycle hh
  have hp := (List.nodup_cons.mp h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
  rw [← rev_cycle hp.2.2.2 hp.1, ← rev_cycle hp.2.2.1 hp.2.1, inv_inv, inv_inv] at h'
  rw [h', mul_assoc, mul_assoc]

end Cycles

/-! A countable family of discs, for following germs and for counting formula values. -/

abbrev Disc := ℕ × ℚ
def disc (d : Disc) : Set ℂ := Metric.ball (TopologicalSpace.denseSeq ℂ d.1) (d.2 : ℝ)
abbrev Chart := Set ℂ × (ℂ → ℂ)

/-- Expressions are finite trees obtained by unfolding the earlier-line references of
a formula. The index is an upper bound on the number of choices on any one branch.
Equality on D forgets any arbitrary values used to represent functions off their disc. -/
inductive Line (D : Set ℂ) : ℕ → (ℂ → ℂ) → Prop
  | num {n} (z : ℂ) : Line D n (fun _ => z)
  | var {n} : Line D n id
  | add {n f g} : Line D n f → Line D n g → Line D n (fun z => f z + g z)
  | sub {n f g} : Line D n f → Line D n g → Line D n (fun z => f z - g z)
  | mul {n f g} : Line D n f → Line D n g → Line D n (fun z => f z * g z)
  | div {n f g} : Line D n f → Line D n g → (∀ z ∈ D, g z ≠ 0) →
      Line D n (fun z => f z / g z)
  | entire {n f} {φ : ℂ → ℂ} : Line D n f → Differentiable ℂ φ → Line D n (φ ∘ f)
  | root {n f g} (m : ℕ) : 0 < m → Line D n f → AnalyticOnNhd ℂ g D →
      (∀ z ∈ D, g z ^ m = f z) → Line D (n+1) g
  | log {n f g} : Line D n f → AnalyticOnNhd ℂ g D →
      (∀ z ∈ D, exp (g z) = f z) → Line D (n+1) g
  | integral {n f} {g : ℂ → ℂ} : Line D n f → (∀ z ∈ D, HasDerivAt g (f z) z) → Line D (n+1) g
  | eq {n f g} : Line D n f → EqOn f g D → Line D n g
  | up {n f} : Line D n f → Line D (n+1) f

def Clear (E : Set ℂ) (γ : J → ℂ) := ∀ s, γ s ∉ E

/-- All paths are understood to lie in the complement of E, including the endpoints.
The return property is imposed only on the indicated iterated commutators. -/
def Works (D E : Set ℂ) (f : ℂ → ℂ) :=
  ∀ x ∈ D, ∀ {y : ℂ} (γ : Path x y), Clear E γ → ∃ g, Follows γ f g

def Returns (D E : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :=
  ∀ x ∈ D, ∀ γ ∈ Arche.Lessons.MissingAlgebra.Parameters.NoFormula.L x n,
    Clear E γ → Follows γ f f

def Good (D : Set ℂ) (n : ℕ) (f : ℂ → ℂ) :=
  AnalyticOnNhd ℂ f D ∧ ∃ E : Set ℂ, E.Countable ∧ Works D E f ∧ Returns D E n f

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
