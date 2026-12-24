import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Cocycles of degree one and two for a central subgroup

Auxiliary results for `Arche.Lessons.LieRings.VanishingCohomology`: the pieces of the inflation and
restriction sequence that are used there, for a central subgroup `X`, and the cohomology of a finite
cyclic group in the degrees one and two. All are proved with inhomogeneous cocycles.
-/

namespace Arche.Lessons.LieRings.VanishingShared

open groupCohomology Finset

/-- `H¹(G, A) = 0`: each cocycle of degree one is a coboundary. -/
def Van1 (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] : Prop :=
  ∀ f : G → A, IsCocycle₁ f → IsCoboundary₁ f

/-- `H²(G, A) = 0`: each cocycle of degree two is a coboundary. -/
def Van2 (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A] : Prop :=
  ∀ f : G × G → A, IsCocycle₂ f → IsCoboundary₂ f

section Cyclic

variable {G A : Type*} [Group G] [Finite G] [AddCommGroup A] [DistribMulAction G A]

/-- The norm `N a = ∑ g a`. -/
noncomputable def norm (G : Type*) {A : Type*} [Group G] [Finite G] [AddCommGroup A]
    [DistribMulAction G A] : A →+ A :=
  letI := Fintype.ofFinite G
  { toFun := fun a => ∑ g : G, g • a
    map_zero' := by simp
    map_add' := by simp [sum_add_distrib] }

theorem norm_apply [Fintype G] (a : A) : norm G a = ∑ g : G, g • a := by
  simp only [norm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr!

theorem smul_norm (g : G) (a : A) : g • norm G a = norm G a := by
  have := Fintype.ofFinite G
  rw [norm_apply, smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by simp [mul_smul]

theorem norm_smul (g : G) (a : A) : norm G (g • a) = norm G a := by
  have := Fintype.ofFinite G
  rw [norm_apply, norm_apply]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by simp [mul_smul]

/-- `a + xa + ⋯ + x^(n-1)a`. -/
def S (x : G) (a : A) (n : ℕ) : A := ∑ j ∈ range n, x ^ j • a

omit [Finite G] in
theorem S_add (x : G) (a : A) (n m : ℕ) : S x a (n + m) = S x a n + x ^ n • S x a m := by
  simp [S, sum_range_add, smul_sum, pow_add, mul_smul]

variable {x : G} (hx : ∀ g : G, g ∈ Subgroup.zpowers x)
include hx

theorem norm_eq_S (a : A) : norm G a = S x a (orderOf x) := by
  classical
  have := Fintype.ofFinite G
  rw [norm_apply, S, ← IsCyclic.image_range_orderOf hx, sum_image]
  intro i hi j hj h
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) h

theorem exists_pow (g : G) : ∃ n : ℕ, x ^ n = g := by
  have := hx g
  rw [← mem_powers_iff_mem_zpowers] at this
  exact this

omit [AddCommGroup A] [DistribMulAction G A] in
/-- A function of the exponent with the period `|x|` is a function on the cyclic group. -/
theorem descend (T : ℕ → A) (hT : ∀ n, T (n + orderOf x) = T n) :
    ∃ h : G → A, ∀ n, h (x ^ n) = T n := by
  choose e he using exists_pow hx
  refine ⟨fun g => T (e g), fun n => ?_⟩
  have h1 : e (x ^ n) ≡ n [MOD orderOf x] := pow_eq_pow_iff_modEq.1 (he _)
  have hp : Function.Periodic T (orderOf x) := hT
  change T (e (x ^ n)) = T n
  rw [← hp.map_mod_nat, ← hp.map_mod_nat n]
  exact congrArg T h1

/-- An element of norm zero is the value at `x` of a cocycle. -/
theorem exists_cocycle (a : A) (ha : norm G a = 0) : ∃ g : G → A, IsCocycle₁ g ∧ g x = a := by
  rw [norm_eq_S hx] at ha
  obtain ⟨g, hg⟩ := descend hx (S x a) fun n => by rw [S_add, ha, smul_zero, add_zero]
  refine ⟨g, fun u v => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := exists_pow hx u
    obtain ⟨m, rfl⟩ := exists_pow hx v
    rw [← pow_add, hg, hg, hg, S_add, add_comm]
  · simpa [S] using hg 1

/-- Two cocycles with the same value at the generator agree. -/
theorem cocycle_ext {g g' : G → A} (h : IsCocycle₁ g) (h' : IsCocycle₁ g') (e : g x = g' x) :
    g = g' := by
  funext u
  obtain ⟨n, rfl⟩ := exists_pow hx u
  induction n with
  | zero => rw [pow_zero, map_one_of_isCocycle₁ h, map_one_of_isCocycle₁ h']
  | succ n ih => rw [pow_succ, h, h', ih, e]

/-- The value at `x` of a cocycle has the norm zero. -/
theorem norm_cocycle {g : G → A} (hg : IsCocycle₁ g) : norm G (g x) = 0 := by
  have h (n : ℕ) : g (x ^ n) = S x (g x) n := by
    induction n with
    | zero => rw [pow_zero, map_one_of_isCocycle₁ hg]; rfl
    | succ n ih => rw [pow_succ, hg, ih, S, S, sum_range_succ, add_comm]
  rw [norm_eq_S hx, ← h, pow_orderOf_eq_one, map_one_of_isCocycle₁ hg]

/-- `H¹(G, A) = ker N / (x - 1)A`, in the form in which it is used. -/
theorem van1_cyclic : Van1 G A ↔ ∀ a : A, norm G a = 0 → ∃ b, x • b - b = a := by
  constructor
  · intro h a ha
    obtain ⟨g, hg, rfl⟩ := exists_cocycle hx a ha
    obtain ⟨b, hb⟩ := h g hg
    exact ⟨b, hb x⟩
  · intro h g hg
    obtain ⟨b, hb⟩ := h _ (norm_cocycle hx hg)
    exact ⟨b, fun u => congrFun (cocycle_ext hx (g := fun u => u • b - b) (fun u v => by
      simp only [mul_smul, smul_sub]; abel) hg hb) u⟩

/-- If each fixed element is a norm, then the second cohomology of the cyclic group is trivial. -/
theorem van2_cyclic (hN : ∀ a : A, x • a = a → ∃ b, norm G b = a) : Van2 G A := by
  intro f hf
  let u : ℕ → A := fun n => ∑ j ∈ range n, f (x ^ j, x)
  have key (i k : ℕ) : f (x ^ i, x ^ k) = x ^ i • f (1, 1) + u (i + k) - u i - x ^ i • u k := by
    induction k with
    | zero =>
      rw [pow_zero, map_one_snd_of_isCocycle₂ hf, show u 0 = 0 from sum_range_zero _, smul_zero,
        add_zero]
      abel
    | succ k ih =>
      have h := hf (x ^ i) (x ^ k) x
      rw [← pow_succ, ← pow_add, ih] at h
      have h1 : u (i + (k + 1)) = u (i + k) + f (x ^ (i + k), x) := sum_range_succ _ _
      have h2 : u (k + 1) = u k + f (x ^ k, x) := sum_range_succ _ _
      rw [h1, h2, smul_add]
      have h3 := eq_sub_of_add_eq' h.symm
      rw [h3]; abel
  have hper (n : ℕ) : u (n + orderOf x) = u n + u (orderOf x) := by
    rw [add_comm n, add_comm (u n)]
    simp [u, sum_range_add, pow_add, pow_orderOf_eq_one]
  have hfix : x • u (orderOf x) = u (orderOf x) := by
    have h := key 1 (orderOf x)
    rw [pow_orderOf_eq_one, hper, map_one_snd_of_isCocycle₂ hf, pow_one] at h
    have : x • f (1, 1) + (u 1 + u (orderOf x)) - u 1 - x • u (orderOf x) =
      x • f (1, 1) + (u (orderOf x) - x • u (orderOf x)) := by abel
    rw [this] at h
    exact (sub_eq_zero.1 (left_eq_add.1 h)).symm
  obtain ⟨b, hb⟩ := hN _ hfix
  rw [norm_eq_S hx] at hb
  obtain ⟨F, hF⟩ := descend hx (fun n => S x b n - u n + f (1, 1)) fun n => by
    have : S x b (n + orderOf x) = u (orderOf x) + S x b n := by
      rw [add_comm n, S_add, hb, pow_orderOf_eq_one, one_smul]
    rw [this, hper]; abel
  refine ⟨F, fun g h => ?_⟩
  obtain ⟨i, rfl⟩ := exists_pow hx g
  obtain ⟨k, rfl⟩ := exists_pow hx h
  rw [← pow_add, hF, hF, hF, key, S_add, smul_add, smul_sub]
  abel

end Cyclic

section Central

variable {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A]

/-- The group `A^X` of fixed elements. -/
def Fix (X : Subgroup Q) (A : Type*) [AddCommGroup A] [DistribMulAction Q A] : AddSubgroup A where
  carrier := {a | ∀ x ∈ X, x • a = a}
  zero_mem' := fun x _ => smul_zero x
  add_mem' := fun ha hb x hx => by rw [smul_add, ha x hx, hb x hx]
  neg_mem' := fun ha x hx => by rw [smul_neg, ha x hx]

theorem mem_Fix {X : Subgroup Q} {a : A} : a ∈ Fix X A ↔ ∀ x ∈ X, x • a = a := Iff.rfl

variable (X : Subgroup Q) [X.Normal]

theorem smul_mem_Fix (q : Q) {a : A} (ha : a ∈ Fix X A) : q • a ∈ Fix X A := fun x hx => by
  have := ha (q⁻¹ * x * q) (by simpa using ‹X.Normal›.conj_mem x hx q⁻¹)
  calc x • q • a = q • (q⁻¹ * x * q) • a := by simp [← mul_smul, mul_assoc]
    _ = q • a := by rw [this]

/-- The action of `Q/X` on `A^X`. -/
instance : DistribMulAction (Q ⧸ X) (Fix X A) where
  smul q b := Quotient.liftOn' q (fun q => ⟨q • (b : A), smul_mem_Fix X q b.2⟩) fun q r h => by
    have := b.2 _ (QuotientGroup.leftRel_apply.1 h)
    refine Subtype.ext ?_
    change q • (b : A) = r • (b : A)
    rw [← this, ← mul_smul, mul_inv_cancel_left, this]
  one_smul b := Subtype.ext (one_smul Q (b : A))
  mul_smul q r b := by
    induction q using QuotientGroup.induction_on
    induction r using QuotientGroup.induction_on
    exact Subtype.ext (mul_smul _ _ (b : A))
  smul_zero q := by
    induction q using QuotientGroup.induction_on
    exact Subtype.ext (smul_zero _)
  smul_add q a b := by
    induction q using QuotientGroup.induction_on
    exact Subtype.ext (smul_add _ _ _)

@[simp] theorem coe_mk_smul (q : Q) (b : Fix X A) : (((q : Q ⧸ X) • b : Fix X A) : A) = q • (b : A) :=
  rfl

/-- Inflation is injective in the degree one. -/
theorem van1_quotient (h : Van1 Q A) : Van1 (Q ⧸ X) (Fix X A) := by
  intro f hf
  obtain ⟨a, ha⟩ := h (fun q => (f q : A)) fun q r => by
    change (f ((q * r : Q) : Q ⧸ X) : A) = _
    rw [QuotientGroup.mk_mul, hf]; rfl
  refine ⟨⟨a, fun x hx => ?_⟩, fun q => ?_⟩
  · have : x • a - a = (f (x : Q ⧸ X) : A) := ha x
    rw [(QuotientGroup.eq_one_iff x).2 hx, map_one_of_isCocycle₁ hf] at this
    exact sub_eq_zero.1 this
  · induction q using QuotientGroup.induction_on with
    | H q => exact Subtype.ext (ha q)

/-- A function on `Q × Q` which is constant on cosets of `X` and has values in `A^X` is inflated. -/
theorem inflate₂ (h2 : Van2 (Q ⧸ X) (Fix X A)) (c : Q × Q → A) (hc : IsCocycle₂ c)
    (hfix : ∀ q r, c (q, r) ∈ Fix X A) (hl : ∀ q r, ∀ x ∈ X, c (q * x, r) = c (q, r))
    (hr : ∀ q r, ∀ x ∈ X, c (q, r * x) = c (q, r)) :
    ∃ h : Q ⧸ X → Fix X A, ∀ q r : Q,
      q • (h r : A) - (h ((q * r : Q) : Q ⧸ X) : A) + (h q : A) = c (q, r) := by
  let s : Q ⧸ X → Q := Quotient.out
  have hs (q : Q) : ∃ x ∈ X, s q = q * x := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul X q
    exact ⟨x, x.2, hx⟩
  let c' : (Q ⧸ X) × (Q ⧸ X) → Fix X A := fun z => ⟨c (s z.1, s z.2), hfix _ _⟩
  have hc' (q r : Q) : (c' (q, r) : A) = c (q, r) := by
    obtain ⟨x, hx, ex⟩ := hs q
    obtain ⟨y, hy, ey⟩ := hs r
    change c (s q, s r) = _
    rw [ex, ey, hl _ _ _ hx, hr _ _ _ hy]
  obtain ⟨h, hh⟩ := h2 c' fun q r t => by
    induction q using QuotientGroup.induction_on
    induction r using QuotientGroup.induction_on
    induction t using QuotientGroup.induction_on
    refine Subtype.ext ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    simp only [AddSubgroup.coe_add, coe_mk_smul, hc']
    exact hc _ _ _
  refine ⟨h, fun q r => ?_⟩
  rw [← hc', ← hh]
  rfl

variable (hX : X ≤ Subgroup.center Q)
include hX

omit [X.Normal] in
theorem comm {x : Q} (hx : x ∈ X) (q : Q) : q * x = x * q := Subgroup.mem_center_iff.1 (hX hx) q

/-- Exactness at `H¹(X, A)^(Q/X)`, when `H¹(Q, A)` and `H²(Q/X, A^X)` are trivial and `X` is
central: a cocycle of `X` with an invariant class is a coboundary. -/
theorem transgression (h1 : Van1 Q A) (h2 : Van2 (Q ⧸ X) (Fix X A)) (g : X → A)
    (hg : IsCocycle₁ g) (hinv : ∀ q : Q, ∃ a : A, ∀ y : X, q • g y - g y = y • a - a) :
    IsCoboundary₁ g := by
  classical
  have g1 := map_one_of_isCocycle₁ hg
  let s : Q ⧸ X → Q := Quotient.out
  choose a ha using hinv
  -- an extension of `g` to `Q`
  let t (q : Q) : X := ⟨(s q)⁻¹ * q, QuotientGroup.eq.1 (Quotient.out_eq' _)⟩
  let F : Q → A := fun q => a (s q) + s q • g (t q)
  have hst (q : Q) : q = s q * t q := by simp [t]
  have hF1 (q : Q) (y : X) : q • g y - g y = y • F q - F q := by
    have e1 : (y * t q : X) = t q * y := Subtype.ext (comm X hX (t q).2 y)
    have e2 := hg y (t q)
    rw [e1, hg] at e2
    have e3 := ha (s q) y
    have e4 : y • s q • g (t q) = s q • y • g (t q) := by
      rw [Subgroup.smul_def, Subgroup.smul_def, ← mul_smul, ← mul_smul, comm X hX y.2]
    have e5 : t q • g y = y • g (t q) + g y - g (t q) := eq_sub_of_add_eq e2
    calc q • g y - g y = s q • t q • g y - g y := by
          conv_lhs => rw [hst q, mul_smul]
          rfl
      _ = (s q • g y - g y) + (y • s q • g (t q) - s q • g (t q)) := by
          rw [e5, smul_sub, smul_add, e4]; abel
      _ = _ := by rw [e3]; simp only [F, smul_add]; abel
  have hF2 (q : Q) (y : X) : F (q * y) = F q + q • g y := by
    have e : ((q * y : Q) : Q ⧸ X) = q := by simp
    have e' : t (q * y) = t q * y := Subtype.ext (by simp only [t, e]; simp [mul_assoc])
    simp only [F]
    rw [e, e', hg, smul_add]
    have : q • g y = s q • t q • g y := by
      conv_lhs => rw [hst q, mul_smul]
      rfl
    rw [this]; abel
  let c : Q × Q → A := fun z => z.1 • F z.2 - F (z.1 * z.2) + F z.1
  have hc : IsCocycle₂ c := fun q r u => by
    simp only [c, smul_add, smul_sub, mul_smul, mul_assoc]; abel
  obtain ⟨h, hh⟩ := inflate₂ X h2 c hc
    (fun q r x hx => by
      have e0 : ∀ b : A, x • q • b = q • x • b := fun b => by
        rw [← mul_smul, ← mul_smul, comm X hX hx]
      have e1 := hF1 q ⟨x, hx⟩
      have e2 := hF1 r ⟨x, hx⟩
      have e3 := hF1 (q * r) ⟨x, hx⟩
      simp only [Subgroup.mk_smul] at e1 e2 e3
      rw [← sub_eq_zero]
      have : x • c (q, r) - c (q, r) = q • (x • F r - F r) - (x • F (q * r) - F (q * r))
          + (x • F q - F q) := by
        simp only [c, smul_add, smul_sub, e0]; abel
      rw [this, ← e1, ← e2, ← e3, smul_sub, mul_smul]; abel)
    (fun q r x hx => by
      have e1 := hF2 q ⟨x, hx⟩
      have e2 := hF2 (q * r) ⟨x, hx⟩
      have e3 := hF1 r ⟨x, hx⟩
      simp only [Subgroup.mk_smul] at e1 e2 e3
      have e4 : q * x * r = q * r * x := by rw [mul_assoc, mul_assoc, comm X hX hx r]
      have e5 : x • F r = r • g ⟨x, hx⟩ - g ⟨x, hx⟩ + F r := by rw [e3]; abel
      simp only [c]
      rw [e4, e1, e2, mul_smul, e5, smul_add, smul_sub, mul_smul]; abel)
    (fun q r x hx => by
      have e1 := hF2 r ⟨x, hx⟩
      have e2 := hF2 (q * r) ⟨x, hx⟩
      simp only at e1 e2
      simp only [c]
      rw [← mul_assoc, e1, e2, smul_add, mul_smul]; abel)
  obtain ⟨b, hb⟩ := h1 (fun q => F q - h q) fun q r => by
    have := hh q r
    simp only [c] at this
    have e : (h ((q * r : Q) : Q ⧸ X) : A) = q • (h r : A) + h q - (q • F r - F (q * r) + F q) := by
      rw [← this]; abel
    change F (q * r) - (h ((q * r : Q) : Q ⧸ X) : A) = q • (F r - h r) + (F q - h q)
    rw [e, smul_sub]; abel
  have hbx (y : X) : (y : Q) • b - b = F 1 + g y - h 1 := by
    have h3 := hF2 1 y
    rw [one_mul, one_smul] at h3
    rw [hb]
    change F y - (h ((y : Q) : Q ⧸ X) : A) = _
    rw [h3, (QuotientGroup.eq_one_iff (y : Q)).2 y.2]
  refine ⟨b, fun y => ?_⟩
  have h0 := hbx 1
  rw [g1, add_zero, OneMemClass.coe_one, one_smul, sub_self] at h0
  change (y : Q) • b - b = _
  rw [hbx]
  have : F 1 + g y - h 1 = (F 1 - h 1) + g y := by abel
  rw [this, ← h0, zero_add]

/-- The coboundary of a function. -/
def D (F : Q → A) : Q × Q → A := fun z => z.1 • F z.2 - F (z.1 * z.2) + F z.1

omit hX [X.Normal] X in
theorem cocycle_sub {f : Q × Q → A} (hf : IsCocycle₂ f) (F : Q → A) :
    IsCocycle₂ fun z => f z - D F z := fun q r u => by
  have := hf q r u
  have e : f (q * r, u) = q • f (r, u) + f (q, r * u) - f (q, r) := eq_sub_of_add_eq this
  simp only [D, e, smul_add, smul_sub, mul_smul, mul_assoc]; abel

omit hX [X.Normal] X in
theorem coboundary_of_sub {f : Q × Q → A} (F : Q → A)
    (h : IsCoboundary₂ fun z => f z - D F z) : IsCoboundary₂ f := by
  obtain ⟨k, hk⟩ := h
  refine ⟨fun q => k q + F q, fun q r => ?_⟩
  have : f (q, r) = (q • k r - k (q * r) + k q) + D F (q, r) := by
    rw [hk]; exact (sub_add_cancel _ _).symm
  rw [this]
  simp only [D, smul_add]; abel

/-- Exactness of `0 → H²(Q/X, A^X) → H²(Q, A) → H²(X, A)` at the middle term, for a central `X`
with `H¹(X, A) = 0`, in the case of trivial outer terms. -/
theorem van2_of_quotient (h1 : Van1 X A) (h2 : Van2 (Q ⧸ X) (Fix X A)) (h3 : Van2 X A) :
    Van2 Q A := by
  classical
  intro f0 hf0
  let s : Q → Q := fun q => Quotient.out (q : Q ⧸ X)
  have hst (q : Q) : (s q)⁻¹ * q ∈ X := QuotientGroup.eq.1 (Quotient.out_eq' _)
  have hs (q : Q) {x : Q} (hx : x ∈ X) : s (q * x) = s q := by
    simp only [s]
    rw [show ((q * x : Q) : Q ⧸ X) = q from (QuotientGroup.eq.2 (by simpa using hx)).symm]
  have hss (q : Q) : s (s q) = s q := by
    conv_rhs => rw [show q = s q * ((s q)⁻¹ * q) by simp, hs _ (hst q)]
  have hsX {x : Q} (hx : x ∈ X) : s x ∈ X := by
    have := hst x
    simpa using X.mul_mem hx (X.inv_mem this)
  -- trivial on `X × X`
  obtain ⟨e, he⟩ := h3 (fun z => f0 (z.1, z.2)) fun x y z => hf0 x y z
  let F0 : Q → A := fun q => if h : q ∈ X then e ⟨q, h⟩ else 0
  apply coboundary_of_sub F0
  have hf1 := cocycle_sub hf0 F0
  generalize hf1e : (fun z => f0 z - D F0 z) = f1 at hf1 ⊢
  have hf1X : ∀ x ∈ X, ∀ y ∈ X, f1 (x, y) = 0 := fun x hx y hy => by
    rw [← hf1e]
    have := he ⟨x, hx⟩ ⟨y, hy⟩
    simp only [D, F0, hx, hy, X.mul_mem hx hy, dite_eq_left]
    exact sub_eq_zero.2 this.symm
  clear hf1e
  -- trivial on `Q × X`
  let F1 : Q → A := fun q => - f1 (s q, (s q)⁻¹ * q)
  apply coboundary_of_sub F1
  have hf2 := cocycle_sub hf1 F1
  generalize hf2e : (fun z => f1 z - D F1 z) = f2 at hf2 ⊢
  have F1X : ∀ x ∈ X, F1 x = 0 := fun x hx => by
    simp only [F1]; rw [hf1X _ (hsX hx) _ (hst x), neg_zero]
  have hf2X : ∀ x ∈ X, ∀ y ∈ X, f2 (x, y) = 0 := fun x hx y hy => by
    rw [← hf2e]
    simp only [D]
    rw [hf1X x hx y hy, F1X x hx, F1X y hy, F1X _ (X.mul_mem hx hy)]; simp
  have hf2s (q : Q) : ∀ x ∈ X, f2 (s q, x) = 0 := fun x hx => by
    rw [← hf2e]
    simp only [D]
    rw [F1X x hx]
    simp only [F1]
    rw [hs _ hx, hss, inv_mul_cancel_left, inv_mul_cancel, map_one_snd_of_isCocycle₂ hf1,
      hf1X 1 X.one_mem 1 X.one_mem]
    simp
  have hf2r (q : Q) : ∀ x ∈ X, f2 (q, x) = 0 := fun x hx => by
    have := hf2 (s q) ((s q)⁻¹ * q) x
    rwa [mul_inv_cancel_left, hf2s q _ (hst q), hf2X _ (hst q) _ hx,
      hf2s q _ (X.mul_mem (hst q) hx), smul_zero, add_zero, add_zero] at this
  clear hf2e hf2s
  -- trivial on `X × Q`
  have hinv (q : Q) {x y : Q} (hx : x ∈ X) (hy : y ∈ X) : f2 (x, q * y) = f2 (x, q) := by
    have := hf2 x q y
    rw [hf2r _ y hy, hf2r _ y hy, smul_zero, zero_add, zero_add] at this
    exact this.symm
  have hex (q : Q) : ∃ a : A, ∀ x ∈ X, x • a - a = f2 (x, q) := by
    obtain ⟨a, ha⟩ := h1 (fun x => f2 (x, q)) fun x y => by
      have := hf2 x y q
      rw [hf2X _ x.2 _ y.2, add_zero, ← comm X hX y.2 q, hinv q x.2 y.2] at this
      exact this
    exact ⟨a, fun x hx => ha ⟨x, hx⟩⟩
  choose a ha using hex
  let F2 : Q → A := fun q => if q ∈ X then 0 else a (s q)
  have F2X : ∀ x ∈ X, F2 x = 0 := fun x hx => ite_eq_left hx
  have F2c (q : Q) {x : Q} (hx : x ∈ X) : F2 (q * x) = F2 q := by
    simp only [F2, hs q hx, X.mul_mem_cancel_right hx]
  have F2f (q : Q) {x : Q} (hx : x ∈ X) : x • F2 q - F2 q = f2 (x, q) := by
    by_cases hq : q ∈ X
    · rw [F2X q hq, hf2X x hx q hq, smul_zero, sub_zero]
    · have : F2 q = a (s q) := ite_eq_right hq
      rw [this, ha _ x hx]
      have := hinv (s q) hx (hst q)
      rw [mul_inv_cancel_left] at this
      exact this.symm
  apply coboundary_of_sub F2
  have hf3 := cocycle_sub hf2 F2
  generalize hf3e : (fun z => f2 z - D F2 z) = f3 at hf3 ⊢
  have hr (q : Q) : ∀ x ∈ X, f3 (q, x) = 0 := fun x hx => by
    rw [← hf3e]
    simp only [D]
    rw [hf2r q x hx, F2X x hx, F2c q hx]; simp
  have hl (q : Q) : ∀ x ∈ X, f3 (x, q) = 0 := fun x hx => by
    rw [← hf3e]
    simp only [D]
    rw [← F2f q hx, F2X x hx, ← comm X hX hx q, F2c q hx]; simp
  clear hf3e
  -- inflated from `Q/X`
  have cr (q r : Q) : ∀ x ∈ X, f3 (q, r * x) = f3 (q, r) := fun x hx => by
    have := hf3 q r x
    rw [hr _ x hx, hr _ x hx, smul_zero, zero_add, zero_add] at this
    exact this.symm
  have cl (q r : Q) : ∀ x ∈ X, f3 (q * x, r) = f3 (q, r) := fun x hx => by
    have := hf3 q x r
    rwa [hr _ x hx, hl _ x hx, smul_zero, zero_add, add_zero, ← comm X hX hx r, cr _ _ x hx] at this
  obtain ⟨h, hh⟩ := inflate₂ X h2 f3 hf3
    (fun q r x hx => by
      have := hf3 x q r
      rw [hl _ x hx, hl _ x hx, add_zero, add_zero, ← comm X hX hx q, cl _ _ x hx] at this
      exact this.symm) cl cr
  exact ⟨fun q => h q, hh⟩

end Central

end Arche.Lessons.LieRings.VanishingShared
