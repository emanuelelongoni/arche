import Arche.Lessons.TypesAndTruth.Semialgebraic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The roots of a family of polynomials with parameters

Steps 1 and 2 of `logic.real.cells.proof`.
-/

namespace Arche.Lessons.TypesAndTruth.Roots
open TauCeti Set Polynomial Function Filter Topology Semialgebraic FirstOrder

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n m N : ℕ}

/-- The polynomial `p(y, ·)`. -/
noncomputable def sp (y : Fin n → R) (p : (MvPolynomial (Fin n) R)[X]) : R[X] :=
  p.map (MvPolynomial.eval y)

/-- A polynomial in `(y, x)` as a polynomial in `x`. -/
noncomputable def toP (p : MvPolynomial (Fin (n + 1)) R) : (MvPolynomial (Fin n) R)[X] :=
  MvPolynomial.aeval (Fin.snoc (α := fun _ => (MvPolynomial (Fin n) R)[X])
    (fun j => C (MvPolynomial.X j)) X) p

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma eval_toP (p : MvPolynomial (Fin (n + 1)) R) (z : Fin (n + 1) → R) :
    (sp (base z) (toP p)).eval (top z) = MvPolynomial.eval z p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [toP, MvPolynomial.aeval_C]
    change ((C (MvPolynomial.C a)).map (MvPolynomial.eval (base z))).eval (top z) = _
    rw [Polynomial.map_C, eval_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    rw [show toP (p + q) = toP p + toP q from map_add _ _ _, sp, Polynomial.map_add, eval_add,
      (MvPolynomial.eval z).map_add]
    exact congrArg₂ _ hp hq
  | mul_X p i hp =>
    rw [show toP (p * MvPolynomial.X i) = toP p * toP (MvPolynomial.X i) from map_mul _ _ _, sp,
      Polynomial.map_mul, eval_mul, (MvPolynomial.eval z).map_mul]
    refine congrArg₂ _ hp ?_
    rw [toP, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, map_X, eval_X]; rfl
    · rw [Fin.snoc_castSucc, Polynomial.map_C, eval_C, MvPolynomial.eval_X]; rfl

/-- All roots of the polynomials `p(y, ·) ≠ 0`. -/
noncomputable def Z (P : Fin N → (MvPolynomial (Fin n) R)[X]) (y : Fin n → R) : Finset R :=
  Finset.univ.biUnion fun i => (sp y (P i)).roots.toFinset

variable {P : Fin N → (MvPolynomial (Fin n) R)[X]}

omit [IsStrictOrderedRing R] in
lemma mem_Z {y : Fin n → R} {x : R} :
    x ∈ Z P y ↔ ∃ i, sp y (P i) ≠ 0 ∧ (sp y (P i)).eval x = 0 := by
  simp [Z, mem_roots']

omit [IsStrictOrderedRing R] in
/-- The number of the roots is at most the sum of the degrees. -/
lemma card_Z (y : Fin n → R) : (Z P y).card ≤ ∑ i, (P i).natDegree :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))

/-- The functions `ξ₁ < ⋯ < ξₘ`, where there are `m` roots. -/
noncomputable def rt (P : Fin N → (MvPolynomial (Fin n) R)[X]) (m : ℕ) (j : Fin m)
    (y : Fin n → R) : R :=
  if h : (Z P y).card = m then (Z P y).orderEmbOfFin h j else 0

omit [IsStrictOrderedRing R] in
lemma rt_mono {y : Fin n → R} (h : (Z P y).card = m) : StrictMono fun j => rt P m j y := by
  simp only [rt, dite_eq_left h]; exact ((Z P y).orderEmbOfFin h).strictMono
omit [IsStrictOrderedRing R] in
lemma mem_Z_iff {y : Fin n → R} (h : (Z P y).card = m) (x : R) :
    x ∈ Z P y ↔ ∃ j, x = rt P m j y := by
  simp only [rt, dite_eq_left h]
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ h]
  exact exists_congr fun j => eq_comm
omit [IsStrictOrderedRing R] in
lemma rt_unique {y : Fin n → R} (h : (Z P y).card = m) {x : Fin m → R} (hx : StrictMono x)
    (hZ : ∀ j, x j ∈ Z P y) : x = fun j => rt P m j y := by
  simp only [rt, dite_eq_left h]; exact Finset.orderEmbOfFin_unique h hZ hx

/-! ### Step 1: patterns -/

/-- A pattern gives the sign of each polynomial at the roots and between them. -/
abbrev Pat (N m : ℕ) := Fin N → Fin m ⊕ Fin (m + 1) → SignType

/-- The `y` with `m` roots and the pattern `g`. -/
def D (P : Fin N → (MvPolynomial (Fin n) R)[X]) (m : ℕ) (g : Pat N m) : Set (Fin n → R) :=
  {y | (Z P y).card = m ∧ ∀ k s x, (∀ i, SignType.sign (x - rt P m i y) = pos s i) →
    SignType.sign ((sp y (P k)).eval x) = g k s}

variable [IsRealClosed R]

/-- Each `y` has a pattern: between neighbouring roots the signs are constant. -/
lemma exists_pattern (y : Fin n → R) : ∃ g, y ∈ D P (Z P y).card g := by
  classical
  set m := (Z P y).card with hm
  let t : Fin m ⊕ Fin (m + 1) → R → Prop := fun s x =>
    ∀ i, SignType.sign (x - rt P m i y) = pos s i
  have const : ∀ k s x x', t s x → t s x' →
      SignType.sign ((sp y (P k)).eval x) = SignType.sign ((sp y (P k)).eval x') := by
    intro k s x x' h h'
    by_cases h0 : sp y (P k) = 0
    · rw [h0]; simp
    rcases s with j | j
    · have e : ∀ x, t (.inl j) x → x = rt P m j y := fun x h => by
        have := h j
        simp only [pos, lt_irrefl, ite_false, ite_true, sign_eq_zero_iff] at this
        exact sub_eq_zero.1 this
      rw [e x h, e x' h']
    · refine (sp y (P k)).sign_eval_eq_of_forall_mem_uIcc fun z hz hz0 => ?_
      obtain ⟨i, rfl⟩ := (mem_Z_iff hm.symm z).1 (mem_Z.2 ⟨k, h0, hz0⟩)
      have a := h i; have b := h' i
      simp only [pos] at a b
      rcases mem_uIcc.1 hz with hz | hz <;> split_ifs at a b
      · exact absurd (sub_pos.1 (sign_eq_one_iff.1 a)) (not_lt.2 hz.1)
      · exact absurd (sub_neg.1 (sign_eq_neg_one_iff.1 b)) (not_lt.2 hz.2)
      · exact absurd (sub_pos.1 (sign_eq_one_iff.1 b)) (not_lt.2 hz.1)
      · exact absurd (sub_neg.1 (sign_eq_neg_one_iff.1 a)) (not_lt.2 hz.2)
  refine ⟨fun k s => if h : ∃ x, t s x then SignType.sign ((sp y (P k)).eval h.choose) else 0,
    rfl, fun k s x hx => ?_⟩
  have h : ∃ x, t s x := ⟨x, hx⟩
  refine Eq.trans ?_ (dite_eq_left h).symm
  exact const k s _ _ hx h.choose_spec

/-! The sets `D` and the graphs over them are defined by formulas. -/

section formulas
variable {σ : Type*}

lemma sa_exists (S : (σ → R) → R → Prop)
    (h : IsSemialgebraic {w : Option σ → R | S (w ∘ some) (w none)}) :
    IsSemialgebraic {v : σ → R | ∃ t, S v t} := by
  convert h.image_comp_some using 1
  ext v
  constructor
  · rintro ⟨t, ht⟩; exact ⟨fun o => o.elim t v, ht, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨_, hw⟩

lemma sa_forall (S : (σ → R) → R → Prop)
    (h : IsSemialgebraic {w : Option σ → R | S (w ∘ some) (w none)}) :
    IsSemialgebraic {v : σ → R | ∀ t, S v t} := by
  convert (sa_exists (fun v t => ¬ S v t) h.compl).compl using 1
  ext v; simp

lemma sa_exists_fin (S : (σ → R) → (Fin m → R) → Prop)
    (h : IsSemialgebraic {w : σ ⊕ Fin m → R | S (w ∘ .inl) (w ∘ .inr)}) :
    IsSemialgebraic {v : σ → R | ∃ x, S v x} := by
  let _ := Ring.compatibleRingOfRing R
  let _ := Language.orderStructure R
  have : (Language.ring.sum Language.order).OrderedStructure R := ⟨fun x => Iff.rfl⟩
  rw [isSemialgebraic_iff_definable] at h ⊢
  convert h.image_comp_sumInl_fin m using 1
  ext v
  constructor
  · rintro ⟨x, hx⟩; exact ⟨Sum.elim v x, hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨_, hw⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- `p(y, x)` is a polynomial if `y` and `x` are variables. -/
lemma eval_poly (p : (MvPolynomial (Fin n) R)[X]) (f : Fin n → σ) (a : σ) :
    ∃ q : MvPolynomial σ R, ∀ w, MvPolynomial.eval w q = (sp (w ∘ f) p).eval (w a) := by
  refine ⟨p.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X a), fun w => ?_⟩
  rw [Polynomial.hom_eval₂, sp, eval_map, MvPolynomial.eval_X]
  congr 1
  ext <;> simp

/-- The formula for the `x₁ < ⋯ < xₘ` that are exactly the roots, with the given signs. -/
def Rel (P : Fin N → (MvPolynomial (Fin n) R)[X]) (g : Pat N m) (y : Fin n → R) (x : Fin m → R) :
    Prop :=
  (∀ i j, i < j → x i < x j) ∧
  (∀ t, (∃ i, ¬ (∀ u, (sp y (P i)).eval u = 0) ∧ (sp y (P i)).eval t = 0) ↔ ∃ j, t = x j) ∧
  ∀ t, ∀ k s, (∀ i, SignType.sign (t - x i) = pos s i) →
    SignType.sign ((sp y (P k)).eval t) = g k s

omit [IsRealClosed R] in
lemma rel_iff {g : Pat N m} {y : Fin n → R} {x : Fin m → R} :
    Rel P g y x ↔ y ∈ D P m g ∧ x = fun j => rt P m j y := by
  have z : ∀ i, (¬ ∀ u, (sp y (P i)).eval u = 0) ↔ sp y (P i) ≠ 0 := fun i =>
    not_congr ⟨fun h => Polynomial.funext fun u => by simp [h u], fun h => by simp [h]⟩
  have Zm : ∀ t, (∃ i, ¬ (∀ u, (sp y (P i)).eval u = 0) ∧ (sp y (P i)).eval t = 0) ↔ t ∈ Z P y :=
    fun t => by rw [mem_Z]; exact exists_congr fun i => and_congr_left fun _ => z i
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1 : StrictMono x := fun i j h => h1 i j h
    have c : (Z P y).card = m := by
      have : Z P y = Finset.univ.image x := by
        ext t; rw [← Zm, h2]; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ h1.injective]; simp
    have e := rt_unique c h1 fun j => (Zm _).1 ((h2 _).2 ⟨j, rfl⟩)
    exact ⟨⟨c, fun k s t h => h3 t k s fun i => by rw [e]; exact h i⟩, e⟩
  · rintro ⟨⟨c, h⟩, rfl⟩
    exact ⟨fun i j h => rt_mono c h, fun t => (Zm t).trans (mem_Z_iff c t), fun t k s => h k s t⟩

lemma sa_rel (g : Pat N m) (f : Fin n → σ) (a : Fin m → σ) :
    IsSemialgebraic {w : σ → R | Rel P g (w ∘ f) (w ∘ a)} := by
  have var : ∀ {τ : Type _} (b c : τ), IsSemialgebraic {w : τ → R | w b < w c} := fun b c => by
    simpa only [MvPolynomial.eval_X] using
      isSemialgebraic_eval_lt (R := R) (MvPolynomial.X b) (MvPolynomial.X c)
  have vare : ∀ {τ : Type _} (b c : τ), IsSemialgebraic {w : τ → R | w b = w c} := fun b c => by
    simpa only [MvPolynomial.eval_X] using
      isSemialgebraic_eval_eq (R := R) (MvPolynomial.X b) (MvPolynomial.X c)
  have z : ∀ {τ : Type _} (p : (MvPolynomial (Fin n) R)[X]) (f : Fin n → τ) (a : τ),
      IsSemialgebraic {w : τ → R | (sp (w ∘ f) p).eval (w a) = 0} := by
    intro τ p f a
    obtain ⟨q, hq⟩ := eval_poly p f a
    simpa only [hq] using isSemialgebraic_eval_eq_zero q
  have A1 : IsSemialgebraic {w : σ → R | ∀ i j, i < j → w (a i) < w (a j)} := by
    have : {w : σ → R | ∀ i j, i < j → w (a i) < w (a j)} =
        ⋂ i, ⋂ j, {w | i < j → w (a i) < w (a j)} := by ext; simp
    rw [this]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases h : i < j
    · simpa [h] using var (a i) (a j)
    · simp [h]
  have A2 : IsSemialgebraic {w : σ → R | ∀ t, (∃ i, ¬ (∀ u, (sp (w ∘ f) (P i)).eval u = 0) ∧
      (sp (w ∘ f) (P i)).eval t = 0) ↔ ∃ j, t = w (a j)} := by
    refine sa_forall (fun w t => (∃ i, ¬ (∀ u, (sp (w ∘ f) (P i)).eval u = 0) ∧
      (sp (w ∘ f) (P i)).eval t = 0) ↔ ∃ j, t = w (a j)) ?_
    have B1 : IsSemialgebraic {w : Option σ → R | ∃ i,
        ¬ (∀ u, (sp ((w ∘ some) ∘ f) (P i)).eval u = 0) ∧
          (sp ((w ∘ some) ∘ f) (P i)).eval (w none) = 0} := by
      rw [show {w : Option σ → R | ∃ i, ¬ (∀ u, (sp ((w ∘ some) ∘ f) (P i)).eval u = 0) ∧
          (sp ((w ∘ some) ∘ f) (P i)).eval (w none) = 0} = ⋃ i,
          ({w | ∀ u, (sp ((w ∘ some) ∘ f) (P i)).eval u = 0}ᶜ ∩
            {w | (sp ((w ∘ some) ∘ f) (P i)).eval (w none) = 0}) by ext; simp]
      exact .iUnion fun i => .inter (sa_forall
        (fun (w : Option σ → R) u => (sp ((w ∘ some) ∘ f) (P i)).eval u = 0)
        (z (P i) (some ∘ some ∘ f) none)).compl (z (P i) (some ∘ f) none)
    have B2 : IsSemialgebraic {w : Option σ → R | ∃ j, w none = (w ∘ some) (a j)} := by
      rw [show {w : Option σ → R | ∃ j, w none = (w ∘ some) (a j)} =
        ⋃ j, {w | w none = w (some (a j))} by ext; simp]
      exact .iUnion fun j => vare _ _
    convert (B1.inter B2).union (B1.compl.inter B2.compl) using 1
    ext w; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    exact iff_iff_and_or_not_and_not
  have A3 : IsSemialgebraic {w : σ → R | ∀ t, ∀ k s, (∀ i, SignType.sign (t - w (a i)) = pos s i) →
      SignType.sign ((sp (w ∘ f) (P k)).eval t) = g k s} := by
    refine sa_forall (fun w t => ∀ k s, (∀ i, SignType.sign (t - w (a i)) = pos s i) →
      SignType.sign ((sp (w ∘ f) (P k)).eval t) = g k s) ?_
    have B : ∀ k s, IsSemialgebraic {w : Option σ → R |
        (∀ i, SignType.sign (w none - (w ∘ some) (a i)) = pos s i) →
          SignType.sign ((sp ((w ∘ some) ∘ f) (P k)).eval (w none)) = g k s} := by
      intro k s
      obtain ⟨q, hq⟩ := eval_poly (P k) (some ∘ f) none
      have C1 : IsSemialgebraic (⋂ i, {w : Option σ → R |
          SignType.sign (w none - w (some (a i))) = pos s i}) := .iInter fun i => by
        convert isSemialgebraic_sign_eval_eq (R := R)
          (MvPolynomial.X none - MvPolynomial.X (some (a i))) (pos s i) using 1
        ext w
        simp only [mem_ofPred_eq, map_sub, MvPolynomial.eval_X]
      have C2 := isSemialgebraic_sign_eval_eq q (g k s)
      simp only [hq] at C2
      convert C1.compl.union C2 using 1
      ext w
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, imp_iff_not_or]; rfl
    rw [show {w : Option σ → R | ∀ k s,
        (∀ i, SignType.sign (w none - (w ∘ some) (a i)) = pos s i) →
          SignType.sign ((sp ((w ∘ some) ∘ f) (P k)).eval (w none)) = g k s} =
        ⋂ k, ⋂ s, {w | (∀ i, SignType.sign (w none - (w ∘ some) (a i)) = pos s i) →
          SignType.sign ((sp ((w ∘ some) ∘ f) (P k)).eval (w none)) = g k s} by ext; simp]
    exact .iInter fun k => .iInter fun s => B k s
  exact A1.inter (A2.inter A3)

lemma sa_D (g : Pat N m) : IsSemialgebraic (D P m g) := by
  have := sa_exists_fin (σ := Fin n) (R := R) (Rel P g) (sa_rel g Sum.inl Sum.inr)
  convert this using 1
  ext y; simp [rel_iff]

lemma sa_graph (g : Pat N m) (j : Fin m) : IsSemialgebraic (Semialgebraic.graph (D P m g) (rt P m j)) := by
  have := sa_exists_fin (σ := Fin (n + 1)) (R := R) (m := m)
    (fun z x => Rel P g (z ∘ Fin.castSucc) x ∧ z (Fin.last n) = x j)
    ((sa_rel g (Sum.inl ∘ Fin.castSucc) Sum.inr).inter (by
      simpa only [MvPolynomial.eval_X] using isSemialgebraic_eval_eq (R := R)
        (MvPolynomial.X (Sum.inl (Fin.last n))) (MvPolynomial.X (Sum.inr j))))
  convert this using 1
  ext z
  simp only [rel_iff, mem_ofPred_eq, Semialgebraic.graph]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, ⟨h1, rfl⟩, h2⟩
  · rintro ⟨_, ⟨h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩
end formulas

/-! ### Step 2: the roots are continuous -/

variable [TopologicalSpace R] [OrderTopology R]

omit [IsRealClosed R] in
/-- Near a simple root a polynomial has different signs on both sides. -/
lemma sign_change {q : R[X]} {c : R} (h0 : q.eval c = 0) (h1 : q.derivative.eval c ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : R), q.eval (c - δ) * q.eval (c + δ) < 0 := by
  obtain ⟨w, rfl⟩ := dvd_iff_isRoot.2 h0
  have hw : w.eval c ≠ 0 := by simpa using h1
  have t : Tendsto (fun δ => w.eval (c - δ) * w.eval (c + δ)) (𝓝 0) (𝓝 (w.eval c * w.eval c)) := by
    have : Continuous fun δ => w.eval (c - δ) * w.eval (c + δ) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [nhdsWithin_le_nhds (t.eventually (lt_mem_nhds (mul_self_pos.2 hw))),
    self_mem_nhdsWithin] with δ h hδ
  have hδ : 0 < δ := hδ
  have : ((X - C c) * w).eval (c - δ) * ((X - C c) * w).eval (c + δ) =
      -(δ ^ 2 * (w.eval (c - δ) * w.eval (c + δ))) := by simp; ring
  rw [this]; exact neg_neg_of_pos (mul_pos (pow_pos hδ 2) h)

/-- On a set where the number of the roots is constant, the `j`-th root is continuous. -/
lemma rt_cont (closed : ∀ i, ∃ i', P i' = derivative (P i)) (j : Fin m) :
    ContinuousOn (rt P m j) {y | (Z P y).card = m} := by
  intro y₀ h₀
  have h₀ : (Z P y₀).card = m := h₀
  have iter : ∀ e i, ∃ i', P i' = derivative^[e] (P i) := by
    intro e i
    induction e with
    | zero => exact ⟨i, rfl⟩
    | succ e ih =>
      obtain ⟨i', h⟩ := ih; obtain ⟨k, hk⟩ := closed i'
      exact ⟨k, by rw [hk, h, iterate_succ_apply']⟩
  -- a polynomial of the family for which `ξⱼ(y₀)` is a simple root
  have simple : ∀ j, ∃ i, (sp y₀ (P i)).eval (rt P m j y₀) = 0 ∧
      (sp y₀ (P i)).derivative.eval (rt P m j y₀) ≠ 0 := by
    intro j
    obtain ⟨i, hp, hr⟩ := mem_Z.1 ((mem_Z_iff h₀ _).2 ⟨j, rfl⟩)
    set c := rt P m j y₀
    set p := sp y₀ (P i)
    have he : 0 < p.rootMultiplicity c := (rootMultiplicity_pos hp).2 hr
    obtain ⟨i', hi'⟩ := iter (p.rootMultiplicity c - 1) i
    have hq : sp y₀ (P i') = derivative^[p.rootMultiplicity c - 1] p := by
      rw [hi', sp, ← iterate_derivative_map]; rfl
    refine ⟨i', ?_, ?_⟩
    · rw [hq]; exact isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
    · rw [hq, ← iterate_succ_apply' derivative, Nat.succ_eq_add_one, Nat.sub_add_cancel he,
        eval_iterate_derivative_rootMultiplicity]
      exact smul_ne_zero (Nat.factorial_ne_zero _) (eval_divByMonic_pow_rootMultiplicity_ne_zero c hp)
  choose q q0 q1 using simple
  rw [ContinuousWithinAt, LinearOrderedAddCommGroup.tendsto_nhds]
  intro ε hε
  -- small disjoint intervals at whose ends the signs are different
  have ev : ∀ᶠ δ in 𝓝[>] (0 : R), δ < ε ∧ (∀ i j, i < j → rt P m i y₀ + δ ≤ rt P m j y₀ - δ) ∧
      ∀ j, (sp y₀ (P (q j))).eval (rt P m j y₀ - δ) * (sp y₀ (P (q j))).eval (rt P m j y₀ + δ) < 0 := by
    have a : ∀ᶠ δ in 𝓝[>] (0 : R), δ < ε := nhdsWithin_le_nhds (gt_mem_nhds hε)
    refine a.and (Eventually.and ?_ (eventually_all.2 fun j => sign_change (q0 j) (q1 j)))
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i < j
    · have := rt_mono h₀ h
      have := gt_mem_nhds (half_pos (sub_pos.2 this))
      filter_upwards [nhdsWithin_le_nhds this] with δ hδ _
      have hδ : δ < (rt P m j y₀ - rt P m i y₀) / 2 := hδ
      linarith
    · exact .of_forall fun δ h' => absurd h' h
  obtain ⟨δ, ⟨h1, h2, h3⟩, h4⟩ := (ev.and self_mem_nhdsWithin).exists
  have h4 : 0 < δ := h4
  have cont : ∀ i a, Continuous fun y => (sp y (P i)).eval a := by
    intro i a
    have : (fun y => (sp y (P i)).eval a) = fun y => MvPolynomial.eval y ((P i).eval (MvPolynomial.C a)) := by
      funext y
      have h : (sp y (P i)).eval (MvPolynomial.eval y (MvPolynomial.C a)) = _ :=
        eval_map_apply (MvPolynomial.eval y) (MvPolynomial.C a)
      rw [MvPolynomial.eval_C] at h; exact h
    rw [this]; exact MvPolynomial.continuous_eval _
  have near : ∀ᶠ y in 𝓝 y₀, ∀ j, (sp y (P (q j))).eval (rt P m j y₀ - δ) *
      (sp y (P (q j))).eval (rt P m j y₀ + δ) < 0 :=
    eventually_all.2 fun j => ((cont _ _).mul (cont _ _)).tendsto y₀ |>.eventually
      (gt_mem_nhds (h3 j))
  filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with y hy hm
  -- each interval contains a root, so it contains exactly one, and by the order it is `ξⱼ(y)`
  choose r hr hr0 using fun j => (sp y (P (q j))).exists_root_Ioo_of_mul_neg
    (show rt P m j y₀ - δ < rt P m j y₀ + δ by linarith) (hy j)
  have e := rt_unique hm (x := r)
    (fun i j h => (hr i).2.trans_le ((h2 i j h).trans (hr j).1.le))
    fun j => mem_Z.2 ⟨q j, fun h => by have := hy j; rw [h] at this; simp at this, hr0 j⟩
  rw [← congrFun e j, abs_lt]
  have := hr j
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

end Arche.Lessons.TypesAndTruth.Roots
