import Arche.Lessons.Next.N4Sheets.FiniteFibres
import Arche.Lessons.Coverings.Sheets

set_option autoImplicit false

/-! `top.sheets.polynomials`: a polynomial is a covering away from finitely many values. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.Polynomials
open Set Topology Polynomial SharedA

/-- The values of `f` at the zeros of its derivative. -/
def S (f : ℂ[X]) : Set ℂ := {w | ∃ c, f.derivative.eval c = 0 ∧ f.eval c = w}

/-! ### Step 1 -/

section
variable {f : ℂ[X]} (hf : 1 ≤ f.natDegree) (b : ℂ)
include hf

omit hf in
theorem shift_degree : (f - C b).natDegree = f.natDegree := natDegree_sub_C
theorem shift_ne : f - C b ≠ 0 := fun h => by
  have := shift_degree (f := f) b
  rw [h, natDegree_zero] at this
  omega

theorem fibre_eq : f.eval ⁻¹' {b} = ((f - C b).roots.toFinset : Set ℂ) := by
  ext z
  simp [mem_roots (shift_ne hf b), sub_eq_zero]

omit hf in
/-- `f - b` is a product of `n` factors `z - zᵢ`. -/
theorem card_roots : Multiset.card (f - C b).roots = f.natDegree :=
  (splits_iff_card_roots.1 (IsAlgClosed.splits (f - C b))).trans (shift_degree (f := f) b)

theorem fibre_finite : (f.eval ⁻¹' {b}).Finite := by
  rw [fibre_eq hf]; exact Finset.finite_toSet _

theorem fibre_ncard : (f.eval ⁻¹' {b}).ncard = (f - C b).roots.toFinset.card := by
  rw [fibre_eq hf, ncard_coe_finset]

theorem fibre_le : (f.eval ⁻¹' {b}).ncard ≤ f.natDegree := by
  rw [fibre_ncard hf, ← card_roots (f := f) b]; exact Multiset.toFinset_card_le _

theorem fibre_pos : 1 ≤ (f.eval ⁻¹' {b}).ncard := by
  have : (f - C b).roots ≠ 0 := by
    rw [← Multiset.card_pos, card_roots]; omega
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero this
  rw [fibre_ncard hf]
  exact Finset.card_pos.2 ⟨z, Multiset.mem_toFinset.2 hz⟩

/-- The fibre has fewer than `n` points exactly if two of the `zᵢ` are equal, and this happens
exactly if some `zᵢ` is a zero of `f'`. -/
theorem fibre_iff : (f.eval ⁻¹' {b}).ncard = f.natDegree ↔ b ∉ S f := by
  rw [fibre_ncard hf, ← card_roots (f := f) b, Multiset.toFinset_card_eq_card_iff_nodup,
    Multiset.nodup_iff_count_le_one]
  have key (z : ℂ) : 1 < (f - C b).roots.count z ↔ f.eval z = b ∧ f.derivative.eval z = 0 := by
    rw [count_roots, one_lt_rootMultiplicity_iff_isRoot (shift_ne hf b)]
    simp [sub_eq_zero]
  constructor
  · rintro h ⟨c, h0, hc⟩
    exact absurd ((key c).2 ⟨hc, h0⟩) (not_lt.2 (h c))
  · intro h z
    by_contra hz
    obtain ⟨h1, h2⟩ := (key z).1 (not_le.1 hz)
    exact h ⟨z, h2, h1⟩

/-- For `b ∈ S` the fibre has fewer than `n` points. -/
theorem fibre_lt (hb : b ∈ S f) : (f.eval ⁻¹' {b}).ncard < f.natDegree :=
  (fibre_le hf b).lt_of_ne fun h => (fibre_iff hf b).1 h hb

end

/-! ### Step 2 -/

section
variable {f : ℂ[X]} (hf : 1 ≤ f.natDegree)
include hf

theorem derivative_ne : f.derivative ≠ 0 := fun h => by
  have := derivative_eq_zero.1 h
  omega

theorem S_finite : (S f).Finite := by
  have : S f = f.eval '' (f.derivative.roots.toFinset : Set ℂ) := by
    ext w
    simp [S, mem_roots (derivative_ne hf)]
  rw [this]
  exact (Finset.finite_toSet _).image _

theorem preimage_finite {F : Set ℂ} (hF : F.Finite) : (f.eval ⁻¹' F).Finite := by
  have : f.eval ⁻¹' F = ⋃ b ∈ F, f.eval ⁻¹' {b} := by ext; simp
  rw [this]
  exact hF.biUnion fun b _ => fibre_finite hf b

end

/-- By the inverse function theorem `f` is a local homeomorphism where `f'` has no zero. -/
theorem local_homeo (f : ℂ[X]) : IsLocalHomeomorphOn f.eval {z | f.derivative.eval z ≠ 0} := by
  intro z hz
  have h := (f.hasStrictDerivAt z).hasStrictFDerivAt_equiv hz
  exact ⟨h.toOpenPartialHomeomorph _, h.mem_toOpenPartialHomeomorph_source,
    h.toOpenPartialHomeomorph_coe.symm⟩

/-- Part (a), first half, for every way of writing the restricted map. -/
theorem covering {f : ℂ[X]} (hf : 1 ≤ f.natDegree) {E B : Set ℂ} (hB : B = (S f)ᶜ)
    (hE : E = f.eval ⁻¹' B) (g : E → B) (hg : ∀ z : E, (g z : ℂ) = f.eval (z : ℂ)) :
    IsCoveringMap g ∧ ∀ b, (g ⁻¹' {b}).ncard = f.natDegree := by
  have oB : IsOpen B := hB ▸ (S_finite hf).isClosed.isOpen_compl
  have oE : IsOpen E := hE ▸ oB.preimage f.continuous
  -- on `E` the derivative has no zero, because otherwise `f z ∈ S`
  have nz : E ⊆ {z | f.derivative.eval z ≠ 0} := by
    intro z hz h
    rw [hE, hB] at hz
    exact hz ⟨z, h, rfl⟩
  have count (b : B) : (g ⁻¹' {b}).ncard = f.natDegree := by
    rw [fibre_card hE g hg]
    exact (fibre_iff hf _).2 (hB.subset b.2)
  have loc := restrict_local oE oB ((local_homeo f).mono nz) g hg
  exact ⟨(FiniteFibres.finiteFibres loc.continuous loc).1 _ hf count, count⟩

/-- The arc of a circle from `a` to `b` that belongs to the real number `s`. -/
def arc (a b : ℂ) (s t : ℝ) : ℂ :=
  ((1 - t) * a + t * (1 + s * Complex.I) * b) / (1 + t * s * Complex.I)

theorem denominator (s t : ℝ) : (1 + t * s * Complex.I : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this

theorem arc_continuous (a b : ℂ) (s : ℝ) : Continuous (arc a b s) := by
  have c1 : Continuous fun t : ℝ => (1 - t : ℂ) * a + t * (1 + s * Complex.I) * b := by fun_prop
  have c2 : Continuous fun t : ℝ => (1 + t * s * Complex.I : ℂ) := by fun_prop
  exact c1.div₀ c2 (denominator s)

/-- On the arc, `(z - a)/(z - b)` lies on the line through `0` and `1 + is`. So the arc lies on a
circle through `a` and `b`, or on a line for `s = 0`, and a point that is not `a` or `b` lies on at
most one arc: the point determines `s`. -/
theorem arc_unique {a b z : ℂ} (ha : z ≠ a) (hb : z ≠ b) {s t : ℝ} (h : arc a b s t = z) :
    s = ((z - a) / (z - b)).im / ((z - a) / (z - b)).re := by
  have d := denominator s t
  have h1 : z - a = t * (1 + s * Complex.I) * (b - a) / (1 + t * s * Complex.I) := by
    rw [← h, arc]; field_simp; ring
  have h2 : z - b = (1 - t) * (a - b) / (1 + t * s * Complex.I) := by
    rw [← h, arc]; field_simp; ring
  have ab : a - b ≠ 0 := fun h0 => hb (sub_eq_zero.1 (by rw [h2, h0]; simp))
  have t1 : (1 - t : ℂ) ≠ 0 := fun h0 => hb (sub_eq_zero.1 (by rw [h2, h0]; simp))
  have t0 : t ≠ 0 := fun h0 => ha (sub_eq_zero.1 (by rw [h1, h0]; simp))
  have t1' : 1 - t ≠ 0 := by exact_mod_cast t1
  have q : (z - a) / (z - b) = ((-t / (1 - t) : ℝ) : ℂ) * (1 + s * Complex.I) := by
    rw [h1, h2]; push_cast; field_simp; ring
  have q0 : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.2 t0) t1'
  rw [q, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_div_mul_left _ _ q0]
  simp

/-- The plane without a finite set is path connected: only finitely many of the infinitely many arcs
from `a` to `b` meet the finite set. -/
theorem plane {F : Set ℂ} (hF : F.Finite) : IsPathConnected Fᶜ := by
  rw [isPathConnected_iff]
  refine ⟨hF.infinite_compl.nonempty, fun a ha b hb => ?_⟩
  obtain ⟨s, hs⟩ := (hF.image fun z => ((z - a) / (z - b)).im / ((z - a) / (z - b)).re)
    |>.infinite_compl.nonempty
  have h0 : arc a b s 0 = a := by simp [arc]
  refine JoinedIn.ofLine (f := arc a b s) (arc_continuous a b s).continuousOn h0 ?_ ?_
  · have h := denominator s 1
    rw [arc, div_eq_iff h]
    push_cast
    ring
  · rintro _ ⟨t, -, rfl⟩ hz
    have za : arc a b s t ≠ a := fun h => ha (by rw [h] at hz; exact hz)
    have zb : arc a b s t ≠ b := fun h => hb (by rw [h] at hz; exact hz)
    exact hs ⟨arc a b s t, hz, (arc_unique za zb rfl).symm⟩

/-! ### Step 3 -/

theorem S_empty {f : ℂ[X]} (hf : 1 ≤ f.natDegree) : S f = ∅ ↔ f.natDegree = 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f.derivative (by
      rw [degree_derivative (by omega)]
      exact_mod_cast (by omega : f.natDegree - 1 ≠ 0))
    exact (h ▸ (⟨c, hc, rfl⟩ : f.eval c ∈ S f) : f.eval c ∈ (∅ : Set ℂ))
  · intro h
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨c, hc, -⟩
    have : f.derivative.natDegree = 0 := by have := natDegree_derivative_lt (p := f) (by omega); omega
    rw [eq_C_of_natDegree_eq_zero this, eval_C] at hc
    exact derivative_ne hf (by rw [eq_C_of_natDegree_eq_zero this, hc, C_0])

/-- Part (b). -/
theorem partB {f : ℂ[X]} (hf : 2 ≤ f.natDegree) : ¬ IsCoveringMap (fun z : ℂ => f.eval z) := by
  intro cov
  have h1 : 1 ≤ f.natDegree := by omega
  obtain ⟨v, hv⟩ : (S f).Nonempty :=
    ne_empty_iff_nonempty.1 fun h => by have := (S_empty h1).1 h; omega
  obtain ⟨w, hw⟩ := (S_finite h1).infinite_compl.nonempty
  obtain ⟨φ⟩ := Arche.Lessons.Coverings.Sheets.sheets cov v w
  have same : (f.eval ⁻¹' {v}).ncard = (f.eval ⁻¹' {w}).ncard := Nat.card_congr φ
  have := fibre_lt h1 v hv
  rw [same, (fibre_iff h1 w).2 hw] at this
  exact lt_irrefl _ this

/-! ### Step 4 -/

/-- The polynomial `z³ - 3z`. -/
def cubic : ℂ[X] := X ^ 3 - 3 * X

@[simp] theorem cubic_eval (z : ℂ) : cubic.eval z = z ^ 3 - 3 * z := by simp [cubic]
theorem cubic_degree : cubic.natDegree = 3 := by unfold cubic; compute_degree!
theorem cubic_derivative (z : ℂ) : cubic.derivative.eval z = 3 * (z - 1) * (z + 1) := by
  simp [cubic]; ring

theorem cubic_S : S cubic = {2, -2} := by
  ext w
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [cubic_derivative] at hc
    rcases mul_eq_zero.1 hc with h | h
    · have : c = 1 := by linear_combination h / 3
      right; subst this; norm_num
    · have : c = -1 := by linear_combination h
      left; subst this; norm_num
  · rintro (rfl | h)
    · exact ⟨-1, by rw [cubic_derivative]; norm_num, by norm_num⟩
    · rw [mem_singleton_iff] at h
      subst h
      exact ⟨1, by rw [cubic_derivative]; norm_num, by norm_num⟩

theorem cubic_preimage : cubic.eval ⁻¹' {2, -2} = {1, -1, 2, -2} := by
  ext z
  have h1 : cubic.eval z - 2 = (z + 1) ^ 2 * (z - 2) := by rw [cubic_eval]; ring
  have h2 : cubic.eval z + 2 = (z - 1) ^ 2 * (z + 2) := by rw [cubic_eval]; ring
  rw [mem_preimage, mem_insert_iff, mem_singleton_iff, ← sub_eq_zero, h1, ← add_eq_zero_iff_eq_neg,
    h2]
  simp only [mem_insert_iff, mem_singleton_iff, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg,
    pow_eq_zero_iff (two_ne_zero)]
  tauto

/-- `top.sheets.polynomials.proof`. -/
theorem polynomials :
    (∀ f : ℂ[X], 1 ≤ f.natDegree →
      (S f).Finite ∧ (S f = ∅ ↔ f.natDegree = 1) ∧
      -- (a)
      (IsCoveringMap ((S f)ᶜ.restrictPreimage f.eval) ∧
        (∀ b, ((S f)ᶜ.restrictPreimage f.eval ⁻¹' {b}).ncard = f.natDegree) ∧
        IsPathConnected (f.eval ⁻¹' (S f)ᶜ) ∧ IsPathConnected (S f)ᶜ) ∧
      -- (b)
      (2 ≤ f.natDegree → ¬ IsCoveringMap (fun z : ℂ => f.eval z))) ∧
    -- the example
    (∀ z, cubic.eval z = z ^ 3 - 3 * z) ∧ S cubic = {2, -2} ∧
    ∃ g : ({1, -1, 2, -2}ᶜ : Set ℂ) → ({2, -2}ᶜ : Set ℂ),
      (∀ z, (g z : ℂ) = z ^ 3 - 3 * z) ∧ IsCoveringMap g ∧ ∀ b, (g ⁻¹' {b}).ncard = 3 := by
  refine ⟨fun f hf => ⟨S_finite hf, S_empty hf, ?_, partB⟩, cubic_eval, cubic_S, ?_⟩
  · obtain ⟨h1, h2⟩ := covering hf rfl rfl ((S f)ᶜ.restrictPreimage f.eval) fun _ => rfl
    exact ⟨h1, h2, plane (preimage_finite hf (S_finite hf)), plane (S_finite hf)⟩
  · have hE : ({1, -1, 2, -2}ᶜ : Set ℂ) = cubic.eval ⁻¹' {2, -2}ᶜ := by
      rw [preimage_compl, cubic_preimage]
    let g : ({1, -1, 2, -2}ᶜ : Set ℂ) → ({2, -2}ᶜ : Set ℂ) :=
      fun z => ⟨cubic.eval z, hE.subset z.2⟩
    obtain ⟨h1, h2⟩ := covering (by rw [cubic_degree]; omega) (by rw [cubic_S]) hE g fun _ => rfl
    exact ⟨g, fun z => cubic_eval z, h1, fun b => (h2 b).trans cubic_degree⟩

end Arche.Lessons.Next.N4Sheets.Polynomials

