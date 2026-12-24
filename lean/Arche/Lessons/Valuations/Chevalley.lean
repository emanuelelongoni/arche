import Arche.Lessons.Valuations.ValuationRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Extending a homomorphism to an algebraically closed field as far as possible. -/

namespace Arche.Lessons.Valuations.Chevalley
open Polynomial

section Pairs
variable {K Ω : Type*} [Field K] [Field Ω]

/-! A pair of a subring `V` of `K` and a homomorphism `V → Ω` is given by its graph, a subring of
`K × Ω`. One pair extends another exactly if its graph is larger. -/

/-- The subrings of `K × Ω` that are graphs. -/
def IsGraph (G : Subring (K × Ω)) : Prop := ∀ ω, (0, ω) ∈ G → ω = 0

/-- The graph of a homomorphism. -/
def graph (V : Subring K) (ψ : V →+* Ω) : Subring (K × Ω) := (V.subtype.prod ψ).range

lemma mem_graph {V : Subring K} {ψ : V →+* Ω} {x : K} {ω : Ω} :
    (x, ω) ∈ graph V ψ ↔ ∃ h : x ∈ V, ψ ⟨x, h⟩ = ω := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hv
    exact ⟨v.2, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨x, h⟩, rfl⟩

lemma isGraph_graph (V : Subring K) (ψ : V →+* Ω) : IsGraph (graph V ψ) := by
  intro ω h
  obtain ⟨h0, rfl⟩ := mem_graph.mp h
  exact map_zero ψ

lemma IsGraph.unique {G : Subring (K × Ω)} (hG : IsGraph G) {x : K} {ω ω' : Ω}
    (h : (x, ω) ∈ G) (h' : (x, ω') ∈ G) : ω = ω' := by
  have := G.sub_mem h h'
  rw [Prod.mk_sub_mk, sub_self] at this
  exact sub_eq_zero.mp (hG _ this)

/-- Each such subring is the graph of a homomorphism. -/
lemma IsGraph.exists_hom {G : Subring (K × Ω)} (hG : IsGraph G) :
    ∃ (V : Subring K) (ψ : V →+* Ω), G = graph V ψ := by
  let V : Subring K := G.map (RingHom.fst K Ω)
  have ex (x : V) : ∃ ω, ((x : K), ω) ∈ G := by
    obtain ⟨⟨y, ω⟩, h, e⟩ := x.2
    exact ⟨ω, by rw [← e]; exact h⟩
  choose f hf using ex
  let ψ : V →+* Ω :=
    { toFun := f
      map_one' := hG.unique (hf 1) G.one_mem
      map_zero' := hG.unique (hf 0) G.zero_mem
      map_add' := fun x y => hG.unique (hf (x + y)) (G.add_mem (hf x) (hf y))
      map_mul' := fun x y => hG.unique (hf (x * y)) (G.mul_mem (hf x) (hf y)) }
  refine ⟨V, ψ, Subring.ext fun ⟨x, ω⟩ => ?_⟩
  rw [mem_graph]
  constructor
  · intro h
    exact ⟨⟨(x, ω), h, rfl⟩, hG.unique (hf _) h⟩
  · rintro ⟨h, rfl⟩
    exact hf ⟨x, h⟩

/-- Step 1. The union of a chain of pairs is a pair, so there is a pair above a given one that
cannot be extended further. -/
lemma exists_largest (G₀ : Subring (K × Ω)) (h₀ : IsGraph G₀) :
    ∃ G, IsGraph G ∧ G₀ ≤ G ∧ ∀ G', IsGraph G' → G ≤ G' → G' ≤ G := by
  obtain ⟨G, le, max⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | IsGraph G}
    (fun c hc chain y hy => ⟨sSup c, fun ω h => by
      obtain ⟨G, hG, hω⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ chain.directedOn).mp h
      exact hc hG ω hω, fun _ => le_sSup⟩) G₀ h₀
  exact ⟨G, max.prop, le, fun G' h le => max.le_of_ge h le⟩

/-- Step 1. If `ψ s = t ≠ 0`, then `ψ` extends to `V[s⁻¹]` by `a s⁻ⁿ ↦ ψ(a) t⁻ⁿ`. -/
lemma inverse_mem {G : Subring (K × Ω)} (hG : IsGraph G)
    (max : ∀ G', IsGraph G' → G ≤ G' → G' ≤ G) {s : K} {t : Ω} (hs : (s, t) ∈ G) (ht : t ≠ 0) :
    (s⁻¹, t⁻¹) ∈ G := by
  have s0 : s ≠ 0 := by rintro rfl; exact ht (hG t hs)
  have pow (n : ℕ) : (s ^ n, t ^ n) ∈ G := G.pow_mem hs n
  -- the pairs `(a s⁻ⁿ, ψ(a) t⁻ⁿ)`
  let G' : Subring (K × Ω) :=
    { carrier := {p | ∃ n : ℕ, (s ^ n * p.1, t ^ n * p.2) ∈ G}
      one_mem' := ⟨0, by
        change (s ^ 0 * 1, t ^ 0 * 1) ∈ G
        rw [pow_zero, pow_zero, one_mul, one_mul]; exact G.one_mem⟩
      zero_mem' := ⟨0, by
        change (s ^ 0 * 0, t ^ 0 * 0) ∈ G
        rw [mul_zero, mul_zero]; exact G.zero_mem⟩
      mul_mem' := by
        rintro ⟨x, ω⟩ ⟨y, η⟩ ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        have := G.mul_mem hm hn
        rw [Prod.mk_mul_mk] at this
        convert this using 2 <;> simp only [Prod.mk_mul_mk] <;> ring
      add_mem' := by
        rintro ⟨x, ω⟩ ⟨y, η⟩ ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        have := G.add_mem (G.mul_mem (pow n) hm) (G.mul_mem (pow m) hn)
        rw [Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk_add_mk] at this
        convert this using 2 <;> simp only [Prod.mk_add_mk] <;> ring
      neg_mem' := by
        rintro ⟨x, ω⟩ ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have := G.neg_mem hm
        rw [Prod.neg_mk] at this
        convert this using 2 <;> simp only [Prod.neg_mk] <;> ring }
  refine max G' ?_ ?_ ?_
  · rintro ω ⟨n, hn⟩
    rw [mul_zero] at hn
    exact (mul_eq_zero.mp (hG _ hn)).resolve_left (pow_ne_zero n ht)
  · exact fun p hp => ⟨0, by simpa using hp⟩
  · exact ⟨1, by
      change (s ^ 1 * s⁻¹, t ^ 1 * t⁻¹) ∈ G
      rw [pow_one, pow_one, mul_inv_cancel₀ s0, mul_inv_cancel₀ ht]; exact G.one_mem⟩

end Pairs

section Degrees
variable {K : Type*} [Field K] {V : Subring K} {𝔪 : Ideal V}

/-- There is an equation `1 = a₀ + a₁ x + ⋯ + a_p x ^ p` with `a_i ∈ 𝔪`. -/
def Equation (𝔪 : Ideal V) (x : K) (p : ℕ) : Prop :=
  ∃ f : V[X], (∀ i, f.coeff i ∈ 𝔪) ∧ f.natDegree ≤ p ∧ aeval x f = 1

/-- Step 2. The last member of the first equation is replaced with the help of the second. -/
lemma smaller (units : ∀ s, s ∉ 𝔪 → IsUnit s) (proper : (1 : V) ∉ 𝔪) {x : K} (hx : x ≠ 0)
    {p q : ℕ} (hp : 1 ≤ p) (hq : q ≤ p) (h : Equation 𝔪 x p) (h' : Equation 𝔪 x⁻¹ q) :
    Equation 𝔪 x (p - 1) := by
  classical
  obtain ⟨f, fm, fd, f1⟩ := h
  obtain ⟨g, gm, gd, g1⟩ := h'
  obtain ⟨u, hu⟩ := units (1 - g.coeff 0) fun h => proper (by
    have := 𝔪.add_mem h (gm 0); rwa [sub_add_cancel] at this)
  let w : V := ↑u⁻¹
  have hw : (w : K) * (1 - g.coeff 0) = 1 := by
    have : w * (1 - g.coeff 0) = 1 := by rw [← hu]; exact u.inv_mul
    exact_mod_cast congrArg Subtype.val this
  -- `1 = c₁ x⁻¹ + ⋯ + c_q x⁻q` with `c_j = w b_j`
  have second : ∑ j ∈ Finset.range q, (w : K) * g.coeff (j + 1) * x⁻¹ ^ (j + 1) = 1 := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le gd), Finset.sum_range_succ'] at g1
    simp only [Subring.smul_def, smul_eq_mul, pow_zero, mul_one] at g1
    rw [← hw, ← eq_sub_of_add_eq g1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  refine ⟨f.erase p + ∑ j ∈ Finset.range q,
    monomial (p - 1 - j) (f.coeff p * (w * g.coeff (j + 1))), fun i => ?_, ?_, ?_⟩
  · rw [coeff_add, finsetSum_coeff]
    refine 𝔪.add_mem ?_ (𝔪.sum_mem fun j _ => ?_)
    · rw [coeff_erase]; split_ifs
      · exact 𝔪.zero_mem
      · exact fm i
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs
      · exact 𝔪.mul_mem_right _ (fm p)
      · exact 𝔪.zero_mem
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_add, finsetSum_coeff, Finset.sum_eq_zero, add_zero, coeff_erase]
    · split_ifs with e
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro j _
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
  · have first : aeval x (f.erase p) = 1 - (f.coeff p : K) * x ^ p := by
      have := congrArg (aeval x) (monomial_add_erase f p)
      rw [map_add, f1, aeval_monomial] at this
      exact eq_sub_of_add_eq' this
    have last : aeval x (∑ j ∈ Finset.range q,
        monomial (p - 1 - j) (f.coeff p * (w * g.coeff (j + 1)))) = (f.coeff p : K) * x ^ p := by
      conv_rhs => rw [← mul_one ((f.coeff p : K) * x ^ p), ← second, Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have e : x ^ p * x⁻¹ ^ (j + 1) = x ^ (p - 1 - j) := by
        have : p = (p - 1 - j) + (j + 1) := by omega
        conv_lhs => rw [this]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
      rw [aeval_monomial, ← e]
      change ((f.coeff p * (w * g.coeff (j + 1)) : V) : K) * _ = _
      push_cast; ring
    rw [map_add, first, last, sub_add_cancel]

/-- Step 2. `𝔪 V[x] ≠ V[x]` or `𝔪 V[x⁻¹] ≠ V[x⁻¹]`: two equations of least degrees contradict each
other. -/
lemma not_both (units : ∀ s, s ∉ 𝔪 → IsUnit s) (proper : (1 : V) ∉ 𝔪) {x : K} (hx : x ≠ 0) :
    (¬ ∃ p, Equation 𝔪 x p) ∨ ¬ ∃ q, Equation 𝔪 x⁻¹ q := by
  classical
  by_contra! h
  obtain ⟨hp, hq⟩ := h
  have pos {y : K} {n : ℕ} (h : Equation 𝔪 y n) : 1 ≤ n := by
    by_contra! n0
    obtain ⟨f, fm, fd, f1⟩ := h
    rw [eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega), aeval_C] at f1
    exact proper ((Subtype.ext f1 : f.coeff 0 = 1) ▸ fm 0)
  have P := Nat.find_spec hp
  have Q := Nat.find_spec hq
  rcases le_total (Nat.find hq) (Nat.find hp) with le | le
  · exact Nat.find_min hp (by have := pos P; omega) (smaller units proper hx (pos P) le P Q)
  · exact Nat.find_min hq (by have := pos Q; omega)
      (smaller units proper (inv_ne_zero hx) (pos Q) le Q (by rwa [inv_inv]))

end Degrees

section Adding
variable {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] {V : Subring K} (ψ : V →+* Ω)

/-- Step 3. If `𝔪 V[x] ≠ V[x]`, then `ψ` extends to `V[x]`. -/
lemma extends_to (units : ∀ s, s ∉ RingHom.ker ψ → IsUnit s) {x : K}
    (h : ¬ ∃ p, Equation (RingHom.ker ψ) x p) :
    ∃ ψ' : Algebra.adjoin V {x} →+* Ω, ∀ v : V, ψ' (algebraMap V _ v) = ψ v := by
  set 𝔪 := RingHom.ker ψ with h𝔪
  let B := Algebra.adjoin V {x}
  let y : B := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have surj : Function.Surjective (aeval (R := V) y) := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ Algebra.adjoin V {x} := hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨f, hf⟩ := hz'
    refine ⟨f, Subtype.ext (Eq.trans ?_ hf)⟩
    exact (aeval_algHom_apply B.val y f).symm
  have ne : 𝔪.map (algebraMap V B) ≠ ⊤ := by
    intro top
    have e : algebraMap V B = (aeval (R := V) y : V[X] →ₐ[V] B).toRingHom.comp C := by
      ext v; simp
    rw [e, ← Ideal.map_map, Ideal.eq_top_iff_one] at top
    obtain ⟨f, hf, f1⟩ := (Ideal.mem_map_iff_of_surjective _ surj).mp top
    refine h ⟨f.natDegree, f, Ideal.mem_map_C_iff.mp hf, le_rfl, ?_⟩
    have := congrArg B.val f1
    rw [map_one] at this
    rw [← this]
    exact aeval_algHom_apply B.val y f
  obtain ⟨𝔫, max, le⟩ := Ideal.exists_le_maximal _ ne
  have m_max : 𝔪.IsMaximal := by
    refine ⟨⟨RingHom.ker_ne_top ψ, fun J hJ => ?_⟩⟩
    obtain ⟨s, hs, hs'⟩ := Set.exists_of_ssubset hJ
    exact J.eq_top_of_isUnit_mem hs (units s hs')
  let _ : Field (V ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let _ : Field (B ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  -- the field `V[x]/𝔫` over `k = V/𝔪`, and the embedding of `k` into `Ω`
  let i : V ⧸ 𝔪 →+* B ⧸ 𝔫 := Ideal.quotientMap 𝔫 (algebraMap V B) (Ideal.map_le_iff_le_comap.mp le)
  let j : V ⧸ 𝔪 →+* Ω := RingHom.kerLift ψ
  algebraize [i, j]
  let ybar : B ⧸ 𝔫 := Ideal.Quotient.mk 𝔫 y
  have gen : Function.Surjective (aeval (R := V ⧸ 𝔪) ybar) := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, rfl⟩ := surj b
    refine ⟨f.map (Ideal.Quotient.mk 𝔪), ?_⟩
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
    rfl
  -- `ybar` is algebraic, because a polynomial ring is not a field
  have alg : IsAlgebraic (V ⧸ 𝔪) ybar := by
    by_contra tr
    have inj := transcendental_iff_injective.mp tr
    exact Polynomial.not_isField (V ⧸ 𝔪)
      ((RingEquiv.ofBijective (aeval (R := V ⧸ 𝔪) ybar) ⟨inj, gen⟩).toMulEquiv.isField
        (Field.toIsField _))
  have : Algebra.IsAlgebraic (V ⧸ 𝔪) (B ⧸ 𝔫) := ⟨fun z => by
    obtain ⟨f, rfl⟩ := gen z
    have mem : ybar ∈ integralClosure (V ⧸ 𝔪) (B ⧸ 𝔫) := alg.isIntegral
    have int : IsIntegral (V ⧸ 𝔪) (aeval ybar f) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr mem) (aeval_mem_adjoin_singleton _ ybar)
    exact int.isAlgebraic⟩
  let l : B ⧸ 𝔫 →ₐ[V ⧸ 𝔪] Ω := IsAlgClosed.lift
  refine ⟨l.toRingHom.comp (Ideal.Quotient.mk 𝔫), fun v => ?_⟩
  exact l.commutes (Ideal.Quotient.mk 𝔪 v)

end Adding

variable {K : Type*} [Field K]

/-- Step 3. Part (a), the theorem of Chevalley. -/
lemma chevalley_extension {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (A : Subring K) (φ : A →+* Ω) :
    ∃ (V : ValuationSubring K) (hA : A ≤ V.toSubring) (ψ : V →+* Ω),
      (∀ a : A, ψ ⟨a, hA a.2⟩ = φ a) ∧ RingHom.ker ψ = IsLocalRing.maximalIdeal V := by
  obtain ⟨G, hG, le, max⟩ := exists_largest (graph A φ) (isGraph_graph A φ)
  obtain ⟨V, ψ, rfl⟩ := hG.exists_hom
  have units (s : V) (hs : s ∉ RingHom.ker ψ) : IsUnit s := by
    have ht : ψ s ≠ 0 := hs
    obtain ⟨h, -⟩ := mem_graph.mp (inverse_mem hG max (mem_graph.mpr ⟨s.2, rfl⟩) ht)
    have s0 : (s : K) ≠ 0 := fun e => ht (by rw [show s = 0 from Subtype.ext e, map_zero])
    exact IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ s0))
  have add {x : K} (h : ¬ ∃ p, Equation (RingHom.ker ψ) x p) : x ∈ V := by
    obtain ⟨ψ', hψ'⟩ := extends_to ψ units h
    let B : Subring K := (Algebra.adjoin V {x}).toSubring
    have big := max (graph B ψ') (isGraph_graph B ψ') (by
      rintro ⟨v, ω⟩ hv
      obtain ⟨hvV, rfl⟩ := mem_graph.mp hv
      exact mem_graph.mpr ⟨(Algebra.adjoin V {x}).algebraMap_mem ⟨v, hvV⟩, hψ' ⟨v, hvV⟩⟩)
    have hx : x ∈ B := Algebra.subset_adjoin (Set.mem_singleton x)
    exact (mem_graph.mp (big (mem_graph.mpr ⟨hx, rfl⟩))).1
  let W : ValuationSubring K := { V with
    mem_or_inv_mem' := fun x => by
      by_cases x0 : x = 0
      · left; rw [x0]; exact V.zero_mem
      exact (not_both units (RingHom.ker ψ |>.ne_top_iff_one.mp (RingHom.ker_ne_top ψ)) x0).imp
        add add }
  let ψW : W →+* Ω := ψ
  refine ⟨W, fun a ha => (mem_graph.mp (le (mem_graph.mpr ⟨ha, rfl⟩))).1, ψW, fun a => ?_, ?_⟩
  · exact (mem_graph.mp (le (mem_graph.mpr ⟨a.2, rfl⟩))).2
  · ext s
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hs hu
      exact (hu.map ψW).ne_zero hs
    · intro hs
      by_contra h
      exact hs (units s h)

/-- Step 4. An equation `x = a₀ + a₁ x⁻¹ + ⋯ + a_m x⁻ᵐ` shows that `x` is integral. -/
lemma integral_of_mem {A : Subring K} {x : K} (hx : x ≠ 0) (h : x ∈ Algebra.adjoin A {x⁻¹}) :
    IsIntegral A x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨f, hf⟩ := h
  change aeval x⁻¹ f = x at hf
  let m := f.natDegree
  let g : A[X] := ∑ i ∈ Finset.range (m + 1), monomial (m - i) (f.coeff i)
  have hg : g.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun i _ => (degree_monomial_le _ _).trans_lt ?_)
    exact_mod_cast (by omega : m - i < m + 1)
  refine ⟨X ^ (m + 1) - g, monic_X_pow_sub hg, ?_⟩
  change aeval x (X ^ (m + 1) - g) = 0
  rw [map_sub, map_pow, aeval_X, sub_eq_zero]
  conv_lhs => rw [pow_succ]; arg 2; rw [← hf]
  rw [aeval_eq_sum_range, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
  have e : x ^ m * x⁻¹ ^ i = x ^ (m - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi']
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  rw [aeval_monomial, ← e, Algebra.smul_def]; ring

/-- Step 4. Part (b). -/
lemma integral_iff (A : Subring K) (x : K) :
    IsIntegral A x ↔ ∀ V : ValuationSubring K, A ≤ V.toSubring → x ∈ V := by
  constructor
  · rintro ⟨p, monic, hp⟩ V hA
    let i : A →+* V := Subring.inclusion hA
    have int : IsIntegral V x := ⟨p.map i, monic.map i, by rw [eval₂_map]; exact hp⟩
    have b : ValuationRing.ElementOrInverse V K := fun y _ =>
      (V.mem_or_inv_mem y).imp (fun h => ⟨⟨y, h⟩, rfl⟩) fun h => ⟨⟨_, h⟩, rfl⟩
    obtain ⟨r, rfl⟩ := ValuationRing.integral_mem b x int
    exact r.2
  · intro all
    by_contra hx
    have x0 : x ≠ 0 := by rintro rfl; exact hx isIntegral_zero
    let D := Algebra.adjoin A {x⁻¹}
    let y : D := ⟨x⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
    have nonunit : y ∈ nonunits D := by
      intro hu
      obtain ⟨z, hz⟩ := hu.exists_right_inv
      have e : (z : K) = x := by
        have := congrArg Subtype.val hz
        change x⁻¹ * (z : K) = 1 at this
        field_simp at this
        exact this
      have mem : (z : K) ∈ D := z.2
      rw [e] at mem
      exact hx (integral_of_mem x0 mem)
    obtain ⟨𝔫, max, hy⟩ := exists_max_ideal_of_mem_nonunits nonunit
    let _ : Field (D ⧸ 𝔫) := Ideal.Quotient.field 𝔫
    let φ : D.toSubring →+* AlgebraicClosure (D ⧸ 𝔫) :=
      (algebraMap (D ⧸ 𝔫) _).comp (Ideal.Quotient.mk 𝔫)
    obtain ⟨V, hD, ψ, ext, ker⟩ := chevalley_extension D.toSubring φ
    have hyV : (⟨x⁻¹, hD y.2⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [← ker, RingHom.mem_ker]
      refine (ext y).trans ?_
      change algebraMap (D ⧸ 𝔫) _ (Ideal.Quotient.mk 𝔫 y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
    have hxV : x ∈ V := all V fun a ha => hD (D.algebraMap_mem ⟨a, ha⟩)
    exact hyV (IsUnit.of_mul_eq_one ⟨x, hxV⟩ (Subtype.ext (inv_mul_cancel₀ x0)))

/-- `ring.valuations.chevalley.proof`. (a) A homomorphism from a subring `A` of `K` to an
algebraically closed field extends to a valuation ring of `K`, with the maximal ideal as its kernel.
(b) The integral closure of `A` in `K` is the intersection of the valuation rings of `K` that
contain `A`. -/
theorem chevalley (A : Subring K) :
    (∀ (Ω : Type*) [Field Ω] [IsAlgClosed Ω] (φ : A →+* Ω),
      ∃ (V : ValuationSubring K) (hA : A ≤ V.toSubring) (ψ : V →+* Ω),
        IsFractionRing V K ∧ (∀ a : A, ψ ⟨a, hA a.2⟩ = φ a) ∧
        RingHom.ker ψ = IsLocalRing.maximalIdeal V) ∧
    (integralClosure A K : Set K) =
      ⋂ (V : ValuationSubring K) (_ : A ≤ V.toSubring), (V : Set K) := by
  constructor
  · intro Ω _ _ φ
    obtain ⟨V, hA, ψ, h⟩ := chevalley_extension A φ
    exact ⟨V, hA, ψ, inferInstance, h⟩
  · ext x
    simp only [Set.mem_iInter, SetLike.mem_coe, mem_integralClosure_iff]
    exact integral_iff A x

end Arche.Lessons.Valuations.Chevalley
