import Arche.Lessons.MissingAlgebra.KroneckerWeber.Inertia
import Arche.Lessons.MissingAlgebra.KroneckerWeber.Ramification
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Norm.Transitivity

/-! # Fields in which one prime is totally ramified

The preamble and Steps 1 and 2 of `nt.kronecker-weber.prime-degree.proof`. -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Total

open NumberField Ideal IsDedekindDomain WithZero Pointwise Ramification

/-- No prime number other than `p` is ramified in `K`. -/
def OnlyAt (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (span {(q : ℤ)})

/-- The prime ideal `(p)` of `ℤ`. -/
def pr (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum ℤ :=
  ⟨span {(p : ℤ)}, (span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp.out), by simpa using hp.out.ne_zero⟩

/-- The ring `Z` of the rational numbers whose denominators are not divisible by `p`. -/
noncomputable def Z (p : ℕ) [Fact p.Prime] : ValuationSubring ℚ := ((pr p).valuation ℚ).valuationSubring

variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_Z {r : ℚ} : r ∈ Z p ↔ (pr p).valuation ℚ r ≤ 1 := Iff.rfl

theorem int_mem_Z (m : ℤ) : (m : ℚ) ∈ Z p := by
  simp

theorem val_p : (pr p).valuation ℚ (p : ℚ) = exp (-1) := by
  have := (pr p).intValuation_singleton (r := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero) rfl
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K := ℚ)] at this
  simpa using this

theorem val_int {m : ℤ} (h : ¬ (p : ℤ) ∣ m) : (pr p).valuation ℚ (m : ℚ) = 1 := by
  have := (pr p).valuation_eq_one_iff_notMem (K := ℚ) (r := m)
  have h2 := this.2 (by simpa [pr, mem_span_singleton] using h)
  simpa using h2

variable {K : Type*} [Field K] [NumberField K]

/-- What the preamble shows: `Q` is the only prime ideal above `p`, with `e = n` and the residue
field `𝔽_p`, and `V_1` is the whole Galois group. -/
structure Tot (p n : ℕ) [Fact p.Prime] (w : HeightOneSpectrum (𝓞 K)) : Prop where
  inD : ∀ σ, InD w σ
  V1 : ∀ σ, σ ∈ V w.asIdeal 1
  val : ∀ r : ℚ, w.valuation K (r : K) = (pr p).valuation ℚ r ^ n
  rep : ∀ x : K, Lev w 0 x → ∃ m : ℤ, Lev w 1 (x - m)
  card : Nat.card (𝓞 K ⧸ w.asIdeal) = p

/-- If `G` is commutative and only `p` is ramified, then `I_p = G`, since the inertia groups
generate `G`. -/
theorem inertia_top [IsGalois ℚ K] (hG : ∀ a b : Gal(K/ℚ), a * b = b * a) (ho : OnlyAt p K)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (p : 𝓞 K) ∈ P) : P.inertia Gal(K/ℚ) = ⊤ := by
  have hov {q : ℕ} (hq : q.Prime) (Q : Ideal (𝓞 K)) [Q.IsPrime] (h : (q : 𝓞 K) ∈ Q) :
      Q.LiesOver (span {(q : ℤ)}) :=
    (liesOver_span_iff IsPrime.ne_top' (Nat.prime_iff_prime_int.1 hq)).2 (by simpa using h)
  have hover := hov hp.out P hP
  rw [eq_top_iff, ← Inertia.partB K, Inertia.gen]
  refine iSup_le fun ⟨Q, hQ, hQ0⟩ => ?_
  have : Q.IsMaximal := hQ.isMaximal hQ0
  obtain ⟨q, -, -, hqQ, hq, -⟩ := exists_prime_and_absNorm_eq_pow Q
  have hoQ := hov hq Q hqQ
  rcases eq_or_ne q p with rfl | hqp
  · exact (Inertia.partC_unique K hG q Q P).le
  · rw [show Q.inertia Gal(K/ℚ) = ⊥ from (Inertia.unramified_iff K).1 (ho q hq hqp) Q hoQ]
    exact bot_le

/-- Preamble: if `G` is commutative of `p`-power order `n` and only `p` is ramified, then
`I_p = G`, and `V_1 = G`, since `|V_0 / V_1|` is prime to `p`. -/
theorem tot [IsGalois ℚ K] (hG : ∀ a b : Gal(K/ℚ), a * b = b * a) {n m : ℕ}
    (hn : Nat.card Gal(K/ℚ) = n) (hm : n = p ^ m) (ho : OnlyAt p K) (w : HeightOneSpectrum (𝓞 K))
    (hw : (p : 𝓞 K) ∈ w.asIdeal) : Tot p n w := by
  have := w.isPrime
  have hgal := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have hover : w.asIdeal.LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_iff IsPrime.ne_top' (Nat.prime_iff_prime_int.1 hp.out)).2 (by simpa using hw)
  have hI := inertia_top hG ho w.asIdeal hw
  have hD : ∀ σ : Gal(K/ℚ), InD w σ := fun σ =>
    inertia_le_stabilizer w.asIdeal (hI ▸ Subgroup.mem_top σ : σ ∈ w.asIdeal.inertia Gal(K/ℚ))
  have hV0 : V w.asIdeal 0 = ⊤ := by rw [V_zero, hI]
  have hV1 : V w.asIdeal 1 = ⊤ := by
    have h1 := (ramification w.asIdeal w.ne_bot hp.out hw).2.2.1.2.2.1
    have h2 : ((V w.asIdeal 1).subgroupOf (V w.asIdeal 0)).index ∣ p ^ m := by
      rw [← hm, ← hn]
      exact (Subgroup.index_dvd_card _).trans (Subgroup.card_subgroup_dvd_card _)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 h2
    have h3 : j = 0 := by
      by_contra h; exact h1 (hj ▸ dvd_pow_self p h)
    rw [h3, pow_zero, Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top, hV0] at hj
    exact top_le_iff.1 hj
  have he : w.asIdeal.ramificationIdx ℤ = n := by
    rw [← Inertia.card_inertia, hI, Subgroup.card_top, hn]
  have hcard : Nat.card (𝓞 K ⧸ w.asIdeal) = p := by
    have h1 := card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(K/ℚ)) (span {(p : ℤ)}) w.asIdeal
    have h2 : MulAction.stabilizer Gal(K/ℚ) w.asIdeal = ⊤ := eq_top_iff.2 fun σ _ => hD σ
    rw [h2, hI] at h1
    have h3 : w.asIdeal.inertiaDeg ℤ = 1 :=
      (Nat.mul_eq_left (Nat.card_pos (α := (⊤ : Subgroup Gal(K/ℚ)))).ne').1 h1.symm
    have : w.asIdeal.IsMaximal := w.isMaximal
    have : (span {(p : ℤ)}).IsMaximal := (pr p).isMaximal
    have h4 := cardQuot_pow_inertiaDeg (span {(p : ℤ)}) w.asIdeal
    rw [h3, pow_one, Submodule.cardQuot_apply, Submodule.cardQuot_apply] at h4
    rw [← h4]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  refine ⟨hD, fun σ => hV1 ▸ Subgroup.mem_top σ, fun r => ?_, fun x hx => ?_, hcard⟩
  · have : w.asIdeal.LiesOver (pr p).asIdeal := hover
    rw [← he]
    exact (HeightOneSpectrum.valuation_liesOver K (pr p) w r).symm
  · have := finite_quot w.asIdeal w.ne_bot
    have : w.asIdeal.IsMaximal := w.isMaximal
    let := Ideal.Quotient.field w.asIdeal
    let := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
    have hchar : CharP (𝓞 K ⧸ w.asIdeal) p := by
      refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hw
    obtain ⟨z, hz⟩ := (ZMod.castHom_bijective (𝓞 K ⧸ w.asIdeal)
      (by rw [← Nat.card_eq_fintype_card, hcard])).2 (cl w x)
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨m, ?_⟩
    have h1 : cl w x = Ideal.Quotient.mk w.asIdeal (m : 𝓞 K) := by
      rw [← hz, map_intCast, map_intCast]
    simpa using (cl_eq_iff hx _).1 h1

section Step1

variable {n : ℕ} {w : HeightOneSpectrum (𝓞 K)} {π : K}

theorem Tot.lev_Z (T : Tot p n w) {r : ℚ} (h : r ∈ Z p) : Lev w 0 (r : K) := by
  rw [Lev, T.val]
  simpa using pow_le_one₀ zero_le (mem_Z.1 h)

/-- Modulo `π^m R` every element of `R` is a polynomial in `π` with integers as coefficients. -/
theorem Tot.expand (T : Tot p n w) (hπ : w.valuation K π = exp (-1)) {x : K} (hx : Lev w 0 x)
    (m : ℕ) : ∃ a : ℕ → ℤ, Lev w m (x - ∑ j ∈ Finset.range m, (a j : K) * π ^ j) := by
  classical
  induction m with
  | zero => exact ⟨0, by simpa using hx⟩
  | succ m ih =>
    obtain ⟨a, h⟩ := ih
    have hπm : w.valuation K (π ^ m) = exp (-(m : ℤ)) := by
      rw [map_pow, hπ, ← exp_nsmul]; simp
    have hπ0 : π ^ m ≠ 0 := by
      intro h0; rw [h0, map_zero] at hπm; exact exp_ne_zero hπm.symm
    obtain ⟨c, hc⟩ := T.rep _ (lev_div (m := 0) hπm (by simpa using h))
    refine ⟨Function.update a m c, ?_⟩
    have h2 := hc.mul hπm.le
    rw [add_comm 1 m] at h2
    convert h2 using 1
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_range.1 hj).ne], Function.update_self, sub_mul,
      div_mul_cancel₀ _ hπ0]
    ring

/-- `R` as a module over `Z`. -/
def Tot.ring (T : Tot p n w) : Submodule (Z p) K where
  carrier := {x | Lev w 0 x}
  add_mem' := Lev.add
  zero_mem' := lev_zero
  smul_mem' r x hx := by
    change Lev w 0 ((r : ℚ) • x)
    rw [Algebra.smul_def]
    exact (T.lev_Z r.2).mul0 hx

variable (p) in
/-- `Z[π]` as a module over `Z`. -/
def poly (π : K) : Submodule (Z p) K where
  carrier := {x | ∃ h : Polynomial ℚ, (∀ j, h.coeff j ∈ Z p) ∧ Polynomial.aeval π h = x}
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, fun j => by rw [Polynomial.coeff_add]; exact add_mem (hg j) (hh j), map_add _ _ _⟩
  zero_mem' := ⟨0, by simp [zero_mem], by simp⟩
  smul_mem' := by
    rintro r _ ⟨h, hh, rfl⟩
    exact ⟨Polynomial.C (r : ℚ) * h, fun j => by rw [Polynomial.coeff_C_mul]; exact mul_mem r.2 (hh j),
      by rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def]; rfl⟩

/-- `R` is a finitely generated `Z`-module: it is generated by the integers of `K`, since for
`b ∉ Q` the norm of `b` is an integer outside `(p)` and a multiple of `b`. -/
theorem Tot.fg [IsGalois ℚ K] (T : Tot p n w) (hn : n ≠ 0) : T.ring.FG := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite ℤ (𝓞 K)).fg_top
  classical
  refine ⟨s.image fun y : 𝓞 K => (y : K), le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact lev_int0 y
  · intro x hx
    set S := Submodule.span (Z p) ((s.image fun y : 𝓞 K => (y : K) : Finset K) : Set K)
    have h1 (y : 𝓞 K) : (y : K) ∈ S := by
      have hy : y ∈ Submodule.span ℤ (s : Set (𝓞 K)) := hs ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
      | zero => simp
      | add y z _ _ h h' => push_cast; exact add_mem h h'
      | smul m y _ h =>
        have := S.smul_mem ⟨(m : ℚ), int_mem_Z m⟩ h
        convert this using 1
        change ((m • y : 𝓞 K) : K) = (m : ℚ) • (y : K)
        rw [zsmul_eq_mul, Algebra.smul_def]; simp
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := w.exists_primeCompl_mul_eq_of_integer x
      (by simpa [Lev] using (show Lev w 0 x from hx))
    have hab' : x * (b : K) = a := hab
    have hb1 : w.valuation K (b : K) = 1 := w.valuation_eq_one_iff_notMem.2 hb
    have hb0 : (b : K) ≠ 0 := by intro h; rw [h, map_zero] at hb1; exact zero_ne_one hb1
    obtain ⟨c, hc⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 K) b
    set N := Algebra.intNorm ℤ (𝓞 K) b
    have hN : ((N : ℚ) : K) = b * c := by
      have := congrArg (fun y : 𝓞 K => (y : K)) hc
      simpa using this
    have hN2 : (N : ℚ) = Algebra.norm ℚ (b : K) := by
      have := Algebra.algebraMap_intNorm (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K) b
      simpa using this
    have hv : w.valuation K ((N : ℚ) : K) = 1 := by
      have h2 := Algebra.norm_eq_prod_automorphisms ℚ (b : K)
      rw [← hN2] at h2
      have h3 : ((N : ℚ) : K) = ∏ σ : Gal(K/ℚ), σ (b : K) := h2
      rw [h3, map_prod]
      exact Finset.prod_eq_one fun σ _ => by rw [val_smul (T.inD σ), hb1]
    have hNZ : (N : ℚ)⁻¹ ∈ Z p := by
      rw [T.val] at hv
      rw [mem_Z, map_inv₀, (pow_eq_one_iff.1 hv).resolve_right hn, inv_one]
    have hN0 : ((N : ℚ) : K) ≠ 0 := by intro h; rw [h, map_zero] at hv; exact zero_ne_one hv
    have := S.smul_mem ⟨_, hNZ⟩ (h1 (a * c))
    convert this using 1
    change x = (N : ℚ)⁻¹ • ((a * c : 𝓞 K) : K)
    rw [Algebra.smul_def, map_inv₀]
    change x = ((N : ℚ) : K)⁻¹ * _
    rw [eq_inv_mul_iff_mul_eq₀ hN0, hN,
      show ((a * c : 𝓞 K) : K) = (a : K) * c from map_mul _ _ _, ← hab']
    ring

/-- **Step 1**: `R = Z[π]`, by Nakayama's lemma. -/
theorem Tot.step1 [IsGalois ℚ K] (T : Tot p n w) (hn : n ≠ 0) (hπ : w.valuation K π = exp (-1))
    {x : K} (hx : Lev w 0 x) :
    ∃ h : Polynomial ℚ, (∀ j, h.coeff j ∈ Z p) ∧ Polynomial.aeval π h = x := by
  have hpZ : (p : ℚ) ∈ Z p := by exact_mod_cast int_mem_Z (p := p) p
  have hpv : w.valuation K (p : K) = exp (-(n : ℤ)) := by
    have := T.val p
    rw [val_p, ← exp_nsmul] at this
    simpa using this
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : T.ring ≤ poly p π := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := span {(⟨p, hpZ⟩ : Z p)}) (T.fg hn) ?_ ?_
    · -- `p` generates the maximal ideal of `Z`
      rw [span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
      intro y
      have h1 : (pr p).valuation ℚ ((p : ℚ) * y + 1) = 1 := by
        have h2 : (pr p).valuation ℚ ((p : ℚ) * y) < 1 := by
          rw [map_mul, val_p]
          refine (mul_le_of_le_one_right' (mem_Z.1 y.2)).trans_lt ?_
          rw [← exp_zero, exp_lt_exp]; norm_num
        rw [add_comm]
        exact Valuation.map_one_add_of_lt _ h2
      have h3 : ((p : ℚ) * y + 1)⁻¹ ∈ Z p := by rw [mem_Z, map_inv₀, h1, inv_one]
      have h0 : (p : ℚ) * y + 1 ≠ 0 := by
        intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
      exact IsUnit.of_mul_eq_one ⟨_, h3⟩ (Subtype.ext (mul_inv_cancel₀ h0))
    · -- `R = Z[π] + p R`
      intro x hx
      obtain ⟨a, ha⟩ := T.expand hπ hx n
      rw [← add_sub_cancel (∑ j ∈ Finset.range n, (a j : K) * π ^ j) x]
      refine Submodule.add_mem_sup ⟨∑ j ∈ Finset.range n, Polynomial.C (a j : ℚ) * Polynomial.X ^ j,
        fun i => ?_, by simp⟩ ?_
      · rw [Polynomial.finsetSum_coeff]
        refine sum_mem fun j _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact int_mem_Z _
        · exact zero_mem _
      · have h1 := lev_div (m := 0) hpv (by simpa using ha)
        have h2 := Submodule.smul_mem_smul (mem_span_singleton_self (⟨p, hpZ⟩ : Z p))
          (show _ ∈ T.ring from h1)
        convert h2 using 1
        change _ = ((p : ℚ)) • (_ / (p : K))
        rw [Algebra.smul_def, map_natCast, mul_div_cancel₀ _ hp0]
  exact key hx

end Step1

section Tools

variable {w : HeightOneSpectrum (𝓞 K)}

theorem val_eq_of_lev {n : ℕ} {x : K} (h : Lev w n x) (h' : ¬ Lev w (n + 1) x) :
    w.valuation K x = exp (-(n : ℤ)) := by
  have h0 : w.valuation K x ≠ 0 := by
    intro h0; exact h' (by rw [Lev, h0]; exact zero_le)
  refine le_antisymm h ?_
  rw [Lev, ← exp_log h0, exp_le_exp] at h'
  rw [← exp_log h0, exp_le_exp]
  push_cast at h'; omega

/-- An element of `V_j` outside `V_{j+1}` has `i(σ) = j + 1`. -/
theorem val_move {π : 𝓞 K} (hπ : w.valuation K (π : K) = exp (-1)) {σ : Gal(K/ℚ)} {j : ℕ}
    (h : σ ∈ V w.asIdeal j) (h' : σ ∉ V w.asIdeal (j + 1)) :
    w.valuation K (σ (π : K) - π) = exp (-((j + 1 : ℕ) : ℤ)) := by
  have h0 := V_anti _ (Nat.zero_le j) h
  exact val_eq_of_lev (x := σ (π : K) - π) (lev_int.2 ((partA w hπ j h0).1 h))
    fun hl => h' ((partA w hπ (j + 1) h0).2 (lev_int.1 hl))

/-- The last place at which the chain of the `V_i` has the value `H ≠ 1`. -/
theorem last_index {H : Subgroup Gal(K/ℚ)} (hH : H ≠ ⊥) {a : ℕ} (ha : V w.asIdeal a = H) :
    ∃ j ≥ a, V w.asIdeal j = H ∧ V w.asIdeal (j + 1) < H := by
  by_contra! hcon
  obtain ⟨N, hN⟩ := V_eventually w
  have h : ∀ k, V w.asIdeal (a + k) = H := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih =>
      have h1 : V w.asIdeal (a + k + 1) ≤ H := ih ▸ V_anti _ (Nat.le_succ _)
      exact h1.eq_of_not_lt (hcon (a + k) (by omega) ih)
  exact hH (by rw [← h N, hN _ (by omega)])

/-- Every ring of integers has a prime ideal above `p`. -/
theorem exists_above (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal := by
  have : (span {(p : ℤ)}).IsPrime := (pr p).isPrime
  obtain ⟨Q, hQ, hQ'⟩ := (inferInstance : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 K)))
  have hmem : (p : 𝓞 K) ∈ Q := by
    have h : (p : ℤ) ∈ Q.under ℤ := hQ'.over ▸ mem_span_singleton_self _
    simpa using h
  refine ⟨⟨Q, hQ, fun h => ?_⟩, hmem⟩
  rw [h, mem_bot] at hmem
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hmem)

/-- A prime that is unramified in `K` is unramified in every Galois subfield. -/
theorem unramified_down (K' : Type*) [Field K'] [NumberField K'] [Algebra K' K] [IsGalois ℚ K']
    [IsGalois ℚ K] {q : ℕ} (h : Algebra.IsUnramifiedIn (𝓞 K) (span {(q : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 K') (span {(q : ℤ)}) := by
  rw [Inertia.unramified_iff] at h ⊢
  intro Q' _ hQ'
  obtain ⟨Q, hQ, hQQ⟩ := (inferInstance : Nonempty (Q'.primesOver (𝓞 K)))
  have hover : Q.LiesOver (span {(q : ℤ)}) := LiesOver.trans Q Q' _
  rw [hQQ.over, ← Inertia.partA K' K Q, h Q hover, Subgroup.map_bot]

omit hp in
theorem OnlyAt.down (K' : Type*) [Field K'] [NumberField K'] [Algebra K' K] [IsGalois ℚ K']
    [IsGalois ℚ K] (h : OnlyAt p K) : OnlyAt p K' :=
  fun q hq hqp => unramified_down K' (h q hq hqp)

end Tools

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Total
