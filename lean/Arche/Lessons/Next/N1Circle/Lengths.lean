import Arche.Lessons.Next.N1Circle.Gcd
import Arche.Lessons.Next.N1Circle.Pairings

/-!
# Factorisations of a function on the circle are pairings of its zeros

A factorisation up to order and units is a multiset of irreducible classes of associated elements
whose product is the class of `f`.
-/

namespace Arche.Lessons.Next.N1Circle.Lengths

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial Pairings
open Degree (line deg_line)

noncomputable section

/-- The factorisations of `f` into irreducible factors, up to order and units. -/
def Factorisations (f : Trig) : Set (Multiset (Associates Trig)) :=
  {M | (∀ q ∈ M, Irreducible q) ∧ M.prod = Associates.mk f}

/-- The list of the zeros of a class of associated elements. -/
def zl (q : Associates Trig) : Multiset ℂ := Quotient.lift zeros (fun f g (h : Associated f g) => by
  by_cases hf : f = 0
  · rw [hf, (h.eq_zero_iff.mp hf)]
  · exact (associated_iff hf fun hg => hf (h.eq_zero_iff.mpr hg)).mp h) q

@[simp] theorem zl_mk (f : Trig) : zl (Associates.mk f) = zeros f := rfl

open Classical in
/-- The pairs of zeros of those factors whose zeros lie on the circle. -/
def circlePairs (M : Multiset (Associates Trig)) : Multiset (Multiset ℂ) :=
  (M.map zl).filter fun s => ∀ a ∈ s, ‖a‖ = 1

theorem circlePairs_eq [DecidablePred fun s : Multiset ℂ => ∀ a ∈ s, ‖a‖ = 1]
    (M : Multiset (Associates Trig)) :
    circlePairs M = (M.map zl).filter fun s => ∀ a ∈ s, ‖a‖ = 1 := by
  unfold circlePairs
  congr

/-! ## Step 1: the number of factors -/

theorem card_factors (s : Multiset Trig) (h : ∀ q ∈ s, Irreducible q) :
    s.prod ≠ 0 ∧ deg (s.prod : Trig) = s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [Multiset.prod_zero, Multiset.card_zero, ← isUnit_iff_deg one_ne_zero]
    exact isUnit_one
  | cons q s ih =>
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (by simp [hr])
    have hq := h q (by simp)
    rw [Multiset.prod_cons, Multiset.card_cons]
    refine ⟨mul_ne_zero hq.ne_zero h1, ?_⟩
    rw [deg_mul hq.ne_zero h1, h2, (Primes.irreducible_iff q).mp hq, add_comm]

theorem card_factorisation {f : Trig} (hf : f ≠ 0) {M} (hM : M ∈ Factorisations f) :
    M.card = deg f := by
  obtain ⟨s, rfl⟩ : ∃ s : Multiset Trig, s.map Associates.mk = M :=
    ⟨M.map Quotient.out, by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun q _ => Associates.quot_out q).trans (Multiset.map_id M)⟩
  obtain ⟨h1, h2⟩ := hM
  obtain ⟨h3, h4⟩ := card_factors s fun q hq =>
    Associates.irreducible_mk.mp (h1 _ (Multiset.mem_map_of_mem _ hq))
  rw [Associates.prod_mk, Associates.mk_eq_mk_iff_associated] at h2
  have h5 := congrArg Multiset.card ((associated_iff h3 hf).mp h2)
  rw [card_zeros h3, card_zeros hf, h4] at h5
  rw [Multiset.card_map]
  omega

/-! ## Step 2: factorisations are pairings -/

theorem zl_injOn {p q : Associates Trig} (hp : p ≠ 0) (hq : q ≠ 0) (h : zl p = zl q) : p = q := by
  induction p using Quotient.inductionOn with | _ f =>
  induction q using Quotient.inductionOn with | _ g =>
  change Associates.mk f = Associates.mk g
  have hf : f ≠ 0 := fun e => hp (Associates.mk_eq_zero.mpr e)
  have hg : g ≠ 0 := fun e => hq (Associates.mk_eq_zero.mpr e)
  exact Associates.mk_eq_mk_iff_associated.mpr ((associated_iff hf hg).mpr h)

theorem zl_mul {p q : Associates Trig} (hp : p ≠ 0) (hq : q ≠ 0) : zl (p * q) = zl p + zl q := by
  induction p using Quotient.inductionOn with | _ f =>
  induction q using Quotient.inductionOn with | _ g =>
  change zl (Associates.mk f * Associates.mk g) = zeros f + zeros g
  rw [Associates.mk_mul_mk, zl_mk]
  exact zeros_mul (fun e => hp (Associates.mk_eq_zero.mpr e))
    fun e => hq (Associates.mk_eq_zero.mpr e)

/-- The zeros of a product are those of its factors together. -/
theorem zl_prod {M : Multiset (Associates Trig)} (h : ∀ q ∈ M, Irreducible q) :
    M.prod ≠ 0 ∧ zl M.prod = (M.map zl).sum := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨by simp, zeros_one⟩
  | cons q M ih =>
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (by simp [hr])
    have hq := (h q (by simp)).ne_zero
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ← h2]
    exact ⟨mul_ne_zero hq h1, zl_mul hq h1⟩

/-- The zeros of an irreducible factor: two points of the circle, or a pair `a ≠ 1/conj a`. -/
theorem zl_irreducible {q : Associates Trig} (h : Irreducible q) :
    ((zl q).card = 2 ∧ ∀ a ∈ zl q, ‖a‖ = 1) ∨ ∃ a, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ zl q = small a := by
  induction q using Quotient.inductionOn with | _ f =>
  have hf := (Primes.irreducible_iff f).mp (Associates.irreducible_mk.mp h)
  change ((zeros f).card = 2 ∧ ∀ a ∈ zeros f, ‖a‖ = 1) ∨ ∃ a, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ zeros f = small a
  rcases Primes.two_zeros hf with ⟨a, b, ha, hb, hz⟩ | ⟨a, ha, hn, hz⟩
  · exact Or.inl (by simp [hz, ha, hb])
  · exact Or.inr ⟨a, ha, hn, by rw [hz, small_pair hn]⟩

/-- Each such pair is the list of zeros of an irreducible class. -/
theorem exists_class {s : Multiset ℂ} (hs : Symm s) (h2 : s.card = 2) :
    ∃ q : Associates Trig, Irreducible q ∧ zl q = s := by
  obtain ⟨f, hf, hz⟩ := exists_of_symm hs (by simp [h2])
  refine ⟨Associates.mk f, Associates.irreducible_mk.mpr ((Primes.irreducible_iff f).mpr ?_), hz⟩
  have := card_zeros hf
  rw [hz] at this
  omega

theorem circ_small {a : ℂ} (hn : ‖a‖ ≠ 1) : circ (small a) = 0 := by
  rw [small_pair hn]
  refine Multiset.filter_eq_nil.mpr fun b hb => ?_
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact hn
  · rwa [norm_refl, inv_eq_one]

/-- The pairs on the circle use exactly the zeros on the circle. -/
theorem circ_sum [DecidablePred fun s : Multiset ℂ => ∀ a ∈ s, ‖a‖ = 1] {N : Multiset (Multiset ℂ)}
    (h : ∀ s ∈ N, (s.card = 2 ∧ ∀ a ∈ s, ‖a‖ = 1) ∨ ∃ a, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ s = small a) :
    (N.filter fun s => ∀ a ∈ s, ‖a‖ = 1).sum = circ N.sum := by
  induction N using Multiset.induction_on with
  | empty => simp [circ]
  | cons s N ih =>
    rw [Multiset.sum_cons, circ_add, ← ih fun t ht => h t (by simp [ht])]
    rcases h s (by simp) with ⟨-, h1⟩ | ⟨a, ha, hn, rfl⟩
    · rw [Multiset.filter_cons_of_pos _ h1, Multiset.sum_cons]
      congr 1
      exact (Multiset.filter_eq_self.mpr h1).symm
    · rw [Multiset.filter_cons_of_neg, circ_small hn, zero_add]
      exact fun h' => hn (h' a (by simp [small_pair hn]))

/-- Factorisations correspond to the pairings of the zeros on the circle. -/
theorem bijOn {f : Trig} (hf : f ≠ 0) :
    Set.BijOn circlePairs (Factorisations f) (Joinings (circ (zeros f))) := by
  classical
  have kinds : ∀ M ∈ Factorisations f, ∀ s ∈ M.map zl,
      (s.card = 2 ∧ ∀ a ∈ s, ‖a‖ = 1) ∨ ∃ a, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ s = small a := by
    intro M hM s hs
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hs
    exact zl_irreducible (hM.1 q hq)
  have total : ∀ M ∈ Factorisations f, (M.map zl).sum = zeros f := fun M hM => by
    rw [← (zl_prod hM.1).2, hM.2, zl_mk]
  refine ⟨fun M hM => ⟨fun s hs => ?_, ?_⟩, fun M hM M' hM' h => ?_, fun P hP => ?_⟩
  · rw [circlePairs_eq] at hs
    obtain ⟨hs, h1⟩ := Multiset.mem_filter.mp hs
    rcases kinds M hM s hs with h | ⟨a, ha, hn, rfl⟩
    · exact h.1
    · exact absurd (h1 a (by simp [small_pair hn])) hn
  · rw [← total M hM, circlePairs_eq]
    exact circ_sum (kinds M hM)
  · -- outside the circle there is only one way to form pairs
    have h' : (M.map zl).filter (fun s => ∀ a ∈ s, ‖a‖ = 1) =
        (M'.map zl).filter fun s => ∀ a ∈ s, ‖a‖ = 1 := by
      rwa [circlePairs_eq, circlePairs_eq] at h
    have out : ∀ M ∈ Factorisations f, ∀ s ∈ (M.map zl).filter (fun s => ¬ ∀ a ∈ s, ‖a‖ = 1),
        ∃ a ≠ 0, s = small a := by
      intro M hM s hs
      obtain ⟨hs, h1⟩ := Multiset.mem_filter.mp hs
      rcases kinds M hM s hs with h | ⟨a, ha, -, e⟩
      · exact absurd h.2 h1
      · exact ⟨a, ha, e⟩
    have e1 := Multiset.filter_add_not (fun s : Multiset ℂ => ∀ a ∈ s, ‖a‖ = 1) (M.map zl)
    have e2 := Multiset.filter_add_not (fun s : Multiset ℂ => ∀ a ∈ s, ‖a‖ = 1) (M'.map zl)
    have h2 : (M.map zl).filter (fun s => ¬ ∀ a ∈ s, ‖a‖ = 1) =
        (M'.map zl).filter fun s => ¬ ∀ a ∈ s, ‖a‖ = 1 := by
      refine small_unique (out M hM) (out M' hM') ?_
      have s1 := congrArg Multiset.sum e1
      have s2 := congrArg Multiset.sum e2
      rw [Multiset.sum_add, total M hM] at s1
      rw [Multiset.sum_add, total M' hM', ← h', ← s1] at s2
      exact (add_left_cancel s2).symm
    have h3 : M.map zl = M'.map zl := by rw [← e1, ← e2, h', h2]
    -- and a factor is given up to units by its zeros
    have back : ∀ M ∈ Factorisations f,
        (M.map zl).map (Function.invFunOn zl {q | Irreducible q}) = M := by
      intro M hM
      rw [Multiset.map_map]
      refine (Multiset.map_congr rfl fun q hq => ?_).trans (Multiset.map_id M)
      have hq : q ∈ {q | Irreducible q} := hM.1 q hq
      have hex : ∃ r ∈ {q | Irreducible q}, zl r = zl q := ⟨q, hq, rfl⟩
      exact zl_injOn (Irreducible.ne_zero (Function.invFunOn_mem hex)) (Irreducible.ne_zero hq)
        (Function.invFunOn_eq hex)
    rw [← back M hM, h3, back M' hM']
  · -- the functions with these pairs of zeros have a product with the zeros of `f`
    have hD := zeros_symm hf
    set D := zeros f with hDdef
    have hcs : Symm (circ D) := Symm.of_circle fun a ha => (mem_circ.mp ha).2
    have hsplit : circ D + (D - circ D) = D := by
      rw [add_comm]
      exact Multiset.sub_add_cancel (Multiset.filter_le _ _)
    obtain ⟨N, hN, hNs⟩ := exists_small (hD.sub hcs)
    have hout : ∀ s ∈ N, ∃ a, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ s = small a := by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := hN s hs
      refine ⟨a, fun e => (hD.sub hcs).zero (e ▸ ha), fun hn => ?_, rfl⟩
      rw [← Multiset.one_le_count_iff_mem, Multiset.count_sub, circ,
        Multiset.count_filter_of_pos (p := (‖·‖ = 1)) hn] at ha
      omega
    have hall : ∀ s ∈ P + N, ∃ q : Associates Trig, Irreducible q ∧ zl q = s := by
      intro s hs
      rcases Multiset.mem_add.mp hs with hs | hs
      · refine exists_class (Symm.of_circle fun a ha => ?_) (hP.1 s hs)
        have : a ∈ circ D := by
          rw [← hP.2]
          exact mem_sum_iff.mpr ⟨s, hs, ha⟩
        exact (mem_circ.mp this).2
      · obtain ⟨a, ha, hn, rfl⟩ := hout s hs
        exact exists_class (small_symm ha) (by simp [small_pair hn])
    choose! q hq hz using hall
    have hmap : ((P + N).map q).map zl = P + N := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl hz).trans (Multiset.map_id _)
    have hirr : ∀ r ∈ (P + N).map q, Irreducible r := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hr
      exact hq s hs
    refine ⟨(P + N).map q, ⟨hirr, ?_⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := zl_prod hirr
      refine zl_injOn h1 (fun e => hf (Associates.mk_eq_zero.mp e)) ?_
      rw [h2, hmap, Multiset.sum_add, hP.2, hNs, hsplit, zl_mk]
    · have h1 : (P + N).filter (fun s => ∀ a ∈ s, ‖a‖ = 1) = P := by
        rw [Multiset.filter_add, Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr, add_zero]
        · intro s hs h
          obtain ⟨a, ha, hn, rfl⟩ := hout s hs
          exact hn (h a (by simp [small_pair hn]))
        · intro s hs a ha
          have : a ∈ circ D := by
            rw [← hP.2]
            exact mem_sum_iff.mpr ⟨s, hs, ha⟩
          exact (mem_circ.mp this).2
      rw [circlePairs_eq, hmap, h1]

/-! ## Step 3: counting -/

theorem count {f : Trig} (hf : f ≠ 0) (h1 : ∀ a ∈ zeros f, ‖a‖ = 1) (h2 : (zeros f).Nodup) :
    (Factorisations f).ncard = ∏ i ∈ Finset.range (deg f), (2 * i + 1) := by
  classical
  have hc : circ (zeros f) = zeros f := Multiset.filter_eq_self.mpr h1
  obtain ⟨F, hF, hcard⟩ := count_pairings (deg f) (zeros f) h2 (card_zeros hf)
  have hb := bijOn hf
  rw [hc, ← hF] at hb
  rw [← hcard, ← Set.ncard_coe_finset F, ← hb.image_eq, hb.injOn.ncard_image]

theorem deg_sin {n : ℕ} (hn : 1 ≤ n) : deg (sin n) = n := by
  apply le_antisymm
  · refine Finset.sup_le fun k hk => ?_
    by_contra h
    refine Finsupp.mem_support_iff.mp hk ?_
    rw [Degree.sin_coeff, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · have h : (sin n : A).coeff n ≠ 0 := by
      rw [Degree.sin_coeff, ite_eq_left rfl, ite_eq_right (by omega)]
      simp
    simpa using le_deg h

/-- The zeros of `sin nt` are the `2n` different points for `t = kπ/n` with `0 ≤ k < 2n`. -/
theorem zeros_sin {n : ℕ} (hn : 1 ≤ n) :
    zeros (sin n) = (Multiset.range (2 * n)).map
      (fun k : ℕ => Complex.exp ((k * Real.pi / n : ℝ) * Complex.I)) ∧ (zeros (sin n)).Nodup := by
  have h0 := Primes.ne_zero_of_deg (q := sin n) (by rw [deg_sin hn]; omega)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hprim := Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  have hnd : ((Multiset.range (2 * n)).map
      (fun k : ℕ => Complex.exp ((k * Real.pi / n : ℝ) * Complex.I))).Nodup := by
    refine Multiset.Nodup.map_on ?_ (Multiset.nodup_range _)
    intro i hi j hj h
    rw [Multiset.mem_range] at hi hj
    refine hprim.pow_inj hi hj ?_
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    convert h using 2 <;> push_cast <;> field_simp
  have he : zeros (sin n) = (Multiset.range (2 * n)).map
      (fun k : ℕ => Complex.exp ((k * Real.pi / n : ℝ) * Complex.I)) := by
    refine (Multiset.eq_of_le_of_card_le ?_ (by rw [card_zeros h0, deg_sin hn]; simp)).symm
    rw [Multiset.le_iff_subset hnd]
    intro a ha
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp ha
    refine (mem_circ.mp ((mem_circ_zeros h0 _).mpr ?_)).1
    rw [val_sin, Complex.ofReal_eq_zero]
    have hr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have : ((n : ℤ) : ℝ) * (k * Real.pi / n) = k * Real.pi := by
      push_cast
      field_simp
    rw [this]
    exact Real.sin_nat_mul_pi k
  exact ⟨he, he ▸ hnd⟩

theorem count_sin {n : ℕ} (hn : 1 ≤ n) :
    (Factorisations (sin n)).ncard = ∏ i ∈ Finset.range n, (2 * i + 1) := by
  have h0 := Primes.ne_zero_of_deg (q := sin n) (by rw [deg_sin hn]; omega)
  obtain ⟨h1, h2⟩ := zeros_sin hn
  rw [count h0 ?_ h2, deg_sin hn]
  intro a ha
  rw [h1] at ha
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp ha
  exact Complex.norm_exp_ofReal_mul_I _

/-- **`ring.circle.lengths`**, with the proof `ring.circle.lengths.proof`. (a) Every factorisation
of `f` into irreducible factors has `n = deg f` factors. (b) Sending a factorisation to the pairs of
zeros of those factors whose zeros lie on the circle is a bijection from the factorisations up to
order and units to the pairings of the zeros of `f` on the circle. (c) If the `2n` zeros lie on the
circle and are different, there are `1 · 3 · 5 ⋯ (2n - 1)` factorisations; `sin nt` is of this kind,
and `sin 2t` has `3` and `sin 3t` has `15`. -/
theorem lengths :
    (∀ f : Trig, 1 ≤ deg f → ∀ s : Multiset Trig, (∀ q ∈ s, Irreducible q) → s.prod = f →
      s.card = deg f) ∧
    (∀ f : Trig, 1 ≤ deg f → ∀ Z, IsZeros f Z →
      Set.BijOn circlePairs (Factorisations f) (Joinings (Z.filter (‖·‖ = 1)))) ∧
    (∀ f : Trig, 1 ≤ deg f → ∀ Z, IsZeros f Z → (∀ a ∈ Z, ‖a‖ = 1) → Z.Nodup →
      (Factorisations f).ncard = ∏ i ∈ Finset.range (deg f), (2 * i + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → deg (sin n) = n ∧ ∃ Z, IsZeros (sin n) Z ∧ (∀ a ∈ Z, ‖a‖ = 1) ∧ Z.Nodup) ∧
    (Factorisations (sin 2)).ncard = 3 ∧ (Factorisations (sin 3)).ncard = 15 := by
  refine ⟨fun f _ s h e => e ▸ (card_factors s h).2.symm, fun f hf Z hZ => ?_,
    fun f hf Z hZ h1 h2 => ?_, fun n hn => ⟨deg_sin hn, ?_⟩, ?_, ?_⟩
  · have h0 := Primes.ne_zero_of_deg (q := f) (by omega)
    rw [hZ.unique (isZeros h0)]
    exact bijOn h0
  · have h0 := Primes.ne_zero_of_deg (q := f) (by omega)
    rw [hZ.unique (isZeros h0)] at h1 h2
    exact count h0 h1 h2
  · have h0 := Primes.ne_zero_of_deg (q := sin n) (by rw [deg_sin hn]; omega)
    refine ⟨_, isZeros h0, fun a ha => ?_, (zeros_sin hn).2⟩
    rw [(zeros_sin hn).1] at ha
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp ha
    exact Complex.norm_exp_ofReal_mul_I _
  · exact (count_sin (n := 2) (by norm_num)).trans (by decide)
  · exact (count_sin (n := 3) (by norm_num)).trans (by decide)

/-! ## Which functions factor in one way? -/

theorem zeros_one_sub_cos : (1 - cos 1 : Trig) ≠ 0 ∧ zeros (1 - cos 1) = {1, 1} := by
  have h : ((1 - cos 1 : Trig) : A) = C (-1 / 2) * T (-1) * (T 1 - C 1) * (T 1 - C 1) := by
    have h1 : (T (-1) : A) * T 1 = 1 := by rw [← T_add]; simp
    have h2 : (C (-1 / 2) : A) * 2 = -1 := by
      rw [show (2 : A) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num
    have h3 : (C (1 / 2) : A) = -C (-1 / 2) := by rw [← map_neg]; norm_num
    rw [Subalgebra.coe_sub, Subalgebra.coe_one, cos_coe, h3, map_one]
    linear_combination h2 + (C (-1 / 2) * (2 - T 1)) * h1
  obtain ⟨h0, -, hz⟩ := Zeros.two_zeros (1 - cos 1) one_ne_zero one_ne_zero (by norm_num) h
  exact ⟨h0, (isZeros h0).unique hz⟩

theorem zeros_one_add_cos : (1 + cos 1 : Trig) ≠ 0 ∧ zeros (1 + cos 1) = {-1, -1} := by
  have h : ((1 + cos 1 : Trig) : A) = C (1 / 2) * T (-1) * (T 1 - C (-1)) * (T 1 - C (-1)) := by
    have h1 : (T (-1) : A) * T 1 = 1 := by rw [← T_add]; simp
    have h2 : (C (1 / 2) : A) * 2 = 1 := by
      rw [show (2 : A) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num
    rw [Subalgebra.coe_add, Subalgebra.coe_one, cos_coe, map_neg, map_one]
    linear_combination -h2 - (C (1 / 2) * (2 + T 1)) * h1
  obtain ⟨h0, -, hz⟩ := Zeros.two_zeros (1 + cos 1) (by norm_num) (by norm_num) (by norm_num) h
  exact ⟨h0, (isZeros h0).unique hz⟩

theorem sin_ne_zero : (sin 1 : Trig) ≠ 0 :=
  Primes.ne_zero_of_deg (by rw [Degree.sin_eq_line, deg_line] <;> simp)

/-- A pair of points of the circle in `sin² t` gives one of two pairings. -/
theorem joinings_four {P : Multiset (Multiset ℂ)} (h : P ∈ Joinings ({1, 1, -1, -1} : Multiset ℂ)) :
    P = {{1, 1}, {-1, -1}} ∨ P = {{1, -1}, {1, -1}} := by
  classical
  have hne := Gcd.one_ne_neg
  obtain ⟨w, hw, Q, hQ, rfl⟩ := partner (z := (1 : ℂ)) (S := {1, -1, -1}) h
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hw
  rcases hw with rfl | rfl
  · left
    have h1 : ({1, -1, -1} : Multiset ℂ).erase 1 = Multiset.replicate 2 (-1) :=
      Multiset.erase_cons_head _ _
    rw [h1] at hQ
    rw [unique_of_replicate hQ]
    rfl
  · right
    have h1 : ({1, -1, -1} : Multiset ℂ).erase (-1) = {1, -1} := by
      change ((1 : ℂ) ::ₘ -1 ::ₘ {-1}).erase (-1) = _
      rw [Multiset.erase_cons_tail _ hne, Multiset.erase_cons_head]
      rfl
    rw [h1] at hQ
    have h2 : ({{1, -1}} : Multiset (Multiset ℂ)) ∈ Joinings ({1, -1} : Multiset ℂ) := by
      simp [Joinings]
    rw [unique_pairing (p := 1) ?_ hQ h2]
    · rfl
    · change Multiset.card (Multiset.filter (· ≠ (1 : ℂ)) (1 ::ₘ {-1})) ≤ 1
      rw [Multiset.filter_cons_of_neg _ (by simp)]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)

/-- **`x.ring.circle.one-way`**, with its solution. (a) Up to order and units `sin² t` has exactly
the two factorisations `sin t · sin t` and `(1 - cos t)(1 + cos t)`. (b) A function `f ≠ 0` has only
one factorisation exactly if all its zeros on the circle, or all but one, are at one point `p`.
This includes the functions without zeros on the circle. -/
theorem one_way :
    (Factorisations (sin 1 ^ 2) =
        {{Associates.mk (sin 1), Associates.mk (sin 1)},
          {Associates.mk (1 - cos 1), Associates.mk (1 + cos 1)}} ∧
      ({Associates.mk (sin 1), Associates.mk (sin 1)} : Multiset (Associates Trig)) ≠
        {Associates.mk (1 - cos 1), Associates.mk (1 + cos 1)}) ∧
    (∀ f : Trig, f ≠ 0 → ∀ Z, IsZeros f Z → ((∃! M, M ∈ Factorisations f) ↔
      ∃ p, ((Z.filter (‖·‖ = 1)).filter (· ≠ p)).card ≤ 1)) ∧
    (∀ f : Trig, f ≠ 0 → (∀ t : ℝ, val t f ≠ 0) → ∃! M, M ∈ Factorisations f) := by
  classical
  have main : ∀ f : Trig, f ≠ 0 → ((∃! M, M ∈ Factorisations f) ↔
      ∃ p, ((circ (zeros f)).filter (· ≠ p)).card ≤ 1) := by
    intro f hf
    have hb := bijOn hf
    rw [← unique_iff ((zeros_symm hf).even_iff.mp (even_zeros hf))]
    constructor
    · rintro ⟨M, hM, h⟩
      refine ⟨circlePairs M, hb.mapsTo hM, fun P hP => ?_⟩
      obtain ⟨M', hM', rfl⟩ := hb.surjOn hP
      rw [h M' hM']
    · rintro ⟨P, hP, h⟩
      obtain ⟨M, hM, rfl⟩ := hb.surjOn hP
      exact ⟨M, hM, fun M' hM' => hb.injOn hM' hM (h _ (hb.mapsTo hM'))⟩
  refine ⟨?_, fun f hf Z hZ => ?_, fun f hf h => (main f hf).mpr ⟨0, ?_⟩⟩
  · obtain ⟨h1, z1⟩ := zeros_one_sub_cos
    obtain ⟨h2, z2⟩ := zeros_one_add_cos
    have zs := Gcd.zeros_sin
    have hsq : (sin 1 ^ 2 : Trig) ≠ 0 := pow_ne_zero 2 sin_ne_zero
    have irr : ∀ q : Trig, q ≠ 0 → (zeros q).card = 2 → Irreducible (Associates.mk q) := by
      intro q hq hc
      rw [card_zeros hq] at hc
      exact Associates.irreducible_mk.mpr ((Primes.irreducible_iff q).mpr (by omega))
    have m1 : ({Associates.mk (sin 1), Associates.mk (sin 1)} : Multiset (Associates Trig)) ∈
        Factorisations (sin 1 ^ 2) := by
      refine ⟨fun q hq => ?_, ?_⟩
      · have : q = Associates.mk (sin 1) := by simpa using hq
        rw [this]
        exact irr _ sin_ne_zero (by simp [zs])
      · simp [sq, Associates.mk_mul_mk]
    have m2 : ({Associates.mk (1 - cos 1), Associates.mk (1 + cos 1)} :
        Multiset (Associates Trig)) ∈ Factorisations (sin 1 ^ 2) := by
      refine ⟨fun q hq => ?_, ?_⟩
      · have : q = Associates.mk (1 - cos 1) ∨ q = Associates.mk (1 + cos 1) := by simpa using hq
        rcases this with rfl | rfl
        · exact irr _ h1 (by simp [z1])
        · exact irr _ h2 (by simp [z2])
      · have : (sin 1 ^ 2 : Trig) = (1 - cos 1) * (1 + cos 1) := by
          linear_combination Degree.circle
        rw [this]
        simp [Associates.mk_mul_mk]
    have c1 : circlePairs {Associates.mk (sin 1), Associates.mk (sin 1)} = {{1, -1}, {1, -1}} := by
      rw [circlePairs, Multiset.filter_eq_self.mpr]
      · simp [zs]
      · simp [zs]
    have c2 : circlePairs {Associates.mk (1 - cos 1), Associates.mk (1 + cos 1)} =
        {{1, 1}, {-1, -1}} := by
      rw [circlePairs, Multiset.filter_eq_self.mpr]
      · simp [z1, z2]
      · simp [z1, z2]
    have hz : circ (zeros (sin 1 ^ 2)) = {1, 1, -1, -1} := by
      rw [sq, zeros_mul sin_ne_zero sin_ne_zero, zs, circ, Multiset.filter_eq_self.mpr (by simp)]
      ext x
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      ring
    have hb := bijOn hsq
    rw [hz] at hb
    constructor
    · ext M
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hM
        rcases joinings_four (hb.mapsTo hM) with h | h
        · exact Or.inr (hb.injOn hM m2 (h.trans c2.symm))
        · exact Or.inl (hb.injOn hM m1 (h.trans c1.symm))
      · rintro (rfl | rfl)
        · exact m1
        · exact m2
    · intro e
      have h3 := c1.symm.trans ((congrArg circlePairs e).trans c2)
      have h4 : ({1, 1} : Multiset ℂ) ∈ ({{1, -1}, {1, -1}} : Multiset (Multiset ℂ)) := by
        rw [h3]; simp
      have h5 : ({1, 1} : Multiset ℂ) = {1, -1} := by simpa using h4
      exact Gcd.one_ne_neg (pair_inj h5)
  · rw [hZ.unique (isZeros hf)]
    exact main f hf
  · have : circ (zeros f) = 0 := by
      refine Multiset.filter_eq_nil.mpr ?_
      exact (Primes.no_zero_iff hf).mp h
    simp [this]

end

end Arche.Lessons.Next.N1Circle.Lengths
