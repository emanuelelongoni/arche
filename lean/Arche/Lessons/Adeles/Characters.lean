import Mathlib.Tactic
import Arche.Lessons.Adeles.Shared
import Arche.Lessons.Adeles.Rationals
import Arche.Lessons.Adeles.RealCharacters

/-! The adeles of the rational numbers are their own dual group (`nt.adeles.characters.proof`). -/

open Filter Topology FourierTransform
open scoped RestrictedProduct
namespace Arche.Lessons.Adeles.Characters
open LocalCharacters RationalAdeles

noncomputable section

/-! ### Step 1: the character of the adeles -/

/-- `ψ(x) = e^{-2πi x_∞} ∏ ψ_p(x_p)`; almost all factors are `1`. -/
def psiFun (x : Adele) : Circle := 𝐞 (-x.1) * ∏ᶠ p : Nat.Primes, at' (psi p) (x.2 p)

lemma finite_factors (x : Adele) :
    (Function.mulSupport fun p : Nat.Primes => at' (psi p) (x.2 p)).Finite := by
  have : {p : Nat.Primes | ¬ ‖x.2 p‖ ≤ 1}.Finite := x.2.2
  exact this.subset fun p hp h => hp ((psi_one_iff _).mpr h)

lemma psiFun_eq (x : Adele) (T : Finset Nat.Primes) (h : ∀ p ∉ T, ‖x.2 p‖ ≤ 1) :
    psiFun x = 𝐞 (-x.1) * ∏ p ∈ T, at' (psi p) (x.2 p) := by
  rw [psiFun, finprod_eq_prod_of_mulSupport_subset]
  intro p hp
  by_contra hT
  exact hp ((psi_one_iff _).mpr (h p hT))

lemma psiFun_add (x y : Adele) : psiFun (x + y) = psiFun x * psiFun y := by
  have e (p : Nat.Primes) : at' (psi p) ((x + y).2 p) = at' (psi p) (x.2 p) * at' (psi p) (y.2 p) :=
    at_add _ _ _
  rw [psiFun, psiFun, psiFun]
  simp_rw [e]
  rw [finprod_mul_distrib (finite_factors x) (finite_factors y), Prod.fst_add, neg_add,
    AddChar.map_add_eq_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- On the open subgroup `ℝ × ∏ ℤ_p` the map is `x ↦ e^{-2πi x_∞}`. So it is continuous. -/
lemma psiFun_cont : Continuous psiFun := by
  rw [continuous_iff_continuousAt]
  intro x
  have c : ContinuousAt (fun y : Adele => psiFun x * 𝐞 (-(y - x).1)) x :=
    (continuous_const.mul (Real.continuous_fourierChar.comp
      (continuous_fst.comp (continuous_id.sub continuous_const)).neg)).continuousAt
  have o : IsOpen {y : Adele | ∀ p : Nat.Primes, (y - x).2 p ∈ PadicInt.subring p} :=
    (RestrictedProduct.isOpen_forall_mem (R := fun p : Nat.Primes => ℚ_[p])
      (A := fun p => (PadicInt.subring p : Set ℚ_[p])) isOpen_integers).preimage
        (continuous_snd.comp (continuous_id.sub continuous_const))
  refine c.congr ?_
  filter_upwards [o.mem_nhds (fun p => by
    rw [sub_self]; exact zero_mem (PadicInt.subring p))] with y hy
  have : psiFun (y - x) = 𝐞 (-(y - x).1) := by
    rw [psiFun_eq (y - x) ∅ fun p _ => hy p, Finset.prod_empty, mul_one]
  rw [← this, ← psiFun_add, add_sub_cancel]

/-- The character `ψ` of the adeles. -/
def psiA : Dual Adele := ofHom psiFun psiFun_add psiFun_cont

lemma psiA_eq (x : Adele) (T : Finset Nat.Primes) (h : ∀ p ∉ T, ‖x.2 p‖ ≤ 1) :
    at' psiA x = 𝐞 (-x.1) * ∏ p ∈ T, at' (psi p) (x.2 p) := psiFun_eq x T h

lemma fourier_sum (T : Finset Nat.Primes) (r : Nat.Primes → ℝ) :
    ∏ p ∈ T, 𝐞 (r p) = 𝐞 (∑ p ∈ T, r p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T h ih => rw [Finset.prod_insert h, Finset.sum_insert h, AddChar.map_add_eq_mul, ih]

lemma psiA_rational (q : ℚ) : at' psiA (diag q) = 1 := by
  obtain ⟨T, r, part, out, h⟩ := collect (diag q).2
  obtain ⟨m, hm⟩ := integer (q := q - ∑ l ∈ T, r l) fun p => by
    rw [Rat.cast_sub]; exact h p
  rw [psiA_eq _ T fun p hp => (out p hp).1,
    Finset.prod_congr rfl fun p _ => psi_eq (part p), fourier_sum, ← AddChar.map_add_eq_mul,
    value_one]
  refine ⟨-m, ?_⟩
  have : (q : ℝ) - ∑ l ∈ T, (r l : ℝ) = m := by exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hm
  rw [diag_fst]
  push_cast
  linarith

/-! ### Step 3: existence and uniqueness -/

/-- The adele with the component `z` at `p` and zeros at the other places. -/
def single (p : Nat.Primes) (z : ℚ_[p]) : Adele :=
  (0, RestrictedProduct.single (fun p : Nat.Primes => PadicInt.subring p) p z)

lemma single_fst (p : Nat.Primes) (z : ℚ_[p]) : (single p z).1 = 0 := rfl
lemma single_same (p : Nat.Primes) (z : ℚ_[p]) : (single p z).2 p = z :=
  RestrictedProduct.single_eq_same _ _ _
lemma single_other {p l : Nat.Primes} (h : l ≠ p) (z : ℚ_[p]) : (single p z).2 l = 0 :=
  RestrictedProduct.single_eq_of_ne _ _ h
lemma single_add (p : Nat.Primes) (z w : ℚ_[p]) : single p (z + w) = single p z + single p w :=
  Prod.ext (add_zero 0).symm (RestrictedProduct.single_add _ _ _ _)

lemma single_cont (p : Nat.Primes) : Continuous (single p) := by
  refine continuous_const.prodMk ?_
  have hS : cofinite ≤ 𝓟 ({p}ᶜ : Set Nat.Primes) := le_principal_iff.mpr (by simp)
  let f : ℚ_[p] → Πʳ l : Nat.Primes, [ℚ_[l], PadicInt.subring l]_[𝓟 ({p}ᶜ : Set Nat.Primes)] :=
    fun z => ⟨(Pi.single p z : ∀ l : Nat.Primes, ℚ_[l]), mem_principal.mpr fun l hl => by
      change (Pi.single p z : ∀ l : Nat.Primes, ℚ_[l]) l ∈ PadicInt.subring l
      rw [Pi.single_eq_of_ne hl]; exact zero_mem _⟩
  have cf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_single (A := fun l : Nat.Primes => ℚ_[l]) p)
  exact (RestrictedProduct.continuous_inclusion (R := fun l : Nat.Primes => ℚ_[l])
    (A := fun l => (PadicInt.subring l : Set ℚ_[l])) hS).comp cf

/-- The character `χ_p` of `ℚ_p`. -/
def localPart (χ : Dual Adele) (p : Nat.Primes) : Dual ℚ_[p] :=
  ofHom (fun z => at' χ (single p z)) (fun z w => by rw [single_add, at_add])
    ((at_cont χ).comp (single_cont p))

/-- The character `χ_∞` of `ℝ`. -/
def realPart (χ : Dual Adele) : Dual ℝ :=
  ofHom (fun t => at' χ (t, 0)) (fun t s => by
    rw [← at_add]; congr 1; exact Prod.ext rfl (add_zero _).symm)
    ((at_cont χ).comp (continuous_id.prodMk continuous_const))

/-- The group `G_T`: zeros at `∞` and in `T`, integral elsewhere. -/
def G (T : Finset Nat.Primes) : AddSubgroup Adele where
  carrier := {x | x.1 = 0 ∧ (∀ p ∈ T, x.2 p = 0) ∧ ∀ p ∉ T, x.2 p ∈ PadicInt.subring p}
  zero_mem' := ⟨rfl, fun _ _ => rfl, fun p _ => zero_mem (PadicInt.subring p)⟩
  add_mem' := fun {x y} hx hy => ⟨by rw [Prod.fst_add, hx.1, hy.1, add_zero], fun p hp => by
    change x.2 p + y.2 p = 0
    rw [hx.2.1 p hp, hy.2.1 p hp, add_zero], fun p hp => add_mem (hx.2.2 p hp) (hy.2.2 p hp)⟩
  neg_mem' := fun {x} hx => ⟨by rw [Prod.fst_neg, hx.1, neg_zero], fun p hp => by
    change -x.2 p = 0
    rw [hx.2.1 p hp, neg_zero], fun p hp => neg_mem (hx.2.2 p hp)⟩

/-- Every neighbourhood of `0` contains some `G_T`. -/
lemma G_small {U : Set Adele} (hU : U ∈ 𝓝 0) : ∃ T, (G T : Set Adele) ⊆ U := by
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨T, V, hV, _, h⟩ := Shared.exists_box isOpen_integers (0 : FinAdele) hB
  refine ⟨T, fun x hx => sub ⟨?_, h x.2 (fun p hp => ?_) hx.2.2⟩⟩
  · rw [hx.1]; exact mem_of_mem_nhds hA
  · rw [hx.2.1 p hp]; exact mem_of_mem_nhds (hV p)

lemma trivial_G (χ : Dual Adele) : ∃ T, ∀ x ∈ G T, at' χ x = 1 := by
  have c : ∀ᶠ x in 𝓝 (0 : Adele), ‖(at' χ x : ℂ) - 1‖ < 1 := by
    have : Continuous fun x => ‖(at' χ x : ℂ) - 1‖ :=
      ((continuous_subtypeVal.comp (at_cont χ)).sub continuous_const).norm
    exact this.tendsto 0 |>.eventually (gt_mem_nhds (by simp))
  obtain ⟨T, hT⟩ := G_small c
  exact ⟨T, trivialOn χ _ fun x hx => hT hx⟩

lemma at_sum (χ : Dual Adele) (T : Finset Nat.Primes) (f : Nat.Primes → Adele) :
    at' χ (∑ p ∈ T, f p) = ∏ p ∈ T, at' χ (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T h ih => rw [Finset.prod_insert h, Finset.sum_insert h, at_add, ih]

lemma sum_component (T : Finset Nat.Primes) (x : Adele) (l : Nat.Primes) :
    (∑ p ∈ T, single p (x.2 p)).2 l = if l ∈ T then x.2 l else 0 := by
  classical
  have : (∑ p ∈ T, single p (x.2 p)).2 l = ∑ p ∈ T, (single p (x.2 p)).2 l := by
    induction T using Finset.induction_on with
    | empty => rfl
    | insert p T h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; rfl
  rw [this]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem l h fun p _ ne => single_other ne.symm _, single_same]
  · exact Finset.sum_eq_zero fun p hp => single_other (by rintro rfl; exact h hp) _

/-- `χ` is the product of its characters at the single places. -/
lemma product (χ : Dual Adele) {T : Finset Nat.Primes} (hT : ∀ x ∈ G T, at' χ x = 1) (x : Adele)
    {S : Finset Nat.Primes} (hS : T ⊆ S) (h : ∀ p ∉ S, ‖x.2 p‖ ≤ 1) :
    at' χ x = at' (realPart χ) x.1 * ∏ p ∈ S, at' (localPart χ p) (x.2 p) := by
  let g : Adele := x - (x.1, 0) - ∑ p ∈ S, single p (x.2 p)
  have fst : (∑ p ∈ S, single p (x.2 p)).1 = 0 := by
    rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun p _ => rfl
  have comp (l : Nat.Primes) : g.2 l = x.2 l - if l ∈ S then x.2 l else 0 := by
    rw [← sum_component]
    change x.2 l - 0 - _ = _
    rw [sub_zero]
  have hg : g ∈ G T := by
    refine ⟨?_, fun p hp => ?_, fun p _ => ?_⟩
    · change x.1 - x.1 - (∑ p ∈ S, single p (x.2 p)).1 = 0
      rw [fst]; ring
    · rw [comp, ite_eq_left (hS hp), sub_self]
    · rw [comp]
      split_ifs with hp
      · rw [sub_self]; exact zero_mem _
      · rw [sub_zero]; exact h p hp
  have split : x = g + ((x.1, 0) + ∑ p ∈ S, single p (x.2 p)) := by simp only [g]; abel
  conv_lhs => rw [split, at_add, hT g hg, one_mul, at_add, at_sum]
  rfl

lemma psi_single (p : Nat.Primes) (z : ℚ_[p]) (y : Adele) :
    at' psiA (single p z * y) = at' (psi p) (z * y.2 p) := by
  have c (l : Nat.Primes) : (single p z * y).2 l = (single p z).2 l * y.2 l := rfl
  rw [psiA_eq _ {p} fun l hl => by
    rw [c, single_other (by simpa using hl), zero_mul, norm_zero]; exact zero_le_one,
    Finset.prod_singleton, c, single_same]
  change 𝐞 (-(0 * y.1)) * _ = _
  rw [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul]

lemma psi_real (t : ℝ) (y : Adele) : at' psiA ((t, 0) * y) = 𝐞 (-(t * y.1)) := by
  have c (l : Nat.Primes) : (((t, 0) : Adele) * y).2 l = 0 := zero_mul (y.2 l)
  rw [psiA_eq _ ∅ fun l _ => by rw [c, norm_zero]; exact zero_le_one, Finset.prod_empty, mul_one]
  rfl

lemma unique {y z : Adele} (h : ∀ x, at' psiA (x * y) = at' psiA (x * z)) : y = z := by
  apply Prod.ext
  · obtain ⟨_, _, u⟩ := RealCharacters.real (realPart (twist psiA y))
    exact (u y.1 fun t => psi_real t y).trans (u z.1 fun t => (h _).trans (psi_real t z)).symm
  · refine RestrictedProduct.ext _ _ fun p => uniqueness fun t => ?_
    rw [← psi_single, ← psi_single, h]

theorem character (χ : Dual Adele) : ∃! y : Adele, ∀ x, at' χ x = at' psiA (x * y) := by
  classical
  obtain ⟨T, hT⟩ := trivial_G χ
  obtain ⟨r, hr, _⟩ := RealCharacters.real (realPart χ)
  choose s hs _ using fun p : Nat.Primes => localCharacters.2.2.1 (localPart χ p)
  have int (p : Nat.Primes) (hp : p ∉ T) : ‖s p‖ ≤ 1 := by
    rw [← one_mul (s p), ← psi_one_iff, ← hs p 1]
    refine hT _ ⟨rfl, fun l hl => single_other (by rintro rfl; exact hp hl) _, fun l _ => ?_⟩
    by_cases e : l = p
    · subst e; rw [single_same]; exact one_mem _
    · rw [single_other e]; exact zero_mem _
  let y : Adele := (r, ⟨s, (T.finite_toSet.subset fun p hp => by
    by_contra h; exact hp (int p h))⟩)
  have hy (x : Adele) : at' χ x = at' psiA (x * y) := by
    have fin : {p : Nat.Primes | ¬ ‖x.2 p‖ ≤ 1}.Finite := x.2.2
    let S := T ∪ fin.toFinset
    have hS (p : Nat.Primes) (hp : p ∉ S) : ‖x.2 p‖ ≤ 1 := by
      by_contra h
      exact hp (Finset.mem_union_right _ (fin.mem_toFinset.mpr h))
    rw [product χ hT x Finset.subset_union_left hS, psiA_eq (x * y) S fun p hp =>
      mul_mem (S := Subring ℚ_[p]) (s := PadicInt.subring p) (hS p hp)
        (int p fun h => hp (Finset.mem_union_left _ h)), hr]
    congr 1
    exact Finset.prod_congr rfl fun p _ => hs p _
  exact ⟨y, hy, fun z hz => unique fun x => (hz x).symm.trans (hy x)⟩

/-! ### Step 4: the topology -/

/-- The set `C = [-R,R] × ∏ p^{-n_p} ℤ_p`. -/
def boxC (R : ℝ) (n : Nat.Primes → ℕ) : Set Adele :=
  Set.Icc (-R) R ×ˢ {x | ∀ p : Nat.Primes, x p ∈ Metric.closedBall 0 (((p : ℕ) : ℝ) ^ n p)}

lemma boxC_compact (R : ℝ) (n : Nat.Primes → ℕ) (h : ∀ᶠ p in cofinite, n p = 0) :
    IsCompact (boxC R n) := by
  refine isCompact_Icc.prod (Shared.compact_box (R := fun p : Nat.Primes => ℚ_[p])
    (A := fun p => (PadicInt.subring p : Set ℚ_[p]))
    (fun p => Metric.closedBall 0 (((p : ℕ) : ℝ) ^ n p)) (fun p => isCompact_closedBall _ _) ?_)
  filter_upwards [h] with p hp x hx
  rw [hp, pow_zero, mem_closedBall_zero_iff] at hx
  exact hx

/-- Every compact set of adeles lies in a set `C`. -/
lemma compact_in_box {K : Set Adele} (hK : IsCompact K) :
    ∃ R > 0, ∃ n : Nat.Primes → ℕ, (∀ᶠ p in cofinite, n p = 0) ∧ K ⊆ boxC R n := by
  classical
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  have cp (p : Nat.Primes) : Continuous fun x : Adele => x.2 p :=
    (RestrictedProduct.continuous_eval p).comp continuous_snd
  let O : Finset Nat.Primes → Set Adele := fun T => {x | ∀ p ∉ T, x.2 p ∈ PadicInt.subring p}
  have hO (T) : IsOpen (O T) := (RestrictedProduct.isOpen_forall_imp_mem
    (R := fun p : Nat.Primes => ℚ_[p]) (A := fun p => (PadicInt.subring p : Set ℚ_[p]))
    isOpen_integers (p := (· ∉ T))).preimage continuous_snd
  obtain ⟨T, hT⟩ := hK.elim_directed_cover O hO (fun x _ => by
      have fin : {p : Nat.Primes | ¬ ‖x.2 p‖ ≤ 1}.Finite := x.2.2
      refine Set.mem_iUnion.mpr ⟨fin.toFinset, fun p hp => ?_⟩
      by_contra h
      exact hp (fin.mem_toFinset.mpr h))
    (directed_of_isDirected_le fun S T h x hx p hp => hx p fun hs => hp (Finset.mem_of_subset h hs))
  have bd (p : Nat.Primes) : ∃ n : ℕ, ∀ x ∈ K, ‖x.2 p‖ ≤ ((p : ℕ) : ℝ) ^ n := by
    obtain ⟨B, hB⟩ := (hK.image (cp p)).isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (one_lt_p (p := p))
    exact ⟨n, fun x hx => (hB _ ⟨x, hx, rfl⟩).trans hn.le⟩
  choose m hm using bd
  refine ⟨|R| + 1, by positivity, fun p => if p ∈ T then m p else 0, ?_, fun x hx => ⟨?_, fun p => ?_⟩⟩
  · exact T.finite_toSet.subset fun p hp => by
      by_contra h
      exact hp (ite_eq_right h)
  · have : |x.1| ≤ R := hR _ ⟨x, hx, rfl⟩
    exact abs_le.mp (this.trans ((le_abs_self R).trans (by linarith)))
  · rw [mem_closedBall_zero_iff]
    dsimp only
    split_ifs with h
    · exact hm p x hx
    · rw [pow_zero]; exact hT hx p h

/-- For `y_p ∈ p^{n_p} ℤ_p` and small `y_∞`, `ψ(xy) = e^{-2πi x_∞ y_∞}` is near `1` on `C`. -/
lemma near_zero (K : Set Adele) (hK : IsCompact K) (e : ℝ) (he : 0 < e) :
    ∀ᶠ y in 𝓝 (0 : Adele), ∀ x ∈ K, ‖(at' psiA (x * y) : ℂ) - 1‖ < e := by
  obtain ⟨R, R0, n, hn, sub⟩ := compact_in_box hK
  obtain ⟨d, hd, hc⟩ : ∃ d > 0, ∀ t : ℝ, |t| < d → ‖(𝐞 (-t) : ℂ) - 1‖ < e := by
    have c : Continuous fun t : ℝ => ‖(𝐞 (-t) : ℂ) - 1‖ :=
      ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp continuous_neg)).sub
        continuous_const).norm
    have := c.tendsto 0 |>.eventually (gt_mem_nhds (show ‖(𝐞 (-0) : ℂ) - 1‖ < e by simpa using he))
    obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp this
    exact ⟨d, hd, fun t ht => h (by rwa [dist_zero_right])⟩
  have fin : {p | ¬ n p = 0}.Finite := hn
  have pos (p : Nat.Primes) : (0 : ℝ) < ((p : ℕ) : ℝ) ^ n p := pow_pos (one_pos.trans one_lt_p) _
  have b := Shared.box_mem_nhds isOpen_integers (0 : FinAdele) fin.toFinset
    (fun p => Metric.closedBall 0 (((p : ℕ) : ℝ) ^ n p)⁻¹)
    (fun p _ => Metric.closedBall_mem_nhds 0 (inv_pos.mpr (pos p)))
    (fun p _ => zero_mem (PadicInt.subring p))
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (div_pos hd R0)) b] with y hy x hx
  have hyp (p : Nat.Primes) : ‖y.2 p‖ ≤ (((p : ℕ) : ℝ) ^ n p)⁻¹ := by
    by_cases h : p ∈ fin.toFinset
    · exact mem_closedBall_zero_iff.mp (hy.2.1 p h)
    · have z : n p = 0 := by by_contra h'; exact h (fin.mem_toFinset.mpr h')
      rw [z, pow_zero, inv_one]
      exact hy.2.2 p h
  have hx := sub hx
  rw [psiA_eq (x * y) ∅ fun p _ => by
    change ‖x.2 p * y.2 p‖ ≤ 1
    rw [norm_mul]
    calc _ ≤ ((p : ℕ) : ℝ) ^ n p * (((p : ℕ) : ℝ) ^ n p)⁻¹ :=
          mul_le_mul (mem_closedBall_zero_iff.mp (hx.2 p)) (hyp p) (norm_nonneg _) (pos p).le
      _ = 1 := mul_inv_cancel₀ (pos p).ne', Finset.prod_empty, mul_one]
  apply hc
  have y1 : |y.1| < d / R := by simpa using hy.1
  calc |x.1 * y.1| = |x.1| * |y.1| := abs_mul _ _
    _ ≤ R * |y.1| := by gcongr; exact abs_le.mpr hx.1
    _ < R * (d / R) := by gcongr
    _ = d := by field_simp

/-- If `|ψ(xy) - 1| < 1` on `C`, then `y_p ∈ p^{n_p} ℤ_p` and `|y_∞| < 1/(6R)`. -/
lemma small_on_box {R : ℝ} (R0 : 0 < R) {n : Nat.Primes → ℕ} {y : Adele}
    (h : ∀ x ∈ boxC R n, ‖(at' psiA (x * y) : ℂ) - 1‖ < 1) :
    |y.1| < 1 / (6 * R) ∧ ∀ p : Nat.Primes, ‖y.2 p‖ ≤ ((p : ℕ) : ℝ) ^ (-(n p : ℤ)) := by
  have pos (p : Nat.Primes) : (0 : ℝ) < ((p : ℕ) : ℝ) ^ n p := pow_pos (one_pos.trans one_lt_p) _
  constructor
  · by_contra big
    have big : 1 / (6 * R) ≤ |y.1| := not_lt.mp big
    have y0 : y.1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) big)
    have mem : ((1 / (6 * y.1), 0) : Adele) ∈ boxC R n := by
      refine ⟨abs_le.mp ?_, fun p => mem_closedBall_zero_iff.mpr ?_⟩
      · rw [abs_div, abs_mul, abs_one, abs_of_pos (by norm_num : (0:ℝ) < 6)]
        rw [div_le_iff₀ (by positivity)] at big ⊢
        linarith
      · change ‖(0 : ℚ_[p])‖ ≤ _
        rw [norm_zero]; exact (pos p).le
    have := h _ mem
    rw [psi_real, show 1 / (6 * y.1) * y.1 = 1 / 6 by field_simp, Real.fourierChar_apply'] at this
    have f := far (2 * Real.pi * -(1 / 6))
    rw [show 2 * Real.pi * -(1 / 6) = -(Real.pi / 3) by ring] at f this
    rw [Real.cos_neg, Real.cos_pi_div_three] at f
    nlinarith [norm_nonneg ((Circle.exp (-(Real.pi / 3)) : ℂ) - 1)]
  · intro p
    refine small_on_ball (k := -(n p : ℤ)) fun z hz => ?_
    rw [← psi_single]
    refine h _ ⟨by rw [single_fst]; exact ⟨by linarith, R0.le⟩, fun l => ?_⟩
    rw [mem_closedBall_zero_iff]
    by_cases e : l = p
    · subst e
      rw [single_same]
      simpa using mem_ball.mp hz
    · rw [single_other e, norm_zero]; exact (pos l).le

/-- These `y` form an arbitrarily small neighbourhood of `0`. -/
lemma inverse_small (U : Set Adele) (hU : U ∈ 𝓝 0) : ∃ C : Set Adele, IsCompact C ∧ ∃ e > 0,
    ∀ y, (∀ x ∈ C, ‖(at' psiA (x * y) : ℂ) - 1‖ < e) → y ∈ U := by
  classical
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨d, hd, hA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨T, V, hV, _, h⟩ := Shared.exists_box isOpen_integers (0 : FinAdele) hB
  have sm (p : Nat.Primes) : ∃ n : ℕ, ∀ z : ℚ_[p], ‖z‖ ≤ ((p : ℕ) : ℝ) ^ (-(n : ℤ)) → z ∈ V p := by
    obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp (hV p)
    obtain ⟨n, hn⟩ := small_radius (p := p) he
    exact ⟨n, fun z hz => hs (mem_ball_zero_iff.mpr (hz.trans_lt hn))⟩
  choose m hm using sm
  let n : Nat.Primes → ℕ := fun p => if p ∈ T then m p else 0
  have R0 : 0 < 1 / (6 * d) := by positivity
  refine ⟨boxC (1 / (6 * d)) n, boxC_compact _ n (T.finite_toSet.subset fun p hp => by
    by_contra h; exact hp (ite_eq_right h)), 1, one_pos, fun y hy => ?_⟩
  obtain ⟨y1, y2⟩ := small_on_box R0 hy
  refine sub ⟨hA ?_, h y.2 (fun p hp => hm p _ ?_) fun p hp => ?_⟩
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]
    calc _ < _ := y1
      _ = d := by field_simp
  · have := y2 p
    rwa [show n p = m p from ite_eq_left hp] at this
  · have := y2 p
    rwa [show n p = 0 from ite_eq_right hp, Nat.cast_zero, neg_zero, zpow_zero] at this

/-! ### Step 5: the characters that are trivial on the rational numbers -/

lemma trivial_on_rationals (y : Adele) :
    (∀ q : ℚ, at' psiA (diag q * y) = 1) ↔ ∃ s : ℚ, y = diag s := by
  constructor
  swap
  · rintro ⟨s, rfl⟩ q
    rw [← map_mul]; exact psiA_rational _
  intro h
  obtain ⟨⟨s, w⟩, ⟨e, w1, w2⟩, _⟩ := Rationals.rationals.1 y
  dsimp only at e w1 w2
  have hw (q : ℚ) : at' psiA (diag q * w) = 1 := by
    have := h q
    rwa [e, mul_add, at_add, ← map_mul, psiA_rational, one_mul] at this
  have inf : w.1 = 0 := by
    have := hw 1
    rw [map_one, one_mul, psiA_eq w ∅ fun p _ => w2 p, Finset.prod_empty, mul_one, value_one] at this
    obtain ⟨m, hm⟩ := this
    have a : ((-1 : ℤ) : ℝ) < m := by rw [← hm]; push_cast; linarith [w1.2]
    have b : (m : ℝ) ≤ (0 : ℤ) := by rw [← hm]; push_cast; linarith [w1.1]
    have a := Int.cast_lt.mp a
    have b := Int.cast_le.mp b
    have : m = 0 := by omega
    rw [this] at hm
    simpa using hm
  have fin (p : Nat.Primes) : w.2 p = 0 := by
    have small (k : ℕ) : ‖w.2 p‖ ≤ ((p : ℕ) : ℝ) ^ (-(k : ℤ)) := by
      have c (l : Nat.Primes) : (diag ((((p : ℕ) : ℚ) ^ k)⁻¹) * w).2 l =
          (((p : ℕ) : ℚ_[l]) ^ k)⁻¹ * w.2 l := by
        change (((((p : ℕ) : ℚ) ^ k)⁻¹ : ℚ) : ℚ_[l]) * w.2 l = _
        push_cast; rfl
      have := hw ((((p : ℕ) : ℚ) ^ k)⁻¹)
      rw [psiA_eq _ {p} fun l hl => by
        have : ‖((p : ℕ) : ℚ_[l])‖ = 1 := by
          rw [Padic.norm_natCast_eq_one_iff, Nat.coprime_primes l.2 p.2]
          exact fun h => hl (Finset.mem_singleton.mpr (Subtype.ext h))
        rw [c, norm_mul, norm_inv, norm_pow, this, one_pow, inv_one, one_mul]
        exact w2 l, Finset.prod_singleton, c, Prod.fst_mul, inf, mul_zero, neg_zero,
        AddChar.map_zero_eq_one, one_mul, psi_one_iff, norm_mul, norm_inv, norm_pow, Padic.norm_p,
        inv_pow, inv_inv] at this
      have pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ k := pow_pos (one_pos.trans one_lt_p) k
      rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ pos]
      linarith
    by_contra ne
    obtain ⟨k, hk⟩ := small_radius (p := p) (norm_pos_iff.mpr ne)
    exact absurd (small k) (not_le.mpr hk)
  have : w = 0 := Prod.ext inf (RestrictedProduct.ext _ _ fin)
  exact ⟨s, by rw [e, this, add_zero]⟩

/-- nt.adeles.characters.proof -/
theorem characters :
    ((∀ x : Adele, (Function.mulSupport fun p : Nat.Primes => at' (psi p) (x.2 p)).Finite ∧
        at' psiA x = 𝐞 (-x.1) * ∏ᶠ p : Nat.Primes, at' (psi p) (x.2 p)) ∧
      ∀ q : ℚ, at' psiA (diag q) = 1) ∧
    ((∀ χ : Dual Adele, ∃! y : Adele, ∀ x, at' χ x = at' psiA (x * y)) ∧
      ∃ F : Multiplicative Adele ≃ₜ* Dual Adele, ∀ y x : Adele,
        at' (F (Multiplicative.ofAdd y)) x = at' psiA (x * y)) ∧
    ∀ y : Adele, (∀ q : ℚ, at' psiA (diag q * y) = 1) ↔ ∃ s : ℚ, y = diag s :=
  ⟨⟨fun x => ⟨finite_factors x, rfl⟩, psiA_rational⟩,
    ⟨character, homeomorph psiA character near_zero inverse_small⟩, trivial_on_rationals⟩

end
end Arche.Lessons.Adeles.Characters
