import Mathlib

/-!
Certificates for the claims of the inquiry "The same move" (`library/inquiries/canonical`),
batch P3082B15.
-/

namespace Arche.Lessons.Claims.P3082B15

open Matrix Equiv Equiv.Perm

/-- One step of the cat map on the picture of size `N`. -/
def catStep (N : ℕ) (q : ZMod N × ZMod N) : ZMod N × ZMod N := (2 * q.1 + q.2, q.1 + q.2)

/-- `picture-returns`. -/
theorem picture_returns (N : ℕ) (hN : 1 ≤ N) :
    Function.Bijective (catStep N) ∧ ∃ k : ℕ, 1 ≤ k ∧ (catStep N)^[k] = id := by
  have : NeZero N := ⟨by omega⟩
  have hb : Function.Bijective (catStep N) := by
    have h : Function.LeftInverse
        (fun q : ZMod N × ZMod N => (q.1 - q.2, 2 * q.2 - q.1)) (catStep N) := by
      intro q
      apply Prod.ext <;> simp only [catStep] <;> ring
    exact Finite.injective_iff_bijective.mp h.injective
  refine ⟨hb, ?_⟩
  let e : Equiv.Perm (ZMod N × ZMod N) := Equiv.ofBijective _ hb
  refine ⟨orderOf e, orderOf_pos e, ?_⟩
  have h1 : ⇑(e ^ orderOf e) = id := by rw [pow_orderOf_eq_one]; rfl
  rw [Equiv.Perm.coe_pow] at h1
  exact h1

/-- `film-backwards`. -/
theorem film_backwards :
    IsUnit (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det ∧
    IsUnit (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det ∧
    (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)⁻¹
      = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ)⁻¹ * !![2, 1; 1, 1] * !![0, 1; -1, 0] := by
  refine ⟨by rw [Int.isUnit_iff]; decide, by rw [Int.isUnit_iff]; decide, ?_⟩
  have h1 : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)⁻¹ = !![1, -1; -1, 2] :=
    Matrix.inv_eq_right_inv (by decide)
  have h2 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ)⁻¹ = !![0, -1; 1, 0] :=
    Matrix.inv_eq_right_inv (by decide)
  rw [h1, h2]
  decide

section Cycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On the support of `f`, `x` is back after `k` steps iff the length of its cycle divides `k`. -/
lemma fix_iff_dvd (f : Perm α) (x : α) (hx : x ∈ f.supportFinset) (k : ℕ) :
    (f ^ k) x = x ↔ (f.cycleOf x).supportFinset.card ∣ k := by
  have hx' : f x ≠ x := mem_supportFinset_iff.mp hx
  have hc : (f.cycleOf x).IsCycle := isCycle_cycleOf f hx'
  rw [← hc.orderOf, orderOf_dvd_iff_pow_eq_one, ← cycleOf_pow_apply_self f x k]
  constructor
  · intro h
    exact (hc.pow_eq_one_iff).mpr ⟨x, by rwa [cycleOf_apply_self], h⟩
  · intro h
    rw [h]; rfl

/-- The points lying on a cycle of length `d`. -/
def onCycle (f : Perm α) (d : ℕ) : Finset α :=
  f.supportFinset.filter fun x => (f.cycleOf x).supportFinset.card = d

lemma card_onCycle (f : Perm α) (d : ℕ) : (onCycle f d).card = d * f.cycleType.count d := by
  have h1 : onCycle f d
      = (f.cycleFactorsFinset.filter fun c => c.supportFinset.card = d).biUnion supportFinset := by
    ext x
    simp only [onCycle, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hd⟩
      refine ⟨f.cycleOf x, ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr hx, hd⟩, ?_⟩
      rw [mem_supportFinset_iff, cycleOf_apply_self]
      exact mem_supportFinset_iff.mp hx
    · rintro ⟨c, ⟨hc, hd⟩, hxc⟩
      have : c = f.cycleOf x := cycle_is_cycleOf hxc hc
      subst this
      exact ⟨mem_cycleFactorsFinset_supportFinset_le hc hxc, hd⟩
  rw [h1, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => d) (fun c hc => (Finset.mem_filter.mp hc).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [cycleType_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    refine Multiset.filter_congr fun c _ => ?_
    simp [eq_comm]
  · intro a ha b hb hab
    exact Disjoint.disjoint_supportFinset
      (cycleFactorsFinset_pairwise_disjoint f (Finset.mem_filter.mp ha).1
        (Finset.mem_filter.mp hb).1 hab)

/-- The number of points fixed by `f ^ k`. -/
def fixCount (f : Perm α) (k : ℕ) : ℕ := (Finset.univ.filter fun x => (f ^ k) x = x).card

lemma fixCount_eq (f : Perm α) (k : ℕ) (hk : 1 ≤ k) :
    fixCount f k = fixCount f 1 + ∑ d ∈ k.divisors, (onCycle f d).card := by
  have h1 : (Finset.univ.filter fun x => (f ^ k) x = x)
      = (Finset.univ.filter fun x => (f ^ 1) x = x)
        ∪ k.divisors.biUnion (onCycle f) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
      Nat.mem_divisors, onCycle, pow_one]
    by_cases hx : f x = x
    · simp [hx, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx]
    · have hs : x ∈ f.supportFinset := mem_supportFinset_iff.mpr hx
      rw [fix_iff_dvd f x hs]
      constructor
      · intro h
        exact Or.inr ⟨_, ⟨h, by omega⟩, hs, rfl⟩
      · rintro (h | ⟨d, ⟨hd, -⟩, -, rfl⟩)
        · exact absurd h hx
        · exact hd
  unfold fixCount
  rw [h1, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun x hxa hxb => hab ?_
    rw [onCycle, Finset.mem_filter] at hxa hxb
    exact hxa.2.symm.trans hxb.2
  · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.mp hx'
    rw [onCycle, Finset.mem_filter] at hd
    rw [Finset.mem_filter, pow_one] at hx
    exact mem_supportFinset_iff.mp hd.1 hx.2

lemma fixCount_conj (f c : Perm α) (k : ℕ) : fixCount (c * f * c⁻¹) k = fixCount f k := by
  unfold fixCount
  rw [conj_pow]
  refine Finset.card_equiv c⁻¹ fun x => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [Perm.mul_apply, ← Equiv.eq_symm_apply, Equiv.Perm.inv_def]

/-- `returns-determine-cycles`. -/
theorem returns_determine_cycles (f g : Perm α) :
    IsConj f g ↔ ∀ k : ℕ, 1 ≤ k →
      (Finset.univ.filter fun x => (f ^ k) x = x).card
        = (Finset.univ.filter fun x => (g ^ k) x = x).card := by
  change IsConj f g ↔ ∀ k : ℕ, 1 ≤ k → fixCount f k = fixCount g k
  constructor
  · intro h k _
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    rw [fixCount_conj]
  · intro h
    have hN : ∀ d, 1 ≤ d → (onCycle f d).card = (onCycle g d).card := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        have e1 := fixCount_eq f d hd
        have e2 := fixCount_eq g d hd
        rw [h d hd, h 1 le_rfl] at e1
        have e3 : ∑ m ∈ d.divisors, (onCycle f m).card
            = ∑ m ∈ d.divisors, (onCycle g m).card := by omega
        rw [← Nat.cons_self_properDivisors (show d ≠ 0 by omega), Finset.sum_cons,
          Finset.sum_cons] at e3
        have e4 : ∑ m ∈ d.properDivisors, (onCycle f m).card
            = ∑ m ∈ d.properDivisors, (onCycle g m).card := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := Nat.mem_properDivisors.mp hm
          exact ih m hm'.2 (Nat.pos_of_mem_properDivisors hm)
        omega
    rw [isConj_iff_cycleType_eq]
    refine Multiset.ext.mpr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : ∀ s : Perm α, s.cycleType.count 0 = 0 := fun s =>
        Multiset.count_eq_zero.mpr fun hm => by
          have := two_le_of_mem_cycleType hm
          omega
      rw [h0, h0]
    · have := hN d hd
      rw [card_onCycle, card_onCycle] at this
      exact Nat.eq_of_mul_eq_mul_left hd this

/-- `no-more-than-renaming`. -/
theorem no_more_than_renaming (f g : Perm α)
    (h : ∃ P : (Matrix α α ℝ)ˣ,
      g.permMatrix ℝ = (P : Matrix α α ℝ) * f.permMatrix ℝ * ((P⁻¹ : (Matrix α α ℝ)ˣ) : Matrix α α ℝ)) :
    IsConj f g := by
  obtain ⟨P, hP⟩ := h
  have hpow : ∀ (s : Perm α) (k : ℕ), (s ^ k).permMatrix ℝ = (s.permMatrix ℝ) ^ k := by
    intro s k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.permMatrix_mul, ih, ← pow_succ]
  have htr : ∀ s : Perm α, (s.permMatrix ℝ).trace
      = ((Finset.univ.filter fun x => s x = x).card : ℝ) := by
    intro s
    rw [Matrix.trace_permutation]
    congr 1
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp [Function.mem_fixedPoints, Function.IsFixedPt]
  rw [returns_determine_cycles]
  intro k _
  have e : (g.permMatrix ℝ) ^ k = (P : Matrix α α ℝ) * (f.permMatrix ℝ) ^ k
      * ((P⁻¹ : (Matrix α α ℝ)ˣ) : Matrix α α ℝ) := by
    rw [hP, Units.conj_pow]
  have e' := congrArg Matrix.trace e
  rw [Matrix.trace_units_conj, ← hpow, ← hpow, htr, htr] at e'
  exact_mod_cast e'.symm

end Cycles

/-- The matrix of the cat map over a commutative ring. -/
def catM (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![2, 1; 1, 1]

lemma two_ne (p : ℕ) [Fact p.Prime] (hp : 5 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd (by omega) h') (by omega)

lemma five_ne (p : ℕ) [Fact p.Prime] (hp : 5 < p) : (5 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd (by omega) h') (by omega)

lemma cat_mulVec (R : Type*) [CommRing R] (v : Fin 2 → R) :
    catM R *ᵥ v = ![2 * v 0 + v 1, v 0 + v 1] := by
  ext i
  fin_cases i <;> simp [catM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `cat-lines`. -/
theorem cat_lines (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (∃ (l : ZMod p) (v : Fin 2 → ZMod p), v ≠ 0 ∧ catM (ZMod p) *ᵥ v = l • v)
      ↔ IsSquare (5 : ZMod p) := by
  have h2 := two_ne p hp
  constructor
  · rintro ⟨l, v, hv, h⟩
    rw [cat_mulVec] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    have hx : v 0 = (l - 1) * v 1 := by linear_combination h1
    have hy : v 1 ≠ 0 := by
      intro hy
      apply hv
      ext i
      fin_cases i
      · simp [hx, hy]
      · simpa using hy
    have : (l ^ 2 - 3 * l + 1) * v 1 = 0 := by
      rw [hx] at h0
      linear_combination -h0
    have hl := (mul_eq_zero.mp this).resolve_right hy
    exact ⟨2 * l - 3, by linear_combination (-4 : ZMod p) * hl⟩
  · rintro ⟨r, hr⟩
    obtain ⟨l, hl⟩ : ∃ l : ZMod p, 2 * l = 3 + r := ⟨(3 + r) / 2, by field_simp⟩
    have hq : l ^ 2 - 3 * l + 1 = 0 := by
      have h4 : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have : (4 : ZMod p) * (l ^ 2 - 3 * l + 1) = 0 := by
        linear_combination (2 * l - 3 + r) * hl - hr
      exact (mul_eq_zero.mp this).resolve_left h4
    refine ⟨l, ![l - 1, 1], ?_, ?_⟩
    · intro h
      have := congrFun h 1
      simp at this
    · rw [cat_mulVec]
      ext i
      fin_cases i
      · simp
        linear_combination -hq
      · simp

/-- `cat-period-square`. -/
theorem cat_period_square (p : ℕ) [Fact p.Prime] (hp : 5 < p) (h5 : IsSquare (5 : ZMod p)) :
    catM (ZMod p) ^ ((p - 1) / 2) = 1 := by
  have h2 := two_ne p hp
  obtain ⟨r, hr⟩ := h5
  have hr0 : r ≠ 0 := by
    intro h
    exact five_ne p hp (by rw [hr, h, mul_zero])
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega
  -- an eigenvector for each square root `s` of 5
  have key : ∀ s : ZMod p, s * s = 5 → ∀ l : ZMod p, 2 * l = 3 + s →
      catM (ZMod p) ^ ((p - 1) / 2) *ᵥ ![l - 1, 1] = ![l - 1, 1] := by
    intro s hs l hl
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hq : l ^ 2 - 3 * l + 1 = 0 := by
      have : (4 : ZMod p) * (l ^ 2 - 3 * l + 1) = 0 := by
        linear_combination (2 * l - 3 + s) * hl + hs
      exact (mul_eq_zero.mp this).resolve_left h4
    obtain ⟨t, ht⟩ : ∃ t : ZMod p, 2 * t = 1 + s := ⟨(1 + s) / 2, by field_simp⟩
    have htl : t ^ 2 = l := by
      have : (4 : ZMod p) * (t ^ 2 - l) = 0 := by
        linear_combination (2 * t + 1 + s) * ht + hs - 2 * hl
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h4)
    have ht0 : t ≠ 0 := by
      intro h
      rw [h, mul_zero] at ht
      have : (4 : ZMod p) = 0 := by linear_combination (1 - s) * ht - hs
      exact h4 this
    have hlm : l ^ ((p - 1) / 2) = 1 := by
      rw [← htl, ← pow_mul, hodd]
      exact ZMod.pow_card_sub_one_eq_one ht0
    have hev : catM (ZMod p) *ᵥ ![l - 1, 1] = l • ![l - 1, 1] := by
      rw [cat_mulVec]
      ext i
      fin_cases i
      · simp
        linear_combination -hq
      · simp
    have hpow : ∀ n : ℕ, catM (ZMod p) ^ n *ᵥ ![l - 1, 1] = l ^ n • ![l - 1, 1] := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
    rw [hpow, hlm, one_smul]
  obtain ⟨l, hl⟩ : ∃ l : ZMod p, 2 * l = 3 + r := ⟨(3 + r) / 2, by field_simp⟩
  obtain ⟨m, hm⟩ : ∃ m : ZMod p, 2 * m = 3 + -r := ⟨(3 + -r) / 2, by field_simp⟩
  have k1 := key r hr.symm l hl
  have k2 := key (-r) (by rw [neg_mul_neg]; exact hr.symm) m hm
  have hlm : l - m ≠ 0 := by
    intro h
    have : (2 : ZMod p) * r = 0 := by linear_combination 2 * h - hl + hm
    exact mul_ne_zero h2 hr0 this
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![l - 1, m - 1; 1, 1]
  have hM : IsUnit M.det := by
    have : M.det = l - m := by simp [M, Matrix.det_fin_two]
    rw [this]; exact isUnit_iff_ne_zero.mpr hlm
  have hAM : catM (ZMod p) ^ ((p - 1) / 2) * M = M := by
    ext i j
    have c : ∀ a : ZMod p, ∀ j, M i j = ![a - 1, 1] i →
        (∀ t, M t j = ![a - 1, 1] t) →
        catM (ZMod p) ^ ((p - 1) / 2) *ᵥ ![a - 1, 1] = ![a - 1, 1] →
        (catM (ZMod p) ^ ((p - 1) / 2) * M) i j = M i j := by
      intro a j h1 h3 h4
      rw [h1, ← congrFun h4 i, Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, h3]
    fin_cases j
    · exact c l 0 (by fin_cases i <;> rfl) (fun t => by fin_cases t <;> rfl) k1
    · exact c m 1 (by fin_cases i <;> rfl) (fun t => by fin_cases t <;> rfl) k2
  have := congrArg (· * M⁻¹) hAM
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM] using this

open Polynomial in
/-- `cat-period-not-square`. -/
theorem cat_period_not_square (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (h5 : ¬ IsSquare (5 : ZMod p)) : catM (ZMod p) ^ (p + 1) = 1 := by
  let f : (ZMod p)[X] := X ^ 2 - C 3 * X + C 1
  have hdeg : f.natDegree = 2 := by
    simp only [f]; compute_degree!
  have hroot : ∀ c : ZMod p, c ^ 2 - 3 * c + 1 ≠ 0 := by
    intro c hc
    exact h5 ⟨2 * c - 3, by linear_combination (-4 : ZMod p) * hc⟩
  have hirr : Irreducible f := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun c hc => ?_
    have := (mem_roots'.mp hc).2
    exact hroot c (by simpa [f, IsRoot.def] using this)
  have : Fact (Irreducible f) := ⟨hirr⟩
  let α : AdjoinRoot f := AdjoinRoot.root f
  have : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot f)).injective p
  have hα : α ^ 2 - 3 * α + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
    simpa [α, f, map_ofNat] using h
  have hαp : (α ^ p) ^ 2 - 3 * α ^ p + 1 = 0 := by
    have h := congrArg (frobenius (AdjoinRoot f) p) hα
    rw [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, frobenius_def] at h
    exact h
  have hne : α ^ p ≠ α := by
    intro h
    have : α ∈ (⊥ : Subfield (AdjoinRoot f)) := (Subfield.mem_bot_iff_pow_eq_self (F := AdjoinRoot f) (p := p)).mpr h
    have hr : (⊥ : Subfield (AdjoinRoot f))
        ≤ (algebraMap (ZMod p) (AdjoinRoot f)).fieldRange := bot_le
    obtain ⟨c, hc⟩ := hr this
    apply hroot c
    apply (algebraMap (ZMod p) (AdjoinRoot f)).injective
    rw [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, hc]
    exact hα
  have h1 : α ^ p = 3 - α := by
    have : (α ^ p - α) * (α ^ p - (3 - α)) = 0 := by linear_combination hαp - hα
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact sub_eq_zero.mp h
  have h2 : α ^ (p + 1) = 1 := by
    rw [pow_succ, h1]; linear_combination -hα
  have hdvd : f ∣ X ^ (p + 1) - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one]
    exact sub_eq_zero.mpr h2
  have hsq : catM (ZMod p) ^ 2 - 3 * catM (ZMod p) + 1 = 0 := by
    have h3' : (3 : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![3, 0; 0, 3] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply]
    rw [h3', sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [catM] <;> ring
  have hA : aeval (catM (ZMod p)) f = 0 := by
    have h3 : (algebraMap (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p))) 3 = 3 := map_ofNat _ 3
    simp only [f, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, h3]
    exact hsq
  obtain ⟨g, hg⟩ := hdvd
  have h4 := congrArg (aeval (catM (ZMod p))) hg
  rw [map_sub, map_pow, aeval_X, map_one, map_mul, hA, zero_mul] at h4
  exact sub_eq_zero.mp h4

/-- `cat-modulo-five`. -/
theorem cat_modulo_five (k : ℕ) (_hk : 1 ≤ k) : catM (ZMod 5) ^ k = 1 ↔ 10 ∣ k := by
  have h10 : catM (ZMod 5) ^ 10 = 1 := by unfold catM; decide
  have hsmall : ∀ r < 10, catM (ZMod 5) ^ r = 1 → r = 0 := by unfold catM; decide
  have hred : catM (ZMod 5) ^ k = catM (ZMod 5) ^ (k % 10) := by
    conv_lhs => rw [← Nat.div_add_mod k 10, pow_add, pow_mul, h10, one_pow, one_mul]
  rw [hred, Nat.dvd_iff_mod_eq_zero]
  constructor
  · exact hsmall _ (Nat.mod_lt _ (by omega))
  · intro h
    rw [h, pow_zero]

lemma companion {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hA : ¬ ∃ c : K, A = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
      A * (P : Matrix (Fin 2) (Fin 2) K) = (P : Matrix (Fin 2) (Fin 2) K) * !![0, -A.det; 1, A.trace] := by
  have key : ∀ x y : K,
      x * (A 1 0 * x + A 1 1 * y) - y * (A 0 0 * x + A 0 1 * y) ≠ 0 →
      ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
        A * (P : Matrix (Fin 2) (Fin 2) K)
          = (P : Matrix (Fin 2) (Fin 2) K) * !![0, -A.det; 1, A.trace] := by
    intro x y h
    let M : Matrix (Fin 2) (Fin 2) K :=
      !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]
    have hM : IsUnit M := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have : M.det = x * (A 1 0 * x + A 1 1 * y) - y * (A 0 0 * x + A 0 1 * y) := by
        simp [M, Matrix.det_fin_two]; ring
      rwa [this]
    refine ⟨hM.unit, ?_⟩
    rw [IsUnit.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  by_cases hc : A 1 0 = 0
  · by_cases hb : A 0 1 = 0
    · have had : A 1 1 - A 0 0 ≠ 0 := by
        intro h
        refine hA ⟨A 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, sub_eq_zero.mp h]
      refine key 1 1 ?_
      intro h
      apply had
      rw [hb, hc] at h
      linear_combination h
    · refine key 0 1 ?_
      simpa using hb
  · refine key 1 0 ?_
    simpa using hc

/-- `two-by-two`. -/
theorem two_by_two {K : Type*} [Field K] (A B : Matrix (Fin 2) (Fin 2) K)
    (hA : ¬ ∃ c : K, A = c • (1 : Matrix (Fin 2) (Fin 2) K))
    (hB : ¬ ∃ c : K, B = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    (∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
        B = (P : Matrix (Fin 2) (Fin 2) K) * A * ((P⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K))
      ↔ A.trace = B.trace ∧ A.det = B.det := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨(Matrix.trace_units_conj P A).symm, (Matrix.det_units_conj P A).symm⟩
  · rintro ⟨ht, hd⟩
    obtain ⟨P, hP⟩ := companion A hA
    obtain ⟨Q, hQ⟩ := companion B hB
    rw [← ht, ← hd] at hQ
    refine ⟨Q * P⁻¹, ?_⟩
    have e1 : (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K) * A
        = !![0, -A.det; 1, A.trace] * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K) := by
      have := congrArg (fun X => (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K) * X
        * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K)) hP
      simpa [Matrix.mul_assoc] using this
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul,
      Matrix.mul_assoc (Q : Matrix (Fin 2) (Fin 2) K) (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K) A,
      e1, ← Matrix.mul_assoc (Q : Matrix (Fin 2) (Fin 2) K), ← hQ]
    simp [Matrix.mul_assoc]

end Arche.Lessons.Claims.P3082B15
