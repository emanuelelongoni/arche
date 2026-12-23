import Mathlib
import Arche.Lessons.Additive.Brun

namespace Arche.Lessons.Additive.BrunSieve
open Finset Real Brun

/-- The number of residues `n` modulo a prime `p` with `p ∣ n(n+2)`. -/
def rho (p : ℕ) : ℕ := if p = 2 then 1 else 2

/-- The number of residues `n` modulo `d` with `d ∣ n(n+2)`. -/
def residues (d : ℕ) : ℕ := d.count fun n => d ∣ n * (n+2)

private lemma residues_zmod (d : ℕ) [NeZero d] :
    residues d = Fintype.card {z : ZMod d // z * (z+2) = 0} := by
  rw [residues, Nat.count_eq_card_filter_range, Fintype.card_subtype]
  refine card_bij (fun n _ => (n : ZMod d)) (fun n h => ?_) (fun a ha b hb h => ?_) (fun z hz => ?_)
  · rw [mem_filter] at h ⊢
    exact ⟨mem_univ _, by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h.2⟩
  · rw [mem_filter, mem_range] at ha hb
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp h) ha.1 hb.1
  · refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    rw [mem_filter, mem_range]
    refine ⟨ZMod.val_lt z, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact (mem_filter.mp hz).2

/-- The Chinese remainder theorem makes the number of residues multiplicative. -/
private lemma residues_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    residues (a*b) = residues a * residues b := by
  have := NeZero.mk ha
  have := NeZero.mk hb
  have := NeZero.mk (mul_ne_zero ha hb)
  rw [residues_zmod, residues_zmod, residues_zmod, ← Fintype.card_prod]
  let e := ZMod.chineseRemainder h
  refine Fintype.card_congr (((e.toEquiv.subtypeEquiv fun z => ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun z : ZMod a => z*(z+2)=0)
      (q := fun z : ZMod b => z*(z+2)=0))))
  rw [← e.map_eq_zero_iff, map_mul, map_add, map_ofNat, Prod.ext_iff]
  rfl

private lemma neg_two : (-2 : ZMod 2) = 0 := by decide

private lemma residues_prime {p : ℕ} (hp : p.Prime) : residues p = rho p := by
  have := Fact.mk hp
  rw [residues_zmod, Fintype.card_subtype]
  have h : (univ.filter fun z : ZMod p => z * (z+2) = 0) = {0, -2} := by
    ext z
    simp [add_eq_zero_iff_eq_neg]
  rw [h, rho]
  split
  next h =>
    subst h
    have h0 : (-2 : ZMod 2) = 0 := neg_two
    rw [h0, pair_eq_singleton, card_singleton]
  next h =>
    refine card_pair fun h0 => h ?_
    have h2 : ((2:ℕ) : ZMod p) = 0 := by
      push_cast
      exact (neg_eq_zero.mp h0.symm)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp h2)

private lemma residues_prod (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    residues (∏ p ∈ D, p) = ∏ p ∈ D, rho p := by
  induction D using Finset.induction_on with
  | empty => simp [residues]
  | insert a s ha ih =>
    have hs := fun p h => hD p (mem_insert_of_mem h)
    have hp := hD a (mem_insert_self _ _)
    rw [prod_insert ha, prod_insert ha, residues_mul hp.ne_zero
      (prod_ne_zero_iff.mpr fun p h => (hs p h).ne_zero) (Nat.Coprime.prod_right fun p h =>
        (Nat.coprime_primes hp (hs p h)).mpr fun e => ha (e ▸ h)), residues_prime hp, ih hs]

private lemma periodic (d : ℕ) : Function.Periodic (fun n => d ∣ n*(n+2)) d := by
  intro n
  apply propext
  change d ∣ (n+d)*(n+d+2) ↔ d ∣ n*(n+2)
  rw [show (n+d)*(n+d+2) = n*(n+2) + d*(2*n+d+2) by ring]
  exact (Nat.dvd_add_left (dvd_mul_right _ _))

private lemma blocks (d q : ℕ) :
    ((Ico 1 (1+q*d)).filter fun n => d ∣ n*(n+2)).card = q * residues d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Ico_union_Ico_eq_Ico (show 1 ≤ 1+q*d by omega)
      (show 1+q*d ≤ 1+(q+1)*d by nlinarith), filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      show 1+(q+1)*d = 1+q*d+d by ring, Nat.filter_Ico_card_eq_of_periodic _ _ _ (periodic d)]
    unfold residues
    ring

/-- `|N_d - x ρ(d)/d| ≤ ρ(d)`. -/
theorem distribution {x : ℝ} (hx : 0 ≤ x) (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    |(((Icc 1 ⌊x⌋₊).filter fun n => (∏ p ∈ D, p) ∣ n*(n+2)).card : ℝ) -
      x * ∏ p ∈ D, (rho p : ℝ)/p| ≤ ∏ p ∈ D, (rho p : ℝ) := by
  set d := ∏ p ∈ D, p with hd
  have dp : 0 < d := prod_pos fun p h => (hD p h).pos
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  set q := ⌊x⌋₊ / d
  have q1 : q*d ≤ ⌊x⌋₊ := Nat.div_mul_le_self _ _
  have q2 : ⌊x⌋₊ < (q+1)*d := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) dp
  have lo : q * residues d ≤ ((Icc 1 ⌊x⌋₊).filter fun n => d ∣ n*(n+2)).card := by
    rw [← blocks]
    refine card_le_card (filter_subset_filter _ fun n h => ?_)
    rw [mem_Ico] at h
    rw [mem_Icc]
    omega
  have up : ((Icc 1 ⌊x⌋₊).filter fun n => d ∣ n*(n+2)).card ≤ (q+1) * residues d := by
    rw [← blocks]
    refine card_le_card (filter_subset_filter _ fun n h => ?_)
    rw [mem_Icc] at h
    rw [mem_Ico]
    omega
  have x1 : (q:ℝ) ≤ x/d := by
    rw [le_div_iff₀ dr]
    exact le_trans (by exact_mod_cast q1) (Nat.floor_le hx)
  have x2 : x/d ≤ q+1 := by
    rw [div_le_iff₀ dr]
    exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast q2)
  have e : x * ∏ p ∈ D, (rho p : ℝ)/p = x/d * residues d := by
    rw [prod_div_distrib, hd, residues_prod D hD]
    push_cast
    ring
  have f : ∏ p ∈ D, (rho p : ℝ) = residues d := by
    rw [hd, residues_prod D hD]; push_cast; rfl
  rw [e, f]
  have lo' : (q:ℝ) * residues d ≤ ((Icc 1 ⌊x⌋₊).filter fun n => d ∣ n*(n+2)).card := by
    exact_mod_cast lo
  have up' : (((Icc 1 ⌊x⌋₊).filter fun n => d ∣ n*(n+2)).card : ℝ) ≤ (q+1) * residues d := by
    exact_mod_cast up
  have r0 : (0:ℝ) ≤ residues d := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right x1 r0, mul_le_mul_of_nonneg_right x2 r0]

private lemma power_step (S a : ℝ) (hS : 0 ≤ S) (ha : 0 ≤ a) (j : ℕ) :
    S^(j+1) + (j+1) * a * S^j ≤ (S+a)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := mul_le_mul_of_nonneg_right ih (add_nonneg hS ha)
    rw [pow_succ (S+a)]
    refine le_trans ?_ this
    push_cast
    have : 0 ≤ (j+1) * a * S^j * a := by positivity
    rw [pow_succ S (j+1), pow_succ S j] at *
    nlinarith

/-- Products of `j` different values add up to at most `(∑ f)^j / j!`. -/
theorem elementary (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (j : ℕ) :
    ∑ D ∈ P.powersetCard j, ∏ p ∈ D, f p ≤ (∑ p ∈ P, f p)^j / j.factorial := by
  induction P using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | insert a s ha ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hS : 0 ≤ ∑ p ∈ s, f p := sum_nonneg fun p _ => hf p
      rw [powersetCard_succ_insert ha, sum_union, sum_image, sum_insert ha]
      · have e : ∑ D ∈ s.powersetCard j, ∏ p ∈ insert a D, f p =
            f a * ∑ D ∈ s.powersetCard j, ∏ p ∈ D, f p := by
          rw [mul_sum]
          exact sum_congr rfl fun D hD =>
            prod_insert fun h => ha ((mem_powersetCard.mp hD).1 h)
        rw [e]
        refine (add_le_add (ih (j+1)) (mul_le_mul_of_nonneg_left (ih j) (hf a))).trans ?_
        have h := power_step _ _ hS (hf a) j
        rw [le_div_iff₀ (by positivity), Nat.factorial_succ]
        push_cast
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
        field_simp
      · intro D hD E hE h
        have hD' : a ∉ D := fun h => ha ((mem_powersetCard.mp hD).1 h)
        have hE' : a ∉ E := fun h => ha ((mem_powersetCard.mp hE).1 h)
        rw [← erase_insert hD', h, erase_insert hE']
      · rw [disjoint_left]
        intro D hD h
        obtain ⟨E,_,rfl⟩ := mem_image.mp h
        exact ha ((mem_powersetCard.mp hD).1 (mem_insert_self _ _))

/-- The errors with at most `r` prime factors. -/
private lemma errors (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (r : ℕ) :
    ∑ j ∈ range (r+1), ∑ D ∈ P.powersetCard j, ∏ p ∈ D, f p ≤ (1 + ∑ p ∈ P, f p)^r := by
  have hS : 0 ≤ ∑ p ∈ P, f p := sum_nonneg fun p _ => hf p
  rw [add_comm (1:ℝ), add_pow]
  refine sum_le_sum fun j hj => (elementary P f hf j).trans ?_
  rw [one_pow, mul_one]
  have h1 : (1:ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
  have h2 : (1:ℝ) ≤ r.choose j := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))
  exact (div_le_self (by positivity) h1).trans (le_mul_of_one_le_right (by positivity) h2)

/-- All main terms give the product; the missing ones are the tail of the exponential series. -/
private lemma mainterms (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (r : ℕ)
    (hr : exp 1 ^ 2 * ∑ p ∈ P, f p ≤ r) :
    ∑ j ∈ range (r+1), ∑ D ∈ P.powersetCard j, (-1:ℝ)^j * ∏ p ∈ D, f p ≤
      ∏ p ∈ P, (1 - f p) + 2 * exp (-(r:ℝ)) := by
  let g (j : ℕ) := ∑ D ∈ P.powersetCard j, (-1:ℝ)^j * ∏ p ∈ D, f p
  have full : ∏ p ∈ P, (1 - f p) = ∑ j ∈ range (r+1+P.card), g j := by
    have h : ∏ p ∈ P, (1 - f p) = ∑ j ∈ range (P.card+1), g j := by
      simp_rw [sub_eq_add_neg]
      rw [prod_one_add, sum_powerset]
      refine sum_congr rfl fun j _ => sum_congr rfl fun D hD => ?_
      rw [prod_neg, (mem_powersetCard.mp hD).2]
    rw [h]
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    rw [mem_range, not_lt] at hj
    simp only [g, powersetCard_eq_empty.mpr (show P.card < j by omega), sum_empty]
  rw [full, sum_range_add g (r+1)]
  have hS : 0 ≤ ∑ p ∈ P, f p := sum_nonneg fun p _ => hf p
  have miss : |∑ i ∈ range P.card, g (r+1+i)| ≤ 2 * exp (-(r:ℝ)) := by
    refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
      (tail (∑ p ∈ P, f p) hS r P.card hr)
    refine le_trans ?_ (elementary P f hf (r+1+i))
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun D _ => ?_))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (prod_nonneg fun p _ => hf p)]
  change ∑ j ∈ range (r+1), g j ≤ _
  linarith [(abs_le.mp miss).1]

/-- The numbers `1 ≤ n ≤ x` for which no prime of `P` divides `n(n+2)`. -/
noncomputable def sifted (x : ℝ) (P : Finset ℕ) := (Icc 1 ⌊x⌋₊).filter fun n => ∀ p ∈ P, ¬ p ∣ n*(n+2)

/-- nt.additive.brun.proof, step 2, for any finite set of primes. -/
theorem estimate {x : ℝ} (hx : 0 ≤ x) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r : ℕ)
    (he : Even r) (hr : exp 1 ^ 2 * ∑ p ∈ P, (rho p : ℝ)/p ≤ r) :
    ((sifted x P).card : ℝ) ≤ x * ∏ p ∈ P, (1 - (rho p : ℝ)/p) + 2 * x * exp (-(r:ℝ)) +
      (1 + ∑ p ∈ P, (rho p : ℝ))^r := by
  have hs : sifted x P = (Icc 1 ⌊x⌋₊).filter fun n => (hits P n).card = 0 := by
    refine filter_congr fun n _ => ?_
    rw [card_eq_zero, hits, filter_eq_empty_iff]
  have m := mul_le_mul_of_nonneg_left
    (mainterms P (fun p => (rho p : ℝ)/p) (fun p => by positivity) r hr) hx
  have e := errors P (fun p => (rho p : ℝ)) (fun p => by positivity) r
  rw [hs]
  refine (truncated _ P hP r he).trans ?_
  have key : ∑ j ∈ range (r+1), ∑ D ∈ P.powersetCard j, (-1:ℝ)^j *
      ((Icc 1 ⌊x⌋₊).filter fun n => (∏ p ∈ D, p) ∣ n*(n+2)).card ≤
      x * (∑ j ∈ range (r+1), ∑ D ∈ P.powersetCard j, (-1:ℝ)^j * ∏ p ∈ D, (rho p : ℝ)/p) +
      ∑ j ∈ range (r+1), ∑ D ∈ P.powersetCard j, ∏ p ∈ D, (rho p : ℝ) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => sum_le_sum fun D hD => ?_
    have h := distribution hx D fun p h => hP p ((mem_powersetCard.mp hD).1 h)
    have h' : (-1:ℝ)^j * ((((Icc 1 ⌊x⌋₊).filter fun n => (∏ p ∈ D, p) ∣ n*(n+2)).card : ℝ) -
        x * ∏ p ∈ D, (rho p : ℝ)/p) ≤ ∏ p ∈ D, (rho p : ℝ) := by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith
  linarith

end Arche.Lessons.Additive.BrunSieve
