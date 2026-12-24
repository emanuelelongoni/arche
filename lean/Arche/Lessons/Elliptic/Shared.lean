import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Order
import TauCeti.Analysis.SpecialFunctions.Elliptic.Abel
import TauCeti.Analysis.Meromorphic.Order

/-!
Counting the zeros of an elliptic function whose only pole class is the lattice.
The counts are read off from the cited theorem of Liouville: `finsum_toNat_divisor_sub_const`
(a function takes every value as often as its order) and, for the sum of the zeros,
`finsum_divisor_mul_mem_lattice`.
-/

open PeriodPair Filter Set
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Shared

variable {L : PeriodPair}

/-- `f` is elliptic, its poles are the lattice points, and they have the order `n`. -/
structure PoleAt (L : PeriodPair) (f : ℂ → ℂ) (n : ℕ) : Prop where
  ell : L.IsEllipticFunction f
  reg : ∀ z ∉ L.lattice, AnalyticAt ℂ f z
  pole : ∀ z ∈ L.lattice, meromorphicOrderAt f z = ((-(n : ℤ) : ℤ) : WithTop ℤ)

abbrev D (f : ℂ → ℂ) (z : ℂ) : ℤ := MeromorphicOn.divisor f univ z

/-- The representative of a class in the parallelogram with corner 0. -/
def rep (L : PeriodPair) (z : ℂ) : ℂ := 0 + ZSpan.fract L.basis (z - 0)

lemma rep_mem (z : ℂ) : rep L z ∈ L.periodParallelogram 0 :=
  L.add_fract_sub_mem_periodParallelogram 0 z

lemma rep_sub (z : ℂ) : rep L z - z ∈ L.lattice := L.add_fract_sub_sub_mem_lattice 0 z

lemma rep_eq_iff (z w : ℂ) : rep L z = rep L w ↔ z - w ∈ L.lattice := by
  constructor
  · intro h
    have := sub_mem (rep_sub (L := L) w) (rep_sub (L := L) z)
    rw [h] at this
    simpa using this
  · intro h
    refine L.eq_of_mem_periodParallelogram_of_sub_mem_lattice (rep_mem z) (rep_mem w) ?_
    have := add_mem (sub_mem (rep_sub (L := L) z) (rep_sub (L := L) w)) h
    convert this using 1
    ring

lemma shift_iff {z l : ℂ} (hl : l ∈ L.lattice) : z + l ∈ L.lattice ↔ z ∈ L.lattice :=
  L.lattice.add_mem_iff_left hl

lemma rep_notMem {z : ℂ} : rep L z ∈ L.lattice ↔ z ∈ L.lattice := by
  have := shift_iff (z := z) (rep_sub (L := L) z)
  rwa [add_sub_cancel] at this

/-- A periodic function has the same value at the representative. -/
lemma rep_val {α : Type*} {g : ℂ → α} (hg : ∀ l ∈ L.lattice, Function.Periodic g l) (z : ℂ) :
    g (rep L z) = g z := by
  simpa using hg _ (rep_sub (L := L) z) z

lemma D_rep {f : ℂ → ℂ} (hf : L.IsEllipticFunction f) (z : ℂ) : D f (rep L z) = D f z :=
  rep_val (fun l hl => (hf.periodic l hl).divisor) z

/-- The zeros in the parallelogram, repeated according to their orders. -/
def zeros (L : PeriodPair) (f : ℂ → ℂ) : Multiset ℂ :=
  ∑ z ∈ (L.finite_support_divisor_inter_periodParallelogram f 0).toFinset,
    Multiset.replicate (D f z).toNat z

lemma count_zeros (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ L.periodParallelogram 0) :
    (zeros L f).count z = (D f z).toNat := by
  classical
  rw [zeros, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have : D f z = 0 := by
      by_contra h0
      exact h ((Finite.mem_toFinset _).2 ⟨h0, hz⟩)
    simp [this]

lemma zeros_sub (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ zeros L f) :
    z ∈ L.periodParallelogram 0 ∧ 0 < D f z := by
  classical
  rw [zeros, Multiset.mem_sum] at hz
  obtain ⟨w, hw, h⟩ := hz
  obtain ⟨h0, rfl⟩ := Multiset.mem_replicate.1 h
  exact ⟨((Finite.mem_toFinset _).1 hw).2, by omega⟩

namespace PoleAt
variable {f : ℂ → ℂ} {n : ℕ}

lemma mo (h : PoleAt L f n) : MeromorphicOn f univ := meromorphicOn_univ.2 h.ell.meromorphic

lemma finite (h : PoleAt L f n) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := by
  refine h.mo.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0)
    (mem_univ z) ?_
  rw [h.pole 0 (zero_mem _)]
  exact WithTop.coe_ne_top

lemma D_pole (h : PoleAt L f n) {z : ℂ} (hz : z ∈ L.lattice) : D f z = -n := by
  rw [D, MeromorphicOn.divisor_apply h.mo (mem_univ z), h.pole z hz, WithTop.untop₀_coe]

lemma D_reg (h : PoleAt L f n) {z : ℂ} (hz : z ∉ L.lattice) : 0 ≤ D f z := by
  rw [D, MeromorphicOn.divisor_apply h.mo (mem_univ z)]
  exact WithTop.untop₀_nonneg.2 (h.reg z hz).meromorphicOrderAt_nonneg

/-- The order at a regular point is at least `k` when the first `k` derivatives vanish. -/
lemma le_D (h : PoleAt L f n) {z : ℂ} (hz : z ∉ L.lattice) {k : ℕ}
    (hk : (k : ℕ∞) ≤ analyticOrderAt f z) : (k : ℤ) ≤ D f z := by
  rw [D, MeromorphicOn.divisor_apply h.mo (mem_univ z), (h.reg z hz).meromorphicOrderAt_eq]
  have ht := h.finite z
  rw [(h.reg z hz).meromorphicOrderAt_eq] at ht
  cases ho : analyticOrderAt f z with
  | top => simp [ho] at ht
  | coe m => rw [ho] at hk; simpa using hk

lemma zero_iff (h : PoleAt L f n) {z : ℂ} (hz : z ∉ L.lattice) : 1 ≤ D f z ↔ f z = 0 := by
  constructor
  · intro h1
    by_contra h0
    have : meromorphicOrderAt f z = 0 := by
      rw [(h.reg z hz).meromorphicOrderAt_eq, (h.reg z hz).analyticOrderAt_eq_zero.2 h0]; rfl
    rw [D, MeromorphicOn.divisor_apply h.mo (mem_univ z), this] at h1
    simp at h1
  · intro h0
    have : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt f z := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero]
      exact fun e => (h.reg z hz).analyticOrderAt_eq_zero.1 e h0
    exact_mod_cast h.le_D hz this

/-- A zero of the derivative counts twice. -/
lemma double (h : PoleAt L f n) {z : ℂ} (hz : z ∉ L.lattice) (h0 : f z = 0)
    (h1 : deriv f z = 0) : 2 ≤ D f z := by
  have : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt f z := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h.reg z hz)]
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using h1
  exact_mod_cast h.le_D hz this

/-- [[ana.elliptic.liouville]] (c): the zeros number the order of the pole. -/
lemma card (h : PoleAt L f n) : (zeros L f).card = n := by
  have key := h.ell.finsum_toNat_divisor_sub_const 0 0
  simp only [sub_zero] at key
  have ho : L.ellipticOrder f = n := by
    rw [ellipticOrder_def, finsum_mem_def, finsum_eq_single _ 0 fun z hz ↦ ?_]
    · rw [indicator_of_mem (L.self_mem_periodParallelogram 0)]
      change (-D f 0).toNat = n
      rw [h.D_pole (zero_mem _)]; simp
    · by_cases hzP : z ∈ L.periodParallelogram 0
      · rw [indicator_of_mem hzP]
        have hzl : z ∉ L.lattice := fun h ↦ hz <| L.eq_of_mem_periodParallelogram_of_sub_mem_lattice
          hzP (L.self_mem_periodParallelogram 0) (by rwa [sub_zero])
        have := h.D_reg hzl
        change (-D f z).toNat = 0
        omega
      · rw [indicator_of_notMem hzP]
  rw [← ho, ← key, zeros, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  exact (TauCeti.finsum_mem_eq_sum_of_support_inter_finite
    (g := fun z => (D f z).toNat) (fun z _ h ↦ by simp [h]) _).symm

/-- [[ana.elliptic.liouville]] (d): the zeros add up to a point of the lattice. -/
lemma sum (h : PoleAt L f n) : (zeros L f).sum ∈ L.lattice := by
  have key := h.ell.finsum_divisor_mul_mem_lattice 0
  rw [TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun z _ h ↦ by simp [h])
    (L.finite_support_divisor_inter_periodParallelogram f 0)] at key
  convert key using 1
  rw [zeros, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨-, hzP⟩ := (Finite.mem_toFinset _).1 hz
  rw [Multiset.sum_replicate, nsmul_eq_mul]
  by_cases hzl : z ∈ L.lattice
  · have : z = 0 := L.eq_of_mem_periodParallelogram_of_sub_mem_lattice
      hzP (L.self_mem_periodParallelogram 0) (by rwa [sub_zero])
    simp [this]
  · congr 1
    exact_mod_cast Int.toNat_of_nonneg (h.D_reg hzl)

lemma count (h : PoleAt L f n) (z : ℂ) : (zeros L f).count (rep L z) = (D f z).toNat := by
  rw [count_zeros f (rep_mem z), D_rep h.ell]

lemma mem_iff (h : PoleAt L f n) {z : ℂ} (hz : z ∉ L.lattice) :
    rep L z ∈ zeros L f ↔ f z = 0 := by
  rw [← h.zero_iff hz, ← Multiset.one_le_count_iff_mem, h.count]
  omega

lemma mem_zeros (h : PoleAt L f n) {z : ℂ} (hz : z ∈ zeros L f) :
    z ∉ L.lattice ∧ f z = 0 ∧ rep L z = z := by
  obtain ⟨hP, hD⟩ := zeros_sub f hz
  have hl : z ∉ L.lattice := fun hl => by have := h.D_pole hl; omega
  refine ⟨hl, (h.zero_iff hl).1 (by omega), ?_⟩
  exact L.eq_of_mem_periodParallelogram_of_sub_mem_lattice (rep_mem z) hP (rep_sub z)

/-- Two inequivalent zeros of a function of order two are all the zeros. -/
lemma two (h : PoleAt L f 2) {u v z : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hz : z ∉ L.lattice) (huv : u - v ∉ L.lattice) (fu : f u = 0) (fv : f v = 0) (fz : f z = 0) :
    z - u ∈ L.lattice ∨ z - v ∈ L.lattice := by
  simp only [← rep_eq_iff] at huv ⊢
  have hs : ({rep L u, rep L v} : Multiset ℂ) ≤ zeros L f := by
    rw [Multiset.le_iff_subset (by simpa using huv)]
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(h.mem_iff hu).2 fu, (h.mem_iff hv).2 fv]
  have he := Multiset.eq_of_le_of_card_le hs (by rw [h.card]; simp)
  have := (h.mem_iff hz).2 fz
  rw [← he] at this
  simpa using this

/-- A double zero of a function of order two is the only zero. -/
lemma one (h : PoleAt L f 2) {u z : ℂ} (hu : u ∉ L.lattice) (hz : z ∉ L.lattice)
    (fu : f u = 0) (du : deriv f u = 0) (fz : f z = 0) : z - u ∈ L.lattice := by
  classical
  rw [← rep_eq_iff]
  have hs : Multiset.replicate 2 (rep L u) ≤ zeros L f := by
    rw [← Multiset.le_count_iff_replicate_le, h.count]
    have := h.double hu fu du
    omega
  have he := Multiset.eq_of_le_of_card_le hs (by rw [h.card]; simp)
  have := (h.mem_iff hz).2 fz
  rw [← he] at this
  exact Multiset.eq_of_mem_replicate this

/-- Two inequivalent zeros of a function of order three: there is one more, counted with orders,
and the three together add up to a point of the lattice. -/
lemma three (h : PoleAt L f 3) {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (huv : u - v ∉ L.lattice) (fu : f u = 0) (fv : f v = 0) :
    ∃ t, zeros L f = {rep L u, rep L v, t} ∧ t ∉ L.lattice ∧ f t = 0 ∧ rep L t = t ∧
      u + v + t ∈ L.lattice := by
  rw [← rep_eq_iff] at huv
  have hs : ({rep L u, rep L v} : Multiset ℂ) ≤ zeros L f := by
    rw [Multiset.le_iff_subset (by simpa using huv)]
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(h.mem_iff hu).2 fu, (h.mem_iff hv).2 fv]
  obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.1 hs
  have hc := h.card
  rw [hm, Multiset.card_add] at hc
  obtain ⟨t, rfl⟩ := Multiset.card_eq_one.1 (show m.card = 1 by simp at hc; omega)
  have ht := h.mem_zeros (z := t) (by rw [hm]; simp)
  refine ⟨t, by rw [hm]; rfl, ht.1, ht.2.1, ht.2.2, ?_⟩
  have hS := h.sum
  rw [hm] at hS
  simp only [Multiset.insert_eq_cons, Multiset.sum_add, Multiset.sum_cons,
    Multiset.sum_singleton] at hS
  convert sub_mem (sub_mem hS (rep_sub (L := L) u)) (rep_sub (L := L) v) using 1
  ring

end PoleAt

/-- `℘ - c` has the order two. -/
lemma poleP (L : PeriodPair) (c : ℂ) : PoleAt L (fun z => ℘[L] z - c) 2 where
  ell := L.isEllipticFunction_weierstrassP.sub (.const L c)
  reg z hz := (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  pole z hz := by
    have h := L.order_weierstrassP z hz
    have : meromorphicOrderAt (℘[L] + fun _ => -c) z = meromorphicOrderAt ℘[L] z := by
      apply meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
      rw [h]
      exact lt_of_lt_of_le (by decide) (analyticAt_const (v := -c)).meromorphicOrderAt_nonneg
    simpa only [sub_eq_add_neg, h] using! this

/-- `℘' - A℘ - B` has the order three. -/
lemma poleLine (L : PeriodPair) (A B : ℂ) :
    PoleAt L (fun z => ℘'[L] z - A * ℘[L] z - B) 3 where
  ell := (L.isEllipticFunction_derivWeierstrassP.sub
    ((IsEllipticFunction.const L A).mul L.isEllipticFunction_weierstrassP)).sub (.const L B)
  reg z hz := ((L.analyticOnNhd_derivWeierstrassP z hz).sub
    (analyticAt_const.mul (L.analyticOnNhd_weierstrassP z hz))).sub analyticAt_const
  pole z hz := by
    have h := L.meromorphicOrderAt_derivWeierstrassP hz
    have hm := L.meromorphic_weierstrassP z
    have hb : (-2 : WithTop ℤ) ≤ meromorphicOrderAt (fun z => -(A * ℘[L] z) - B) z := by
      have e : (fun z => -(A * ℘[L] z) - B) = (fun z => -A * ℘[L] z) + fun _ => -B := by
        ext; simp [sub_eq_add_neg]
      have h1 : (-2 : WithTop ℤ) ≤ meromorphicOrderAt (fun z => -A * ℘[L] z) z := by
        rw [show (fun z => -A * ℘[L] z) = (fun _ => -A) * ℘[L] from rfl,
          meromorphicOrderAt_mul (MeromorphicAt.const _ _) hm, L.order_weierstrassP z hz]
        exact le_add_of_nonneg_left (analyticAt_const (v := -A)).meromorphicOrderAt_nonneg
      rw [e]
      refine le_trans (le_min h1 ?_) (meromorphicOrderAt_add
        ((MeromorphicAt.const _ _).mul hm) (MeromorphicAt.const _ _))
      exact le_trans (by decide) (analyticAt_const (v := -B)).meromorphicOrderAt_nonneg
    have : meromorphicOrderAt (℘'[L] + fun z => -(A * ℘[L] z) - B) z
        = meromorphicOrderAt ℘'[L] z := by
      apply meromorphicOrderAt_add_eq_left_of_lt
        (((MeromorphicAt.const _ _).mul hm).neg.sub (MeromorphicAt.const _ _))
      rw [h]
      exact lt_of_lt_of_le (by decide) hb
    rw [h] at this
    convert this using 2
    · ext; simp; ring
    · norm_num

/-- The derivative vanishes where opposite parameters are equivalent. -/
lemma halfZero (L : PeriodPair) {z : ℂ} (h : z + z ∈ L.lattice) : ℘'[L] z = 0 := by
  have hp := L.derivWeierstrassP_add_coe (-z) ⟨_, h⟩
  change ℘'[L] (-z + (z + z)) = _ at hp
  rw [neg_add_cancel_left, L.derivWeierstrassP_neg] at hp
  exact CharZero.eq_neg_self_iff.mp hp

/-- As `℘` is even and of order two, `℘ z = ℘ v` only for `z` equivalent to `v` or `-v`. If `v`
and `-v` are not equivalent they are the two zeros of `℘ - ℘ v`, and otherwise `v` counts twice. -/
lemma sameP (L : PeriodPair) {z v : ℂ} (hz : z ∉ L.lattice) (hv : v ∉ L.lattice)
    (h : ℘[L] z = ℘[L] v) : z - v ∈ L.lattice ∨ z + v ∈ L.lattice := by
  have hP := poleP L (℘[L] v)
  have hn : -v ∉ L.lattice := by simpa using hv
  by_cases hd : v + v ∈ L.lattice
  · refine .inl (hP.one hv hz (sub_self _) ?_ (sub_eq_zero.2 h))
    rw [deriv_sub_const, L.deriv_weierstrassP, halfZero L hd]
  · have := hP.two hv hn hz (by simpa using hd) (sub_self _) (by simp) (sub_eq_zero.2 h)
    simpa using this

/-- Near every point the other points are outside the lattice. -/
lemma awayFrom (L : PeriodPair) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z)] with w hw hw' hl
  exact hw' ⟨hl, hw⟩

lemma stayOut (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) : ∀ᶠ w in 𝓝 z, w ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds hz

end Arche.Lessons.Elliptic.Shared
