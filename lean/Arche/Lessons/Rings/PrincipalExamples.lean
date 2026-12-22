import Arche.Lessons.Foundations.Subgroups
import Arche.Lessons.Foundations.SubgroupLattice
import Arche.Lessons.Rings.Euclid

/-! Principal ideals in the integers, polynomials, series and residue rings.
For nonunital examples we specify the ideals as additive subgroups with absorption. -/
namespace Arche.PrincipalExamples

open Arche.Lessons.Foundations.Subgroups Arche.Lessons.Rings.Euclid

theorem integers (I : Ideal ℤ) :
    (I = ⊥ → I = Ideal.span {0}) ∧
    (I ≠ ⊥ → ∃ d : ℤ, 0 < d ∧ d ∈ I ∧ (∀ x ∈ I, 0 < x → d ≤ x) ∧ I = Ideal.span {d}) := by
  refine ⟨fun h => by simp [h], fun hi => ?_⟩
  obtain ⟨n,h⟩ := integerSubgroupByDivision I.toAddSubgroup
  change ∀ x : ℤ, x ∈ I ↔ (n : ℤ) ∣ x at h
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hn : (n : ℤ) ≠ 0 := by
    intro hz
    exact hx0 (zero_dvd_iff.mp (hz ▸ (h x).mp hx))
  refine ⟨n,by omega,(h _).mpr dvd_rfl,fun y hy hp => Int.le_of_dvd hp ((h y).mp hy),?_⟩
  ext x
  rw [h,Ideal.mem_span_singleton]

variable {K : Type*} [Field K]
section Polynomials
open Polynomial

def deg (a : Nonzero K[X]) := a.val.natDegree

theorem polynomialNorm (K : Type*) [Field K] : IsPair (deg (K := K)) := by
  constructor
  · intro a b
    change a.val.natDegree ≤ (a.val * b.val).natDegree
    rw [natDegree_mul a.2 b.2]
    omega
  · intro a b
    induction b using (measure fun p : K[X] => p.natDegree).wf.induction with
    | h b ih =>
      by_cases hb : b = 0
      · exact ⟨0,b,by simp,Or.inl hb⟩
      by_cases hd : b.natDegree < a.val.natDegree
      · exact ⟨0,b,by simp,Or.inr ⟨hb,hd⟩⟩
      let c := b.leadingCoeff / a.val.leadingCoeff
      have ha := leadingCoeff_ne_zero.mpr a.2
      have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hb) ha
      let m := C c * X^(b.natDegree-a.val.natDegree)
      have hm : m ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
      have he : b.degree = (m*a.val).degree := by
        rw [degree_eq_natDegree hb,degree_eq_natDegree (mul_ne_zero hm a.2),
          natDegree_mul hm a.2, show m.natDegree = _ from natDegree_C_mul_X_pow _ c hc,
          Nat.sub_add_cancel (le_of_not_gt hd)]
      have hl : b.leadingCoeff = (m*a.val).leadingCoeff := by
        rw [leadingCoeff_mul,show m.leadingCoeff = c by
          simp only [m,leadingCoeff_mul_X_pow,leadingCoeff_C]]
        exact (div_mul_cancel₀ _ ha).symm
      have small := degree_sub_lt_left he hb hl
      by_cases hz : b-m*a.val = 0
      · exact ⟨m,0,by rw [add_zero,sub_eq_zero.mp hz],Or.inl rfl⟩
      obtain ⟨q,r,eq,hr⟩ := ih (b-m*a.val) (natDegree_lt_natDegree hz small)
      exact ⟨m+q,r,by rw [add_mul,add_assoc,← eq,add_sub_cancel],hr⟩

theorem polynomial (I : Ideal K[X]) :
    (I = ⊥ → I = Ideal.span {0}) ∧
    (I ≠ ⊥ → ∃ f : K[X], f.Monic ∧ I = Ideal.span {f} ∧
      (∀ g ∈ I, g ≠ 0 → f.natDegree ≤ g.natDegree) ∧
      ∀ g : K[X], g.Monic → I = Ideal.span {g} → g = f) := by
  have hp := (generator K[X]).1 _ (polynomialNorm K) I
  refine ⟨fun h => (hp.2 h).2.1,fun hi => ?_⟩
  obtain ⟨⟨a,ha⟩,gen⟩ := hp.1 hi
  let f := a.val * C a.val.leadingCoeff⁻¹
  have mon : f.Monic := monic_mul_leadingCoeff_inv a.2
  have hd : f.natDegree = a.val.natDegree :=
    natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr a.2))) _
  have fm : f ∈ I := I.mul_mem_right _ ha.1
  have low : ∀ g ∈ I, g ≠ 0 → f.natDegree ≤ g.natDegree := by
    intro g hg hg0
    rw [hd]
    exact ha.2 ⟨g,hg0⟩ hg
  have eq := (gen ⟨f,mon.ne_zero⟩ ⟨fm,fun g hg => low g.val hg g.2⟩).2
  refine ⟨f,mon,eq,low,fun g mg eg => ?_⟩
  have gd : g ∣ f := Ideal.mem_span_singleton.mp (eg ▸ fm)
  have gm : g ∈ I := by rw [eg]; exact Ideal.subset_span (by simp)
  obtain ⟨q,hq⟩ := gd
  have hn : q ≠ 0 := by
    intro hz
    exact mon.ne_zero (by rw [hq,hz,mul_zero])
  have le := low g gm mg.ne_zero
  rw [hq,natDegree_mul mg.ne_zero hn] at le
  have hc : q.natDegree = 0 := by omega
  have hl := mon
  change f.leadingCoeff = 1 at hl
  rw [hq,leadingCoeff_mul,mg.leadingCoeff,one_mul] at hl
  have h1 : q = 1 := by
    rw [leadingCoeff,hc] at hl
    rw [eq_C_of_natDegree_eq_zero hc,hl,map_one]
  rw [hq,h1,mul_one]

theorem intPolynomial :
    let I := Ideal.span ({X,C (2 : ℤ)} : Set ℤ[X])
    (∀ p, p ∈ I ↔ ∃ a b : ℤ[X], a * X + b * C 2 = p) ∧
    (X : ℤ[X])^2 ∈ I ∧
    (¬∃ a b : ℤ, C a * X + C (2*b) = (X : ℤ[X])^2) ∧
    ¬∃ g, I = Ideal.span {g} := by
  intro I
  have x : X ∈ I := Ideal.subset_span (by simp)
  have two : C (2 : ℤ) ∈ I := Ideal.subset_span (by simp)
  refine ⟨fun _ => Ideal.mem_span_pair,by rw [sq]; exact I.mul_mem_left X x,?_,?_⟩
  · rintro ⟨a,b,h⟩
    have e := congrArg (fun p : ℤ[X] => p.coeff 2) h
    simp only [coeff_add,coeff_mul_X,coeff_C,coeff_X_pow] at e; norm_num at e
  · rintro ⟨g,hg⟩
    have d : g ∣ C (2 : ℤ) := Ideal.mem_span_singleton.mp (hg ▸ two)
    have deg0 : g.natDegree = 0 := by
      simpa using natDegree_le_of_dvd d (by simp)
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp (show g ∈ I by rw [hg]; exact Ideal.subset_span (by simp))
    have even := congrArg (fun p : ℤ[X] => p.coeff 0) e
    simp at even
    obtain ⟨q,hq⟩ := (show g ∣ X from Ideal.mem_span_singleton.mp (hg ▸ x))
    rw [eq_C_of_natDegree_eq_zero deg0] at hq
    have t := congrArg (fun p : ℤ[X] => p.coeff 1) hq
    simp at t
    have bad : (2 : ℤ) ∣ 1 := ⟨b.coeff 0 * q.coeff 1,by rw [t,← even]; ring⟩
    norm_num at bad

theorem twoVariables (K : Type*) [Field K] :
    let I := Ideal.span ({C (X : K[X]), X} : Set K[X][X])
    (∀ z, z ∈ I ↔ (z.coeff 0).coeff 0 = 0) ∧ ¬∃ g, I = Ideal.span {g} := by
  intro I
  have mem (z : K[X][X]) : z ∈ I ↔ (z.coeff 0).coeff 0 = 0 := by
    rw [show I = Ideal.span {C (X : K[X]),X} from rfl,Ideal.mem_span_pair]
    constructor
    · rintro ⟨a,b,rfl⟩
      simp
    · intro hz
      obtain ⟨a,ha⟩ := X_dvd_iff.mpr hz
      obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show (z - C (z.coeff 0)).coeff 0 = 0 by simp)
      refine ⟨C a,b,?_⟩
      rw [mul_comm (C a), ← map_mul, ← ha, mul_comm b, ← hb]
      abel
  refine ⟨mem,?_⟩
  rintro ⟨g,hg⟩
  have d : g ∣ C (X : K[X]) :=
    Ideal.mem_span_singleton.mp (hg ▸ (show C (X : K[X]) ∈ I from Ideal.subset_span (by simp)))
  have deg0 : g.natDegree = 0 := by simpa using natDegree_le_of_dvd d (by simp)
  have c := (mem g).mp (by rw [hg]; exact Ideal.subset_span (by simp))
  obtain ⟨q,hq⟩ := (show g ∣ X from Ideal.mem_span_singleton.mp
    (hg ▸ (show X ∈ I from Ideal.subset_span (by simp))))
  rw [eq_C_of_natDegree_eq_zero deg0] at hq
  have t := congrArg (fun p : K[X][X] => (p.coeff 1).coeff 0) hq
  simp [coeff_C_mul,c] at t
end Polynomials

section Series
open PowerSeries

theorem seriesIdeal (I : Ideal (PowerSeries K)) :
    (I = ⊥ → I = Ideal.span {0}) ∧
    (I ≠ ⊥ → ∃ k : ℕ, (∃ f ∈ I, f.order = (k : ℕ∞)) ∧
      (∀ f ∈ I, (k : ℕ∞) ≤ f.order) ∧ I = Ideal.span {X ^ k} ∧ (I ≠ ⊤ → 0 < k)) := by
  classical
  refine ⟨fun h => by simp [h],fun h => ?_⟩
  let P (n : ℕ) := ∃ f ∈ I, f.order = (n : ℕ∞)
  obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have fin (f : PowerSeries K) (hf : f ≠ 0) : (f.order.toNat : ℕ∞) = f.order :=
    ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hf)
  have some : ∃ n, P n := ⟨_,u,hu,(fin u hu0).symm⟩
  let k := Nat.find some
  obtain ⟨f,hf,eq⟩ := Nat.find_spec some
  change f.order = (k : ℕ∞) at eq
  have fn : f ≠ 0 := by intro e; simp [e] at eq
  have low (g : PowerSeries K) (hg : g ∈ I) : (k : ℕ∞) ≤ g.order := by
    by_cases hn : g = 0
    · simp [hn]
    rw [← fin g hn]
    exact_mod_cast (show k ≤ g.order.toNat from Nat.find_min' some ⟨g,hg,(fin g hn).symm⟩)
  have unit : IsUnit f.divXPowOrder :=
    isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (constantCoeff_divXPowOrder_eq_zero_iff.not.mpr fn))
  have fact : X ^ k * f.divXPowOrder = f := by
    simpa [eq] using X_pow_order_mul_divXPowOrder (f := f)
  have x : X ^ k ∈ I := by
    obtain ⟨v,hv⟩ := unit.exists_right_inv
    have e : f*v = X^k := by rw [← fact,mul_assoc,hv,mul_one]
    rw [← e]
    exact I.mul_mem_right _ hf
  have gen : I = Ideal.span {X ^ k} := by
    refine le_antisymm (fun g hg => Ideal.mem_span_singleton.mpr (X_pow_dvd_iff.mpr ?_))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr x))
    intro m hm
    exact coeff_of_lt_order m (lt_of_lt_of_le (by exact_mod_cast hm) (low g hg))
  refine ⟨k,⟨f,hf,eq⟩,low,gen,fun ne => Nat.pos_of_ne_zero ?_⟩
  intro z
  exact ne (by simpa [z] using gen)
theorem series (I : Ideal (PowerSeries K)) :
    (∀ f g : PowerSeries K, f ≠ 0 → g ≠ 0 → f*g ≠ 0) ∧
    (I = ⊥ → I = Ideal.span {0}) ∧
    (I ≠ ⊥ → ∃ k : ℕ, (∃ f ∈ I, f.order = (k : ℕ∞)) ∧
      (∀ f ∈ I, (k : ℕ∞) ≤ f.order) ∧ I = Ideal.span {X ^ k} ∧ (I ≠ ⊤ → 0 < k)) := by
  refine ⟨?_,seriesIdeal I⟩
  intro f g hf hg
  rw [← order_finite_iff_ne_zero,order_mul,
    ← ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hf),
    ← ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hg),← Nat.cast_add]
  simp
end Series

theorem residue {n : ℕ} [NeZero n] (I : Ideal (ZMod n)) :
    (I = ⊥ → I = Ideal.span {0}) ∧
    (I ≠ ⊥ → ∃ d : ℕ, 0 < d ∧ d < n ∧ (d : ZMod n) ∈ I ∧
      (∀ a : ℕ, 0 < a → (a : ZMod n) ∈ I → d ≤ a) ∧ I = Ideal.span {(d : ZMod n)}) := by
  classical
  refine ⟨fun h => by simp [h],fun h => ?_⟩
  let P (a : ℕ) := 0 < a ∧ (a : ZMod n) ∈ I
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have pos : 0 < x.val := by
    apply Nat.pos_of_ne_zero
    intro he
    exact hx0 (by rw [← ZMod.natCast_zmod_val x,he,Nat.cast_zero])
  have wit : P x.val := ⟨pos,by simpa using hx⟩
  have ex : ∃ a, P a := ⟨_,wit⟩
  let d := Nat.find ex
  obtain ⟨hd,hm⟩ := Nat.find_spec ex
  change 0 < d at hd
  change (d : ZMod n) ∈ I at hm
  refine ⟨d,hd,lt_of_le_of_lt (Nat.find_min' ex wit) (ZMod.val_lt x),hm,
    fun _ ha hi => Nat.find_min' ex ⟨ha,hi⟩,le_antisymm ?_
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))⟩
  intro y hy
  let r := y.val % d
  have eq : (r : ZMod n) + (d : ZMod n) * ↑(y.val / d) = y := by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  have hr : (r : ZMod n) ∈ I := by
    rw [eq_sub_of_add_eq eq]
    exact I.sub_mem hy (I.mul_mem_right _ hm)
  have hz : r = 0 := by
    by_contra hn
    exact (Nat.mod_lt y.val hd).not_ge (Nat.find_min' ex ⟨Nat.pos_of_ne_zero hn,hr⟩)
  rw [hz,Nat.cast_zero,zero_add] at eq
  exact Ideal.mem_span_singleton.mpr ⟨_,eq.symm⟩

theorem residuePID {n : ℕ} [NeZero n] :
    (IsDomain (ZMod n) ∧ ∀ I : Ideal (ZMod n), ∃ x, I = Ideal.span {x}) ↔ n.Prime := by
  constructor
  · rintro ⟨hd,_⟩
    have hn : n ≠ 0 := NeZero.ne _
    have one : n ≠ 1 := by
      intro e
      have h := (ZMod.natCast_eq_zero_iff 1 n).mpr (by rw [e])
      simp at h
    by_contra np
    obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp np
    have prod : 0 < a*b := by omega
    have hz : (a : ZMod n) * b = 0 := by rw [← Nat.cast_mul,e,ZMod.natCast_self]
    rcases mul_eq_zero.mp hz with za|zb
    · exact ha.not_ge (Nat.le_of_dvd (Nat.pos_of_mul_pos_right prod)
        ((ZMod.natCast_eq_zero_iff a n).mp za))
    · exact hb.not_ge (Nat.le_of_dvd (Nat.pos_of_mul_pos_left prod)
        ((ZMod.natCast_eq_zero_iff b n).mp zb))
  · intro hp
    have hn : Nontrivial (ZMod n) := by
      refine ⟨0,1,fun h => ?_⟩
      have he : ((1 : ℕ) : ZMod n) = 0 := by simpa using h.symm
      exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 n).mp he)
    have nz : NoZeroDivisors (ZMod n) := by
      constructor
      intro x y he
      have prod : ((x.val*y.val : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,he]
      rcases hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ n).mp prod) with hx|hy
      · left
        simpa using (ZMod.natCast_eq_zero_iff _ n).mpr hx
      · right
        simpa using (ZMod.natCast_eq_zero_iff _ n).mpr hy
    refine ⟨(isDomain_iff_noZeroDivisors_and_nontrivial (ZMod n)).mpr ⟨nz,hn⟩,fun I => ?_⟩
    by_cases h : I = ⊥
    · exact ⟨0,(residue I).1 h⟩
    obtain ⟨d,_,_,_,_,e⟩ := (residue I).2 h
    exact ⟨d,e⟩

def line (m : ℕ) : AddSubgroup ℤ := AddSubgroup.zmultiples (2 * (m : ℤ))
def evenIdeal (H : AddSubgroup ℤ) := H ≤ line 1 ∧ ∀ x ∈ line 1, ∀ y ∈ H, x*y ∈ H

lemma line_mem {m : ℕ} {x : ℤ} : x ∈ line m ↔ 2 * (m : ℤ) ∣ x := by
  rw [line,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  exact ⟨fun ⟨k,h⟩ => ⟨k,h.symm.trans (mul_comm _ _)⟩,fun ⟨k,h⟩ => ⟨k,(mul_comm _ _).trans h.symm⟩⟩

lemma le_line {m n : ℕ} : line m ≤ line n ↔ n ∣ m := by
  constructor
  · intro h
    have d := line_mem.mp (h (line_mem.mpr (dvd_refl _)))
    have e : (n : ℤ) ∣ m := (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp d
    exact_mod_cast e
  · intro d x hx
    exact line_mem.mpr (dvd_trans (mul_dvd_mul_left 2 (show (n : ℤ) ∣ m by exact_mod_cast d))
      (line_mem.mp hx))

lemma line_ideal (m : ℕ) : evenIdeal (line m) :=
  ⟨le_line.mpr (one_dvd _),fun _ _ _ hy => line_mem.mpr (dvd_mul_of_dvd_right (line_mem.mp hy) _)⟩

theorem evenClass (H : AddSubgroup ℤ) :
    (evenIdeal H ↔ ∃ m : ℕ, H = line m) ∧
    (∀ m : ℕ, 2 * (m : ℤ) ∈ line m ∧
      ∀ J : AddSubgroup ℤ, evenIdeal J → 2 * (m : ℤ) ∈ J → line m ≤ J) ∧
    line 0 = ⊥ := by
  refine ⟨⟨fun hh => ?_,?_⟩,?_,?_⟩
  · obtain ⟨n,h⟩ := integerSubgroupByDivision H
    have div : 2 ∣ n := by
      have := line_mem.mp (hh.1 ((h n).mpr dvd_rfl))
      simp only [Nat.cast_one,mul_one] at this
      exact_mod_cast this
    obtain ⟨m,rfl⟩ := div
    exact ⟨m,by ext x; rw [h,line_mem]; simp⟩
  · rintro ⟨m,rfl⟩
    exact line_ideal m
  · intro m
    refine ⟨line_mem.mpr dvd_rfl,?_⟩
    intro J _ h x hx
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact J.zsmul_mem h k
  · ext x
    simp [line_mem]

def maximalEven (H : AddSubgroup ℤ) :=
  evenIdeal H ∧ H ≠ line 1 ∧
    ∀ J : AddSubgroup ℤ, evenIdeal J → H ≤ J → J ≠ line 1 → J = H

theorem maximal :
    (∀ H : AddSubgroup ℤ, evenIdeal H → H ≠ line 1 →
      ∃ p : ℕ, p.Prime ∧ H ≤ line p ∧ maximalEven (line p)) ∧
    (∀ m, maximalEven (line m) ↔ m.Prime) ∧ maximalEven (line 2) := by
  have inj {m n : ℕ} (e : line m = line n) : m = n :=
    Nat.dvd_antisymm (le_line.mp e.ge) (le_line.mp e.le)
  have mp (p : ℕ) (hp : p.Prime) : maximalEven (line p) := by
    refine ⟨line_ideal _,fun e => hp.ne_one (inj e),?_⟩
    intro J hj h ne
    obtain ⟨m,rfl⟩ := (evenClass J).1.mp hj
    rcases (Nat.dvd_prime hp).mp (le_line.mp h) with e|e
    · exact (ne (by rw [e])).elim
    · rw [e]
  have ex (H : AddSubgroup ℤ) (hh : evenIdeal H) (ne : H ≠ line 1) :
      ∃ p : ℕ, p.Prime ∧ H ≤ line p ∧ maximalEven (line p) := by
    obtain ⟨m,rfl⟩ := (evenClass H).1.mp hh
    by_cases z : m = 0
    · exact ⟨2,Nat.prime_two,le_line.mpr (by simp [z]),mp 2 Nat.prime_two⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from fun e => ne (by rw [e]))
    exact ⟨p,hp,le_line.mpr d,mp p hp⟩
  refine ⟨ex,fun m => ⟨?_,mp m⟩,mp 2 Nat.prime_two⟩
  intro hm
  obtain ⟨p,hp,h,hm'⟩ := ex _ hm.1 hm.2.1
  exact inj (hm.2.2 _ hm'.1 h hm'.2.1) ▸ hp

theorem evenProducts :
    (∀ x ∈ line 1, x * 2 ∈ line 2) ∧ (∀ y ∈ line 2, ∃ x ∈ line 1, y = x * 2) ∧
    (2 : ℤ) ∉ line 2 ∧ ¬∃ e ∈ line 1, ∀ x ∈ line 1, e * x = x := by
  refine ⟨?_,?_,by norm_num [line_mem],?_⟩
  · intro x hx
    obtain ⟨k,rfl⟩ := line_mem.mp hx
    exact line_mem.mpr ⟨k,by push_cast; ring⟩
  · intro y hy
    obtain ⟨k,rfl⟩ := line_mem.mp hy
    exact ⟨2*k,line_mem.mpr (by simp),by push_cast; ring⟩
  · rintro ⟨e,he,h⟩
    have := h 2 (by simp [line_mem])
    simp [line_mem] at he
    omega

def zeroProduct (_ _ : ℚ) : ℚ := 0

def ZeroAbsorbs (H : AddSubgroup ℚ) := ∀ x : ℚ, ∀ y ∈ H, zeroProduct x y ∈ H

theorem zeroRingLaws :
    (∀ x y z, zeroProduct (zeroProduct x y) z = zeroProduct x (zeroProduct y z)) ∧
    (∀ x y, zeroProduct x y = zeroProduct y x) ∧
    (∀ x y z, zeroProduct x (y + z) = zeroProduct x y + zeroProduct x z) ∧
    (∀ x y z, zeroProduct (x + y) z = zeroProduct x z + zeroProduct y z) ∧
    (¬∃ x, ∀ y, zeroProduct x y = y) ∧ (⊥ : AddSubgroup ℚ) ≠ ⊤ := by
  refine ⟨fun _ _ _ => rfl,fun _ _ => rfl,by simp [zeroProduct],by simp [zeroProduct],?_,bot_ne_top⟩
  rintro ⟨x,h⟩
  exact zero_ne_one (h 1)

theorem rational :
    (∀ H : AddSubgroup ℚ, ZeroAbsorbs H) ∧
    ¬∃ M : AddSubgroup ℚ, ZeroAbsorbs M ∧ M ≠ ⊤ ∧
      ∀ J : AddSubgroup ℚ, ZeroAbsorbs J → M < J → J = ⊤ := by
  have all (H : AddSubgroup ℚ) : ZeroAbsorbs H := fun _ _ _ => H.zero_mem
  refine ⟨all,?_⟩
  rintro ⟨M,_,ne,h⟩
  obtain ⟨x,_,hx⟩ := Set.not_subset.mp (show ¬(⊤ : AddSubgroup ℚ) ≤ M from top_le_iff.not.mpr ne)
  exact Arche.Lessons.Foundations.SubgroupLattice.rationalMaximalImpossibleA M x hx
    (fun J hj => h J (all J) hj)

end Arche.PrincipalExamples
