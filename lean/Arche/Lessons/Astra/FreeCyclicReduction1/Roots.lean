import Arche.Lessons.GroupProofs.FreeCentralisers1.Shared
import Arche.Lessons.GroupProofs.FreeWords2.Rotations
import Mathlib.Data.Nat.Find


namespace Arche.Lessons.Astra.FreeCyclicReduction1.Roots

open FreeGroup Arche.Lessons.GroupProofs
open FreeCentralisers1.Shared FreeCentralisers1.Torsion FreeWords1.PeelConjugator
open FreeWords2
variable {X : Type*}
abbrev W (X : Type*) := List (X × Bool)

def Primitive (z : W X) := ∀ t : W X, ∀ m : ℕ, 2 ≤ m → z ≠ Rotations.pow t m

lemma period {c : W X} (hc : c ≠ []) :
    ∃ (z : W X) (m : ℕ), 1 ≤ m ∧ Primitive z ∧ c = Rotations.pow z m ∧
      ∀ (t : W X) (n : ℕ), 1 ≤ n → c = Rotations.pow t n →
        ∃ i : ℕ, 1 ≤ i ∧ i*n = m ∧ t = Rotations.pow z i := by
  obtain ⟨_,_,_,_,hd,dvd,_,he,_,roots,_,prim⟩ :=
    ((Rotations.periods_of_a_word _).1 c hc).2
  exact ⟨_,_,Nat.div_pos (Nat.le_of_dvd (List.length_pos_iff.mpr hc) dvd) hd,
    prim,he,fun t n hn h => (roots t n hn).mp h⟩

variable [DecidableEq X] {g r : FreeGroup X} {k : ℕ}

lemma bound (hg : g ≠ 1) (hk : 1 ≤ k) (h : g = r^k) : k ≤ g.norm := by
  obtain ⟨u,hu⟩ := decomposition r
  have hr : r ≠ 1 := fun e => hg (by rw [h,e,one_pow])
  have b := ((power_words r u _ (cyclicReduction_cyclic r) hu hr).2 k (by omega)).2.2.2.2.2.1
  simpa [h] using b

lemma maximal (hg : g ≠ 1) : ∃ r k, IsRoot g r k := by
  classical
  let P (n : ℕ) := 1 ≤ n ∧ ∃ x : FreeGroup X, g = x^n
  let K := Nat.findGreatest P g.norm
  have pk : P K := Nat.findGreatest_spec (bound hg (k := 1) le_rfl (pow_one g).symm)
    (show P 1 from ⟨le_rfl,g,(pow_one g).symm⟩)
  obtain ⟨hk,r,hr⟩ := pk
  refine ⟨r,K,hk,hr,?_⟩
  rintro ⟨s,j,hj,e⟩
  have gt : K < j*K := by have := Nat.mul_le_mul_right K hj; omega
  have eq : g = s^(j*K) := by rw [pow_mul,← e,← hr]
  exact Nat.findGreatest_is_greatest gt (bound hg (by omega) eq) ⟨by omega,s,eq⟩

lemma readRoot {u c : W X} (hc : IsCyclicallyReduced c)
    (hu : g.toWord = u ++ c ++ invRev u) (hr : IsRoot g r k) :
    ∃ t : W X, c = Rotations.pow t k ∧ r = FreeGroup.mk u * FreeGroup.mk t * (FreeGroup.mk u)⁻¹ ∧
      Primitive t := by
  obtain ⟨v,hv⟩ := decomposition r
  have hw := toWord_pow_nat hv (cyclicReduction_cyclic r) hr.ne_zero
  rw [← hr.eq] at hw
  have eq : (u,c) = (v,Rotations.pow (cyclicReduction r) k) :=
    (decomposition_unique g).unique ⟨hc,hu⟩ ⟨(cyclicReduction_cyclic r).flatten_replicate k,hw⟩
  obtain ⟨rfl,e⟩ := Prod.mk.inj eq
  have rep : r = FreeGroup.mk u * FreeGroup.mk (cyclicReduction r) * (FreeGroup.mk u)⁻¹ := by
    rw [inv_mk,mul_mk,mul_mk,← hv,mk_toWord]
  refine ⟨_,e,rep,?_⟩
  intro t i hi ht
  refine hr.prim ⟨FreeGroup.mk u * FreeGroup.mk t * (FreeGroup.mk u)⁻¹,i,hi,?_⟩
  rw [conj_pow,pow_mk]
  exact rep.trans (by rw [ht]; rfl)

omit [DecidableEq X] in
lemma wordUnique {c z t : W X} {m n : ℕ} (hc : c ≠ []) (hz : Primitive z) (ht : Primitive t)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (he : c = Rotations.pow z m) (hf : c = Rotations.pow t n) :
    z = t ∧ m = n := by
  obtain ⟨p,l,_,_,_,hp⟩ := period hc
  obtain ⟨i,hi,ei,fi⟩ := hp z m hm he
  obtain ⟨j,hj,ej,fj⟩ := hp t n hn hf
  have : i = 1 := by by_contra h; exact hz p i (by omega) fi
  subst i
  have : j = 1 := by by_contra h; exact ht p j (by omega) fj
  subst j
  exact ⟨fi.trans fj.symm, by omega⟩

lemma identify (hg : g ≠ 1) {u c z : W X} {m : ℕ} (hc : IsCyclicallyReduced c)
    (hu : g.toWord = u ++ c ++ invRev u) (hz : Primitive z) (hm : 1 ≤ m)
    (he : c = Rotations.pow z m) (hr : IsRoot g r k) :
    r = FreeGroup.mk u * FreeGroup.mk z * (FreeGroup.mk u)⁻¹ ∧ k = m := by
  obtain ⟨t,et,er,ht⟩ := readRoot hc hu hr
  obtain ⟨rfl,rfl⟩ := wordUnique (power_words g u c hc hu hg).1 ht hz hr.pos hm et he
  exact ⟨er,rfl⟩

lemma unique (hg : g ≠ 1) {s : FreeGroup X} {j : ℕ} (hr : IsRoot g r k) (hs : IsRoot g s j) :
    r = s ∧ k = j := by
  obtain ⟨u,hu⟩ := decomposition g
  obtain ⟨z,he,er,hz⟩ := readRoot (cyclicReduction_cyclic g) hu hs
  obtain ⟨e,h⟩ := identify hg (cyclicReduction_cyclic g) hu hz hs.pos he hr
  exact ⟨e.trans er.symm,h⟩

lemma nth (hg : g ≠ 1) (hr : IsRoot g r k) (n : ℕ) (hn : 1 ≤ n) (h : FreeGroup X) :
    g = h^n ↔ n ∣ k ∧ h = r^(k/n) := by
  constructor
  · intro e
    obtain ⟨s,j,hs⟩ := maximal (g := h) (fun f => hg (by rw [e,f,one_pow]))
    have h' : IsRoot g s (j*n) := ⟨Nat.mul_pos hs.pos hn,by rw [pow_mul,← hs.eq,← e],hs.prim⟩
    obtain ⟨rfl,rfl⟩ := unique hg h' hr
    exact ⟨dvd_mul_left _ _,by rw [Nat.mul_div_cancel _ hn,← hs.eq]⟩
  · rintro ⟨hd,rfl⟩
    rw [← pow_mul,Nat.div_mul_cancel hd,← hr.eq]

lemma test (hg : g ≠ 1) : IsProperPower g ↔
    ∃ (t : W X) (m : ℕ), 2 ≤ m ∧ cyclicReduction g = Rotations.pow t m := by
  obtain ⟨u,hu⟩ := decomposition g
  constructor
  · rintro ⟨h,n,hn,e⟩
    obtain ⟨r,k,hr⟩ := maximal hg
    obtain ⟨t,he,_,_⟩ := readRoot (cyclicReduction_cyclic g) hu hr
    have d := ((nth hg hr n (by omega) h).mp e).1
    exact ⟨t,k,hn.trans (Nat.le_of_dvd hr.pos d),he⟩
  · rintro ⟨t,m,hm,e⟩
    refine ⟨FreeGroup.mk u * FreeGroup.mk t * (FreeGroup.mk u)⁻¹,m,hm,?_⟩
    rw [conj_pow,pow_mk,inv_mk,mul_mk,mul_mk]
    rw [e,Rotations.pow] at hu
    rw [← hu,mk_toWord]

lemma cancelNat (n : ℕ) (hn : 1 ≤ n) (v w : FreeGroup X) (e : v^n = w^n) : v = w := by
  by_cases h : v^n = 1
  · have key : ∀ a : FreeGroup X, a^n = 1 → a = 1 := by
      intro a ha
      by_contra ne
      obtain ⟨u,hu⟩ := decomposition a
      have hne := ((power_words a u _ (cyclicReduction_cyclic a) hu ne).2 n (by omega)).2.2.2.2.2.2
      exact hne (by simpa using ha)
    exact (key v h).trans (key w (e.symm.trans h)).symm
  obtain ⟨r,k,hr⟩ := maximal h
  exact ((nth h hr n hn v).mp rfl).2.trans ((nth h hr n hn w).mp e).2.symm

include X in
theorem certificate :
    (∀ g : FreeGroup X, g ≠ 1 →
      (∃! p : FreeGroup X × ℕ, IsRoot g p.1 p.2) ∧
      (∀ u c : W X, IsCyclicallyReduced c → g.toWord = u ++ c ++ invRev u →
        (∃ z : W X, ∃ m : ℕ, 1 ≤ m ∧ Primitive z ∧ c = Rotations.pow z m) ∧
        ∀ z : W X, ∀ m : ℕ, 1 ≤ m → Primitive z → c = Rotations.pow z m →
          IsRoot g (FreeGroup.mk u * FreeGroup.mk z * (FreeGroup.mk u)⁻¹) m) ∧
      (IsProperPower g ↔ ∃ (t : W X) (m : ℕ), 2 ≤ m ∧ cyclicReduction g = Rotations.pow t m) ∧
      ∀ r k, IsRoot g r k → ∀ n : ℕ, 1 ≤ n →
        ((∃ h : FreeGroup X, g = h^n) ↔ n ∣ k) ∧
        ∀ h : FreeGroup X, g = h^n ↔ n ∣ k ∧ h = r^(k/n)) ∧
    ∀ v w : FreeGroup X, ∀ n : ℤ, n ≠ 0 → v^n = w^n → v = w := by
  constructor
  · intro g hg
    obtain ⟨r,k,hr⟩ := maximal hg
    refine ⟨⟨(r,k),hr,?_⟩,?_,test hg,?_⟩
    · rintro ⟨s,j⟩ hs
      exact Prod.ext (unique hg hs hr).1 (unique hg hs hr).2
    · intro u c hc hu
      obtain ⟨z,m,hm,hz,he,_⟩ := period (power_words g u c hc hu hg).1
      refine ⟨⟨z,m,hm,hz,he⟩,?_⟩
      intro t n hn ht h
      obtain ⟨er,ek⟩ := identify hg hc hu ht hn h hr
      rw [← er,← ek]
      exact hr
    · intro s j hs n hn
      refine ⟨⟨?_,fun d => ⟨_,(nth hg hs n hn _).mpr ⟨d,rfl⟩⟩⟩,nth hg hs n hn⟩
      rintro ⟨h,hh⟩
      exact ((nth hg hs n hn h).mp hh).1
  · intro v w n hn e
    rcases le_or_gt 0 n with h|h
    · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact cancelNat m (by omega) v w (by simpa using e)
    · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs,by omega⟩
      exact cancelNat m (by omega) v w (by simpa using e)

end Arche.Lessons.Astra.FreeCyclicReduction1.Roots
