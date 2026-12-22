import Arche.Lessons.Rings.ReductionTests
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Int.Order.Units

open Polynomial IsLocalization
open scoped nonZeroDivisors
namespace Arche.KroneckerSearch
noncomputable section
abbrev liftQ (f : ℤ[X]) := f.map (algebraMap ℤ ℚ)
lemma degreeQ (f : ℤ[X]) : (liftQ f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) f

theorem small {f : ℤ[X]} (hn : 1 < f.natDegree) (hr : ¬ Irreducible (liftQ f)) :
    ∃ g : ℤ[X], g ∣ f ∧ 0 < g.natDegree ∧ g.natDegree ≤ f.natDegree / 2 := by
  have hd : 0 < (liftQ f).natDegree := by rw [degreeQ]; omega
  rw [irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hd)
    (not_isUnit_of_natDegree_pos _ hd)] at hr
  push Not at hr
  obtain ⟨q, _, hq, hdiv⟩ := hr
  rw [Finset.mem_Ioc, degreeQ] at hq
  let u := integerNormalization ℤ⁰ q
  obtain ⟨c,hc,(e : liftQ u = c • q)⟩ := integerNormalization_spec ℤ⁰ q
  have nz : algebraMap ℤ ℚ c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr (nonZeroDivisors.ne_zero hc)
  rw [← algebraMap_smul ℚ c q, ← C_mul'] at e
  have du : u.primPart.natDegree = q.natDegree := by
    rw [natDegree_primPart, ← degreeQ u, e, natDegree_C_mul nz]
  refine ⟨u.primPart, u.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) ?_,
    du.symm ▸ hq.1, du.symm ▸ hq.2⟩
  apply dvd_trans (Polynomial.map_dvd (algebraMap ℤ ℚ) (show u.primPart ∣ u from
    ⟨C u.content, by rw [mul_comm]; exact u.eq_C_content_mul_primPart⟩))
  change liftQ u ∣ liftQ f
  rw [e]
  exact ((mul_dvd_right_iff_isUnit (ne_zero_of_natDegree_gt hq.1)).mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr nz))).trans hdiv

variable (f : ℤ[X]) (d : ℕ)
abbrev Node (d : ℕ) := Fin (d+1)
def node (i : Node d) : ℚ := i.val
abbrev Choices := (i : Node d) → {z : ℤ // z ∣ f.eval (i.val : ℤ)}
def interpolate (v : Choices f d) : ℚ[X] :=
  Lagrange.interpolate Finset.univ (node d) (fun i => (v i).val)

theorem values {g : ℤ[X]} (hg : g ∣ f) (x : ℤ) : g.eval x ∣ f.eval x := by
  obtain ⟨h,rfl⟩ := hg
  rw [eval_mul]
  exact dvd_mul_right _ _

theorem reconstruct {g : ℤ[X]} (hg : g ∣ f) (hd : g.natDegree ≤ d) :
    ∃ v : Choices f d, liftQ g = interpolate f d v := by
  refine ⟨fun i => ⟨g.eval i.val, values f hg _⟩, ?_⟩
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro i _ j _ h
    exact Fin.ext (Nat.cast_injective (R := ℚ) h)
  · rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by rw [degreeQ]; exact_mod_cast Nat.lt_succ_of_le hd)
  · intro i _
    simp [node, liftQ, eval_map]

theorem finiteChoices (h : ∀ i : Node d, f.eval (i.val : ℤ) ≠ 0) :
    Finite (Choices f d) := by
  let : ∀ i : Node d, Fintype {z : ℤ // z ∣ f.eval (i.val : ℤ)} :=
    fun i => UniqueFactorizationMonoid.fintypeSubtypeDvd _ (h i)
  unfold Choices
  infer_instance

def candidates : Set ℚ[X] :=
  {p | p ∈ Set.range (interpolate f d) ∧ ∃ g : ℤ[X], liftQ g = p ∧
    0 < g.natDegree ∧ g.natDegree ≤ d ∧ g ∣ f}

theorem finiteSearch (h : ∀ i : Node d, f.eval (i.val : ℤ) ≠ 0) :
    (candidates f d).Finite := by
  let := finiteChoices f d h
  exact (Set.finite_range (interpolate f d)).subset fun _ hx => hx.1

theorem descend (hn : 1 < f.natDegree) {g : ℤ[X]} (hd : g ∣ f)
    (hp : 0 < g.natDegree) (hb : g.natDegree ≤ f.natDegree / 2) :
    ∃ k : ℤ[X], f = g*k ∧ 0 < k.natDegree ∧
      k.natDegree < f.natDegree ∧ g.natDegree < f.natDegree := by
  obtain ⟨k,hk⟩ := hd
  have nz : g*k ≠ 0 := hk ▸ ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  have he := natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
  rw [← hk] at he
  exact ⟨k,hk,by omega,by omega,by omega⟩

theorem rootStep (hn : 1 < f.natDegree) (x : ℤ) (hx : f.eval x = 0) :
    ∃ k : ℤ[X], f = (X-C x)*k ∧ 0 < k.natDegree ∧
      k.natDegree < f.natDegree ∧ (X-C x).natDegree < f.natDegree := by
  apply descend f hn (dvd_iff_isRoot.mpr hx)
  · rw [natDegree_X_sub_C]; decide
  · rw [natDegree_X_sub_C]; omega

theorem search (hn : 1 < f.natDegree) :
    ¬ Irreducible (liftQ f) ↔ (candidates f (f.natDegree / 2)).Nonempty := by
  constructor
  · intro hr
    obtain ⟨g,hg,hp,hb⟩ := small hn hr
    obtain ⟨v,hv⟩ := reconstruct f _ hg hb
    exact ⟨_,⟨v,hv.symm⟩,g,rfl,hp,hb,hg⟩
  · rintro ⟨_,_,g,rfl,hp,hb,hg⟩ hr
    obtain ⟨k,hk,hkp,_⟩ := descend f hn hg hp hb
    have e : liftQ f = liftQ g * liftQ k := by simp only [liftQ, hk, Polynomial.map_mul]
    rcases hr.isUnit_or_isUnit e with hu | hu
    · exact not_isUnit_of_natDegree_pos (liftQ g) (by rwa [degreeQ]) hu
    · exact not_isUnit_of_natDegree_pos (liftQ k) (by rwa [degreeQ]) hu

theorem method (hn : 1 < f.natDegree) :
    (∃ i : Node (f.natDegree / 2), ∃ k : ℤ[X],
      f = (X-C (i.val : ℤ))*k ∧ 0 < k.natDegree ∧ k.natDegree < f.natDegree ∧
        (X-C (i.val : ℤ)).natDegree < f.natDegree) ∨
    ((candidates f (f.natDegree / 2)).Finite ∧
      (¬ Irreducible (liftQ f) ↔ (candidates f (f.natDegree / 2)).Nonempty) ∧
      ∀ p ∈ candidates f (f.natDegree / 2), ∃ g k : ℤ[X], liftQ g = p ∧ f = g*k ∧
        0 < g.natDegree ∧ 0 < k.natDegree ∧
        g.natDegree < f.natDegree ∧ k.natDegree < f.natDegree) := by
  by_cases h : ∃ i : Node (f.natDegree / 2), f.eval (i.val : ℤ) = 0
  · obtain ⟨i,hi⟩ := h
    exact .inl ⟨i,rootStep f hn _ hi⟩
  refine .inr ⟨finiteSearch f _ (not_exists.mp h), search f hn, ?_⟩
  rintro p ⟨_,g,hg,hp,hb,hd⟩
  obtain ⟨k,hk,hkp,hkl,hgl⟩ := descend f hn hd hp hb
  exact ⟨g,k,hg,hk,hp,hkp,hgl,hkl⟩

/-- The trace records only permitted choices, including the final failed search. -/
inductive Trace : ℤ[X] → List ℤ[X] → Prop
  | constant {g} (h : natDegree g = 0) : Trace g []
  | line {g} (h : natDegree g = 1) : Trace g [g]
  | stop {g} (h : 1 < natDegree g) (fin : (candidates g (g.natDegree/2)).Finite)
      (empty : ¬ (candidates g (g.natDegree/2)).Nonempty) : Trace g [g]
  | split {g a b s t} (e : g = a*b)
      (pick : (∃ i : Node (g.natDegree/2), a = X-C (i.val : ℤ)) ∨
        liftQ a ∈ candidates g (g.natDegree/2))
      (hs : Trace a s) (ht : Trace b t) : Trace g (s ++ t)

theorem finish (h : f ≠ 0) :
    ∃ s, Trace f s ∧ (∀ g ∈ s, Irreducible (liftQ g)) ∧
      Associated ((s.map liftQ).prod) (liftQ f) := by
  induction f using WellFounded.induction (measure (fun f : ℤ[X] => f.natDegree)).wf with
  | h f ih =>
    by_cases hz : f.natDegree = 0
    · have u : IsUnit (liftQ f) := by
        have nz : f.coeff 0 ≠ 0 := by
          intro z
          exact h ((eq_C_of_natDegree_eq_zero hz).trans (by rw [z,C_0]))
        change IsUnit (f.map _)
        rw [eq_C_of_natDegree_eq_zero hz,map_C,isUnit_C,isUnit_iff_ne_zero]
        exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr nz
      exact ⟨[],.constant hz,by simp,by simpa using associated_one_iff_isUnit.mpr u |>.symm⟩
    by_cases hl : f.natDegree = 1
    · have ir : Irreducible (liftQ f) := by
        apply irreducible_of_degree_eq_one
        have d : (liftQ f).natDegree = 1 := (degreeQ f).trans hl
        rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < (liftQ f).natDegree)),d]
        rfl
      exact ⟨[f],.line hl,by simpa using ir,by simp⟩
    have hn : 1 < f.natDegree := by omega
    have join (a b : ℤ[X]) (e : f = a*b)
        (pick : (∃ i : Node (f.natDegree/2), a = X-C (i.val : ℤ)) ∨
          liftQ a ∈ candidates f (f.natDegree/2))
        (da : a.natDegree < f.natDegree) (db : b.natDegree < f.natDegree) :
        ∃ s, Trace f s ∧ (∀ g ∈ s, Irreducible (liftQ g)) ∧
          Associated ((s.map liftQ).prod) (liftQ f) := by
      have nz : a*b ≠ 0 := e ▸ h
      obtain ⟨s,hs,us,es⟩ := ih a da (left_ne_zero_of_mul nz)
      obtain ⟨t,ht,ut,et⟩ := ih b db (right_ne_zero_of_mul nz)
      refine ⟨s++t,.split e pick hs ht,?_,?_⟩
      · intro g hg
        exact (List.mem_append.mp hg).elim (us g) (ut g)
      · rw [List.map_append,List.prod_append,e,show liftQ (a*b) = liftQ a*liftQ b by
          exact Polynomial.map_mul _]
        obtain ⟨u,hu⟩ := es
        obtain ⟨v,hv⟩ := et
        exact ⟨u*v,by rw [Units.val_mul,← hu,← hv,mul_mul_mul_comm]⟩
    rcases method f hn with ⟨i,k,e,_,dk,da⟩|⟨fin,test,divide⟩
    · exact join _ k e (.inl ⟨i,rfl⟩) da dk
    by_cases he : (candidates f (f.natDegree / 2)).Nonempty
    · obtain ⟨p,hp⟩ := he
      obtain ⟨g,k,rfl,e,_,_,dg,dk⟩ := divide p hp
      exact join _ _ e (.inr hp) dg dk
    have ir : Irreducible (liftQ f) := by_contra fun nh => he (test.mp nh)
    exact ⟨[f],.stop hn fin he,by simpa using ir,by simp⟩

theorem rational (q : ℚ[X]) :
    q = 0 ∨ ∃ f : ℤ[X], ∃ s, Associated (liftQ f) q ∧ Trace f s ∧
      (∀ g ∈ s, Irreducible (liftQ g)) ∧ Associated ((s.map liftQ).prod) q := by
  by_cases hn : q = 0
  · exact .inl hn
  let f := integerNormalization ℤ⁰ q
  obtain ⟨c,hc,(e : liftQ f = c • q)⟩ := integerNormalization_spec ℤ⁰ q
  rw [← algebraMap_smul ℚ c q, ← C_mul'] at e
  have nz : algebraMap ℤ ℚ c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr (nonZeroDivisors.ne_zero hc)
  have hu : IsUnit (C (algebraMap ℤ ℚ c)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr nz)
  have ha : Associated (liftQ f) q := by
    obtain ⟨u,hu⟩ := hu
    exact Associated.symm ⟨u,by rw [hu,mul_comm,e]⟩
  have nf : f ≠ 0 := by
    intro z
    apply hn
    exact ha.eq_zero_iff.mp (by simp [z,liftQ])
  obtain ⟨s,t,i,a⟩ := finish f nf
  exact .inr ⟨f,s,ha,t,i,a.trans ha⟩

theorem samples {g : ℤ[X]} (hg : g ∣ f) (hd : g.natDegree ≤ d) :
    (∀ i : ℤ, g.eval i ∣ f.eval i) ∧
    (∃ v : Choices f d, liftQ g = interpolate f d v) ∧
    (∀ q : ℤ[X], q.natDegree ≤ d → (∀ i : Node d, g.eval (i.val : ℤ) = q.eval (i.val : ℤ)) → g = q) ∧
    ((∀ i : Node d, f.eval (i.val : ℤ) ≠ 0) → Finite (Choices f d)) ∧
    (∀ i : ℤ, f.eval i = 0 → X-C i ∣ f ∧ ∀ a : ℤ, a ∣ f.eval i) := by
  refine ⟨values f hg,reconstruct f d hg hd,?_,finiteChoices f d,?_⟩
  · intro q hq h
    apply eq_of_natDegree_lt_card_of_eval_eq g q (f := fun i : Node d => (i.val : ℤ)) _ h
    · simp [Node]; omega
    · intro i j e
      exact Fin.ext (Int.ofNat_injective e)
  · intro i hi
    exact ⟨dvd_iff_isRoot.mpr hi,fun a => by rw [hi]; exact dvd_zero _⟩
theorem sampleAndRoot {g : ℤ[X]} (hg : g ∣ f) (hd : g.natDegree ≤ d) :
    ((∀ i : ℤ, g.eval i ∣ f.eval i) ∧
    (∃ v : Choices f d, liftQ g = interpolate f d v) ∧
    (∀ q : ℤ[X], q.natDegree ≤ d → (∀ i : Node d, g.eval (i.val : ℤ) = q.eval (i.val : ℤ)) → g = q) ∧
    ((∀ i : Node d, f.eval (i.val : ℤ) ≠ 0) → Finite (Choices f d)) ∧
    (∀ i : ℤ, f.eval i = 0 → X-C i ∣ f ∧ ∀ a : ℤ, a ∣ f.eval i)) ∧
    (1 < f.natDegree → ∀ i : ℤ, f.eval i = 0 → ∃ k : ℤ[X], f = (X-C i)*k ∧
      0 < k.natDegree ∧ k.natDegree < f.natDegree ∧ (X-C i).natDegree < f.natDegree) :=
  ⟨samples f d hg hd, rootStep f⟩

open Arche.ReductionTests in
theorem procedureAndExample :
    (∀ q : ℚ[X], q = 0 ∨ ∃ f : ℤ[X], ∃ s, Associated (liftQ f) q ∧ Trace f s ∧
      (∀ g ∈ s, Irreducible (liftQ g)) ∧ Associated ((s.map liftQ).prod) q) ∧
    (∀ f : ℤ[X], 1 < f.natDegree → ((∃ i : Node (f.natDegree / 2), ∃ k : ℤ[X],
      f = (X-C (i.val : ℤ))*k ∧ 0 < k.natDegree ∧ k.natDegree < f.natDegree ∧
        (X-C (i.val : ℤ)).natDegree < f.natDegree) ∨
    ((candidates f (f.natDegree / 2)).Finite ∧
      (¬ Irreducible (liftQ f) ↔ (candidates f (f.natDegree / 2)).Nonempty) ∧
      ∀ p ∈ candidates f (f.natDegree / 2), ∃ g k : ℤ[X], liftQ g = p ∧ f = g*k ∧
        0 < g.natDegree ∧ 0 < k.natDegree ∧
        g.natDegree < f.natDegree ∧ k.natDegree < f.natDegree))) ∧
    (H.eval 0 = 1 ∧ H.eval 1 = -3 ∧ G.eval 0 = 1 ∧ G.eval 1 = 3 ∧
    L.eval 0 = 1 ∧ L.eval 1 = -1 ∧ H = L*G ∧
    let j := algebraMap ℤ ℚ
    (G.map j).eval (1/4) = 21/16 ∧ (G.map j).eval (1/2) = 7/4 ∧
    (G.map j).eval (-1/2) = 3/4 ∧
    (∀ a : ℤ, a ≠ 0 → 1+a ∣ (3 : ℤ) → ¬ (1+C a*X) ∣ G) ∧
    Irreducible (L.map j) ∧ Irreducible (G.map j) ∧
    H.map j = L.map j * G.map j) :=
  ⟨rational,method,kroneckerExample⟩
end
end Arche.KroneckerSearch
