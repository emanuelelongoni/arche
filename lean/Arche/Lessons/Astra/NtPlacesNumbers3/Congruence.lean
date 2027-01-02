import Arche.Lessons.Astra.NtPlacesNumbers3.Order
import Arche.Lessons.Astra.NtPlacesNumbers3.Lattice

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Congruence
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared
open Arche.Lessons.Astra.NtPlacesNumbers3.Order

abbrev principal (v : E) := Ideal.span ({v} : Set E)

/-- Congruence modulo n after substituting r for θ. We use this only
for r³ = 6 modulo n, when it is the kernel of evaluation. -/
def K (r : ℤ) (n : ℕ) : Ideal E := Ideal.span {v | (n:ℤ) ∣ ev v r}

variable {r Z d : ℤ} {n s t : ℕ}

lemma ev_mul (u v : E) (r : ℤ) : ev (u*v) r =
    ev u r * ev v r + (6-r^3)*(u.b*v.c+u.c*v.b+r*u.c*v.c) := by
  simp only [ev,times,Shared.mul]
  ring

def reduction (root : (n:ℤ) ∣ 6-r^3) : E →+* ZMod n where
  toFun x := (ev x r : ZMod n)
  map_zero' := by simp [zero,ev]
  map_one' := by simp [one,ev]
  map_add' x y := by
    simp only [ev,plus,Shared.add]
    push_cast
    ring
  map_mul' x y := by
    rw [ev_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr root,zero_mul,add_zero]

lemma onto (root : (n:ℤ) ∣ 6-r^3) : Function.Surjective (reduction root) := by
  intro u
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective u
  refine ⟨⟨a,0,0⟩,?_⟩
  change ((ev _ r:ℤ) : ZMod n) = _
  simp [ev]

lemma ker (root : (n:ℤ) ∣ 6-r^3) : K r n = RingHom.ker (reduction root) := by
  have eq (x : E) : x ∈ RingHom.ker (reduction root) ↔ (n:ℤ) ∣ ev x r :=
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  refine le_antisymm (Ideal.span_le.mpr fun x hx => (eq x).mpr hx) ?_
  exact fun x hx => Ideal.subset_span ((eq x).mp hx)

lemma mem (root : (n:ℤ) ∣ 6-r^3) (x : E) : x ∈ K r n ↔ (n:ℤ) ∣ ev x r := by
  rw [ker root]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- The ideal norm (the size of the quotient), including for powers
of a prime. -/
theorem index (root : (n:ℤ) ∣ 6-r^3) : Nat.card (E ⧸ K r n) = n := by
  rw [ker root]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (onto root)).toEquiv).trans
    (Nat.card_zmod n)

theorem maximal (root : (n:ℤ) ∣ 6-r^3) (pr : n.Prime) : (K r n).IsMaximal := by
  have : Fact n.Prime := ⟨pr⟩
  rw [ker root]
  exact RingHom.ker_isMaximal_of_surjective _ (onto root)

def strip (r : ℤ) : E := ⟨r^2,r,1⟩

/-- The adjugate becomes a multiple of θ²+rθ+r² modulo Z. -/
lemma expand {v : E} (root : 6-r^3 = Z*d) (h : Z ∣ ev v r) :
    ∃ u, adj v = add (sc Z u) (sc (adj v).c (strip r)) := by
  obtain ⟨A,hA⟩ := h
  unfold ev at hA
  refine ⟨⟨(v.a-v.b*r)*A - v.b*v.c*d,(v.c*r-v.b)*A+v.c^2*d,0⟩,?_⟩
  ext <;> simp only [add,sc,adj,strip]
  · linear_combination (v.a-v.b*r)*hA - v.b*v.c*root
  · linear_combination (v.c*r-v.b)*hA + v.c^2*root
  ring

lemma annihilate (root : 6-r^3 = Z*d) {w : E} (h : Z ∣ ev w r) :
    ∃ t, Shared.mul w (strip r) = sc Z t := by
  obtain ⟨L,hL⟩ := h
  unfold ev at hL
  refine ⟨⟨r^2*L+(w.b+w.c*r)*d,r*L+w.c*d,L⟩,?_⟩
  ext <;> simp only [Shared.mul,sc,strip]
  · linear_combination r^2*hL+(w.b+w.c*r)*root
  · linear_combination r*hL+w.c*root
  linear_combination hL

lemma divide {v w : E} (hz : Z ≠ 0) (root : 6-r^3 = Z*d)
    (hv : Z ∣ ev v r) (hw : Z ∣ ev w r) (nv : N v = Z) : v ∣ w := by
  obtain ⟨u,hu⟩ := expand root hv
  obtain ⟨t,ht⟩ := annihilate root hw
  have e : w * adj v = (Z:E) * Shared.add (Shared.mul w u) (sc (adj v).c t) := by
    rw [scalar,times w]
    conv_lhs => rw [hu,distrib,sc_right,sc_right,ht,sc_sc (adj v).c,sc_sum]
  refine ⟨Shared.add (Shared.mul w u) (sc (adj v).c t),?_⟩
  have he := congrArg (fun x => x*v) e
  rw [mul_assoc w,mul_comm (adj v),cofactor,nv,mul_comm w,mul_assoc,mul_comm _ v,
    scalar,scalar] at he
  ext
  · exact mul_left_cancel₀ hz (congrArg E.a he)
  · exact mul_left_cancel₀ hz (congrArg E.b he)
  exact mul_left_cancel₀ hz (congrArg E.c he)

lemma generates (hn : n ≠ 0) (root : (n:ℤ) ∣ 6-r^3) {v : E}
    (hv : (n:ℤ) ∣ ev v r) (nv : (N v).natAbs = n) : K r n = principal v := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ((mem root v).mpr hv))
  intro w hw
  have zn : N v ≠ 0 := by omega
  have eq (x : ℤ) : N v ∣ x ↔ (n:ℤ) ∣ x := by
    rw [Int.natCast_dvd,← Int.natAbs_dvd_natAbs,nv]
  obtain ⟨d,h⟩ := (eq _).mpr root
  exact Ideal.mem_span_singleton.mpr (divide zn h ((eq _).mpr hv)
    ((eq _).mpr ((mem root w).mp hw)) rfl)

theorem generator (hn : n ≠ 0) (root : (n:ℤ) ∣ 6-r^3) :
    ∃ v, K r n = principal v ∧ (N v).natAbs = n := by
  obtain ⟨d,h⟩ := root
  obtain ⟨v,hv,nv⟩ := Lattice.generator (by exact_mod_cast hn : (n:ℤ) ≠ 0) h
  have eq : (N v).natAbs = n := by
    have := eq_or_eq_neg_of_sq_eq_sq _ _ nv
    omega
  exact ⟨v,generates hn ⟨d,h⟩ hv eq,eq⟩

lemma down {m : ℕ} (a : m ∣ n) (root : (n:ℤ) ∣ 6-r^3) :
    (m:ℤ) ∣ 6-r^3 := dvd_trans (by exact_mod_cast a : (m:ℤ) ∣ n) root

lemma mono {m : ℕ} (a : m ∣ n) (root : (n:ℤ) ∣ 6-r^3) : K r n ≤ K r m := by
  intro x hx
  exact (mem (down a root) _).mpr (dvd_trans (by exact_mod_cast a : (m:ℤ) ∣ n)
    ((mem root x).mp hx))

/-- The lifted substitution r gives multiplicativity even for repeated
factors. Generators of the two kernels multiply to a generator at st. -/
theorem product (h : s*t ≠ 0) (root : ((s*t:ℕ):ℤ) ∣ 6-r^3) :
    K r (s*t) = K r s * K r t := by
  have hs := down (dvd_mul_right s t) root
  have ht := down (dvd_mul_left t s) root
  obtain ⟨v,hv,nv⟩ := generator (left_ne_zero_of_mul h) hs
  obtain ⟨w,hw,nw⟩ := generator (right_ne_zero_of_mul h) ht
  have vs := (mem hs v).mp (by rw [hv]; exact Ideal.subset_span (by simp))
  have wt := (mem ht w).mp (by rw [hw]; exact Ideal.subset_span (by simp))
  rw [hv,hw,Ideal.span_singleton_mul_span_singleton]
  apply generates h root
  · rw [ev_mul]
    exact dvd_add (by rw [Nat.cast_mul]; exact mul_dvd_mul vs wt) (dvd_mul_of_dvd_left root _)
  rw [nm,Int.natAbs_mul,nv,nw]

theorem powers (hn : n ≠ 0) (root : ((n^3:ℕ):ℤ) ∣ 6-r^3) : K r (n^3) = K r n ^ 3 := by
  rw [pow_succ,sq] at root ⊢
  rw [product (by positivity) root,product (by positivity) (down (dvd_mul_right _ _) root),
    pow_succ,sq]

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Congruence
