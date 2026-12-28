import Arche.Lessons.Singular.Space

/-! Barycentric coordinates in the order complex of the cells. The points with largest supported cell i form the open cone on the chains strictly below i. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.OrderComplex

open Set Metric Filter Topology
open scoped Classical unitInterval
open Function Arche.Lessons.Singular.Space
open Arche.Lessons.Simplicial.Chains (Complex)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000


variable {V : Type} [Fintype V] [LinearOrder V]

def vertex (i : V) : full V := ⟨Pi.single i 1,by
  constructor
  · intro j; simp [Pi.single_apply]; split <;> norm_num
  · simp⟩

@[simp] lemma self (i : V) : (vertex i).val i = 1 := by simp [vertex]
lemma other {i j : V} (ne : j ≠ i) : (vertex i).val j = 0 := by simp [vertex,ne]

def cone (i : V) (t : I) (x : full V) : full V :=
  ⟨(1-(t:ℝ)) • (vertex i).val + (t:ℝ) • x.val,
    convex_full (vertex i).property x.property (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)⟩

lemma continuous_cone (i : V) : Continuous (fun p : I × full V => cone i p.1 p.2) := by
  apply Continuous.subtype_mk
  fun_prop

@[simp] lemma apex (i : V) (x : full V) : cone i 0 x = vertex i := by
  apply Subtype.ext; simp [cone]
@[simp] lemma base (i : V) (x : full V) : cone i 1 x = x := by
  apply Subtype.ext; simp [cone]

lemma at_i {i : V} (t : I) {x : full V} (h : x.val i = 0) :
    (cone i t x).val i = 1-(t:ℝ) := by simp [cone,h]
lemma away {i j : V} (t : I) (x : full V) (ne : j ≠ i) :
    (cone i t x).val j = (t:ℝ) * x.val j := by simp [cone,other ne]

lemma recover {i : V} {s t : I} {x y : full V} (hx : x.val i = 0) (hy : y.val i = 0)
    (e : cone i s x = cone i t y) : s = t ∧ (s = 0 ∨ x = y) := by
  have a : (cone i s x).val i = (cone i t y).val i := by rw [e]
  rw [at_i s hx,at_i t hy] at a
  have st : s = t := Subtype.ext (by linarith)
  subst t
  refine ⟨rfl,or_iff_not_imp_left.mpr fun ne => ?_⟩
  have h : (s:ℝ) ≠ 0 := fun h => ne (Subtype.ext h)
  ext j
  by_cases n : j = i
  · exact n.symm ▸ hx.trans hy.symm
  have b : (cone i s x).val j = (cone i s y).val j := by rw [e]
  rw [away s x n,away s y n] at b
  exact mul_left_cancel₀ h b

lemma upper (x : full V) (i : V) : x.val i ≤ 1 :=
  (Finset.single_le_sum (f := x.val) (fun v _ => x.2.1 v) (Finset.mem_univ i)).trans_eq x.2.2

lemma single {i : V} {x : full V} (h : ∀ j, j ≠ i → x.val j = 0) : x = vertex i := by
  have s := x.2.2
  rw [Finset.sum_eq_single i (fun j _ ne => h j ne) (by simp)] at s
  apply Subtype.ext
  funext j
  by_cases e : j = i
  · subst j; exact s.trans (self i).symm
  · exact (h j e).trans (other e).symm

lemma full_weight {i : V} {x : full V} (h : x.val i = 1) : x = vertex i := by
  apply single
  intro j ne
  have k := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j,i} : Finset V)) (fun v _ _ => x.2.1 v)
  rw [Finset.sum_pair ne,x.2.2,h] at k
  exact le_antisymm (by linarith) (x.2.1 j)

/-- Delete the last vertex and renormalize. -/
lemma split {i : V} {x : full V} (h : 0 < x.val i) (ne : x ≠ vertex i) :
    ∃ (t : I) (y : full V), 0 < t ∧ t < 1 ∧ y.val i = 0 ∧
      supp y ⊆ supp x ∧ cone i t y = x := by
  have hi : x.val i < 1 := lt_of_le_of_ne (upper x i) (fun e => ne (full_weight e))
  let t : I := ⟨1 - x.val i,(sub_pos.mpr hi).le,sub_le_self _ h.le⟩
  have pos : 0 < (t:ℝ) := sub_pos.mpr hi
  let f := fun j => (x.val j - (vertex i).val j * x.val i) / (t:ℝ)
  have z : f i = 0 := by simp [f]
  have out {j : V} (n : j ≠ i) : f j = x.val j / (t:ℝ) := by simp [f,other n]
  have good : f ∈ full V := by
    constructor
    · intro j
      by_cases e : j = i
      · rw [e,z]
      rw [out e]
      exact div_nonneg (x.2.1 j) pos.le
    · unfold f
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,x.2.2,(vertex i).2.2,one_mul]
      exact div_self pos.ne'
  let y : full V := ⟨f,good⟩
  have yz : y.val i = 0 := z
  refine ⟨t,y,pos,show 1-x.val i < 1 by linarith,yz,?_,?_⟩
  · intro j hj
    have n : j ≠ i := fun e => not_supp.mpr yz (e ▸ hj)
    by_contra e
    have eq : y.val j = 0 := (out n).trans (by rw [not_supp.mp e,zero_div])
    exact not_supp.mpr eq hj
  · apply Subtype.ext
    funext j
    by_cases e : j = i
    · rw [e,at_i _ yz]; exact sub_sub_cancel _ _
    rw [away _ _ e,show y.val j = _ from out e,mul_div_cancel₀ _ pos.ne']

structure Ranking (V : Type) where
  dim : V → ℕ
  below : V → V → Prop
  lower : ∀ {i j}, below i j → dim i < dim j
  trans : ∀ {i j k}, below i j → below j k → below i k

namespace Ranking
variable (R : Ranking V)

def complex : Complex V where
  faces := {s | ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R.below i j ∨ R.below j i}
  empty := by simp
  down h a i hi j hj := h i (a hi) j (a hj)

def core (i : V) := {x : full V | x ∈ sp R.complex ∧ i ∈ supp x ∧
  ∀ j ∈ supp x, j ≠ i → R.below j i}

def rim (i : V) := {x : full V | ∃ j, R.below j i ∧ x ∈ R.core j}

lemma exists_top {x : full V} (hx : x ∈ sp R.complex) : ∃ i, x ∈ R.core i := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image (supp x) R.dim (supp_ne x)
  exact ⟨i,hx,hi,fun j hj n => (hx j hj i hi n).resolve_right (fun g =>
    (R.lower g).not_ge (h j hj))⟩

lemma only_top {x : full V} {i j} (hi : x ∈ R.core i) (hj : x ∈ R.core j) : i = j := by
  by_contra n
  exact (R.lower (hi.2.2 _ hj.2.1 (Ne.symm n))).asymm (R.lower (hj.2.2 _ hi.2.1 n))

lemma point (i : V) : vertex i ∈ R.core i := by
  have h {j} (hj : j ∈ supp (vertex i)) : j = i := by
    by_contra n
    exact not_supp.mpr (other n) hj
  exact ⟨fun _ a _ b n => (n ((h a).trans (h b).symm)).elim,
    mem_supp.mpr (by rw [self]; norm_num),fun _ a n => (n (h a)).elim⟩

lemma bottom {i} (h : R.dim i = 0) {x} (hx : x ∈ R.core i) : x = vertex i := by
  apply single
  intro j n
  apply not_supp.mp
  intro hj
  exact (R.lower (hx.2.2 _ hj n)).not_ge (h ▸ Nat.zero_le _)

lemma down {i} {x} (h : x ∈ R.rim i) {j} (hj : j ∈ supp x) : R.below j i := by
  obtain ⟨k,lt,hk⟩ := h
  by_cases e : j = k
  · exact e.symm ▸ lt
  exact R.trans (hk.2.2 j hj e) lt

lemma absent {i} {x} (h : x ∈ R.rim i) : x.val i = 0 :=
  not_supp.mp (fun hi => lt_irrefl _ (R.lower (R.down h hi)))

lemma fill {i} {x} (h : x ∈ R.rim i) {t : I} (ht : t < 1) : cone i t x ∈ R.core i := by
  have m {j} (hj : j ∈ supp (cone i t x)) (n : j ≠ i) : j ∈ supp x := by
    by_contra e
    exact not_supp.mpr (by rw [away _ _ n,not_supp.mp e,mul_zero]) hj
  have s : x ∈ sp R.complex := by obtain ⟨_,_,a⟩ := h; exact a.1
  refine ⟨?_,mem_supp.mpr (by rw [at_i t (R.absent h)]; exact sub_pos.mpr ht),
    fun _ hj n => R.down h (m hj n)⟩
  intro j hj k hk n
  by_cases a : j = i
  · subst j; exact .inr (R.down h (m hk n.symm))
  by_cases b : k = i
  · subst k; exact .inl (R.down h (m hj n))
  exact s j (m hj a) k (m hk b) n

lemma obtain_cone {i x} (h : x ∈ R.core i) (n : x ≠ vertex i) :
    ∃ (t : I) (y : full V), t < 1 ∧ y ∈ R.rim i ∧ cone i t y = x := by
  obtain ⟨t,y,_,ht,z,sub,e⟩ := split (mem_supp.mp h.2.1) n
  obtain ⟨j,hj⟩ := R.exists_top (x := y) (R.complex.down h.1 sub)
  exact ⟨t,y,ht,⟨j,h.2.2 _ (sub hj.2.1) (fun u => not_supp.mpr z (u ▸ hj.2.1)),hj⟩,e⟩
end Ranking

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.OrderComplex
