import Mathlib
import Arche.Lessons.Reflections.SimpleRoots

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.AlternatingSum
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

-- Local derivation of the cited results so only SimpleRoots is required.
namespace Prerequisites
def n (g : G) := (R.P.filter fun x => R.A g x ∉ R.P).card

lemma opposite (x) (hx : x ∈ R.P) : -x ∉ R.P := by
  intro h
  have H := R.pos _ h
  rw [inner_neg_right] at H
  linarith [R.pos _ hx]

lemma step (g : G) (i : I) :
    if R.A g (R.d i) ∈ R.P then n R (g * R.s i) = n R g + 1
    else n R g = n R (g * R.s i) + 1 := by
  let T := R.P.erase (R.d i)
  let F (w : G) := T.filter fun x => R.A w x ∉ R.P
  have perm (x) (hx : x ∈ T) : R.A (R.s i) x ∈ T := by
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr (off R i x b a).symm
  have count : (F (g * R.s i)).card = (F g).card := by
    apply Finset.card_bij (fun x _ => R.A (R.s i) x)
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨perm x a,by simpa using b⟩
    · exact fun _ _ _ _ h => (R.A _).injective h
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      have e : R.A (R.s i) (R.A (R.s i) x) = x := by rw [← R.act]; simp
      exact ⟨_,Finset.mem_filter.mpr ⟨perm x a,by rw [R.act,e]; exact b⟩,e⟩
  have splitN (w) : n R w = (F w).card + if R.A w (R.d i) ∈ R.P then 0 else 1 := by
    unfold n
    conv => lhs; arg 1; arg 2; rw [← Finset.insert_erase (R.mem i)]
    rw [Finset.filter_insert]
    have hn : R.d i ∉ F w := by simp [F,T]
    change (if R.A w (R.d i) ∉ R.P then insert (R.d i) (F w) else F w).card = _
    by_cases h : R.A w (R.d i) ∈ R.P <;> simp [h,hn]
  rw [splitN,splitN,count,R.act,R.flip,map_neg]
  split
  next h => simp [opposite R _ h]
  next h => simp [(R.signs g _ (R.mem i)).resolve_left h]

lemma crossing (l : List I) (i) (h : R.A (R.word l) (R.d i) ∉ R.P) :
    ∃ a j b, l = a ++ j :: b ∧ R.word l * R.s i = R.word (a ++ b) := by
  induction l with
  | nil => simp [R.mem] at h
  | cons j l ih =>
    by_cases hp : R.A (R.word l) (R.d i) ∈ R.P
    · have e : R.A (R.word l) (R.d i) = R.d j := by
        by_contra e
        exact h (by rw [R.cons,R.act]; exact (off R j _ hp e).1)
      have c := R.conj _ _ (R.mem i) hp
      rw [e] at c
      refine ⟨[],j,l,rfl,?_⟩
      have hj : R.s j = R.word l * R.s i * (R.word l)⁻¹ := c
      have hh : R.s j * R.word l = R.word l * R.s i := by rw [hj,inv_mul_cancel_right]
      rw [R.cons,hh,mul_assoc,R.sq,mul_one]; rfl
    obtain ⟨a,k,b,he,eq⟩ := ih hp
    exact ⟨j::a,k,b,by simp [he],by rw [R.cons,mul_assoc,eq]; simp⟩

lemma bound (l : List I) : n R (R.word l) ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [n]
  | append_singleton l i ih =>
    simp only [Roots.append, Roots.cons, Roots.nil, mul_one,List.length_append,List.length_singleton]
    have h := step R (R.word l) i
    split at h <;> omega

lemma deletion (l : List I) (h : n R (R.word l) < l.length) :
    ∃ a i b j c, l = a ++ i :: (b ++ j :: c) ∧ R.word l = R.word (a ++ b ++ c) := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l j ih =>
    by_cases p : n R (R.word l) < l.length
    · obtain ⟨a,i,b,k,c,e,eq⟩ := ih p
      exact ⟨a,i,b,k,c ++ [j],by simp [e],by rw [R.append,eq]; simp [mul_assoc]⟩
    have neg : R.A (R.word l) (R.d j) ∉ R.P := by
      intro hp
      have H := step R (R.word l) j
      rw [ite_eq_left hp] at H
      simp only [Roots.append,Roots.cons,Roots.nil,mul_one,List.length_append,List.length_singleton] at h
      omega
    obtain ⟨a,i,b,e,eq⟩ := crossing R l j neg
    exact ⟨a,i,b,j,[],by simp [e],by simpa using eq⟩

lemma reduced (g : G) : ∃ l, R.word l = g ∧ l.length = n R g := by
  have hex : ∃ k : ℕ, ∃ l, R.word l = g ∧ l.length = k := by
    obtain ⟨l,e⟩ := words R g
    exact ⟨_,l,e,rfl⟩
  obtain ⟨l,rfl,hk⟩ := Nat.find_spec hex
  refine ⟨l,rfl,le_antisymm (le_of_not_gt ?_) (bound R l)⟩
  intro h
  obtain ⟨a,i,b,j,c,e,eq⟩ := deletion R l h
  have m := Nat.find_min' hex (m := (a ++ b ++ c).length) ⟨_,eq.symm,rfl⟩
  rw [← hk,e] at m
  simp at m
end Prerequisites
open Prerequisites

variable [FiniteDimensional ℝ E]
open Submodule

def D (g : G) := LinearMap.det (R.A g).toLinearMap

omit [FiniteDimensional ℝ E] in
lemma mult (g h : G) : D R (g*h) = D R g * D R h := by
  unfold D
  rw [map_mul]
  exact map_mul (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ) (R.A g).toLinearMap (R.A h).toLinearMap

lemma determinant (x : E) (hx : x ∈ R.P) : D R (R.refl x) = -1 := by
  have ne : x ≠ 0 := by
    intro e
    simpa [e] using R.unit _ hx
  have eq : (R.A (R.refl x)).toLinearMap =
      (ℝ ∙ x)ᗮ.reflection.toLinearEquiv.toLinearMap := by
    ext y
    change R.A (R.refl x) y = (ℝ ∙ x)ᗮ.reflection y
    rw [R.formula _ hx, reflection_orthogonal_apply, reflection_singleton_apply, R.unit _ hx]
    norm_num
    module
  unfold D
  rw [eq,det_reflection,orthogonal_orthogonal,finrank_span_singleton ne,pow_one]

lemma parity (g : G) : D R g = (-1 : ℝ) ^ n R g := by
  obtain ⟨l,rfl,h⟩ := reduced R g
  rw [← h]
  clear h
  induction l with
  | nil => simp [D]
  | cons i l ih =>
    rw [R.cons,mult,ih,Roots.s,determinant R _ (R.mem i),List.length_cons,pow_succ']

/-- x.grp.reflections.alternating-sum.solution — parity and cancellation. -/
theorem alternatingSum (h : R.P.Nonempty) :
    (∑ g : G, (-1 : ℝ) ^ n R g) = 0 ∧
    ∀ g, Even (n R g) ↔ D R g = 1 := by
  have criterion (g : G) : Even (n R g) ↔ D R g = 1 := by
    rw [parity,neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)]
  obtain ⟨x,hx⟩ := h
  have changeSign (g : G) : D R (R.refl x * g) = -D R g := by
    rw [mult,determinant R _ hx,neg_one_mul]
  have e := Equiv.sum_comp (Equiv.mulLeft (R.refl x)) (D R)
  change ∑ g, D R (R.refl x * g) = ∑ g, D R g at e
  simp_rw [changeSign,Finset.sum_neg_distrib] at e
  refine ⟨?_,criterion⟩
  simp_rw [← parity R]
  linarith
end Arche.Lessons.Reflections.AlternatingSum
