import Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Shorten
namespace Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Words
open scoped commutatorElement
variable {G : Type*} [Group G]

def value (l : List (commutatorSet G)) : G := (l.map Subtype.val).prod

@[simp] lemma cons (c : commutatorSet G) (l : List (commutatorSet G)) :
    value (c::l) = c.val * value l := by simp [value]

@[simp] lemma app (l r : List (commutatorSet G)) :
    value (l ++ r) = value l * value r := by simp [value]

@[simp] lemma copies (c : commutatorSet G) (k : ℕ) :
    value (List.replicate k c) = c.val^k := by simp [value]

def reverseLetter (c : commutatorSet G) : commutatorSet G :=
  ⟨c.val⁻¹,by
    obtain ⟨x,y,h⟩ := c.property
    exact ⟨y,x,by rw [← h,commutatorElement_inv]⟩⟩

lemma represented {g : G} (hg : g ∈ commutator G) :
    ∃ l : List (commutatorSet G), value l = g := by
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[⟨x,hx⟩],by simp [value]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u++v,app _ _⟩
  | inv x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    refine ⟨(u.map reverseLetter).reverse,?_⟩
    simp [value,List.map_reverse,List.prod_reverse_noncomm,Function.comp_def,reverseLetter]

def move (u : commutatorSet G) (g : G) : commutatorSet G :=
  ⟨g⁻¹ * u.val * g,by
    obtain ⟨x,y,h⟩ := u.property
    exact ⟨g⁻¹*x*g,g⁻¹*y*g,by simpa only [inv_inv,h] using
      (conjugate_commutatorElement x y g⁻¹).symm⟩⟩

lemma gather [DecidableEq (commutatorSet G)] (c : commutatorSet G)
    (l : List (commutatorSet G)) (k : ℕ) (hk : k ≤ l.count c) :
    ∃ r : List (commutatorSet G), k+r.length = l.length ∧ value l = c.val^k * value r := by
  induction l generalizing k with
  | nil =>
    simp at hk
    subst k
    exact ⟨[],rfl,by simp⟩
  | cons u l ih =>
    by_cases he : u = c
    · subst u
      cases k with
      | zero => exact ⟨c::l,by simp,by simp⟩
      | succ k =>
        obtain ⟨r,hr,er⟩ := ih k (by simpa using hk)
        exact ⟨r,by simp; omega,by rw [cons,er,pow_succ',mul_assoc]⟩
    · obtain ⟨r,hr,er⟩ := ih k (by simpa [List.count_cons,he] using hk)
      refine ⟨move u (c.val^k)::r,by simp; omega,?_⟩
      rw [cons,cons,er]
      simp [move,mul_assoc]

open Subgroup
variable [(center G).FiniteIndex]

lemma reduce (c : commutatorSet G) :
    ∃ l : List (commutatorSet G), l.length = (center G).index ∧
      value l = c.val ^ ((center G).index+1) := by
  obtain ⟨x,y,h⟩ := c.property
  let d : commutatorSet G := ⟨_,commutator_mem_commutatorSet x (y^2)⟩
  let e : commutatorSet G := ⟨_,commutator_mem_commutatorSet (y*x*y⁻¹) y⟩
  refine ⟨d::List.replicate ((center G).index-1) e,?_,?_⟩
  · simp only [List.length_cons,List.length_replicate]
    exact Nat.sub_add_cancel index_pos
  · rw [cons,copies,← h]
    exact (Shorten.shorten x y).2.symm

lemma shortest [Finite (commutatorSet G)] {g : G} (hg : g ∈ commutator G) :
    ∃ l : List (commutatorSet G), value l = g ∧
      l.length ≤ (center G).index * Nat.card (commutatorSet G) := by
  classical
  letI : DecidableEq (commutatorSet G) := Classical.typeDecidableEq _
  letI : BEq (commutatorSet G) := instBEqOfDecidableEq
  let n := (center G).index
  obtain ⟨l,hl⟩ := represented hg
  have p : ∃ k, ∃ w : List (commutatorSet G), value w = g ∧ w.length = k :=
    ⟨_,l,hl,rfl⟩
  obtain ⟨w,hw,len⟩ := Nat.find_spec p
  refine ⟨w,hw,?_⟩
  have bound (c : commutatorSet G) : w.count c ≤ n := by
    by_contra! high
    obtain ⟨r,hr,er⟩ := gather c w (n+1) high
    obtain ⟨u,hu,eu⟩ := reduce c
    have e : value (u++r) = g := by rw [app,eu,← er,hw]
    have min := Nat.find_min' p (show ∃ z : List (commutatorSet G),
      value z = g ∧ z.length = (u++r).length from ⟨_,e,rfl⟩)
    rw [List.length_append,hu] at min
    omega
  calc
    _ = ∑ c ∈ w.toFinset, w.count c := w.sum_toFinset_count_eq_length.symm
    _ ≤ ∑ _c ∈ w.toFinset, n := Finset.sum_le_sum fun c _ => bound c
    _ = n * w.toFinset.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left n (by
      let : Fintype (commutatorSet G) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _)

end Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Words
