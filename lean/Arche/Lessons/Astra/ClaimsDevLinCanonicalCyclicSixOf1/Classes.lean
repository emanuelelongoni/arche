import Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Monics
import Arche.Lessons.Next.LinCanonical.FieldOfTwo

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Classes
open Polynomial Matrix
open Arche.Lessons.Next.LinCanonical.SizeThree
open Arche.Lessons.Next.LinCanonical.FieldOfTwo (exists_of_list unit_iff_last)
open Arche.Lessons.ModulesPid.RationalForm (Similar)

open Monics

def lists (K : Type*) [Field K] (n : ℕ) (u : Bool) : Set (List K[X]) :=
  {l | ∃ A : Matrix (Fin n) (Fin n) K, HasList A l ∧ (u = true → IsUnit A)}

variable {K : Type*} [Field K] {u : Bool} {n : ℕ} {l : List K[X]}

def pair (p : K[X] × K[X]) := [p.1, p.1 * p.2]

lemma shapes (h : l ∈ lists K n u) (lo : 2 ≤ n) (hi : n ≤ 3) :
    (∃ p ∈ polys K n u, l = [p]) ∨
    (∃ p ∈ polys K 1 u, l = List.replicate n p) ∨
    (n = 3 ∧ l ∈ pair '' (polys K 1 u ×ˢ polys K 1 u)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨A, hl, hu⟩ := h
  obtain ⟨as, rfl, hc⟩ := list_polys hl
  obtain ⟨ma, da⟩ := list_members hl
  set m := minpoly K A
  obtain ⟨mon, pos⟩ := ma m (by simp)
  have nz : u = true → m.eval 0 ≠ 0 := fun e => (unit_iff_last hl (by simp)).mp (hu e)
  rw [List.pairwise_append] at da
  have ha : ∀ f ∈ as, f.Monic ∧ 0 < f.natDegree ∧ f ∣ m := fun f hf =>
    ⟨(ma f (by simp [hf])).1, (ma f (by simp [hf])).2, da.2.2 f hf m (by simp)⟩
  have deg : (as ++ [m]).prod.natDegree = n := by
    rw [hc, charpoly_natDegree_eq_dim, Fintype.card_fin]
  rcases before hi mon pos ha deg with ⟨d,rfl⟩ | ⟨d,rfl⟩ | ⟨d,rfl,e⟩
  · exact .inl ⟨m, ⟨mon,d,nz⟩, rfl⟩
  · right; left
    refine ⟨m, ⟨mon,d,nz⟩, ?_⟩
    rw [← List.replicate_succ', Nat.sub_add_cancel (by omega)]
  · right; right
    let p := as.prod
    change as = [p] at e
    obtain ⟨mp, _, q, eq⟩ := ha p (by rw [e]; simp)
    have mq := Monic.of_mul_monic_left mp (eq ▸ mon)
    rw [e, List.prod_append, List.prod_singleton, List.prod_singleton,
      natDegree_mul mp.ne_zero mon.ne_zero] at deg
    have dp : p.natDegree = 1 := by omega
    rw [eq, natDegree_mul mp.ne_zero mq.ne_zero] at d
    have dq : q.natDegree = 1 := by omega
    have nonzero (he : u = true) : p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 := by
      simpa [eq] using nz he
    exact ⟨rfl, (p,q), ⟨⟨mp,dp,fun he => (nonzero he).1⟩,
      ⟨mq,dq,fun he => (nonzero he).2⟩⟩, by rw [e,eq]; rfl⟩

lemma realize {p : K[X]} (hm : ∀ f ∈ l, f.Monic ∧ 0 < f.natDegree)
    (hc : l.Pairwise (· ∣ ·)) (hd : (l.map natDegree).sum = n) (hn : 0 < n)
    (he : l.getLast? = some p) (hu : u = true → p.eval 0 ≠ 0) : l ∈ lists K n u := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨A, h⟩ := exists_of_list hm hc hd
  exact ⟨A,h,fun e => (unit_iff_last h he).mpr (hu e)⟩

lemma single {p : K[X]} (hp : p ∈ polys K n u) (hn : 0 < n) : [p] ∈ lists K n u := by
  obtain ⟨hm,hd,hu⟩ := hp
  exact realize (by simp [hm,hd,hn]) (by simp) (by simp [hd]) hn rfl hu

lemma both {p : K[X] × K[X]} (hp : p ∈ polys K 1 u ×ˢ polys K 1 u) :
    pair p ∈ lists K 3 u := by
  obtain ⟨⟨h,d,v⟩,⟨h',d',v'⟩⟩ := hp
  have dp := natDegree_mul h.ne_zero h'.ne_zero
  unfold pair
  apply realize (p := p.1 * p.2)
  · simp [h,h.mul h',dp,d,d']
  · simp
  · simp [dp,d,d']
  · decide
  · rfl
  · intro e; rw [eval_mul]; exact mul_ne_zero (v e) (v' e)

lemma two [Fintype K] :
    (lists K 2 u).ncard = (polys K 2 u).ncard + (polys K 1 u).ncard := by
  let a := fun p : K[X] => [p]
  let b := fun p : K[X] => [p,p]
  have e : lists K 2 u = a '' polys K 2 u ∪ b '' polys K 1 u := by
    ext l
    constructor
    · intro h
      rcases shapes h le_rfl (by decide) with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨h,_⟩
      · exact .inl ⟨p,hp,rfl⟩
      · exact .inr ⟨p,hp,rfl⟩
      · contradiction
    · rintro (⟨p,hp,rfl⟩ | ⟨p,⟨hm,hd,hu⟩,rfl⟩)
      · exact single hp (by decide)
      · exact realize (p := p) (by simp [b,hm,hd]) (by simp [b]) (by simp [b,hd])
          (by decide) rfl hu
  rw [e, Set.ncard_union_eq (by simp [Set.disjoint_left,a,b])
    ((fin K 2 u).image a) ((fin K 1 u).image b),
    Set.ncard_image_of_injective _ (show Function.Injective a by simp [Function.Injective,a]),
    Set.ncard_image_of_injective _ (show Function.Injective b by simp [Function.Injective,b])]

lemma three [Fintype K] :
    (lists K 3 u).ncard = (polys K 3 u).ncard + (polys K 1 u).ncard ^ 2 +
      (polys K 1 u).ncard := by
  let a := fun p : K[X] => [p]
  let b := fun p : K[X] => [p,p,p]
  let c := polys K 1 u ×ˢ polys K 1 u
  have e : lists K 3 u = (a '' polys K 3 u ∪ pair '' c) ∪ b '' polys K 1 u := by
    ext l
    constructor
    · intro h
      rcases shapes h (by decide) le_rfl with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨_,h⟩
      · exact .inl (.inl ⟨p,hp,rfl⟩)
      · exact .inr ⟨p,hp,rfl⟩
      · exact .inl (.inr h)
    · rintro ((⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) | ⟨p,⟨hm,hd,hu⟩,rfl⟩)
      · exact single hp (by decide)
      · exact both hp
      · exact realize (p := p) (by simp [b,hm,hd]) (by simp [b]) (by simp [b,hd])
          (by decide) rfl hu
  have inj : Set.InjOn pair c := by
    rintro ⟨p,q⟩ h ⟨r,s⟩ _ eq
    simp [pair] at eq
    obtain ⟨rfl,eq⟩ := eq
    exact Prod.ext rfl (mul_left_cancel₀ h.1.1.ne_zero eq)
  have fc : (pair '' c).Finite := ((fin K 1 u).prod (fin K 1 u)).image _
  have fa := (fin K 3 u).image a
  rw [e, Set.ncard_union_eq (by simp [Set.disjoint_left,a,b,pair]) (fa.union fc)
      ((fin K 1 u).image b),
    Set.ncard_union_eq (by simp [Set.disjoint_left,a,pair]) fa fc,
    Set.ncard_image_of_injective _ (show Function.Injective a by simp [Function.Injective,a]),
    Set.ncard_image_of_injective _ (show Function.Injective b by simp [Function.Injective,b]),
    inj.ncard_image, Set.ncard_prod, sq]

/-- Each list labels exactly one similarity class. The flag selects classes
containing an invertible matrix. -/
theorem certificate (K : Type*) [Field K] [Fintype K] :
    (∀ n (A : Matrix (Fin n) (Fin n) K), (∃! l, HasList A l) ∧
      ∀ l, HasList A l → ∀ B : Matrix (Fin n) (Fin n) K, Similar A B ↔ HasList B l) ∧
    (lists K 2 false).ncard = Fintype.card K ^ 2 + Fintype.card K ∧
    (lists K 2 true).ncard = Fintype.card K ^ 2 - 1 ∧
    (lists K 3 false).ncard = Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K ∧
    (lists K 3 true).ncard = Fintype.card K ^ 3 - Fintype.card K := by
  refine ⟨fun n A => ⟨list_unique A, fun l h B =>
    ⟨fun e => list_of_similar e.symm h, similar_of_list h⟩⟩, ?_⟩
  simp only [two, three, count K 1 (by decide), count K 2 (by decide), count K 3 (by decide)]
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := K)).ne'
  rw [hq]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Bool.false_eq_true, ↓reduceIte,
    Nat.reduceSub, pow_zero, pow_one, one_mul]
  refine ⟨by ring, ?_, by ring, ?_⟩ <;> apply (Nat.sub_eq_of_eq_add ?_).symm <;> ring

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Classes
