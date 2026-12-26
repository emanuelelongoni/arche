import Arche.Lessons.Next.LinCanonical.FieldOfTwo

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Classes
open Polynomial Matrix
open Arche.Lessons.Next.LinCanonical.SizeThree
open Arche.Lessons.Next.LinCanonical.FieldOfTwo (exists_of_list unit_iff_last)
open Arche.Lessons.ModulesPid.RationalForm (Similar)

def polys (K : Type*) [Field K] (d : ℕ) (u : Bool) : Set K[X] :=
  {p | p.Monic ∧ p.natDegree = d ∧ (u = true → p.eval 0 ≠ 0)}

def lists (K : Type*) [Field K] (n : ℕ) (u : Bool) : Set (List K[X]) :=
  {l | ∃ A : Matrix (Fin n) (Fin n) K, HasList A l ∧ (u = true → IsUnit A)}

variable {K : Type*} [Field K] {u : Bool} {n : ℕ} {l : List K[X]}

def pair (p : K[X] × K[X]) := [p.1, p.1 * p.2]

lemma shapes (h : l ∈ lists K n u) (lo : 2 ≤ n) (hi : n ≤ 3) :
    (∃ p ∈ polys K n u, l = [p]) ∨
    (∃ p ∈ polys K 1 u, l = List.replicate n p) ∨
    (n = 3 ∧ l ∈ pair '' (polys K 1 u ×ˢ polys K 1 u)) := by
  haveI : NeZero n := ⟨by omega⟩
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
    interval_cases n <;> rfl
  · right; right
    let p := as.prod
    change as = [p] at e
    obtain ⟨mp, _, q, eq⟩ := ha p (by rw [e]; simp)
    have mq := Monic.of_mul_monic_left mp (eq ▸ mon)
    rw [e, List.prod_append, List.prod_singleton, List.prod_singleton,
      natDegree_mul mp.ne_zero mon.ne_zero] at deg
    rw [eq, natDegree_mul mp.ne_zero mq.ne_zero] at d
    have nonzero (he : u = true) : p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 := by
      simpa [eq] using nz he
    exact ⟨rfl, (p,q), ⟨⟨mp,by omega,fun he => (nonzero he).1⟩,
      ⟨mq,by omega,fun he => (nonzero he).2⟩⟩, by rw [e,eq]; rfl⟩

lemma realize {p : K[X]} (hm : ∀ f ∈ l, f.Monic ∧ 0 < f.natDegree)
    (hc : l.Pairwise (· ∣ ·)) (hd : (l.map natDegree).sum = n) (hn : 0 < n)
    (he : l.getLast? = some p) (hu : u = true → p.eval 0 ≠ 0) : l ∈ lists K n u := by
  haveI : NeZero n := ⟨hn.ne'⟩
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

