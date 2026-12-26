import Mathlib

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric

open Subgroup Equiv
variable {G : Type*} [Group G] {n : ℕ}

lemma exchange {x y : G} (hx : x^2 = 1) (hy : y^2 = 1) :
    ((x*y)^3 = 1 ↔ x*y*x = y*x*y) ∧ ((x*y)^2 = 1 ↔ x*y = y*x) := by
  have a : x⁻¹ = x := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  have b : y⁻¹ = y := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  constructor
  · rw [show (x*y)^3 = (x*y*x)*(y*x*y) by simp [pow_succ,mul_assoc],
      mul_eq_one_iff_eq_inv,mul_inv_rev,mul_inv_rev,a,b,mul_assoc]
    simp only [mul_assoc]
  · rw [sq,mul_eq_one_iff_eq_inv,mul_inv_rev,a,b]

def rels (n : ℕ) (braid : Bool) : Set (FreeGroup (Fin n)) :=
  let s := FreeGroup.of (α := Fin n)
  {w | (∃ i, w = s i ^ 2) ∨
    (∃ i j : Fin n, i.val + 1 = j.val ∧ w =
      if braid then (s i*s j*s i)*(s j*s i*s j)⁻¹ else (s i*s j)^3) ∨
    (∃ i j : Fin n, i.val + 2 ≤ j.val ∧ w =
      if braid then (s i*s j)*(s j*s i)⁻¹ else (s i*s j)^2)}

structure Rules (s : Fin n → G) : Prop where
  sq : ∀ i, s i ^ 2 = 1
  braid : ∀ i j, i.val + 1 = j.val → s i*s j*s i = s j*s i*s j
  far : ∀ i j, i.val + 2 ≤ j.val → s i*s j = s j*s i

lemma test (f : FreeGroup (Fin n) →* G) (v : Bool) :
    (∀ w ∈ rels n v, f w = 1) ↔ Rules (fun i => f (.of i)) := by
  constructor
  · intro h
    have a (i : Fin n) : f (.of i)^2 = 1 := by rw [← map_pow]; exact h _ (.inl ⟨i,rfl⟩)
    refine ⟨a,?_,?_⟩
    · intro i j e
      cases v
      · apply (exchange (a i) (a j)).1.mp
        rw [← map_mul,← map_pow]
        exact h _ (.inr (.inl ⟨i,j,e,rfl⟩))
      · apply mul_inv_eq_one.mp
        simp only [← map_mul,← map_inv]
        exact h _ (.inr (.inl ⟨i,j,e,rfl⟩))
    · intro i j e
      cases v
      · apply (exchange (a i) (a j)).2.mp
        rw [← map_mul,← map_pow]
        exact h _ (.inr (.inr ⟨i,j,e,rfl⟩))
      · apply mul_inv_eq_one.mp
        simp only [← map_mul,← map_inv]
        exact h _ (.inr (.inr ⟨i,j,e,rfl⟩))
  · rintro h _ (⟨i,rfl⟩|⟨i,j,e,rfl⟩|⟨i,j,e,rfl⟩)
    · rw [map_pow]; exact h.sq i
    · cases v
      · simp only [Bool.false_eq_true,↓reduceIte,map_pow,map_mul]
        exact (exchange (h.sq i) (h.sq j)).1.mpr (h.braid i j e)
      · simp only [↓reduceIte,map_mul,map_inv,mul_inv_eq_one]
        exact h.braid i j e
    · cases v
      · simp only [Bool.false_eq_true,↓reduceIte,map_pow,map_mul]
        exact (exchange (h.sq i) (h.sq j)).2.mpr (h.far i j e)
      · simp only [↓reduceIte,map_mul,map_inv,mul_inv_eq_one]
        exact h.far i j e

lemma same (n : ℕ) : normalClosure (rels n false) = normalClosure (rels n true) := by
  have inc (v w : Bool) : normalClosure (rels n v) ≤ normalClosure (rels n w) := by
    apply normalClosure_le_normal
    intro x hx
    apply PresentedGroup.mk_eq_one_iff.mp
    exact (test _ v).mpr ((test (PresentedGroup.mk (rels n w)) w).mp
      (fun _ h => PresentedGroup.one_of_mem h)) x hx
  exact le_antisymm (inc _ _) (inc _ _)

/-- The parameter n counts generators, so there are n+1 points. -/
abbrev W (n : ℕ) := PresentedGroup (rels n false)

def s (n i : ℕ) : W n := if h : i < n then PresentedGroup.of ⟨i,h⟩ else 1

lemma rules (n : ℕ) : Rules (PresentedGroup.of : Fin n → W n) :=
  (test (PresentedGroup.mk (rels n false)) false).mp (fun _ h => PresentedGroup.one_of_mem h)

lemma invol {j : ℕ} (hj : j < n) : s n j * s n j = 1 := by
  rw [← sq,s,dite_eq_left hj]
  exact (rules n).sq _

lemma far {i j : ℕ} (h : i+2 ≤ j) (hj : j < n) : s n i * s n j = s n j * s n i := by
  simp only [s,dite_eq_left (show i < n by omega),dite_eq_left hj]
  exact (rules n).far _ _ h

lemma braid {i : ℕ} (h : i+1 < n) :
    s n i * s n (i+1) * s n i = s n (i+1) * s n i * s n (i+1) := by
  simp only [s,dite_eq_left (show i < n by omega),dite_eq_left h]
  exact (rules n).braid _ _ rfl

/-- Descending suffix of the new row, with the empty suffix at k = m. -/
def run (n m k : ℕ) : W n :=
  if _ : k < m then run n m (k+1) * s n k else 1
termination_by m-k

lemma peel {m k : ℕ} (h : k < m) : run n m k = run n m (k+1) * s n k := by
  rw [run, dite_eq_left h]

lemma low {m k j : ℕ} (hm : m ≤ n) (h : j+2 ≤ k) :
    run n m k * s n j = s n j * run n m k := by
  by_cases hk : k < m
  · rw [peel hk,mul_assoc,← far h (by omega : k < n),← mul_assoc,
      low hm (by omega : j+2 ≤ k+1),mul_assoc]
  · rw [run,dite_eq_right hk,one_mul,mul_one]
termination_by m-k

lemma high {m k j : ℕ} (hm : m ≤ n) (hj : j+1 < m) (hk : k ≤ j) :
    run n m k * s n (j+1) = s n j * run n m k := by
  rcases hk.eq_or_lt with rfl|e
  · rw [peel (by omega : k < m),peel hj]
    calc
      _ = run n m (k+1+1) * (s n (k+1)*s n k*s n (k+1)) := by simp only [mul_assoc]
      _ = _ := by
        rw [← braid (by omega : k+1 < n),← mul_assoc,← mul_assoc,← mul_assoc,
          low hm (by omega : k+2 ≤ k+1+1)]
        simp only [mul_assoc]
  · rw [peel (by omega : k < m),mul_assoc,far (by omega : k+2 ≤ j+1) (by omega : j+1 < n),
      ← mul_assoc,high hm hj (by omega : k+1 ≤ j),mul_assoc]
termination_by m-k

/-- Four transitions of the right coset table. The first two change the
suffix, and the other two absorb a generator into the previous group. -/
lemma transition (k : Fin (n+2)) (j : Fin (n+1)) :
    ∃ l : Fin (n+2), run (n+1) (n+1) k * s (n+1) j = run (n+1) (n+1) l ∨
      ∃ i : Fin n, run (n+1) (n+1) k * s (n+1) j = s (n+1) i * run (n+1) (n+1) l := by
  by_cases a : j.val+1 = k.val
  · exact ⟨j.castSucc,.inl (by rw [← a]; exact (peel j.isLt).symm)⟩
  by_cases b : j.val = k.val
  · refine ⟨j.succ,.inl ?_⟩
    rw [← b,peel j.isLt,mul_assoc,invol j.isLt,mul_one]
    rfl
  by_cases c : j.val < k.val
  · exact ⟨k,.inr ⟨⟨j,by omega⟩,low le_rfl (by omega)⟩⟩
  obtain ⟨i,hi⟩ : ∃ i : ℕ, j.val = i+1 := ⟨j.val-1,by omega⟩
  exact ⟨k,.inr ⟨⟨i,by omega⟩,by rw [hi]; exact high le_rfl (by omega) (by omega)⟩⟩

/-- The previous presentation maps onto the subgroup of the old letters. -/
def previous (n : ℕ) : W n →* W (n+1) :=
  PresentedGroup.toGroup (f := fun i : Fin n => PresentedGroup.of i.castSucc) (by
    apply (test _ _).mpr
    simp only [FreeGroup.lift_apply_of]
    exact ⟨fun i => (rules (n+1)).sq i.castSucc,
      fun i j h => (rules (n+1)).braid i.castSucc j.castSucc h,
      fun i j h => (rules (n+1)).far i.castSucc j.castSucc h⟩)

lemma previous_of (i : Fin n) : previous n (PresentedGroup.of i) = s (n+1) i := by
  rw [s,dite_eq_left (show i.val < n+1 by omega)]
  exact PresentedGroup.toGroup.of _

def Code : ℕ → Type
  | 0 => Unit
  | n+1 => Code n × Fin (n+2)

def word : (n : ℕ) → Code n → W n
  | 0, _ => 1
  | n+1, z => previous n (word n z.1) * run (n+1) (n+1) z.2

lemma count (n : ℕ) : Finite (Code n) ∧ Nat.card (Code n) = (n+1).factorial := by
  induction n with
  | zero => simp [Code]; infer_instance
  | succ n ih =>
    rw [Code]
    have := ih.1
    exact ⟨inferInstance, by rw [Nat.card_prod,ih.2,Nat.card_fin,Nat.factorial_succ (n+1),mul_comm]⟩

lemma cover (n : ℕ) : Function.Surjective (word n) := by
  induction n with
  | zero =>
    intro x
    have e : x ∈ (⊥ : Subgroup (W 0)) := PresentedGroup.generated_by _ _ (fun j => j.elim0) x
    exact ⟨(),(mem_bot.mp e).symm⟩
  | succ n ih =>
    let f := word (n+1)
    have step (p : Code (n+1)) (j : Fin (n+1)) :
        ∃ q, f p * s (n+1) j = f q := by
      change Code n × Fin (n+2) at p
      obtain ⟨u,k⟩ := p
      obtain ⟨l,h|⟨i,h⟩⟩ := transition k j
      · exact ⟨(u,l),by simp only [f,word,mul_assoc,h]⟩
      · obtain ⟨v,hv⟩ := ih (word n u * PresentedGroup.of i)
        refine ⟨(v,l),?_⟩
        simp only [f,word,hv,map_mul,previous_of,mul_assoc,h]
    let S : Subgroup (W (n+1)) :=
      { carrier := {g | ∀ p, (∃ q, f p * g = f q) ∧ ∃ q, f p * g⁻¹ = f q}
        one_mem' := fun p => ⟨⟨p,mul_one _⟩,⟨p,by simp⟩⟩
        inv_mem' := fun h p => ⟨(h p).2,by rw [inv_inv]; exact (h p).1⟩
        mul_mem' := by
          intro g h hg hh p
          obtain ⟨q,e⟩ := (hg p).1
          obtain ⟨r,d⟩ := (hh p).2
          rw [← mul_assoc,e,mul_inv_rev,← mul_assoc,d]
          exact ⟨(hh q).1,(hg r).2⟩ }
    have gen (i : Fin (n+1)) : PresentedGroup.of i ∈ S := by
      intro p
      have e : s (n+1) i = PresentedGroup.of i := by rw [s,dite_eq_left i.isLt]
      have inv : (PresentedGroup.of (rels := rels (n+1) false) i)⁻¹ = PresentedGroup.of i :=
        inv_eq_iff_mul_eq_one.mpr (by rw [← sq]; exact (rules _).sq i)
      rw [inv,← e]
      exact ⟨step p i,step p i⟩
    obtain ⟨u,hu⟩ := ih 1
    let o : Code (n+1) := (u,Fin.last (n+1))
    have fo : f o = 1 := by
      simp only [f,o,word,hu,map_one,one_mul,Fin.val_last]
      rw [run,dite_eq_right (by omega)]
    intro g
    obtain ⟨p,e⟩ := (PresentedGroup.generated_by _ S gen g o).1
    rw [fo,one_mul] at e
    exact ⟨p,e.symm⟩

def adjacent (i : Fin n) : Perm (Fin (n+1)) := swap i.castSucc i.succ

lemma model (n : ℕ) : Rules (@adjacent n) := by
  refine ⟨fun i => by rw [sq]; exact swap_mul_self _ _, ?_, ?_⟩
  · intro i j h
    have := Fin.val_castSucc i
    have := Fin.val_succ i
    have := Fin.val_castSucc j
    have := Fin.val_succ j
    unfold adjacent
    rw [show i.succ = j.castSucc by omega,swap_mul_swap_mul_swap (by omega) (by omega)]
    rw [mul_swap_eq_swap_mul (swap i.castSucc j.castSucc),mul_assoc,swap_mul_self,mul_one,swap_apply_right,
      swap_apply_of_ne_of_ne (by omega) (by omega),swap_comm]
  · intro i j h
    have := Fin.val_castSucc i
    have := Fin.val_succ i
    have := Fin.val_castSucc j
    have := Fin.val_succ j
    exact (Perm.disjoint_swap_swap (by simp; omega)).commute.eq

def toPerm (n : ℕ) : W n →* Perm (Fin (n+1)) :=
  PresentedGroup.toGroup (f := @adjacent n) (by
    apply (test _ false).mpr
    simp only [FreeGroup.lift_apply_of]
    exact model n)

lemma toPerm_gen (i : Fin n) : toPerm n (PresentedGroup.of i) = adjacent i :=
  PresentedGroup.toGroup.of _

lemma onto (n : ℕ) : Function.Surjective (toPerm n) := by
  have sub : Submonoid.closure (Set.range (@adjacent n)) ≤ (toPerm n).range.toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,toPerm_gen i⟩
  unfold adjacent at sub
  rw [Perm.mclosure_swap_castSucc_succ] at sub
  exact fun g => sub (Submonoid.mem_top g)

theorem certificate (n : ℕ) :
    (∃ e : W n ≃* Perm (Fin (n+1)), ∀ i, e (PresentedGroup.of i) = adjacent i) ∧
    Nat.card (W n) = (n+1).factorial ∧ Function.Bijective (word n) ∧
    normalClosure (rels n false) = normalClosure (rels n true) ∧
    (∀ {H : Type*} [Group H] {x y : H}, x^2 = 1 → y^2 = 1 →
      ((x*y)^3 = 1 ↔ x*y*x = y*x*y) ∧ ((x*y)^2 = 1 ↔ x*y = y*x)) := by
  have := (count n).1
  have : Finite (W n) := Finite.of_surjective _ (cover n)
  have upper := Nat.card_le_card_of_surjective _ (cover n)
  rw [(count n).2] at upper
  have bij := (onto n).bijective_of_nat_card_le (by rw [Nat.card_perm,Nat.card_fin]; exact upper)
  have eq := Nat.card_congr (Equiv.ofBijective _ bij)
  rw [Nat.card_perm,Nat.card_fin] at eq
  exact ⟨⟨MulEquiv.ofBijective _ bij,fun i => toPerm_gen i⟩,eq,
    (cover n).bijective_of_nat_card_le (by rw [(count n).2,eq]),same n,@exchange⟩

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric
