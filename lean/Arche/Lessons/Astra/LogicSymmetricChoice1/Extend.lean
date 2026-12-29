import Arche.Lessons.Astra.LogicSymmetricChoice1.Condition

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Extend
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells Condition

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}


lemma from_turn {π : Perm r} (h : Coded M π) {z : ℕ → ZMod r} (w : Shifts π z) :
    ∃ g : Gr M r, act g = π ∧ turn g = z := by
  refine ⟨⟨π,⟨h,z,w⟩⟩,rfl,funext fun n => ?_⟩
  exact (w (n,0,0)).2.trans (zero_add _)

lemma swap (i j : Ball r) (s : i.1 = j.1) (t : i.2.1 = j.2.1) :
    ∃ g : Gr M r, act g = Equiv.swap i j ∧ Pure g := by
  refine from_turn (z := 0) (coded_finite ?_) ?_
  · refine (Set.finite_singleton i |>.insert j).subset ?_
    intro k h
    by_contra v
    exact h (Equiv.swap_apply_of_ne_of_ne (fun e => v (by simp [e])) (fun e => v (by simp [e])))
  · intro k
    by_cases v : k = i
    · subst k; simp [s,t]
    by_cases w : k = j
    · subst k; simp [s,t]
    simp [Equiv.swap_apply_of_ne_of_ne v w]

lemma extend (E : Set (Ball r)) (f : E.Finite) (τ : Ball r → Ball r) (u : Set.InjOn τ E)
    (e : ∀ i ∈ E, (τ i).1 = i.1 ∧ (τ i).2.1 = i.2.1) :
    ∃ g : Gr M r, Pure g ∧ ∀ i ∈ E, act g i = τ i := by
  induction E,f using Set.Finite.induction_on with
  | empty => exact ⟨1,turn_one,by simp⟩
  | @insert a s i _ ih =>
    obtain ⟨g,k,l⟩ := ih (u.mono (Set.subset_insert _ _)) (fun b m => e _ (.inr m))
    obtain ⟨y,z⟩ := e a (.inl rfl)
    obtain ⟨h,w,b⟩ := swap (M := M) (act g a) (τ a) ((ring g a).trans y.symm)
      ((pure_iff.mp k a).trans z.symm)
    refine ⟨h*g,show turn (h*g) = 0 by rw [turn_mul,show turn g = 0 from k,
      show turn h = 0 from b,zero_add],?_⟩
    rintro x (rfl|m)
    · rw [act_mul,w,Equiv.swap_apply_left]
    · have r : x ≠ a := by rintro rfl; exact i m
      have n : act g x ≠ τ a := fun p => r (u (.inr m) (.inl rfl) ((l x m).symm.trans p))
      rw [act_mul,w,Equiv.swap_apply_of_ne_of_ne ((act g).injective.ne r) n,l x m]

def Active (r : ℕ) [NeZero r] (p : M) := Prod.fst '' entries r p
lemma active_fin (m : Good r p) : (Active r p).Finite := (fin_entries m).image _
lemma active {p : M} (h : At p i n d) : i ∈ Active r p := ⟨(i,n,d),h,rfl⟩

lemma fresh (f : E.Finite) (s : F.Finite) (A : Set (Ball r)) (t : A.Finite) :
    ∃ g : Gr M r, Pure g ∧ (∀ i ∈ E, act g i = i) ∧ ∀ i ∈ A, i ∉ E → act g i ∉ F := by
  classical
  obtain ⟨N,v⟩ := ((f.union s).image (fun i => i.2.2)).bddAbove
  have large (j : Ball r) (u : j ∈ E ∪ F) : j.2.2 ≤ N := v ⟨j,u,rfl⟩
  let τ (i : Ball r) : Ball r := if i ∈ E then i else (i.1,i.2.1,i.2.2+N+1)
  have out (i : Ball r) (h : i ∉ E) : τ i ∉ E ∪ F := by
    intro b
    have d := large (τ i) b
    simp [τ,h] at d
  have inj : Function.Injective τ := by
    intro i j e
    by_cases b : i ∈ E
    · rw [show τ i = i by simp [τ,b] ] at e
      by_cases c : j ∈ E
      · simpa [τ,c] using e
      · exact (out j c (by rw [← e]; exact .inl b)).elim
    by_cases c : j ∈ E
    · rw [show τ j = j by simp [τ,c] ] at e
      exact (out i b (by rw [e]; exact .inl c)).elim
    simp [τ,b,c] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  obtain ⟨g,v',w⟩ := extend (M := M) (E ∪ A) (f.union t) τ inj.injOn
    (by intro i _; unfold τ; split <;> exact ⟨rfl,rfl⟩)
  exact ⟨g,v',fun i m => by rw [w i (.inl m)]; simp [τ,m],
    fun i m n h => out i n (.inr (w i (.inr m) ▸ h))⟩

def rotation (n : ℕ) (u : ZMod r) : Perm r where
  toFun i := if i.1 = n then (n,i.2.1+u,i.2.2) else i
  invFun i := if i.1 = n then (n,i.2.1-u,i.2.2) else i
  left_inv := by
    rintro ⟨k,s,t⟩; by_cases h : k = n
    · subst k; simp
    · simp [h]
  right_inv := by
    rintro ⟨k,s,t⟩; by_cases h : k = n
    · subst k; simp
    · simp [h]

lemma code_rotation (n : ℕ) (u : ZMod r) : Coded M (rotation n u) := by
  let R (x y : M) := ∃ k i j : M, x = pr k (pr i j) ∧
    ((k ≠ num n ∧ x = y) ∨ ∃ l, k = num n ∧ pr i (pr (color u) l) ∈ pluses M r ∧ y = pr k (pr l j))
  have v : SmallIn (pluses M r) := of_finite (Set.finite_range _)
  refine give_code (R := R) (by unfold R; dfb [dfb_mem v ?_,DfbF.const (Set.mem_univ _)]) ?_
  rintro ⟨k,i,j⟩ ⟨m,s,t⟩
  constructor
  · rintro ⟨a,b,c,e,o⟩
    obtain ⟨rfl,w⟩ := pr_inj.mp e
    obtain ⟨rfl,rfl⟩ := pr_inj.mp w
    rcases o with ⟨l,rfl'⟩|⟨d,l,f,h⟩
    · have y : k ≠ n := fun a => l (a ▸ rfl)
      rw [← ix_inj rfl']
      simp [rotation,y]
    · obtain rfl : k = n := num_inj l
      obtain ⟨z,o⟩ := pr_inj.mp h
      obtain ⟨a,b⟩ := pr_inj.mp o
      rw [← a] at f
      obtain ⟨w,d',v'⟩ := plus_code.mp f
      obtain rfl := color_inj d'
      obtain rfl : m = k := num_inj z
      obtain rfl : t = j := num_inj b
      simp [rotation,v']
  · intro l
    refine ⟨num k,color i,num j,rfl,?_⟩
    rw [← l]
    by_cases v : k = n
    · subst k
      exact .inr ⟨color (i+u),rfl,plus_code.mpr ⟨_,rfl,rfl⟩,by simp [rotation,ix]⟩
    · exact .inl ⟨fun h => v (num_inj h),by simp [rotation,v]⟩

lemma spin (n : ℕ) (u : ZMod r) :
    ∃ g : Gr M r, act g = rotation n u ∧ turn g = fun k => if k = n then u else 0 := by
  apply from_turn (code_rotation _ _)
  rintro ⟨k,s,t⟩; by_cases h : k = n
  · subst k; simp [rotation]
  · simp [rotation,h]

end Arche.Lessons.Astra.LogicSymmetricChoice1.Extend
