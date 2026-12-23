import Mathlib
namespace Arche.Lessons.Games.Fifteen
open Equiv Equiv.Perm

abbrev G := Perm (Fin 16)
-- Snake positions are zero-based. In adjacent rows, vertically aligned
-- indices sum to 7, 15, or 23, respectively.
def edge (i j : (Fin 16)) : Prop :=
  Nat.dist i j = 1 ∨ (i.val / 4 + 1 = j.val / 4 ∧
    i.val + j.val = 8*(i.val/4)+7) ∨ (j.val / 4 + 1 = i.val / 4 ∧
    i.val + j.val = 8*(j.val/4)+7)
inductive Path : (Fin 16) → (Fin 16) → G → Prop
| stay (i) : Path i i 1
| step {i j} (h : edge i j) : Path i j (swap i j)
| cat {i j k p q} : Path i j p → Path j k q → Path i k (q*p)
| back {i j p} : Path i j p → Path j i p⁻¹

def shade (i : (Fin 16)) : ℤˣ := if i.val%2=0 then 1 else -1
lemma parity {i j p} (h : Path i j p) : sign p * shade i = shade j := by
  induction h with
  | stay => simp
  | @step i j a =>
    unfold edge Nat.dist at a
    have ne : i ≠ j := by intro e; subst j; omega
    rw [sign_swap ne]
    unfold shade
    split_ifs <;> first | simp; done | exfalso; omega
  | cat _ _ u v => rw [map_mul,mul_assoc,u,v]
  | back _ u => rw [map_inv,← u,inv_mul_cancel_left]

-- Move the hole n steps from the end without disturbing the order.
def pos (n : ℕ) : (Fin 16) := ⟨15-n,by omega⟩
def snake : ℕ → G
  | 0 => 1
  | n+1 => swap (pos n) (pos (n+1)) * snake n
lemma slide (n : ℕ) (h : n ≤ 15) : Path 15 (pos n) (snake n) := by
  induction n with
  | zero => exact .stay _
  | succ n ih =>
    apply Path.cat (ih (by omega))
    apply Path.step
    left
    simp only [Nat.dist,pos]
    omega

def loop (i j : (Fin 16)) : G := (snake (15-j.val))⁻¹ * (swap i j * snake (15-i.val))
abbrev Plays := Path 15 15
lemma vertical (i j : (Fin 16)) (h : edge i j) : Plays (loop i j) := by
  have s (x : (Fin 16)) : Path 15 x (snake (15-x.val)) := by
    have a := slide (15-x.val) (by omega)
    rw [show pos (15-x.val)=x by ext; simp [pos]; omega] at a
    exact a
  exact ((s i).cat (.step h)).cat (s j).back

def cell (k : ℕ) : (Fin 16) := ⟨k%16, Nat.mod_lt _ (by decide)⟩
def tri (k : ℕ) : G := swap (cell k) (cell (k+1)) *
  swap (cell (k+1)) (cell (k+2))

lemma shift {p : G} {k l : ℕ} (a : Plays p) (b : Plays (tri k))
    (x : p (cell k) = cell l) (y : p (cell (k+1)) = cell (l+1))
    (z : p (cell (k+2)) = cell (l+2)) : Plays (tri l) := by
  have h := (a.back.cat b).cat a
  unfold tri at *
  rw [← mul_assoc, ← mul_assoc, mul_swap_eq_swap_mul p, mul_assoc (swap _ _) p,
    mul_swap_eq_swap_mul p, x,y,z, mul_assoc, mul_assoc, mul_inv_cancel,mul_one] at h
  exact h

lemma order (n : ℕ) (h : n ≤ 15) (x : (Fin 16)) :
    (snake n x).val = if x.val = 15 then 15-n else if x.val < 15-n then x.val else x.val+1 := by
  induction n with
  | zero => simp [snake]; split_ifs <;> omega
  | succ n ih =>
    specialize ih (by omega)
    rw [snake,Perm.mul_apply,swap_apply_def]
    simp only [pos, Fin.ext_iff, apply_ite Fin.val]
    split_ifs at * <;> omega

lemma action (i j x y : (Fin 16)) :
    loop i j x = y ↔
    (if (snake (15-i.val) x).val = i.val then j.val
     else if (snake (15-i.val) x).val = j.val then i.val
     else (snake (15-i.val) x).val) = (snake (15-j.val) y).val := by
  rw [loop,Perm.mul_apply,inv_eq_iff_eq, Perm.mul_apply,swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> simp_all

lemma slideAt (i x : (Fin 16)) : (snake (15-i.val) x).val =
    if x.val = 15 then i.val else if x.val < i.val then x.val else x.val+1 := by
  rw [order _ (by omega),show 15-(15-i.val)=i.val by omega]

lemma cycleAction (i j x y : (Fin 16)) : loop i j x = y ↔
    (let t := if x.val = 15 then i.val else if x.val < i.val then x.val else x.val+1
     (if t = i.val then j.val else if t = j.val then i.val else t) =
       (if y.val = 15 then j.val else if y.val < j.val then y.val else y.val+1)) := by
  rw [action,slideAt,slideAt]
lemma long0 : Plays (loop 0 7) := vertical 0 7 (by unfold edge; decide)
lemma short0 : Plays (tri 2) := by
    have eq : loop 2 5 = tri 2 := by
      apply Equiv.ext
      suffices h : ∀ x : (Fin 16), loop 2 5 x = tri 2 x from h
      simp_rw [cycleAction]
      decide
    rw [← eq]
    exact vertical _ _ (by unfold edge; decide)
lemma p0_1 : Plays (tri 1) := shift long0.back short0
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
lemma p0_0 : Plays (tri 0) := shift long0.back p0_1
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
lemma p0_3 : Plays (tri 3) := shift long0 short0
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
lemma p0_4 : Plays (tri 4) := shift long0 p0_3
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
lemma long4 : Plays (loop 4 11) := vertical 4 11 (by unfold edge; decide)
lemma short4 : Plays (tri 6) := by
    have eq : loop 6 9 = tri 6 := by
      apply Equiv.ext
      suffices h : ∀ x : (Fin 16), loop 6 9 x = tri 6 x from h
      simp_rw [cycleAction]
      decide
    rw [← eq]
    exact vertical _ _ (by unfold edge; decide)
lemma p4_1 : Plays (tri 5) := shift long4.back short4
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
lemma p4_0 : Plays (tri 4) := shift long4.back p4_1
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
lemma p4_3 : Plays (tri 7) := shift long4 short4
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
lemma p4_4 : Plays (tri 8) := shift long4 p4_3
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
lemma long8 : Plays (loop 8 15) := vertical 8 15 (by unfold edge; decide)
lemma short8 : Plays (tri 10) := by
    have eq : loop 10 13 = tri 10 := by
      apply Equiv.ext
      suffices h : ∀ x : (Fin 16), loop 10 13 x = tri 10 x from h
      simp_rw [cycleAction]
      decide
    rw [← eq]
    exact vertical _ _ (by unfold edge; decide)
lemma p8_1 : Plays (tri 9) := shift long8.back short8
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
lemma p8_0 : Plays (tri 8) := shift long8.back p8_1
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
    (by rw [inv_eq_iff_eq,eq_comm,cycleAction]; decide)
lemma p8_3 : Plays (tri 11) := shift long8 short8
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
lemma p8_4 : Plays (tri 12) := shift long8 p8_3
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
    (by rw [cycleAction]; decide)
lemma consecutive (k : ℕ) (hk : k ≤ 12) : Plays (tri k) := by
  interval_cases k
  · exact p0_0
  · exact p0_1
  · exact short0
  · exact p0_3
  · exact p4_0
  · exact p4_1
  · exact short4
  · exact p4_3
  · exact p8_0
  · exact p8_1
  · exact short8
  · exact p8_3
  · exact p8_4

def Fixes (p : G) (k : ℕ) := ∀ i : (Fin 16), i.val < k ∨ i = 15 → p i = i
lemma cellVal {n : ℕ} (h : n < 16) : (cell n).val = n := Nat.mod_eq_of_lt h
lemma untouched {k n : ℕ} (l : k ≤ n) (u : n ≤ 12) : Fixes (tri n) k := by
  intro i hi
  have a := cellVal (n:=n) (by omega)
  have b := cellVal (n:=n+1) (by omega)
  have c := cellVal (n:=n+2) (by omega)
  unfold tri
  simp only [Perm.mul_apply,swap_apply_def]
  split_ifs <;> omega

lemma bring (k n : ℕ) (hk : k ≤ 12) (l : k ≤ n) (u : n < 15) :
    ∃ p, Plays p ∧ Fixes p k ∧ p (cell n) = cell k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases eq : n=k
    · subst n
      exact ⟨1,.stay _, fun _ _ => rfl,rfl⟩
    by_cases step : n=k+1
    · subst n
      refine ⟨(tri k)⁻¹,(consecutive k hk).back,fun i hi => ?_,?_⟩
      · exact inv_eq_iff_eq.mpr (untouched le_rfl hk i hi).symm
      · apply inv_eq_iff_eq.mpr
        have a := cellVal (n:=k) (by omega)
        have b := cellVal (n:=k+1) (by omega)
        have c := cellVal (n:=k+2) (by omega)
        simp only [tri,Perm.mul_apply,swap_apply_def]
        split_ifs <;> omega
    obtain ⟨p,hp,f,e⟩ := ih (n-2) (by omega) (by omega) (by omega)
    refine ⟨p * tri (n-2),(consecutive _ (by omega)).cat hp,?_,?_⟩
    · intro i hi
      rw [Perm.mul_apply,untouched (by omega : k ≤ n-2) (by omega) i hi,f i hi]
    · rw [Perm.mul_apply,tri, Perm.mul_apply,show n-2+2=n by omega,swap_apply_right,
        swap_apply_right,e]

lemma lastTwo (p : G) (f : Fixes p 13) (e : sign p = 1) : p = 1 := by
  have left (i : (Fin 16)) (h : i = 13 ∨ i = 14) : p i = 13 ∨ p i = 14 := by
    by_contra! a
    have := p.injective (f (p i) (by omega))
    omega
  have a := left 13 (by simp)
  have b := left 14 (by simp)
  have ne : p 13 ≠ p 14 := p.injective.ne (by decide)
  by_cases q : p 13 = 13
  · have r : p 14 = 14 := by grind
    apply Equiv.ext
    intro i
    by_cases h : i.val < 13 ∨ i = 15
    · exact f i h
    rcases (show i = 13 ∨ i = 14 by omega) with rfl|rfl <;> assumption
  have t : p = swap 13 14 := by
    apply Equiv.ext
    intro i
    by_cases h : i.val < 13 ∨ i = 15
    · rw [f i h,swap_apply_of_ne_of_ne (by omega) (by omega)]
    rcases (show i = 13 ∨ i = 14 by omega) with rfl|rfl
    · rw [swap_apply_left]; grind
    · rw [swap_apply_right]; grind
  rw [t,sign_swap (by decide)] at e
  exact absurd e (by decide)

lemma sort (k : ℕ) (hk : k ≤ 13) (p : G) (f : Fixes p k) (e : sign p = 1) : Plays p := by
  by_cases done : k=13
  · subst k
    rw [lastTwo p f e]
    exact .stay _
  let x := p (cell k)
  have a := cellVal (n:=k) (by omega)
  have outside : ¬(x.val < k ∨ x=15) := by
    intro g
    have eq : x = cell k := p.injective (f x g)
    rw [eq] at g
    omega
  obtain ⟨q,hq,b,m⟩ := bring k x.val (by omega) (by omega) (by omega)
  rw [show cell x.val=x by ext; exact cellVal x.isLt] at m
  have fixed : Fixes (q*p) (k+1) := by
    intro i hi
    rw [Perm.mul_apply]
    by_cases h : i.val < k ∨ i=15
    · rw [f i h,b i h]
    rw [show i=cell k by omega]
    exact m
  have sq : sign q = 1 := mul_right_cancel (by rw [parity hq,one_mul])
  have sorted := sort (k+1) (by omega) (q*p) fixed (by rw [map_mul,sq,e,one_mul])
  simpa using sorted.cat hq.back
termination_by 13-k

/-- comb.games.fifteen.proof. The lower right hole is snake index 12.
The relative permutation of all objects fixes it. -/
theorem fifteen (p : G) (hole : p 12 = 12) : Path 12 12 p ↔ sign p = 1 := by
  constructor
  · intro h
    exact mul_right_cancel (by rw [parity h,one_mul])
  intro e
  have s : Path 15 12 (snake 3) := slide 3 (by decide)
  have move : snake 3 15 = 12 := by decide
  have fix : Fixes ((snake 3)⁻¹ * p * snake 3) 0 := by
    intro i hi
    rw [show i=15 by omega,Perm.mul_apply,move,Perm.mul_apply,hole,← move]
    simp
  have even : sign ((snake 3)⁻¹ * p * snake 3) = 1 := by simp [e]
  have play := sort 0 (by decide) _ fix even
  simpa [mul_assoc] using (s.back.cat play).cat s
end Arche.Lessons.Games.Fifteen
