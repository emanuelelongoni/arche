import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Shared
namespace Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Levels
open Shared
open Matrix Subgroup
open scoped MatrixGroups commutatorElement
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers
variable {F : Type*} [Field F] {n k m i j : ℕ}


abbrev row (a : Fin (n-(k+1))) : Fin n := ⟨a.val,by omega⟩
abbrev col (a : Fin (n-(k+1))) : Fin n := ⟨a.val+(k+1),by omega⟩

def read (F : Type*) [Field F] (n k : ℕ) :
    level F n (k+1) →* Multiplicative (Fin (n-(k+1)) → F) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (fun a => V g.val (row a) (col a)))
    (fun g h => congrArg Multiplicative.ofAdd (funext fun _ => entry g.property h.property _ _ rfl))

lemma onto : Function.Surjective (read F n k) := by
  intro c
  let A : M F n := Matrix.of fun i j =>
    if h : i.val < n-(k+1) then
      (if j.val = i.val+(k+1) then c.toAdd ⟨i.val,h⟩ else 0) else 0
  have h : Gap (k+1) A := by
    intro a b l
    simp [A,l.ne]
  obtain ⟨g,hg,e⟩ := realise A h (by omega)
  refine ⟨⟨g,hg⟩,Multiplicative.toAdd.injective (funext fun i => ?_)⟩
  change V g (row i) (col i) = c.toAdd i
  have ne : row i ≠ col i := fun e => by
    have h := congrArg Fin.val e; simp at h
  rw [e,Matrix.add_apply,one_apply_ne ne,zero_add]
  simp [A,row,col]

lemma kernel : (read F n k).ker = (level F n (k+2)).subgroupOf (level F n (k+1)) := by
  ext g
  rw [MonoidHom.mem_ker]
  change _ ↔ Gap (k+2) (V g.val - 1)
  constructor
  · intro h a b l
    by_cases e : b.val = a.val+(k+1)
    · have t := congrFun (congrArg Multiplicative.toAdd h) ⟨a.val,by omega⟩
      have ne : a ≠ b := by omega
      change V g.val a ⟨a.val+(k+1),_⟩ = 0 at t
      rw [show (⟨a.val+(k+1),_⟩ : Fin n) = b from Fin.ext e.symm] at t
      simp [t,ne]
    exact level_mem.mp g.property a b (by omega)
  · intro h
    apply Multiplicative.toAdd.injective
    funext a
    have t := h (row a) (col a) (by simp)
    have ne : row a ≠ col a := by simp [row,col]
    change V g.val (row a) (col a) = 0
    simpa [ne] using t

lemma card_step [Finite F] : Nat.card (level F n (k+1)) =
    Nat.card (level F n (k+2)) * (Nat.card F)^(n-(k+1)) := by
  have h := card_ker_mul_card_of_surjective (f := read F n k) onto
  rw [kernel,Nat.card_congr (subgroupOfEquivOfLe (incl (Nat.le_succ (k+1)))).toEquiv] at h
  rw [← h,Nat.card_congr Multiplicative.toAdd,Nat.card_fun,Nat.card_fin]

lemma count [Finite F] (n k : ℕ) (hk : 1 ≤ k) :
    Nat.card (level F n k) = (Nat.card F)^((n-k)*(n-k+1)/2) := by
  by_cases h : k ≤ n
  · revert hk
    refine Nat.decreasingInduction (motive := fun k _ => 1 ≤ k →
      Nat.card (level F n k) = (Nat.card F)^((n-k)*(n-k+1)/2)) ?_ ?_ h
    · rintro (_|k) h ih hk
      · omega
      rw [card_step,ih (by omega),← pow_add]
      have l : n-(k+1) = n-(k+2)+1 := by omega
      rw [l]
      congr 1
      generalize n-(k+2) = a
      rw [show (a+1)*(a+1+1) = a*(a+1)+2*(a+1) by ring]
      omega
    · intro _
      simp [last F le_rfl]
  · simp [last F (by omega : n ≤ k),Nat.sub_eq_zero_of_le (show n ≤ k by omega)]

abbrev B (F : Type*) [Field F] (n : ℕ) := Arche.Lessons.Astra.LinearGlAndSl1.Shared.B n F

def inside (F : Type*) [Field F] (n k : ℕ) : Subgroup (B F n) :=
  ((level F n k).map (U F n).subtype).subgroupOf (B F n)

lemma inside_iff (hk : 1 ≤ k) (g : B F n) : g ∈ inside F n k ↔ Gap k (g.val.val - 1) := by
  constructor
  · rintro ⟨x,hx,e⟩
    change x.val = g.val at e
    rw [← e]; exact hx
  · intro h
    exact ⟨⟨g.val,(gap_iff g.val).mp (h.weaken hk)⟩,h,rfl⟩

lemma normalB (hk : 1 ≤ k) : (inside F n k).Normal := by
  constructor
  intro x hx b
  rw [inside_iff hk] at hx ⊢
  have up (g : B F n) : Gap 0 g.val.val := fun i j l => g.property i j (by omega)
  have a := ((up b).mul hx).mul (up b⁻¹)
  rw [Nat.zero_add,Nat.add_zero] at a
  change Gap k (b.val.val * x.val.val * (b⁻¹).val.val - 1)
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,show b.val.val * (b⁻¹).val.val = 1 from
    b.val.val_inv] at a

theorem certificate (n : ℕ) (F : Type*) [Field F] (_hn : 1 ≤ n) :
    (∀ i j : ℕ, ∀ A B : M F n, Gap i A → Gap j B → Gap (i+j) (A*B)) ∧
    (∀ i : ℕ, ∀ A B : M F n, Gap i A → Gap i B → Gap i (A+B)) ∧
    (∀ i ≥ n, ∀ A : M F n, Gap i A → A = 0) ∧
    level F n 1 = ⊤ ∧ level F n n = ⊥ ∧
    (∀ k ≥ 1, (∀ A : M F n, Gap k A ↔ ∃ g ∈ level F n k, V g = 1+A) ∧
      (∀ g : B F n, g ∈ inside F n k ↔ Gap k (g.val.val - 1)) ∧
      (inside F n k).Normal ∧ level F n (k+1) ≤ level F n k ∧
      (level F n k = ⊥ ↔ n ≤ k) ∧ level F n k = closure (elementary F n k) ∧
      (Finite F → Nat.card (level F n k) = (Nat.card F)^((n-k)*(n-k+1)/2))) ∧
    (∀ k : ℕ, (∀ g : level F n (k+1), ∀ a : Fin (n-(k+1)),
        (read F n k g).toAdd a = (V g.val - 1) (row a) (col a)) ∧
      Function.Surjective (read F n k) ∧
      (read F n k).ker = (level F n (k+2)).subgroupOf (level F n (k+1)) ∧
      Nonempty ((level F n (k+1) ⧸ (read F n k).ker) ≃*
        Multiplicative (Fin (n-(k+1)) → F))) := by
  refine ⟨fun _ _ _ _ x y => x.mul y, fun _ _ _ x y => x.add y,fun _ l _ h => h.zero l,
    first F n,last F le_rfl,fun k hk => ⟨fun A => ⟨fun h => realise A h hk,?_⟩,
      inside_iff hk,normalB hk,incl (by omega),top_test F n k hk,generators F n k hk,
      fun _ => count n k hk⟩,fun k => ⟨?_,onto,kernel,
      ⟨QuotientGroup.quotientKerEquivOfSurjective _ onto⟩⟩⟩
  · rintro ⟨g,hg,e⟩
    rw [level_mem,e,add_sub_cancel_left] at hg
    exact hg
  · intro g a
    have ne : row a ≠ col a := fun e => by have := congrArg Fin.val e; simp at this
    rw [Matrix.sub_apply,one_apply_ne ne,sub_zero]
    rfl

end Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Levels
