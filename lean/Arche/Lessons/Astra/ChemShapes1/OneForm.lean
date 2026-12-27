import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ChemShapes1.OneForm
open Matrix Equiv Equiv.Perm
abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev I := Fin 4
abbrev S := Perm I

def d (x y : V) := (x-y) ⬝ᵥ (x-y)
def Regular (P : I → V) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → d (P i) (P j) = r
def Moves (P : I → V) (σ : S) (A : M) (u : V) : Prop :=
  Aᵀ * A = 1 ∧ ∀ i, A *ᵥ P i + u = P (σ i)
def acts (P : I → V) (proper : Bool) : Set S :=
  {σ | ∃ A u, Moves P σ A u ∧ (proper = true → A.det = 1)}
def PairTransitive (P : I → V) : Prop :=
  ∀ i j k l, i ≠ j → k ≠ l →
    ∃ σ ∈ acts P false, (σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k)

lemma keep {P : I → V} {σ : S} {A : M} {u : V} (h : Moves P σ A u) (i j : I) :
    d (P (σ i)) (P (σ j)) = d (P i) (P j) := by
  unfold d
  rw [← h.2,← h.2,add_sub_add_right_eq_sub,← mulVec_sub,← vecMul_transpose A,
    ← dotProduct_mulVec, vecMul_transpose,mulVec_mulVec,h.1,one_mulVec]

lemma first {P : I → V} (inj : Function.Injective P) (h : PairTransitive P) : Regular P := by
  refine ⟨d (P 0) (P 1),?_,?_⟩
  · simpa [d] using dotProduct_self_star_pos_iff.mpr (sub_ne_zero.mpr (inj.ne (by decide : (0:I) ≠ 1)))
  intro i j ne
  obtain ⟨σ,⟨A,u,e,_⟩,h⟩ := h i j 0 1 ne (by decide)
  rw [← keep e i j]
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
  unfold d
  rw [← neg_sub (P 0), dotProduct_neg,neg_dotProduct,neg_neg]

lemma mirror (a : V) (r : ℝ) (hr : 0 < r) (ha : a ⬝ᵥ a = r) :
    let F : M := 1 - (2/r) • vecMulVec a a
    Fᵀ * F = 1 ∧ F.det = -1 ∧ ∀ x, F *ᵥ x = x - ((2/r)*(a ⬝ᵥ x)) • a := by
  have z : 2 / r * r = 2 := div_mul_cancel₀ _ hr.ne'
  refine ⟨?_,?_,?_⟩
  · rw [transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec,
      sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      vecMulVec_mul_vecMulVec,ha,vecMulVec_smul,smul_smul (2/r) r,z]
    module
  · suffices (1 - (2/r) • vecMulVec a a).det = 1 - (2/r)*(a ⬝ᵥ a) by
      rw [this,ha,z]; norm_num
    generalize 2/r = c
    simp [det_fin_three,vecMulVec_apply,dotProduct,Fin.sum_univ_three]
    ring
  · intro x
    rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
    ext i
    simp [mul_assoc]

lemma exchange {P : I → V} (reg : Regular P) (i j : I) (h : i ≠ j) :
    ∃ A u, Moves P (swap i j) A u ∧ A.det = -1 := by
  obtain ⟨r,hr,w⟩ := reg
  let a := P i - P j
  let A : M := 1 - (2/r) • vecMulVec a a
  have ha : a ⬝ᵥ a = r := w i j h
  obtain ⟨o,f,m⟩ := mirror a r hr ha
  refine ⟨A,P j - A *ᵥ P i,⟨o,?_⟩,f⟩
  intro k
  rw [add_sub_left_comm,← mulVec_sub]
  change P j + ((1 - (2/r) • vecMulVec a a) *ᵥ _) = _
  rw [m]
  by_cases x : k = i
  · subst k; simp
  by_cases y : k = j
  · subst k
    rw [swap_apply_right,← neg_sub (P i),dotProduct_neg,show P i - P j = a from rfl,
      ha,mul_neg,div_mul_cancel₀ _ hr.ne']
    unfold a
    module
  have s : a ⬝ᵥ (P k - P i) = -r/2 := by
    have t := w k i x
    have u := w k j y
    unfold d at t u
    rw [show P k - P j = a + (P k - P i) by unfold a; abel,
      add_dotProduct,dotProduct_add,dotProduct_add,ha,t,dotProduct_comm (P k-P i) a] at u
    linarith
  rw [swap_apply_of_ne_of_ne x y,s,show 2/r*(-r/2) = -1 by field_simp]
  unfold a
  module

def edges (P : I → V) : M := Matrix.of (fun i j => (P j.succ - P 0) i)

lemma full {P : I → V} (reg : Regular P) : (edges P).det ≠ 0 := by
  obtain ⟨r,hr,w⟩ := reg
  have e : (edges P)ᵀ * edges P = Matrix.of (fun i j : Fin 3 => if i = j then r else r/2) := by
    ext i j
    change (P i.succ - P 0) ⬝ᵥ (P j.succ - P 0) = if i = j then r else r/2
    by_cases eq : i = j
    · subst i; rw [ite_eq_left rfl]; exact w _ _ (Fin.succ_ne_zero j)
    rw [ite_eq_right eq]
    have a := w i.succ 0 (Fin.succ_ne_zero _)
    have b := w j.succ 0 (Fin.succ_ne_zero _)
    have c := w i.succ j.succ (by simpa using eq)
    unfold d at *
    rw [show P i.succ - P j.succ = P i.succ - P 0 - (P j.succ - P 0) by abel,
      sub_dotProduct,dotProduct_sub,dotProduct_sub (P j.succ-P 0),a,b,dotProduct_comm (P j.succ-P 0)] at c
    linarith
  have k := congrArg Matrix.det e
  rw [det_mul,det_transpose] at k
  intro u
  rw [u,zero_mul] at k
  norm_num [det_fin_three] at k
  nlinarith [pow_pos hr 3]

lemma unique {P : I → V} (reg : Regular P) {σ : S} {A B : M} {u w : V}
    (h : Moves P σ A u) (g : Moves P σ B w) : A = B := by
  have e : A * edges P = B * edges P := by
    ext i j
    have eq := congrArg₂ (· - ·) ((h.2 j.succ).trans (g.2 j.succ).symm)
      ((h.2 0).trans (g.2 0).symm)
    simp only [add_sub_add_right_eq_sub,← mulVec_sub] at eq
    exact congrFun eq i
  simpa only [Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (full reg)),mul_one]
    using congrArg (· * (edges P)⁻¹) e

lemma signed {P : I → V} (reg : Regular P) (σ : S) :
    ∃ A u, Moves P σ A u ∧ A.det = ((sign σ : ℤˣ) : ℤ) := by
  induction σ using swap_induction_on with
  | one => exact ⟨1,0,by simp [Moves],by simp⟩
  | swap_mul σ i j h ih =>
    obtain ⟨A,u,a,d⟩ := exchange reg i j h
    obtain ⟨B,w,b,f⟩ := ih
    refine ⟨A*B,A *ᵥ w + u,⟨?_,?_⟩,?_⟩
    · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,a.1,one_mul,b.1]
    · intro k
      rw [← mulVec_mulVec, ← add_assoc, ← mulVec_add,b.2,a.2]
      rfl
    · rw [det_mul,d,f,map_mul,sign_swap h]
      simp

lemma tetra {P : I → V} (reg : Regular P) :
    acts P false = Set.univ ∧ acts P true = alternatingGroup I ∧ PairTransitive P ∧
    ∀ σ A u, Moves P σ A u → A.det = -1 → σ ∉ acts P true := by
  have all : acts P false = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro σ
    obtain ⟨A,u,e,_⟩ := signed reg σ
    exact ⟨A,u,e,by simp⟩
  refine ⟨all,?_,?_,?_⟩
  · ext σ
    obtain ⟨A,u,e,h⟩ := signed reg σ
    change _ ↔ σ ∈ alternatingGroup I
    rw [mem_alternatingGroup]
    constructor
    · rintro ⟨B,w,g,a⟩
      rw [unique reg e g,a rfl] at h
      rcases Int.units_eq_one_or (sign σ) with n|n
      · exact n
      · rw [n] at h; norm_num at h
    · intro n
      exact ⟨A,u,e,fun _ => by rw [h,n]; norm_num⟩
  · intro i j k l x y
    let a := swap i k
    have z : a j ≠ k := by simpa [a] using a.injective.ne x.symm
    exact ⟨swap (a j) l * a, by rw [all]; trivial, .inl
      ⟨by rw [Perm.mul_apply,show a i = k from swap_apply_left _ _,swap_apply_of_ne_of_ne z.symm y],
       by simp⟩⟩
  · rintro σ A u h d ⟨B,w,e,f⟩
    rw [unique reg h e,f rfl] at d
    norm_num at d

lemma product {P : I → V} {b : Bool} {σ τ : S} (h : σ ∈ acts P b) (g : τ ∈ acts P b) :
    σ * τ ∈ acts P b := by
  obtain ⟨A,u,a,d⟩ := h
  obtain ⟨B,w,e,f⟩ := g
  refine ⟨A*B,A *ᵥ w + u,⟨?_,?_⟩,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,a.1,one_mul,e.1]
  · intro k
    rw [← mulVec_mulVec, ← add_assoc, ← mulVec_add,e.2,a.2]
    rfl
  · intro t
    rw [det_mul,d t,f t,one_mul]

def group (P : I → V) (b : Bool) : Subgroup S where
  carrier := acts P b
  one_mem' := ⟨1,0,by simp [Moves], by simp⟩
  mul_mem' := product
  inv_mem' := by
    rintro σ ⟨A,u,a,d⟩
    refine ⟨Aᵀ,-(Aᵀ *ᵥ u),⟨?_,?_⟩,by simpa using d⟩
    · rw [transpose_transpose]
      exact mul_eq_one_comm.mp a.1
    · intro i
      have q := a.2 (σ⁻¹ i)
      simp at q
      rw [← q,mulVec_add,mulVec_mulVec,a.1,one_mulVec,add_neg_cancel_right]
      rfl

-- Four distinct labels amount to a bijection of places with label numbers.
-- They form left cosets under precomposition (the action is free).
def forms (P : I → V) (b : Bool) := Nat.card (S ⧸ group P b)

lemma count {P : I → V} {b : Bool} :
    forms P b * (acts P b).ncard = 24 := by
  have m := (group P b).index_mul_card
  rw [Nat.card_perm,Nat.card_fin] at m
  rw [← Nat.card_coe_set_eq]
  exact m

def square (r : ℝ) : I → V := ![![r,0,0],![0,r,0],![-r,0,0],![0,-r,0]]
def shift (k : I) : S := Equiv.addLeft k
def flip (k : I) : S := (Equiv.neg I).trans (shift k)
def D : Set S := Set.range shift ∪ Set.range flip

lemma squareAll (r : ℝ) : D ⊆ acts (square r) true := by
  have a : shift 1 ∈ acts (square r) true := by
    refine ⟨!![0,-1,0;1,0,0;0,0,1],0,⟨?_,?_⟩,by norm_num [det_fin_three]⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]
    · intro i; ext j; fin_cases i <;> fin_cases j <;> norm_num [shift,square]
  have b : flip 0 ∈ acts (square r) true := by
    refine ⟨!![1,0,0;0,-1,0;0,0,-1],0,⟨?_,?_⟩,by norm_num [det_fin_three]⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]
    · intro i; ext j; fin_cases i <;> fin_cases j <;> norm_num [flip,shift,square]
  have s (k : I) : shift k ∈ acts (square r) true := by
    have e : ∀ k : I, shift k = shift 1 ^ k.val := by decide
    rw [e]
    exact (group (square r) true).pow_mem a _
  rintro _ (⟨k,rfl⟩|⟨k,rfl⟩)
  · exact s k
  · rw [(by decide : ∀ k, flip k = shift k * flip 0) k]
    exact product (s _) b

lemma diameter {r : ℝ} (hr : 0 < r) (i j : I) :
    d (square r i) (square r j) = 4*r^2 ↔ j = i + 2 := by
  have e := sq_pos_of_pos hr
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [d,square,dotProduct,Fin.sum_univ_three] <;> linarith

lemma squareActs {r : ℝ} (hr : 0 < r) (b : Bool) : acts (square r) b = D := by
  have op (σ : S) (h : σ ∈ acts (square r) b) (i : I) : σ (i+2) = σ i+2 := by
    obtain ⟨_,_,g,_⟩ := h
    rw [← diameter hr, keep g,diameter hr]
  apply Set.Subset.antisymm
  · intro σ h
    have e : σ 1 = σ 0 + 1 ∨ σ 1 = σ 0 - 1 := by
      have n := σ.injective.ne (show (1:I) ≠ 2 by decide)
      rw [show (2:I) = 0+2 by rfl,op σ h] at n
      exact (by decide : ∀ i j : I, j ≠ i → j ≠ i+2 → j = i+1 ∨ j = i-1) _ _
        (σ.injective.ne (by decide)) n
    have u := op σ h 0
    have w := op σ h 1
    change σ 2 = _ at u
    change σ 3 = _ at w
    rcases e with e|e
    · refine .inl ⟨σ 0,?_⟩
      ext i : 1
      fin_cases i <;> norm_num [shift,e,u,w,add_assoc]
    · refine .inr ⟨σ 0,?_⟩
      ext i : 1
      fin_cases i <;> norm_num [flip,shift,e,u,w,sub_eq_add_neg,add_assoc] <;> decide
  · intro σ h
    obtain ⟨A,u,g,q⟩ := squareAll r h
    exact ⟨A,u,g,fun _ => q rfl⟩

lemma dSize : D.ncard = 8 := by
  have hs : Function.Injective shift := by unfold Function.Injective; decide
  have hf : Function.Injective flip := by unfold Function.Injective; decide
  have neq : ∀ a b, shift a ≠ flip b := by decide
  have dis : Disjoint (Set.range shift) (Set.range flip) :=
    Set.disjoint_left.mpr (by rintro _ ⟨a,rfl⟩ ⟨b,e⟩; exact neq a b e.symm)
  rw [D,Set.ncard_union_eq dis,Set.ncard_range_of_injective hs,Set.ncard_range_of_injective hf]
  simp [I]

def pairClass (T : Set S) (i j : I) := {q : I × I |
  ∃ σ ∈ T, (σ i = q.1 ∧ σ j = q.2) ∨ (σ i = q.2 ∧ σ j = q.1)}
def pairs (T : Set S) := {C | ∃ i j, i ≠ j ∧ C = pairClass T i j}

lemma tetraPairs {P : I → V} (reg : Regular P) (b : Bool) :
    (pairs (acts P b)).ncard = 1 := by
  let C : Set (I × I) := {q | q.1 ≠ q.2}
  suffices pairs (acts P b) = {C} by rw [this,Set.ncard_singleton]
  have all (i j : I) (ne : i ≠ j) : pairClass (acts P b) i j = C := by
    ext ⟨k,l⟩
    change (∃ σ ∈ acts P b, (σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k)) ↔ k ≠ l
    constructor
    · rintro ⟨σ,_,h⟩
      have n := σ.injective.ne ne
      grind
    · intro y
      obtain ⟨σ,_,a⟩ := (tetra reg).2.2.1 i j k l ne y
      obtain ⟨A,u,h,d⟩ := signed reg σ
      rcases Int.units_eq_one_or (sign σ) with e|e
      · exact ⟨σ,⟨A,u,h,by rw [d,e]; norm_num⟩,a⟩
      · obtain ⟨B,w,g,f⟩ := signed reg (σ * swap i j)
        rw [map_mul,e,sign_swap ne] at f
        refine ⟨_,⟨B,w,g,by rw [f]; norm_num⟩,?_⟩
        simp only [Perm.mul_apply,swap_apply_left,swap_apply_right]
        tauto
  ext Z
  exact ⟨fun ⟨i,j,ne,e⟩ => e.trans (all i j ne),
    fun e => ⟨0,1,by decide,(show Z = C from e).trans (all _ _ (by decide)).symm⟩⟩

lemma squarePairs : (pairs D).ncard = 2 := by
  let A : Set (I × I) := {q | q.1 ≠ q.2 ∧ q.2 ≠ q.1 + 2}
  let B : Set (I × I) := {q | q.1 ≠ q.2 ∧ q.2 = q.1 + 2}
  have ne : A ≠ B := by
    intro h
    have p : (0,1) ∈ A := by change (0:I) ≠ 1 ∧ (1:I) ≠ 0+2; decide
    rw [h] at p
    exact (by decide : (1:I) ≠ 0+2) p.2
  have m : ∀ i j k l : I, i ≠ j →
      (((∃ a, shift a i = k ∧ shift a j = l) ∨ (∃ a, flip a i = k ∧ flip a j = l)) ↔
        k ≠ l ∧ (j = i+2 ↔ l = k+2)) := by decide
  have c (i j : I) (e : i ≠ j) : pairClass D i j = if j = i+2 then B else A := by
    ext ⟨k,l⟩
    have v : (k,l) ∈ pairClass D i j ↔ k ≠ l ∧ (j = i+2 ↔ l = k+2) := by
      constructor
      · rintro ⟨σ,h,q⟩
        have w : σ i ≠ σ j ∧ (j = i+2 ↔ σ j = σ i+2) := by
          apply (m _ _ _ _ e).mp
          rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
          · exact .inl ⟨a,rfl,rfl⟩
          · exact .inr ⟨a,rfl,rfl⟩
        change (σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k) at q
        have s : k = l+2 ↔ l = k+2 := (by decide : ∀ k l : I, k = l+2 ↔ l = k+2) k l
        grind
      · intro q
        rcases (m i j k l e).mpr q with ⟨a,g⟩|⟨a,g⟩
        · exact ⟨_,.inl ⟨a,rfl⟩,.inl g⟩
        · exact ⟨_,.inr ⟨a,rfl⟩,.inl g⟩
    rw [v]; split <;> simp_all only [Set.mem_ofPred_eq,A,B] <;> tauto
  suffices pairs D = {A,B} by rw [this,Set.ncard_pair ne]
  ext C
  constructor
  · rintro ⟨i,j,h,rfl⟩
    rw [c i j h]; split <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact ⟨0,1,by decide,by rw [c 0 1 (by decide),ite_eq_right (by decide)]⟩
    · exact ⟨0,2,by decide,by rw [c 0 2 (by decide),ite_eq_left (by decide)]⟩

def same (P : I → V) (p q : S) : Prop :=
  (QuotientGroup.mk p : S ⧸ group P true) = QuotientGroup.mk q

theorem certificate :
    (∀ P : I → V, Function.Injective P → PairTransitive P → Regular P) ∧
    (∀ P : I → V, Regular P →
      PairTransitive P ∧ (∀ b, (pairs (acts P b)).ncard = 1) ∧
      (acts P false).ncard = 24 ∧ (acts P true).ncard = 12 ∧
      forms P false = 1 ∧ forms P true = 2 ∧
      (∃ σ A u, Moves P σ A u ∧ A.det = -1) ∧
      (∀ p σ A u, Moves P σ A u → A.det = -1 → ¬ same P p (p * σ))) ∧
    ∀ r : ℝ, 0 < r →
      (∀ b, (pairs (acts (square r) b)).ncard = 2 ∧
        (acts (square r) b).ncard = 8 ∧ forms (square r) b = 3) ∧
      ∀ p σ A u, Moves (square r) σ A u → same (square r) p (p * σ) := by
  refine ⟨fun _ => first,?_,?_⟩
  · intro P h
    obtain ⟨a,b,c,e⟩ := tetra h
    have m : (acts P false).ncard = 24 := by
      rw [a,Set.ncard_univ,Nat.card_perm,Nat.card_fin]; rfl
    have n : (acts P true).ncard = 12 := by
      rw [b,← Nat.card_coe_set_eq]
      have t := (alternatingGroup I).index_mul_card
      rw [alternatingGroup.index_eq_two,Nat.card_perm,Nat.card_fin] at t
      change Nat.card (alternatingGroup I) = 12
      change 2 * Nat.card (alternatingGroup I) = 24 at t
      omega
    have f := count (P := P) (b := false)
    have g := count (P := P) (b := true)
    rw [m] at f
    rw [n] at g
    refine ⟨c,tetraPairs h,m,n,by omega,by omega,⟨_,exchange h 0 1 (by decide)⟩,?_⟩
    intro p σ A u w z
    rw [same,QuotientGroup.eq,inv_mul_cancel_left]
    exact e _ _ _ w z
  · intro r h
    constructor
    · intro b
      have n : (acts (square r) b).ncard = 8 := by rw [squareActs h b,dSize]
      have m := count (P := square r) (b := b)
      rw [n] at m
      exact ⟨by rw [squareActs h b,squarePairs],n,by omega⟩
    · intro p σ A u m
      rw [same,QuotientGroup.eq,inv_mul_cancel_left]
      change σ ∈ acts (square r) true
      rw [squareActs h,← squareActs h false]
      exact ⟨_,_,m,by simp⟩
end Arche.Lessons.Astra.ChemShapes1.OneForm
