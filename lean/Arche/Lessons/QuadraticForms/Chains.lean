import Mathlib
import Arche.Lessons.QuadraticForms.Diagonal

/-! nt.quadratic.invariant.proof: step 1: Witt's chains of binary steps. -/

namespace Arche.Lessons.QuadraticForms.Chains
open Shared Representing Diagonal QuadraticMap Relation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n m : ℕ}

/-- The coefficients differ only at two places `i` and `j`, and there the binary forms are isometric. -/
def Binary (a b : Fin n → K) : Prop :=
  ∃ i j, i ≠ j ∧ (∀ k, k ≠ i → k ≠ j → a k = b k) ∧ (diag ![a i,a j]).Equivalent (diag ![b i,b j])

/-- A binary step between diagonal forms with nonzero coefficients. -/
def Step (a b : Fin n → K) : Prop :=
  (∀ i, a i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧ (Binary a b ∨ ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ)

/-- Diagonal forms that are connected by finitely many binary steps. -/
abbrev Chain (a b : Fin n → K) : Prop := ReflTransGen Step a b

/-- Two places can be moved to the front. -/
lemma front {i j : Fin (n+2)} (h : i ≠ j) : ∃ σ : Equiv.Perm (Fin (n+2)), σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap 0 i
  have nz : τ j ≠ 0 := by
    intro e
    have : τ (τ j) = τ 0 := congrArg τ e
    rw [Equiv.swap_apply_self,Equiv.swap_apply_left] at this
    exact h this.symm
  refine ⟨(Equiv.swap 1 (τ j)).trans τ,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by simp) nz.symm,Equiv.swap_apply_left]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_self]

/-- After a permutation a binary step changes the first two coefficients. -/
lemma binaryFront {a b : Fin n → K} (h : Binary a b) : ∃ (k : ℕ) (e : n = k+2) (σ : Equiv.Perm (Fin n))
    (x y x' y' : K) (r : Fin k → K), (diag ![x,y]).Equivalent (diag ![x',y']) ∧
    (a ∘ σ) ∘ Fin.cast e.symm = Fin.cons x (Fin.cons y r : Fin (k+1) → K) ∧
    (b ∘ σ) ∘ Fin.cast e.symm = Fin.cons x' (Fin.cons y' r : Fin (k+1) → K) := by
  obtain ⟨i,j,ne,same,iso⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by have := i.2; have := j.2; have : i.val ≠ j.val := fun e => ne (Fin.ext e); omega⟩
  obtain ⟨σ,h0,h1⟩ := front ne
  have form (c : Fin (k+2) → K) (c' : Fin k → K) (hc : ∀ l : Fin k, c (σ l.succ.succ) = c' l) :
      (c ∘ σ) ∘ Fin.cast rfl = Fin.cons (c i) (Fin.cons (c j) c' : Fin (k+1) → K) := by
    ext l
    refine Fin.cases (congrArg c h0) (fun l => Fin.cases (congrArg c h1) (fun l => hc l) l) l
  refine ⟨k,rfl,σ,a i,a j,b i,b j,fun l => a (σ l.succ.succ),iso,form a _ fun _ => rfl,form b _ fun l => (same _ ?_ ?_).symm⟩
  · rw [← h0]; exact σ.injective.ne (Fin.succ_ne_zero _)
  · rw [← h1]; exact σ.injective.ne (by rw [← Fin.succ_zero_eq_one]; exact (Fin.succ_injective _).ne (Fin.succ_ne_zero _))

/-- Binary steps are isometries. -/
lemma stepEquivalent {a b : Fin n → K} (h : Step a b) : (diag a).Equivalent (diag b) := by
  obtain ⟨-,-,h | ⟨σ,rfl⟩⟩ := h
  · obtain ⟨k,rfl,σ,x,y,x',y',r,iso,ha,hb⟩ := binaryFront h
    refine (permute a σ).trans (.trans ?_ (permute b σ).symm)
    change (diag ((a ∘ σ) ∘ Fin.cast rfl)).Equivalent (diag ((b ∘ σ) ∘ Fin.cast rfl))
    rw [ha,hb]
    exact pairCongr r iso
  · exact permute a σ

lemma chainEquivalent {a b : Fin n → K} (h : Chain a b) : (diag a).Equivalent (diag b) := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact ih.trans (stepEquivalent s)

lemma chainNe {a b : Fin n → K} (h : Chain a b) (ha : ∀ i, a i ≠ 0) : ∀ i, b i ≠ 0 := by
  induction h with
  | refl => exact ha
  | tail _ s _ => exact s.2.1

/-- A common first coefficient does not disturb a chain. -/
lemma chainCons {t : K} (ht : t ≠ 0) {c d : Fin n → K} (h : Chain c d) :
    Chain (Fin.cons t c : Fin (n+1) → K) (Fin.cons t d) := by
  have nz {c : Fin n → K} (h : ∀ i, c i ≠ 0) (i : Fin (n+1)) : (Fin.cons t c : Fin (n+1) → K) i ≠ 0 :=
    Fin.cases ht h i
  refine ReflTransGen.lift (fun c => (Fin.cons t c : Fin (n+1) → K)) (fun c d s => ?_) _ _ h
  refine ⟨nz s.1,nz s.2.1,?_⟩
  obtain ⟨i,j,ne,same,iso⟩ | ⟨σ,rfl⟩ := s.2.2
  · refine .inl ⟨i.succ,j.succ,(Fin.succ_injective _).ne ne,fun k => ?_,iso⟩
    exact Fin.cases (fun _ _ => rfl) (fun k hi hj => same k (fun e => hi (e ▸ rfl)) (fun e => hj (e ▸ rfl))) k
  · refine .inr ⟨Equiv.Perm.decomposeFin.symm (0,σ),?_⟩
    ext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp

open Classical in
/-- Step 1. Among the forms connected with the first one choose one for which `t` is a combination of as few
coefficients as possible. Then it is one coefficient times a square. -/
lemma fewest (two : (2 : K) ≠ 0) {a : Fin n → K} (ha : ∀ i, a i ≠ 0) {t : K} (ht : t ≠ 0) (h : ∃ x, diag a x = t) :
    ∃ (a' : Fin n → K) (i : Fin n) (s : K), Chain a a' ∧ t = a' i*s^2 := by
  let P (k : ℕ) := ∃ a' x, Chain a a' ∧ diag a' x = t ∧ (Finset.univ.filter fun i => x i ≠ 0).card = k
  have ex : ∃ k, P k := by obtain ⟨x,hx⟩ := h; exact ⟨_,a,x,.refl,hx,rfl⟩
  obtain ⟨a',x,ch,hx,card⟩ := Nat.find_spec ex
  have least (a'' y) (c : Chain a a'') (e : diag a'' y = t) (S : Finset (Fin n)) (hS : ∀ i, y i ≠ 0 → i ∈ S) :
      Nat.find ex ≤ S.card := by
    refine (Nat.find_min' ex ⟨a'',y,c,e,rfl⟩).trans (Finset.card_le_card fun i hi => hS i ?_)
    simpa using hi
  have some : ∃ i, x i ≠ 0 := by
    by_contra! z
    exact ht (by rw [← hx,diag_apply]; simp [z])
  obtain ⟨i,hi⟩ := some
  by_cases single : ∀ j, j ≠ i → x j = 0
  · refine ⟨a',i,x i,ch,?_⟩
    rw [← hx,diag_apply,Finset.sum_eq_single i (fun j _ ne => by rw [single j ne]; ring) (by simp)]
  push Not at single
  obtain ⟨j,ne,hj⟩ := single
  exfalso
  let S := Finset.univ.filter fun i => x i ≠ 0
  have cS : S.card = Nat.find ex := by convert card
  have iS : i ∈ S := by simp [S,hi]
  have jS : j ∈ S.erase i := by simp [S,hj,ne]
  -- the value in terms of the places i, j and the others
  have expand (c y : Fin n → K) : diag c y = c i*y i^2+(c j*y j^2+∑ k ∈ (Finset.univ.erase i).erase j, c k*y k^2) := by
    rw [diag_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩)]
  let c := a' i*x i^2+a' j*x j^2
  by_cases c0 : c = 0
  · -- fewer summands would be enough
    let y := fun k => if k = i ∨ k = j then 0 else x k
    have hy : diag a' y = t := by
      rw [← hx,expand,expand]
      have r : ∑ k ∈ (Finset.univ.erase i).erase j, a' k*y k^2 = ∑ k ∈ (Finset.univ.erase i).erase j, a' k*x k^2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_erase] at hk
        simp [y,hk.1,hk.2.1]
      rw [r]; simp only [y,true_or,or_true,ite_true]
      linear_combination -c0
    have := least a' y ch hy (S.erase i) (fun k hk => by
      simp only [y,ne_eq,ite_eq_left_iff,not_or,Classical.not_imp] at hk
      simp [S,hk.1.1,hk.2])
    have := Finset.card_erase_lt_of_mem iS
    omega
  · -- join the two summands to one coefficient
    have ha' := chainNe ch ha
    obtain ⟨d,hd,iso⟩ := splitValue two (a := ![a' i,a' j]) (fun k => by fin_cases k <;> simp [ha']) c0
      ⟨![x i,x j],pairValue _ _ _ _⟩
    let a'' := fun k => if k = i then c else if k = j then d 0 else a' k
    let y := fun k => if k = i then 1 else if k = j then 0 else x k
    have st : Step a' a'' := by
      refine ⟨ha',fun k => ?_,.inl ⟨i,j,ne.symm,fun k hi hj => by simp [a'',hi,hj],?_⟩⟩
      · by_cases ki : k = i
        · simpa [a'',ki] using c0
        by_cases kj : k = j
        · simpa [a'',kj,ne] using hd 0
        simpa [a'',ki,kj] using ha' k
      · rw [show ![a'' i,a'' j] = Fin.cons c d by
          ext k; fin_cases k <;> simp [a'',ne]]
        exact iso
    have hy : diag a'' y = t := by
      rw [← hx,expand,expand]
      have r : ∑ k ∈ (Finset.univ.erase i).erase j, a'' k*y k^2 = ∑ k ∈ (Finset.univ.erase i).erase j, a' k*x k^2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_erase] at hk
        simp [y,a'',hk.1,hk.2.1]
      rw [r]; simp only [y,a'',ne,ite_true,ite_false,c]; ring
    have := least a'' y (ch.tail st) hy (S.erase j) (fun k hk => by
      by_cases ki : k = i
      · subst ki; simp [S,hi,ne.symm]
      by_cases kj : k = j
      · simp [y,kj,ne] at hk
      simpa [S,kj,y,ki] using hk)
    have := Finset.card_erase_lt_of_mem (Finset.mem_of_mem_erase jS)
    omega

/-- Step 1. The wanted coefficient can be made the first one, if there are at least two. -/
lemma first (two : (2 : K) ≠ 0) {a : Fin (n+2) → K} (ha : ∀ i, a i ≠ 0) {t : K} (ht : t ≠ 0)
    (h : ∃ x, diag a x = t) : ∃ c : Fin (n+1) → K, Chain a (Fin.cons t c) := by
  classical
  obtain ⟨a',i,s,ch,e⟩ := fewest two ha ht h
  have ha' := chainNe ch ha
  have hs : s ≠ 0 := by rintro rfl; exact ht (by rw [e]; ring)
  obtain ⟨j,ne⟩ := exists_ne i
  let b := Function.update a' i t
  have hb (k) : b k ≠ 0 := by
    by_cases ki : k = i
    · subst ki; simpa [b] using ht
    · simpa [b,ki] using ha' k
  have s1 : Step a' b := by
    refine ⟨ha',hb,.inl ⟨i,j,ne.symm,fun k hi _ => by simp [b,hi],?_⟩⟩
    rw [show b i = a' i*s^2 by simp [b,e],show b j = a' j by simp [b,ne]]
    exact (pairScale _ _ hs).symm
  have s2 : Step b (b ∘ Equiv.swap 0 i) := ⟨hb,fun k => hb _,.inr ⟨_,rfl⟩⟩
  refine ⟨Fin.tail (b ∘ Equiv.swap 0 i),?_⟩
  have z : (Fin.cons t (Fin.tail (b ∘ Equiv.swap 0 i)) : Fin (n+2) → K) = b ∘ Equiv.swap 0 i := by
    conv_rhs => rw [← Fin.cons_self_tail (b ∘ Equiv.swap 0 i)]
    congr 1; simp [b]
  rw [z]
  exact (ch.tail s1).tail s2

/-- nt.quadratic.invariant.proof, step 1, for at least two variables (Witt). -/
theorem chain (two : (2 : K) ≠ 0) (a b : Fin (n+2) → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : (diag a).Equivalent (diag b)) : Chain a b := by
  induction n with
  | zero =>
    refine .single ⟨ha,hb,.inl ⟨0,1,by simp,fun k h0 h1 => by
      fin_cases k
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim,?_⟩⟩
    have e (c : Fin 2 → K) : ![c 0,c 1] = c := by ext i; fin_cases i <;> rfl
    rwa [e,e]
  | succ n ih =>
    have value : ∃ x, diag a x = b 0 := by
      refine (valueCongr h _).mpr ⟨Pi.single 0 1,?_⟩
      rw [diag_apply,Finset.sum_eq_single 0 (fun j _ ne => by simp [ne]) (by simp)]; simp
    obtain ⟨c,hc⟩ := first two ha (hb 0) value
    have eb : (Fin.cons (b 0) (Fin.tail b) : Fin (n+3) → K) = b := Fin.cons_self_tail b
    have rest : (diag c).Equivalent (diag (Fin.tail b)) := by
      apply cancelFirst two (hb 0)
      rw [eb]
      exact (chainEquivalent hc).symm.trans h
    have := chainCons (hb 0) (ih c (Fin.tail b) (fun i => chainNe hc ha i.succ) (fun i => hb i.succ) rest)
    rw [eb] at this
    exact hc.trans this

end Arche.Lessons.QuadraticForms.Chains
