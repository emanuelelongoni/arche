import Mathlib
import Arche.Lessons.Designs.Parameters
import Arche.Lessons.Designs.Design

namespace Arche.Lessons.Designs.Steiner
open Finset Arche.Lessons.Designs.Design
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X] {t k l : ℕ}
open Arche.Lessons.Designs.Parameters

def STS (v : ℕ) := ∃ X J : Type, ∃ _ : Fintype X, ∃ _ : Fintype J,
  ∃ _ : DecidableEq X, Fintype.card X = v ∧ Nonempty (Family X J 2 3 1)

lemma exactCover (B : J → Finset X) (size : ∀ j, (B j).card = 3)
    (cover : ∀ x y, x ≠ y → ∃ j, x ∈ B j ∧ y ∈ B j)
    (count : Fintype.card J * 6 = Fintype.card X * (Fintype.card X-1))
    (hv : 3 < Fintype.card X) : STS (Fintype.card X) := by
  let S := powersetCard 2 (univ : Finset X)
  have lower (T) (ht : T ∈ S) : 1 ≤ through B T := by
    obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    obtain ⟨j,a,b⟩ := cover x y h
    exact card_pos.mpr ⟨j,by simp [insert_subset_iff,a,b]⟩
  have total : ∑ T ∈ S, through B T = ∑ _T ∈ S, 1 := by
    unfold through
    simp_rw [← sum_boole_nat]
    rw [sum_comm]
    have col (j : J) : #{T ∈ S | T ⊆ B j} = 3 := by
      have e : S.filter (fun T => T ⊆ B j) = powersetCard 2 (B j) := by
        ext T
        simp [S,and_comm]
      rw [e,card_powersetCard,size]
      decide
    simp_rw [sum_boole_nat,col]
    simp [S]
    have := twice (Fintype.card X)
    omega
  refine ⟨X,J,_,_,_,rfl,⟨⟨B,by decide,by decide,hv,by decide,size,?_⟩⟩⟩
  intro T ht
  change through B T = 1
  have t : T ∈ S := mem_powersetCard.mpr ⟨subset_univ _,ht⟩
  exact ((sum_eq_sum_iff_of_le lower).mp total.symm T t).symm

abbrev Layer := Fin 3
variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A]

def ordered (Q : Type) [Fintype Q] [LinearOrder Q] :=
  {z ∈ (univ : Finset Q) ×ˢ (univ : Finset Q) | z.1 < z.2}

lemma construct (op : Q → Q → Q) (comm : ∀ x y, op x y = op y x)
    (solve : ∀ x, Function.Bijective (op x)) (f : Q × Layer ↪ X)
    (extra : A → Finset X) (sz : ∀ a, (extra a).card = 3)
    (diag : ∀ x i, ∃ a, f (x,i) ∈ extra a ∧ f (op x x,i+1) ∈ extra a)
    (outside : ∀ p q : X, p ≠ q → (∃ a, p ∈ extra a ∧ q ∈ extra a) ∨
      ∃ u v, p = f u ∧ q = f v)
    (num : ((Fintype.card Q).choose 2 * 3 + Fintype.card A)*6 =
      Fintype.card X * (Fintype.card X-1))
    (hv : 3 < Fintype.card X) : STS (Fintype.card X) := by
  let B : (↥(ordered Q) × Layer) ⊕ A → Finset X := Sum.elim
    (fun z => {f (z.1.val.1,z.2), f (z.1.val.2,z.2),f (op z.1.val.1 z.1.val.2,z.2+1)}) extra
  have triple (x y : Q) (i : Layer) (h : x ≠ y) :
      ∃ j, B j = {f (x,i), f (y,i), f (op x y,i+1)} := by
    rcases lt_or_gt_of_ne h with a|a
    · exact ⟨.inl (⟨(x,y),by simp [ordered,a]⟩,i),rfl⟩
    · refine ⟨.inl (⟨(y,x),by simp [ordered,a]⟩,i),?_⟩
      simp only [B,Sum.elim_inl,comm y x]
      exact insert_comm _ _ _
  have nextLayer (x y : Q) (i : Layer) : ∃ j, f (x,i) ∈ B j ∧ f (y,i+1) ∈ B j := by
    obtain ⟨z,rfl⟩ := (solve x).2 y
    by_cases h : x = z
    · subst z
      obtain ⟨a,ha⟩ := diag x i
      exact ⟨.inr a,ha⟩
    obtain ⟨j,hj⟩ := triple x z i h
    exact ⟨j,by simp [hj]⟩
  apply exactCover B _ _ _ hv
  · rintro (⟨⟨⟨x,y⟩,h⟩,i⟩|a)
    · have hxy : x < y := by simpa [ordered] using h
      have hi : i ≠ i+1 := by revert i; decide
      simp [B,f.injective.eq_iff,hxy.ne,hi]
    · exact sz a
  · intro p q hp
    rcases outside p q hp with ⟨a,ha⟩|⟨⟨x,i⟩,⟨y,j⟩,rfl,rfl⟩
    · exact ⟨.inr a,ha⟩
    have cases3 : ∀ i j : Layer, i = j ∨ j = i+1 ∨ i = j+1 := by decide
    rcases cases3 i j with rfl|rfl|rfl
    · obtain ⟨u,hu⟩ := triple x y i (by rintro rfl; contradiction)
      exact ⟨u,by simp [hu]⟩
    · exact nextLayer x y i
    · obtain ⟨u,hu⟩ := nextLayer y x j
      exact ⟨u,hu.symm⟩
  · have co : (ordered Q).card = (Fintype.card Q).choose 2 := by
      unfold ordered
      rw [card_product_filter_lt,card_univ]
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,co]
    exact num

attribute [local instance] Fin.instCommRing

lemma bose (n : ℕ) (hn : 0 < n) : STS (6*n+3) := by
  let Q := Fin (2*n+1)
  let a : Q := ↑(n+1)
  have inv : a * 2 = 1 := by
    have e : ((↑(2*n+1) : Fin (2*n+1))) = 0 := Fin.natCast_eq_zero.mpr dvd_rfl
    unfold a Q
    push_cast at *
    linear_combination e
  let op (x y : Q) := a*(x+y)
  have diag (x : Q) : op x x = x := by
    unfold op
    rw [← two_mul,← mul_assoc,inv,one_mul]
  have solve (x : Q) : Function.Bijective (op x) := by
    apply Finite.injective_iff_bijective.mp
    intro y z h
    change a*(x+y) = a*(x+z) at h
    have e := congrArg (fun u => (2 : Q)*u) h
    simp only [← mul_assoc,mul_comm (2 : Q) a,inv,one_mul] at e
    exact add_left_cancel e
  have v : Fintype.card (Q × Layer) = 6*n+3 := by simp [Q,Layer]; ring
  rw [← v]
  apply construct op (fun x y => by simp [op,add_comm]) solve (Function.Embedding.refl _)
    (fun x : Q => {(x,0),(x,1),(x,2)})
  · intro x
    exact card_eq_three.mpr ⟨_,_,_,by simp,by simp,by simp,rfl⟩
  · intro x i
    refine ⟨x,?_⟩
    rw [diag]
    fin_cases i <;> simp
  · exact fun p q _ => Or.inr ⟨p,q,rfl,rfl⟩
  · rw [v]
    simp only [Q,Fintype.card_fin]
    have e := twice (2*n+1)
    rw [Nat.add_sub_cancel] at e
    rw [show 6*n+3-1 = 6*n+2 by omega]
    nlinarith
  · omega


lemma skolem (n : ℕ) (hn : 0 < n) : STS (6*n+1) := by
  let Q := Fin (2*n)
  let : NeZero (2*n) := ⟨by omega⟩
  let low (x : Fin n) : Q := ⟨x,by omega⟩
  let high (x : Fin n) : Q := ⟨x+n,by omega⟩
  have splitQ (x : Q) : ∃ u, x = low u ∨ x = high u := by
    by_cases h : x.val < n
    · exact ⟨⟨x,h⟩,Or.inl rfl⟩
    exact ⟨⟨x.val-n,by omega⟩,Or.inr (Fin.ext (by simp [high]; omega))⟩
  let perm (s : Q) : Q := ⟨if s.val%2 = 0 then s.val/2 else n+(s.val-1)/2,by
    split <;> omega⟩
  have inj : Function.Injective perm := by
    intro x y he
    have e := congrArg Fin.val he
    simp only [perm] at e
    apply Fin.ext
    split_ifs at e <;> omega
  let op (x y : Q) := perm (x+y)
  have solve (x : Q) : Function.Bijective (op x) :=
    Finite.injective_iff_bijective.mp fun _ _ h => add_left_cancel (inj h)
  have diag (u : Fin n) : op (low u) (low u) = low u ∧ op (high u) (high u) = low u := by
    have a : (u.val+u.val) % (2*n) = u.val+u.val := Nat.mod_eq_of_lt (by omega)
    have b : (u.val+n+(u.val+n)) % (2*n) = u.val+u.val := by
      rw [show u.val+n+(u.val+n) = u.val+u.val+2*n by ring,Nat.add_mod_right,a]
    constructor <;> apply Fin.ext <;>
      simp only [op,perm,low,high,Q,Fin.val_add,a,b] <;> split <;> omega
  let X := Option (Q × Layer)
  let f : Q × Layer ↪ X := ⟨some,fun _ _ h => Option.some.inj h⟩
  let extra : Fin n ⊕ Fin n × Layer → Finset X := Sum.elim
    (fun u => {f (low u,0), f (low u,1), f (low u,2)})
    (fun z => {none,f (high z.1,z.2),f (low z.1,z.2+1)})
  have inf (p : X) (h : p ≠ none) : ∃ a, none ∈ extra a ∧ p ∈ extra a := by
    match p with
    | none => contradiction
    | some (x,i) =>
      obtain ⟨u,rfl|rfl⟩ := splitQ x
      · exact ⟨.inr (u,i-1),by simp [extra]; exact Or.inr rfl⟩
      · exact ⟨.inr (u,i),by simp [extra]; exact Or.inl rfl⟩
  have v : Fintype.card X = 6*n+1 := by simp [X,Q,Layer]; ring
  rw [← v]
  apply construct op (fun x y => by simp [op,add_comm]) solve f extra
  · rintro (u|⟨u,i⟩)
    · apply card_eq_three.mpr
      exact ⟨_,_,_,by simp [f],by simp [f],by simp [f],rfl⟩
    · have h : high u ≠ low u := by
        intro he
        have g : u.val+n = u.val := congrArg Fin.val he
        omega
      apply card_eq_three.mpr
      exact ⟨_,_,_,by simp [f],by simp [f],by simp [f,h],rfl⟩
  · intro x i
    obtain ⟨u,rfl|rfl⟩ := splitQ x
    · refine ⟨.inl u,?_⟩
      rw [(diag u).1]
      fin_cases i <;> simp [extra]
    · exact ⟨.inr (u,i),by simp [extra,(diag u).2]⟩
  · rintro (_|p) (_|q) h
    · contradiction
    · exact Or.inl (inf _ h.symm)
    · obtain ⟨a,ha⟩ := inf _ h
      exact Or.inl ⟨a,ha.symm⟩
    · exact Or.inr ⟨p,q,rfl,rfl⟩
  · rw [v]
    simp only [Q,Layer,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,Nat.add_sub_cancel]
    have e := twice (2*n)
    rw [Nat.mul_sub_left_distrib,mul_one] at e
    have h : 2*n ≤ 2*n*(2*n) := by nlinarith
    have g := Nat.eq_add_of_sub_eq h e.symm
    nlinarith
  · omega

/-- comb.designs.steiner.proof with the strict block-size convention of comb.designs.design. -/
theorem steiner (v : ℕ) (hv : 3 < v) : STS v ↔ v%6 = 1 ∨ v%6 = 3 := by
  constructor
  · rintro ⟨X,J,fx,fj,dx,rfl,⟨D⟩⟩
    exact residues D
  · rintro (h|h)
    · exact (show 6*(v/6)+1 = v by omega) ▸ skolem (v/6) (by omega)
    · exact (show 6*(v/6)+3 = v by omega) ▸ bose (v/6) (by omega)

theorem boundary : ¬ STS 3 := by
  rintro ⟨X,J,fx,fj,dx,h,⟨D⟩⟩
  have := D.upper
  omega

end Arche.Lessons.Designs.Steiner
