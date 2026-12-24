import Mathlib
import Arche.Lessons.Matroids.SymmetricExchange
import Arche.Lessons.Matroids.Union

namespace Arche.Lessons.Matroids.Intersection
open Finset
open Rado (Rank)
open Matroids.Union (total cover cost opt lower)
open SymmetricExchange (increment flat)

variable {E : Type} [DecidableEq E]

variable (M : Rank E)

lemma grow {S T : Finset E} (s : S ⊆ T) (h : M.r S = S.card) :
    ∃ B, S ⊆ B ∧ B ⊆ T ∧ M.r B = B.card ∧ B.card = M.r T := by
  classical
  let L := T.powerset.filter fun B => S ⊆ B ∧ M.r B = B.card
  obtain ⟨B,hb,m⟩ := L.exists_max_image card ⟨S,by simp [L,s,h]⟩
  simp only [L,mem_filter,mem_powerset] at hb
  refine ⟨B,hb.2.1,hb.1,hb.2.2,?_⟩
  have l (y) (hy : y ∈ T) : M.r (insert y B) = M.r B := by
    by_cases he : y ∈ B
    · rw [insert_eq_of_mem he]
    by_contra ne
    have := increment M B y
    have := M.mono (subset_insert y B)
    have c := card_insert_of_notMem he
    have q := m (insert y B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hb.1),
      hb.2.1.trans (subset_insert _ _),by omega⟩)
    omega
  have a := flat M B T l
  rw [union_eq_right.mpr hb.1,hb.2.2] at a
  exact a.symm

lemma restrictFree {S T : Finset E} (s : S ⊆ T) (h : M.r T = T.card) :
    M.r S = S.card := by
  have a := M.sub S (T \ S)
  rw [union_sdiff_of_subset s,h] at a
  have := M.bound (T \ S)
  have := card_sdiff_of_subset s
  have := card_le_card s
  have := M.bound S
  omega

lemma diffBound {S T : Finset E} (s : S ⊆ T) :
    M.r T ≤ M.r S + (T.card - S.card) := by
  have a := M.sub S (T \ S)
  rw [union_sdiff_of_subset s] at a
  have := M.bound (T \ S)
  have := card_sdiff_of_subset s
  omega

variable [Fintype E]

def dr (S : Finset E) := S.card + M.r (univ \ S) - M.r univ

lemma dualEq (S : Finset E) : dr M S + M.r univ = S.card + M.r (univ \ S) := by
  have h := diffBound M (subset_univ (univ \ S))
  rw [card_sdiff_of_subset (subset_univ S)] at h
  have := card_le_univ S
  unfold dr
  omega

def dual : Rank E where
  r := dr M
  bound S := by
    have := dualEq M S
    have := M.mono (subset_univ (univ \ S))
    omega
  mono {S T} s := by
    have h := diffBound M (show univ \ T ⊆ univ \ S from sdiff_subset_sdiff (Subset.refl _) s)
    rw [card_sdiff_of_subset (subset_univ S),card_sdiff_of_subset (subset_univ T)] at h
    have := card_le_univ T
    have := card_le_card s
    have := dualEq M S
    have := dualEq M T
    omega
  sub S T := by
    have h := M.sub (univ \ S) (univ \ T)
    rw [show univ \ S ∪ (univ \ T) = univ \ (S ∩ T) by ext; simp; tauto,
        show (univ \ S) ∩ (univ \ T) = univ \ (S ∪ T) by ext; simp] at h
    have := dualEq M S
    have := dualEq M T
    have := dualEq M (S ∪ T)
    have := dualEq M (S ∩ T)
    have := card_union_add_card_inter S T
    omega

variable (N : Rank E)
def pair (i : Bool) := if i then dual N else M

/-- comb.matroids.intersection.proof -/
theorem certificate : ∃ C Y : Finset E, M.r C = C.card ∧ N.r C = C.card ∧
    C.card = M.r Y + N.r (univ \ Y) ∧
    (∀ A : Finset E, M.r A = A.card → N.r A = A.card → A.card ≤ C.card) ∧
    ∀ Z, C.card ≤ M.r Z + N.r (univ \ Z) := by
  obtain ⟨U,hu,free⟩ := Union.certificate (pair M N)
  have z (P : Rank E) : P.r ∅ = (∅ : Finset E).card := by simpa using P.bound ∅
  obtain ⟨S,_,_,fs,rs⟩ := grow U (empty_subset univ) (z U)
  obtain ⟨D,hd,fd⟩ := (free S).mp fs
  let A := D false
  let T := D true
  have fa : M.r A = A.card := fd false
  have ft : dr N T = T.card := fd true
  have st : A ∪ T = S := by rw [← hd]; ext; simp [A,T]; tauto
  have dt := dualEq N T
  obtain ⟨B,_,sb,fb,rb⟩ := grow N (empty_subset (univ \ T)) (z N)
  have bn : B.card = N.r univ := by omega
  let C := A ∩ B
  have mc : M.r C = C.card := restrictFree M inter_subset_left fa
  have nc : N.r C = C.card := restrictFree N inter_subset_right fb
  have count (X P : Finset E) : (X ∪ (univ \ P)).card + P.card =
      Fintype.card E + (X ∩ P).card := by
    have a := card_union_add_card_inter X (univ \ P)
    rw [card_sdiff_of_subset (subset_univ P),card_univ,
      show X ∩ (univ \ P) = X \ P by ext; simp] at a
    have := card_le_univ P
    have := card_sdiff_add_card_inter X P
    omega
  have up : U.r univ + N.r univ ≤ Fintype.card E + C.card := by
    have s : T ⊆ univ \ B := by
      intro e he
      simp only [mem_sdiff,mem_univ,true_and]
      exact fun l => (mem_sdiff.mp (sb l)).2 he
    have a := card_le_card (union_subset_union (Subset.refl A) s)
    rw [st,rs] at a
    simpa [C,bn] using (Nat.add_le_add_right a B.card).trans_eq (count A B)
  have lo (X : Finset E) (p : M.r X = X.card) (q : N.r X = X.card) :
      Fintype.card E + X.card ≤ U.r univ + N.r univ := by
    obtain ⟨P,xp,_,fp,rp⟩ := grow N (subset_univ X) q
    have d := dualEq N (univ \ P)
    rw [show univ \ (univ \ P) = P by ext; simp] at d
    let H : Bool → Finset E := fun i => if i then univ \ P else X
    have g : cover (pair M N) (X ∪ (univ \ P)) := by
      refine ⟨H,?_,?_⟩
      · ext; simp [H]; tauto
      intro i
      cases i
      · exact p
      change dr N (univ \ P) = _
      simp only [H,ite_true]
      omega
    have l := U.mono (subset_univ (X ∪ (univ \ P)))
    rw [(free _).mpr g] at l
    have c := count X P
    rw [inter_eq_left.mpr xp] at c
    omega
  have eq := le_antisymm up (lo C mc nc)
  have costEq (Z : Finset E) : cost (pair M N) univ Z + N.r univ =
      Fintype.card E + (M.r Z + N.r (univ \ Z)) := by
    simp only [cost,total,Fintype.sum_bool,pair,ite_true,Bool.false_eq_true,ite_false,
      dual,card_sdiff_of_subset (subset_univ Z),card_univ]
    have := dualEq N Z
    have := card_le_univ Z
    omega
  obtain ⟨Y,_,e⟩ := opt (pair M N) univ
  rw [hu] at eq
  have cy := costEq Y
  refine ⟨C,Y,mc,nc,by omega,?_,?_⟩
  · intro X p q
    have := lo X p q
    rw [hu] at this
    omega
  intro Z
  have := lower (pair M N) (subset_univ Z)
  have := costEq Z
  omega

end Arche.Lessons.Matroids.Intersection
