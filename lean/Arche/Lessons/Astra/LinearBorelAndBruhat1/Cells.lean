import Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Shared
import Arche.Lessons.Cosets.DoubleCosetFibres

namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.Cells
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Cosets.DoubleCosetFibres
open Arche.Lessons.CertFour.PermSign.Shared
open Matrix Equiv Bruhat
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

abbrev both (F : Type*) [Field F] (w : Perm (Fin n)) := overlap (B F n) (B F n) (P F w)

lemma criterion (w : Perm (Fin n)) (g : GL (Fin n) F) :
    g ∈ both F w ↔ g ∈ B F n ∧
      ∀ i j, i < j → w⁻¹ j < w⁻¹ i → g.val i j = 0 := by
  change g ∈ B F n ∧ (P F w)⁻¹ * g * P F w ∈ B F n ↔ _
  have entry (i j : Fin n) :
      ((P F w)⁻¹ * g * P F w).val (w⁻¹ i) (w⁻¹ j) = g.val i j := by
    have h := Shared.entry w⁻¹ g.val i j
    rw [inv_inv] at h
    exact h
  constructor
  · exact fun h => ⟨h.1,fun i j _ hij => (entry i j).symm.trans (h.2 _ _ hij)⟩
  · rintro ⟨hb,h⟩
    refine ⟨hb, ?_⟩
    intro i j hij
    obtain ⟨i,rfl⟩ := (w⁻¹).surjective i
    obtain ⟨j,rfl⟩ := (w⁻¹).surjective j
    rw [entry]
    rcases lt_trichotomy i j with ht|rfl|ht
    · exact h _ _ ht hij
    · exact (lt_irrefl _ hij).elim
    · exact hb _ _ ht

def places (n : ℕ) := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
def free (w : Perm (Fin n)) := places n \ inversions w⁻¹

lemma count_places (n : ℕ) : (places n).card = n * (n - 1) / 2 := by
  have e : ↥(places n) ≃ Σ j : Fin n, Fin j.val := {
    toFun := fun p => ⟨p.val.2,⟨p.val.1.val,(Finset.mem_filter.mp p.property).2⟩⟩
    invFun := fun p => ⟨(⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.2.isLt⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc := Nat.card_congr e
  rw [Nat.card_sigma] at hc
  simp only [Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  rw [hc, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

lemma count_free (w : Perm (Fin n)) :
    (free w).card + inv w = n * (n - 1) / 2 := by
  have sub : inversions w⁻¹ ⊆ places n := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_inversions.mp hp).1⟩
  rw [free, Finset.card_sdiff_of_subset sub, ← Shared.inv_inverse w, Arche.Lessons.CertFour.PermSign.Shared.inv,
    Nat.sub_add_cancel (Finset.card_le_card sub), count_places]

lemma card_both [Finite F] (w : Perm (Fin n)) :
    Nat.card (both F w) = (Nat.card F - 1)^n * Nat.card F^(free w).card := by
  let D := (Fin n → F)ˣ × (↥(free w) → F)
  let A (x : D) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
    if h : (i,j) ∈ free w then x.2 ⟨(i,j),h⟩ else if i = j then x.1.val i else 0
  have above {i j : Fin n} (h : (i,j) ∈ free w) : i < j :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
  have upperA (x : D) (i j : Fin n) (h : j < i) : A x i j = 0 := by
    have e : (i,j) ∉ free w := fun f => h.not_gt (above f)
    simp [A,e,h.ne']
  have diagA (x : D) (i : Fin n) : A x i i = x.1.val i := by
    have e : (i,i) ∉ free w := fun f => lt_irrefl _ (above f)
    simp [A,e]
  have detA (x : D) : (A x).det ≠ 0 := by
    rw [det_of_isUpperTriangular (fun i j h => upperA x i j h)]
    simp only [diagA]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (MulEquiv.piUnits x.1 i).ne_zero
  let mk (x : D) : both F w := ⟨GeneralLinearGroup.mkOfDetNeZero (A x) (detA x),
    (criterion w _).mpr ⟨upperA x, by
      intro i j h hij
      have e : (i,j) ∉ free w := fun f =>
        (Finset.mem_sdiff.mp f).2 (mem_inversions.mpr ⟨h,hij⟩)
      change A x i j = _
      simp [A,e,h.ne]⟩⟩
  let read (g : both F w) : D :=
    (Arche.Lessons.Catalogue.Sylow.SharedS08Flags.diagonal ⟨g.val,g.property.1⟩,
      fun p => g.val.val p.val.1 p.val.2)
  have e : both F w ≃ D := {
    toFun := read
    invFun := mk
    left_inv := by
      intro g
      apply Subtype.ext
      apply Units.ext
      ext i j
      change A (read g) i j = g.val.val i j
      by_cases h : (i,j) ∈ free w
      · simp [A,h,read]
      rcases lt_trichotomy i j with ht|rfl|ht
      · have hh : (i,j) ∈ inversions w⁻¹ := by
          by_contra hn
          exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,hn⟩)
        rw [((criterion w g.val).mp g.property).2 i j ht (mem_inversions.mp hh).2]
        simp [A,h,ht.ne]
      · exact diagA _ _
      · exact (upperA _ _ _ ht).trans (g.property.1 _ _ ht).symm
    right_inv := by
      intro x
      apply Prod.ext
      · exact Units.ext (funext (diagA x))
      · funext ⟨⟨i,j⟩,h⟩
        change A x i j = _
        simp [A,h] }
  unfold D at e
  rw [Nat.card_congr e, Nat.card_prod, card_diagonals, Nat.card_fun]
  simp

lemma size [Finite F] (w : Perm (Fin n)) :
    Nat.card (cell F w) = Nat.card F ^ inv w * Nat.card (B F n) := by
  have rg : Set.range (productMap (B F n) (B F n) (P F w)) = cell F w := by
    ext x
    constructor
    · rintro ⟨⟨b,c⟩,rfl⟩
      exact ⟨_,b.property,_,c.property,rfl⟩
    · rintro ⟨b,hb,c,hc,rfl⟩
      exact ⟨(⟨b,hb⟩,⟨c,hc⟩),rfl⟩
  have e := (finiteSize (B F n) (B F n) (P F w)).1
  rw [rg] at e
  apply mul_right_cancel₀ (Nat.card_pos (α := both F w)).ne'
  rw [← e, mul_comm (Nat.card F ^ inv w), mul_assoc]
  congr 1
  rw [card_B,card_both, mul_comm (Nat.card F ^ inv w), mul_assoc, ← pow_add, count_free]

lemma total (F : Type*) [Field F] [Finite F] (n : ℕ) :
    ∑ w : Perm (Fin n), Nat.card F ^ inv w = (B F n).index := by
  let f : (Σ w : Perm (Fin n), ↥(cell F w)) → GL (Fin n) F := fun p => p.2.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨w,⟨g,hg⟩⟩ ⟨v,⟨k,hk⟩⟩ (e : g = k)
      subst k
      obtain rfl := (Bruhat.partition g).unique hg hk
      rfl
    · intro g
      obtain ⟨w,hw,_⟩ := Bruhat.partition g
      exact ⟨⟨w,g,hw⟩,rfl⟩
  apply mul_right_cancel₀ (Nat.card_pos (α := B F n)).ne'
  rw [Subgroup.index_mul_card, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => (size w).symm

open Polynomial in
lemma identity (n : ℕ) :
    ∑ w : Perm (Fin n), (X : ℤ[X]) ^ inv w =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), (X : ℤ[X]) ^ j := by
  apply eq_of_infinite_eval_eq
  refine (Nat.infinite_setOfPred_prime.image (Nat.cast_injective (R := ℤ)).injOn).mono ?_
  rintro _ ⟨p,hp,rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  have h := (total (ZMod p) n).trans Flags.index_B
  rw [Nat.card_eq_fintype_card, ZMod.card] at h
  simp only [Set.mem_ofPred_eq,eval_finsetSum,eval_pow,eval_X,eval_prod]
  exact_mod_cast h

open Polynomial in
theorem certificate (F : Type*) [Field F] (w : Perm (Fin n)) :
    (∀ g : GL (Fin n) F, g ∈ both F w ↔ g ∈ B F n ∧
      ∀ i j, i < j → w⁻¹ j < w⁻¹ i → g.val i j = 0) ∧
    Flags.T F n ≤ both F w ∧
    (∀ [Finite F],
      Nat.card (both F w) = (Nat.card F - 1)^n * Nat.card F^(n*(n-1)/2 - inv w) ∧
      Nat.card (cell F w) = Nat.card F ^ inv w * Nat.card (B F n) ∧
      (∑ v : Perm (Fin n), Nat.card F ^ inv v) = Nat.card (Flags.Flag F n) ∧
      Nat.card (Flags.Flag F n) =
        ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), Nat.card F ^ j) ∧
    (∀ q : ℕ, ∑ v : Perm (Fin n), q ^ inv v =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), q ^ j) ∧
    (∑ v : Perm (Fin n), (X : ℤ[X]) ^ inv v =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), (X : ℤ[X]) ^ j) := by
  refine ⟨criterion w, ?_, ?_, ?_, identity n⟩
  · rintro _ ⟨u,rfl⟩
    exact (criterion w _).mpr ⟨Flags.diag_upper u,
      fun i j h _ => Matrix.diagonal_apply_ne _ h.ne⟩
  · intro _
    obtain ⟨e,_⟩ := Flags.cosets (F := F) (n := n)
    have h : Nat.card (Flags.Flag F n) = (B F n).index := Nat.card_congr e.symm
    refine ⟨?_,size w,(total F n).trans h.symm,h.trans Flags.index_B⟩
    rw [card_both, ← count_free w, Nat.add_sub_cancel]
  · intro q
    have h := congrArg (eval (q : ℤ)) (identity n)
    simp only [eval_finsetSum,eval_pow,eval_X,eval_prod] at h
    exact_mod_cast h

end
end Arche.Lessons.Astra.LinearBorelAndBruhat1.Cells
