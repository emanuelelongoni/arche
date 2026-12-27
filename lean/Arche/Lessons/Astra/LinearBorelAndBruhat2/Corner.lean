import Arche.Lessons.Astra.LinearBorelAndBruhat2.Reduction
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner
open Matrix Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
variable {F : Type*} [Field F] {n : ℕ}

abbrev R (i : Fin n) := {k : Fin n // i ≤ k}
abbrev C (j : Fin (n+1)) := {k : Fin n // k.val < j.val}

def block (g : GL (Fin n) F) (i : Fin n) (j : Fin (n+1)) : Matrix (R i) (C j) F :=
  g.val.submatrix Subtype.val Subtype.val

lemma left_le (g b : GL (Fin n) F) (hb : b ∈ B F n) (i : Fin n) (j : Fin (n+1)) :
    corner (b * g) i j ≤ corner g i j := by
  let L : Matrix (R i) (R i) F := b.val.submatrix Subtype.val Subtype.val
  have he : block (b * g) i j = L * block g i j := by
    ext a c
    simp only [block,L,submatrix_apply,Units.val_mul,Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => i ≤ k) (fun k => b.val a.val k * g.val k c.val)]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun k _ => ?_)
    rw [hb _ _ (lt_of_lt_of_le (not_le.mp k.property) a.property),zero_mul]
  change (block _ _ _).rank ≤ _
  rw [he]
  exact rank_mul_le_right _ _


lemma right_le (g b : GL (Fin n) F) (hb : b ∈ B F n) (i : Fin n) (j : Fin (n+1)) :
    corner (g * b) i j ≤ corner g i j := by
  let L : Matrix (C j) (C j) F := b.val.submatrix Subtype.val Subtype.val
  have he : block (g * b) i j = block g i j * L := by
    ext a c
    simp only [block,L,submatrix_apply,Units.val_mul,Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => k.val < j.val)
      (fun k => g.val a.val k * b.val k c.val)]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun k _ => ?_)
    rw [hb _ _ (show c.val < k.val from Fin.lt_def.mpr <| lt_of_lt_of_le c.property (not_lt.mp k.property)),mul_zero]
  change (block _ _ _).rank ≤ _
  rw [he]
  exact rank_mul_le_left _ _

lemma invariant (g b c : GL (Fin n) F) (hb : b ∈ B F n) (hc : c ∈ B F n)
    (i : Fin n) (j : Fin (n+1)) : corner (b * g * c) i j = corner g i j := by
  apply le_antisymm ((right_le _ _ hc i j).trans (left_le _ _ hb i j))
  simpa [mul_assoc] using
    (left_le (b*g*c*c⁻¹) b⁻¹ ((B F n).inv_mem hb) i j).trans
      (right_le (b*g*c) c⁻¹ ((B F n).inv_mem hc) i j)

lemma permRank (w : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin (n+1)) :
    corner (P F w) i j = Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count (fun k => i ≤ w k) j := by
  let A := block (P F w) i j
  let s := Finset.univ.filter fun k : C j => i ≤ w k.val
  have card : s.card = Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count (fun k => i ≤ w k) j := by
    apply Finset.card_bij (fun (k : C j) _ => k.val)
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.property,(Finset.mem_filter.mp hk).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro k hk
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hk
      exact ⟨⟨k,h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩,rfl⟩
  rw [← card]
  change A.rank = _
  apply le_antisymm
  · rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro k hk
    have h : ¬ i ≤ w k.val := fun e => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    funext r
    have ne : r.val ≠ w k.val := fun e => h (e ▸ r.property)
    change (P F w).val r.val k.val = 0
    simp [P_apply,ne]
  · let col : {k // k ∈ s} → C j := Subtype.val
    let row : {k // k ∈ s} → R i := fun k => ⟨w k.val.val,(Finset.mem_filter.mp k.property).2⟩
    have mat : A.submatrix row col = 1 := by
      ext x y
      change (P F w).val (w x.val.val) y.val.val = _
      simp [P_apply,Matrix.one_apply,Subtype.val_inj]
    have h := Matrix.rank_submatrix_le A row col
    rwa [mat, Matrix.rank_one,Fintype.card_coe] at h

variable {g h : GL (Fin n) F} {w : Equiv.Perm (Fin n)}

lemma formula (hg : g ∈ cell F w) (i : Fin n) (j : Fin (n+1)) :
    corner g i j = Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count (fun k => i ≤ w k) j := by
  obtain ⟨b,hb,c,hc,rfl⟩ := hg
  rw [invariant _ _ _ hb hc,permRank]

lemma readOff (hg : g ∈ cell F w) (j : Fin n) :
    IsGreatest {i | corner g i j.castSucc < corner g i j.succ} (w j) := by
  have eq (i) : corner g i j.castSucc < corner g i j.succ ↔ i ≤ w j := by
    rw [formula hg,formula hg,jump]
  exact ⟨(eq _).mpr le_rfl,fun i e => (eq i).mp e⟩

lemma recognize {v : Equiv.Perm (Fin n)} (hg : g ∈ cell F v) (hh : h ∈ cell F w)
    (eq : ∀ i j, corner g i j = corner h i j) : v = w := by
  apply Equiv.ext
  intro j
  have h₁ := readOff hg j
  simp_rw [eq] at h₁
  exact h₁.unique (readOff hh j)

lemma cover (g : GL (Fin n) F) : ∃! w, g ∈ cell F w := by
  obtain ⟨w,_,_,_,_,_,_,_,hg,_⟩ := Reduction.certificate g
  exact ⟨w,hg,fun _ e => recognize e hg (fun _ _ => rfl)⟩

theorem certificate (F : Type*) [Field F] (n : ℕ) :
    (∀ g : GL (Fin n) F, ∃! w, g ∈ cell F w) ∧
    (∀ (g : GL (Fin n) F) w, g ∈ cell F w →
      (∀ i j, corner g i j = Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count (fun k => i ≤ w k) j) ∧
      (∀ i, corner g i 0 = 0) ∧
      ∀ j, IsGreatest {i | corner g i j.castSucc < corner g i j.succ} (w j)) ∧
    ∀ g h : GL (Fin n) F, (∃ w, g ∈ cell F w ∧ h ∈ cell F w) ↔
      ∀ i j, corner g i j = corner h i j := by
  refine ⟨cover,fun _ _ hg => ⟨formula hg,?_,readOff hg⟩,?_⟩
  · intro i
    rw [formula hg]
    simp [Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count]
  · intro g h
    constructor
    · rintro ⟨_,hg,hh⟩ i j
      exact (formula hg i j).trans (formula hh i j).symm
    · intro eq
      obtain ⟨v,hg,_⟩ := cover g
      obtain ⟨w,hh,_⟩ := cover h
      exact ⟨w,recognize hg hh eq ▸ hg,hh⟩

end Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner
