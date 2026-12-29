import Arche.Lessons.Astra.NtRemaindersNumbers1.Shared

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Diagonals
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared


variable {g : Numbering} {δ : ℕ} {k : ℤ}

def β (g : Numbering) (s : ℕ) := g (0,s)

structure Law (g : Numbering) (δ : ℕ) (k : ℤ) : Prop where
  pos : 0 < δ
  row : ∀ x y, g (x,y) = β g (x+y) + x*δ
  diff : ∀ s t : ℕ, 2*((β g t : ℤ) - β g s) = (t-(s:ℤ))*(t+s+k)

def Return (g : Numbering) (δ s h : ℕ) : Prop :=
  0 < h ∧ ∃ m : ℕ, β g (s+h) = β g s + m*δ

theorem inc (r : Law g δ k) {s t : ℕ} (ht : k.natAbs < t) (lt : s < t) :
    β g s < β g t := by
  have x : (0:ℤ) < (t:ℤ)-s := by omega
  have y : (0:ℤ) < t+s+k := by omega
  have z := mul_pos x y
  rw [← r.diff s t] at z
  omega

theorem returns (r : Law g δ k) (s : ℕ) (hs : k.natAbs < s) : Return g δ s (2*δ) := by
  have pos := r.pos
  let l := 2*(s:ℤ) + 2*δ + k
  have pl : 0 ≤ l := by unfold l; omega
  refine ⟨by omega,l.toNat,?_⟩
  have e := r.diff s (s+2*δ)
  apply Nat.cast_injective (R := ℤ)
  push_cast at e ⊢
  rw [Int.toNat_of_nonneg pl]
  unfold l
  linarith

/-- The first return to the same residue starts exactly one step
beyond the end of the current row. -/
theorem next_row (r : Law g δ k) (s : ℕ) (hs : k.natAbs < s) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 2*δ ∧ (∀ j, Return g δ s j → h ≤ j) ∧
      (h : ℤ)*(2*(s:ℤ)+h+k) = 2*δ*(s+1:ℤ) := by
  classical
  have ex : ∃ h, Return g δ s h := ⟨_,returns r s hs⟩
  let h := Nat.find ex
  have least (j) (hj : Return g δ s j) : h ≤ j := Nat.find_min' ex hj
  obtain ⟨ph,m,em⟩ := Nat.find_spec ex
  change 0 < h at ph
  change β g (s+h) = _ at em
  have pd := r.pos
  refine ⟨h,ph,least _ (returns r s hs),least,?_⟩
  let w := β g s + (s+1)*δ
  obtain ⟨⟨x,y⟩,e⟩ := g.surjective w
  rw [r.row] at e
  have lt : s < x+y := by
    by_contra! no
    have le : β g (x+y) ≤ β g s :=
      no.eq_or_lt.elim (fun f => f ▸ le_rfl) (fun f => (inc r hs f).le)
    have z := Nat.mul_le_mul_right δ (show x ≤ s by omega)
    unfold w at e
    rw [add_mul,one_mul] at e
    omega
  have up : β g s < β g (x+y) := inc r (hs.trans lt) lt
  have lx : x ≤ s+1 := by
    by_contra! n
    have := Nat.mul_le_mul_right δ n.le
    unfold w at e
    omega
  have back : Return g δ s (x+y-s) := by
    refine ⟨by omega,s+1-x,?_⟩
    rw [Nat.add_sub_of_le lt.le,Nat.sub_mul]
    unfold w at e
    omega
  have head : β g (s+h) ≤ w := by
    have stop := least _ back
    have le : s+h ≤ x+y := by omega
    rcases le.eq_or_lt with q|q
    · rw [q]; omega
    · exact (inc r (hs.trans lt) q).le.trans (by omega)
  have past : s < m := by
    by_contra! small
    have coincide : g (m,s-m) = g (0,s+h) := by
      rw [r.row m, Nat.add_sub_of_le small]
      exact em.symm
    have bad := g.injective coincide
    simp only [Prod.mk.injEq] at bad
    omega
  have lb : w ≤ β g (s+h) := by
    rw [em]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ past) _
  have eq := r.diff s (s+h)
  rw [le_antisymm head lb] at eq
  unfold w at eq
  push_cast at eq
  linarith
/-- Two distinct large arguments have the same least return. Compare
the two linear equations and then the constant terms. -/
theorem constant (r : Law g δ k) : (δ : ℤ)+k = 2 := by
  let s (n : ℕ) := n+k.natAbs+1
  choose h pos le _ eq using fun n => next_row r (s n) (by unfold s;omega)
  let f (n : ℕ) : Fin (2*δ+1) := ⟨h n, Nat.lt_succ_iff.mpr (le n)⟩
  obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hh : h j = h i := congrArg Fin.val same.symm
  have hi := eq i
  have hj := eq j
  rw [hh] at hj
  have ds : (s i : ℤ) - s j ≠ 0 := by unfold s;omega
  have root : ((h i:ℤ)-δ) * ((s i:ℤ)-s j) = 0 := by linarith
  have one := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right ds)
  rw [one] at hi
  have final : (δ:ℤ) * ((δ:ℤ)+k-2) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp final).resolve_left (by exact_mod_cast r.pos.ne'))

/-- For a large s with s+(k+1)/2 a multiple of δ, the very next row
has the required residue. -/
theorem step (r : Law g δ k) (odd : ∃ v : ℤ, k = 2*v-1) : δ = 1 ∧ k = 1 := by
  have pd := r.pos
  have con := constant r
  obtain ⟨v,hv⟩ := odd
  let m := k.natAbs+v.natAbs+2
  have le : m ≤ m*δ := Nat.le_mul_of_pos_right _ pd
  let s := ((m*δ : ℕ) - v : ℤ).toNat
  have z : (s:ℤ) = (m*δ:ℕ)-v := Int.toNat_of_nonneg (by unfold m at *;omega)
  have hs : k.natAbs < s := by unfold m at *;omega
  have back : Return g δ s 1 := by
    refine ⟨by decide,m,?_⟩
    have d := r.diff s (s+1)
    apply Nat.cast_injective (R := ℤ)
    push_cast at d z ⊢
    rw [hv] at d
    linarith
  obtain ⟨h,ph,_,small,eq⟩ := next_row r s hs
  have le := small _ back
  have : h = 1 := by omega
  rw [this] at eq
  push_cast at eq
  have root : ((δ:ℤ)-1)*(2*(s:ℤ)+3) = 0 := by linarith
  have d := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right (by omega))
  omega

theorem origin (r : Law g 1 1) : g (0,0) = 0 := by
  obtain ⟨⟨x,y⟩,e⟩ := g.surjective 0
  rw [r.row] at e
  have h := r.diff 0 (x+y)
  change β g 0 = 0
  have pos : 0 ≤ ((x+y:ℕ):ℤ) * (((x+y:ℕ):ℤ)+1) := by positivity
  simp only [Nat.cast_zero,sub_zero,add_zero] at h
  omega

end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Diagonals

