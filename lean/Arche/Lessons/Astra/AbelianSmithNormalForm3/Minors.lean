import Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner

noncomputable section
namespace Arche.Lessons.Astra.AbelianSmithNormalForm3.Minors
open Matrix Function
open Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner
open scoped Classical
variable {m n k r : ℕ}

def Δ (A : Mat m n) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun a : (Fin k → Fin m) × (Fin k → Fin n) =>
    StrictMono a.1 ∧ StrictMono a.2)).gcd fun a => (A.submatrix a.1 a.2).det.natAbs

lemma divides {A : Mat m n} {d : ℕ} : d ∣ Δ A k ↔
    ∀ (i : Fin k → Fin m) (j : Fin k → Fin n), StrictMono i → StrictMono j →
      (d : ℤ) ∣ (A.submatrix i j).det := by
  simp only [Δ,Finset.dvd_gcd_iff,Finset.mem_filter,Finset.mem_univ,true_and,
    Prod.forall,Int.natCast_dvd,and_imp]

lemma unsorted (A : Mat m n) (i : Fin k → Fin m) (j : Fin k → Fin n) (h : StrictMono j) :
    (Δ A k : ℤ) ∣ (A.submatrix i j).det := by
  by_cases hi : Injective i
  · let σ := Tuple.sort i
    have hs : StrictMono (i ∘ σ) :=
      (Tuple.monotone_sort i).strictMono_of_injective (hi.comp σ.injective)
    have d := divides.mp (dvd_refl (Δ A k)) _ j hs h
    have e := det_permute σ.symm (A.submatrix (i ∘ σ) j)
    rw [submatrix_submatrix,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
      Function.comp_id] at e
    rw [e]
    exact dvd_mul_of_dvd_right d _
  unfold Injective at hi
  push Not at hi
  obtain ⟨x,y,e,ne⟩ := hi
  rw [det_zero_of_row_eq ne (by funext l; simp [e])]
  exact dvd_zero _

lemma left (A : Mat m n) (P : Mat m m) : Δ A k ∣ Δ (P*A) k := by
  apply divides.mpr
  intro i j _ hj
  let f := (detRowAlternating (R := ℤ) (n := Fin k)).toMultilinearMap
  let g := fun (a : Fin k) (b : Fin m) => P (i a) b • (fun t => A b (j t))
  have e : ((P*A).submatrix i j) = of (fun a => ∑ b, g a b) := by
    ext a t
    simp [g,Matrix.mul_apply,Finset.sum_apply]
  rw [e]
  change (Δ A k : ℤ) ∣ f (fun a => ∑ b, g a b)
  rw [f.map_sum (α := fun _ => Fin m) g]
  apply Finset.dvd_sum
  intro b _
  unfold g
  rw [f.map_smul_univ (fun a => P (i a) (b a)) (fun a t => A (b a) (j t)),smul_eq_mul]
  exact dvd_mul_of_dvd_right (unsorted A b j hj) _

lemma transposeDvd (A : Mat m n) : Δ A k ∣ Δ Aᵀ k := by
  apply divides.mpr
  intro i j hi hj
  rw [← det_transpose,transpose_submatrix,transpose_transpose]
  exact divides.mp (dvd_refl (Δ A k)) j i hj hi

lemma right (A : Mat m n) (Q : Mat n n) : Δ A k ∣ Δ (A*Q) k := by
  refine (transposeDvd A).trans ((left _ Qᵀ).trans ?_)
  rw [← transpose_mul]
  simpa using (transposeDvd (k := k) (A*Q)ᵀ)

lemma invariant (A : Mat m n) (P : Mat m m) (Q : Mat n n) (hp : IsUnit P) (hq : IsUnit Q)
    (k : ℕ) : Δ (P*A*Q) k = Δ A k := by
  apply Nat.dvd_antisymm _ ((left A P).trans (right _ Q))
  obtain ⟨U,rfl⟩ := hp
  obtain ⟨V,rfl⟩ := hq
  simpa [Matrix.mul_assoc] using
    ((right (k := k) (U.val*A*V.val) V⁻¹.val).trans (left _ U⁻¹.val))

def entry (D : Mat m n) (i : ℕ) :=
  if h : i < m ∧ i < n then (D ⟨i,h.1⟩ ⟨i,h.2⟩).natAbs else 0

lemma lower {i : Fin k → Fin n} (h : StrictMono i) (a : Fin k) : a.val ≤ (i a).val := by
  obtain ⟨a,ha⟩ := a
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
      (show (i ⟨a,by omega⟩).val < (i ⟨a+1,ha⟩).val from h (by simp)))

variable {D : Mat m n}

lemma value (s : Smith D r) (i : Fin m) (j : Fin n) (h : i.val = j.val) :
    (entry D i.val : ℤ) = D i j := by
  obtain ⟨a,ha⟩ := i
  obtain ⟨b,hb⟩ := j
  change a = b at h
  subst b
  simp only [entry,dite_eq_left (show a < m ∧ a < n from ⟨ha,hb⟩)]
  exact Int.natAbs_of_nonneg (s.nonneg _ _)

lemma positive (s : Smith D r) (i : ℕ) (h : i < r) : 0 < entry D i := by
  have := s.size
  let a : Fin m := ⟨i,by omega⟩
  let b : Fin n := ⟨i,by omega⟩
  have e := value s a b rfl
  have ne := (s.support a b).mpr ⟨rfl,h⟩
  change (entry D i : ℤ) = _ at e
  omega

lemma initialProduct (s : Smith D r) (h : k ≤ r) : Δ D k = ∏ a : Fin k, entry D a.val := by
  have hm := (le_min_iff.mp s.size).1
  have hn := (le_min_iff.mp s.size).2
  let i := Fin.castLE (h.trans hm)
  let j := Fin.castLE (h.trans hn)
  have hi : StrictMono i := fun _ _ x => x
  have hj : StrictMono j := fun _ _ x => x
  apply Nat.dvd_antisymm
  · have e : D.submatrix i j = diagonal (fun a => (entry D a.val : ℤ)) := by
      ext a b
      rw [submatrix_apply,diagonal_apply]
      split
      · subst b
        exact (value s (i a) (j a) rfl).symm
      next ne =>
        exact by_contra fun nz => ne (Fin.ext ((s.support _ _).mp nz).1)
    have d := divides.mp (dvd_refl (Δ D k)) i j hi hj
    rw [e,det_diagonal,← Nat.cast_prod,Int.natCast_dvd_natCast] at d
    exact d
  apply divides.mpr
  intro u v _ hv
  rw [Nat.cast_prod,det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  apply Finset.prod_dvd_prod_of_dvd
  intro a _
  rw [submatrix_apply]
  by_cases e : D (u (σ a)) (v a) = 0
  · rw [e]
    exact dvd_zero _
  have eq := ((s.support _ _).mp e).1
  change (entry D (i a).val : ℤ) ∣ _
  rw [value s (i a) (j a) rfl]
  exact s.chain _ _ _ _ rfl eq (show a.val ≤ (u (σ a)).val by rw [eq]; exact lower hv a)

lemma above (s : Smith D r) (h : r < k) : Δ D k = 0 := by
  apply Nat.eq_zero_of_zero_dvd
  apply divides.mpr
  intro i j hi _
  let a : Fin k := ⟨r,h⟩
  have he : ∀ b, D.submatrix i j a b = 0 := by
    intro b
    exact by_contra fun nz => (not_lt_of_ge (lower hi a)) ((s.support _ _).mp nz).2
  rw [det_eq_zero_of_row_eq_zero a he]
  exact dvd_zero _

lemma ratio (s : Smith D r) (a : ℕ) : entry D a = Δ D (a+1) / Δ D a := by
  by_cases h : a < r
  · rw [initialProduct s h,initialProduct s h.le,Fin.prod_univ_castSucc]
    exact (Nat.mul_div_cancel_left _ (Finset.prod_pos fun i _ =>
      positive s i.val (i.isLt.trans h))).symm
  rw [above s (by omega),Nat.zero_div]
  unfold entry
  split
  · apply Int.natAbs_eq_zero.mpr
    exact by_contra fun nz => h ((s.support _ _).mp nz).2
  rfl

def Form (A D : Mat m n) (r : ℕ) : Prop :=
  Smith D r ∧ ∃ (P : Mat m m) (Q : Mat n n), IsUnit P ∧ IsUnit Q ∧ D = P*A*Q

lemma transfer {A : Mat m n} (e : Form A D r) (k : ℕ) : Δ D k = Δ A k := by
  obtain ⟨_,P,Q,hp,hq,rfl⟩ := e
  exact invariant _ _ _ hp hq k

lemma detects {A : Mat m n} (e : Form A D r) (k : ℕ) : Δ A k ≠ 0 ↔ k ≤ r := by
  rw [← transfer e k]
  constructor
  · intro z
    exact le_of_not_gt fun h => z (above e.1 h)
  intro h
  rw [initialProduct e.1 h]
  exact (Finset.prod_pos fun i _ => positive e.1 i.val (i.isLt.trans_le h)).ne'

lemma agree {A D' : Mat m n} {r' : ℕ} (e : Form A D r) (e' : Form A D' r') :
    r = r' ∧ D = D' := by
  refine ⟨le_antisymm ((detects e' r).mp ((detects e r).mpr le_rfl))
    ((detects e r').mp ((detects e' r').mpr le_rfl)),?_⟩
  ext i j
  by_cases eq : i.val = j.val
  · rw [← value e.1 i j eq,← value e'.1 i j eq,ratio e.1,ratio e'.1,
      transfer e,transfer e,transfer e',transfer e']
  have z : D i j = 0 := by_contra fun nz => eq ((e.1.support _ _).mp nz).1
  have z' : D' i j = 0 := by_contra fun nz => eq ((e'.1.support _ _).mp nz).1
  exact z.trans z'.symm

lemma example23 : Δ (!![2,0;0,3] : Mat 2 2) 1 = 1 := by
  let A : Mat 2 2 := !![2,0;0,3]
  have h (i : Fin 2) : (Δ A 1 : ℤ) ∣ A i i := by
    let f := fun _ : Fin 1 => i
    have hf : StrictMono f := by intro x y h; exact False.elim (by omega)
    simpa [det_fin_one,f] using (divides.mp (dvd_refl (Δ A 1)) f f hf hf)
  have a : (Δ A 1 : ℤ) ∣ 2 := h 0
  have b : (Δ A 1 : ℤ) ∣ 3 := h 1
  change Δ A 1 = 1
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub b a))

theorem certificate (A : Mat m n) :
    (∀ (P : Mat m m) (Q : Mat n n), IsUnit P → IsUnit Q → ∀ k, Δ (P*A*Q) k = Δ A k) ∧
    (∀ (D : Mat m n) (r : ℕ), Form A D r →
      (∀ k, Δ A k ≠ 0 ↔ k ≤ r) ∧
      (∀ k, k ≤ r → Δ A k = ∏ i : Fin k, entry D i.val) ∧
      (∀ k, r < k → Δ A k = 0) ∧
      (∀ i, i < r → entry D i = Δ A (i+1) / Δ A i)) ∧
    (∃! D : Mat m n, ∃ r, Form A D r) ∧
    Δ (!![2,0;0,3] : Mat 2 2) 1 = 1 := by
  refine ⟨invariant A,?_,?_,example23⟩
  · intro D r e
    refine ⟨detects e,fun k h => (transfer e k).symm.trans (initialProduct e.1 h),
      fun k h => (transfer e k).symm.trans (above e.1 h),?_⟩
    intro i _
    rw [ratio e.1,transfer e,transfer e]
  obtain ⟨P,Q,D,r,hp,hq,_,_,hd,_,s,_⟩ := smallestEntryToTheCorner A
  have e : Form A D r := ⟨s,P,Q,hp,hq,hd⟩
  refine ⟨D,⟨r,e⟩,?_⟩
  rintro D' ⟨r',e'⟩
  exact (agree e' e).2

end Arche.Lessons.Astra.AbelianSmithNormalForm3.Minors
