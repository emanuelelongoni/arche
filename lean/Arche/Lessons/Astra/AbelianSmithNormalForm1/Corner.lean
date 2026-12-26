import Arche.Lessons.Astra.AbelianSmithNormalForm1.Rank

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner

open Matrix

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

variable {m n : ℕ}

inductive Op (m : ℕ) where
  | swap (i j : Fin m)
  | neg (i : Fin m)
  | add (i j : Fin m) (h : i ≠ j) (z : ℤ)

def Op.act (o : Op m) (A : Mat m n) : Mat m n :=
  Matrix.of fun i j => match o with
    | .swap a b => A (Equiv.swap a b i) j
    | .neg a => if i = a then -A i j else A i j
    | .add a b _ z => if i = a then A i j + z * A b j else A i j

def Op.undo : Op m → Op m
  | .swap a b => .swap a b
  | .neg a => .neg a
  | .add a b h z => .add a b h (-z)

lemma Op.cancel (o : Op m) (A : Mat m n) : o.undo.act (o.act A) = A := by
  ext i j
  cases o with
  | swap a b => simp [act, undo]
  | neg a => by_cases h : i = a <;> simp [act, undo, h]
  | add a b h z => by_cases e : i = a <;> simp [act, undo, e, h.symm]

lemma Op.mul (o : Op m) (A : Mat m n) : o.act (1 : Mat m m) * A = o.act A := by
  ext i j
  have eq (a : Fin m) : ∑ k, (1 : Mat m m) a k * A k j = A a j :=
    congrArg (fun M : Mat m n => M a j) (Matrix.one_mul A)
  cases o with
  | swap a b => exact eq _
  | neg a => by_cases h : i = a <;> simp [Matrix.mul_apply, act, h, Finset.sum_neg_distrib, eq]
  | add a b h z =>
    by_cases e : i = a <;>
      simp [Matrix.mul_apply, act, e, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, eq]

lemma Op.unit (o : Op m) : IsUnit (o.act (1 : Mat m m)) := by
  have e := (o.undo.mul (o.act (1 : Mat m m))).trans (o.cancel 1)
  have e2 := (o.mul (o.undo.act (1 : Mat m m)))
  have u : o.undo.undo = o := by cases o <;> simp [undo]
  have f := o.undo.cancel (1 : Mat m m)
  rw [u] at f
  exact ⟨⟨_, _, e2.trans f, e⟩, rfl⟩

def Elementary (E : Mat m m) : Prop :=
  ∃ o : Op m, E = o.act (1 : Mat m m) ∨ E = (o.act (1 : Mat m m))ᵀ

def Product (P : Mat m m) : Prop := P ∈ Submonoid.closure {E | Elementary E}

inductive Moves : {m n : ℕ} → Mat m n → Mat m n → Prop where
  | refl {m n : ℕ} (A : Mat m n) : Moves A A
  | row {m n : ℕ} (A : Mat m n) (o : Op m) : Moves A (o.act A)
  | transpose {m n : ℕ} {A B : Mat m n} : Moves A B → Moves Aᵀ Bᵀ
  | trans {m n : ℕ} {A B C : Mat m n} : Moves A B → Moves B C → Moves A C

variable {A B : Mat m n}

lemma Moves.symm (h : Moves A B) : Moves B A := by
  induction h with
  | refl A => exact .refl A
  | row A o => simpa only [o.cancel] using Moves.row (o.act A) o.undo
  | transpose _ ih => exact ih.transpose
  | trans _ _ ih jk => exact jk.trans ih

lemma Moves.dvd (h : Moves A B) {d : ℤ} (hd : ∀ i j, d ∣ A i j) : ∀ i j, d ∣ B i j := by
  induction h with
  | refl => exact hd
  | row A o =>
    intro i j
    cases o with
    | swap a b => exact hd _ _
    | neg a => by_cases e : i = a <;> simp [Op.act, e, hd]
    | add a b h z =>
      by_cases e : i = a
      · simp only [Op.act, of_apply, ite_eq_left e]
        exact dvd_add (hd _ _) (dvd_mul_of_dvd_right (hd _ _) _)
      · simp [Op.act, e, hd]
  | transpose _ ih => exact fun i j => ih (fun a b => hd b a) j i
  | trans _ _ ih jk => exact jk (ih hd)

lemma Product.transpose {P : Mat m m} (h : Product P) : Product Pᵀ := by
  unfold Product at *
  induction h using Submonoid.closure_induction with
  | mem E h =>
    obtain ⟨o, rfl | rfl⟩ := (show Elementary E from h)
    · exact Submonoid.subset_closure (show Elementary _ from ⟨o, Or.inr rfl⟩)
    · rw [transpose_transpose]
      exact Submonoid.subset_closure (show Elementary _ from ⟨o, Or.inl rfl⟩)
  | one => rw [transpose_one]; exact one_mem _
  | mul _ _ _ _ ih jk => rw [transpose_mul]; exact mul_mem jk ih

lemma Moves.products (h : Moves A B) :
    ∃ (P : Mat m m) (Q : Mat n n), IsUnit P ∧ IsUnit Q ∧ Product P ∧ Product Q ∧ B = P * A * Q := by
  induction h with
  | refl A => exact ⟨1, 1, isUnit_one, isUnit_one, one_mem _, one_mem _, by simp⟩
  | row A o =>
    refine ⟨o.act 1, 1, o.unit, isUnit_one, ?_, one_mem _, by rw [Matrix.mul_one, o.mul]⟩
    exact Submonoid.subset_closure (show Elementary _ from ⟨o, Or.inl rfl⟩)
  | transpose _ ih =>
    obtain ⟨P,Q,hp,hq,ep,eq,e⟩ := ih
    exact ⟨Qᵀ,Pᵀ,(by rwa [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]), (by rwa [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]),eq.transpose,ep.transpose,by rw [e]; simp [Matrix.mul_assoc]⟩
  | trans _ _ ih jk =>
    obtain ⟨P,Q,hp,hq,ep,eq,e⟩ := ih
    obtain ⟨U,V,hu,hv,eu,ev,f⟩ := jk
    exact ⟨U*P,Q*V,hu.mul hp,hq.mul hv,mul_mem eu ep,mul_mem eq ev,by rw [f,e]; simp [Matrix.mul_assoc]⟩

def block (d : ℤ) (A : Mat m n) : Mat (m+1) (n+1) :=
  Matrix.of (Fin.cons (Fin.cons d (fun _ => 0))
    (fun i => Fin.cons 0 (fun j => A i j)))

@[simp] lemma corner (d : ℤ) : block d A 0 0 = d := rfl
@[simp] lemma firstCol (d : ℤ) (i : Fin m) : block d A i.succ 0 = 0 := by simp [block]
@[simp] lemma firstRow (d : ℤ) (j : Fin n) : block d A 0 j.succ = 0 := by simp [block]
@[simp] lemma tail (d : ℤ) (i : Fin m) (j : Fin n) : block d A i.succ j.succ = A i j := by simp [block]

lemma block_transpose (d : ℤ) : (block d A)ᵀ = block d Aᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

def Op.shift : Op m → Op (m+1)
  | .swap a b => .swap a.succ b.succ
  | .neg a => .neg a.succ
  | .add a b h z => .add a.succ b.succ (by simpa) z

lemma Moves.block (h : Moves A B) (d : ℤ) :
    Moves (Corner.block d A) (Corner.block d B) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih jk => exact ih.trans jk
  | transpose _ ih => simpa only [block_transpose] using ih.transpose
  | row A o =>
    have e : o.shift.act (Corner.block d A) = Corner.block d (o.act A) := by
      ext i j
      cases o <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [Op.shift, Op.act, Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero _)] <;> split_ifs <;> simp_all
    rw [← e]
    exact .row _ _

def Least (A : Mat m n) (d : ℤ) : Prop :=
  ∀ B, Moves A B → ∀ i j, B i j ≠ 0 → d ≤ |B i j|

lemma Least.move {d : ℤ} (h : Least A d) (e : Moves A B) : Least B d :=
  fun C g => h C (e.trans g)

lemma Least.transpose {d : ℤ} (h : Least A d) : Least Aᵀ d :=
  fun C g i j => h Cᵀ g.transpose j i

section
variable {M : Mat (m+1) (n+1)} {d : ℤ}

lemma pivot (hM : M ≠ 0) :
    ∃ (B : Mat (m+1) (n+1)) (d : ℤ), Moves M B ∧ 0 < d ∧ B 0 0 = d ∧ Least B d := by
  classical
  let S := fun r : ℕ => ∃ B, Moves M B ∧ ∃ i j, B i j ≠ 0 ∧ (B i j).natAbs = r
  have ex : ∃ r, S r := by
    obtain ⟨i,j,h⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra! h
      exact hM (Matrix.ext h)
    exact ⟨_,M,.refl _,i,j,h,rfl⟩
  obtain ⟨B,hB,i,j,hij,e⟩ := Nat.find_spec ex
  have low : Least M |B i j| := by
    intro C hC a b hn
    have l := Nat.find_min' ex (m := (C a b).natAbs) ⟨C,hC,a,b,hn,rfl⟩
    rw [← e] at l
    simpa using (Int.ofNat_le.mpr l)
  let T := (Op.swap 0 i).act B
  let U := ((Op.swap 0 j).act Tᵀ)ᵀ
  have hu : Moves M U := (hB.trans (.row _ (.swap 0 i))).trans (Moves.row Tᵀ (.swap 0 j)).transpose
  have eu : U 0 0 = B i j := by simp [U,T,Op.act,Function.swap]
  by_cases pos : 0 ≤ B i j
  · exact ⟨U,_,hu,abs_pos.mpr hij,eu.trans (abs_of_nonneg pos).symm,low.move hu⟩
  · have hv := hu.trans (.row _ (.neg 0))
    exact ⟨_,_,hv,abs_pos.mpr hij,by simp [Op.act,eu,abs_of_neg (lt_of_not_ge pos)],low.move hv⟩

lemma dividesCol (pos : 0 < d) (e : M 0 0 = d) (h : Least M d) (i : Fin m) :
    d ∣ M i.succ 0 := by
  let x := M i.succ 0
  let o := Op.add i.succ 0 (Fin.succ_ne_zero _) (-(x / d))
  have eq : o.act M i.succ 0 = x % d := by
    simp only [o, Op.act, of_apply, ite_true, e]
    change x + -(x / d) * d = x % d
    rw [Int.emod_def]
    ring
  have small := h _ (.row _ o) i.succ 0
  rw [eq, abs_of_nonneg (Int.emod_nonneg x pos.ne')] at small
  exact Int.dvd_of_emod_eq_zero (Classical.byContradiction fun hn => (Int.emod_lt_of_pos x pos).not_ge (small hn))

lemma clearCol (pos : 0 < d) (e : M 0 0 = d) (h : Least M d) (s : Finset (Fin m)) :
    ∃ B, Moves M B ∧ (∀ j, B 0 j = M 0 j) ∧ ∀ i ∈ s, B i.succ 0 = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M,.refl _,fun _ => rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B,hb,er,ec⟩ := ih
    obtain ⟨z,hz⟩ := dividesCol pos ((er 0).trans e) (h.move hb) i
    refine ⟨_,hb.trans (.row B (.add i.succ 0 (Fin.succ_ne_zero _) (-z))),?_,?_⟩
    · intro j
      simp [Op.act, Ne.symm (Fin.succ_ne_zero i), er]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [Op.act, hz, er, e, mul_comm]
      · have ne : a ≠ i := by rintro rfl; contradiction
        simp [Op.act, ne, ec a ha]

lemma reduce (hm : M ≠ 0) : ∃ (d : ℤ) (B : Mat m n), Moves M (block d B) ∧ 0 < d ∧
    ∀ i j, d ∣ B i j := by
  obtain ⟨A,d,ha,pos,e,h⟩ := pivot hm
  obtain ⟨T,ht,et,ct⟩ := clearCol pos (show Aᵀ 0 0 = d from e) h.transpose Finset.univ
  obtain ⟨U,hu,eu,cu⟩ := clearCol pos (show Tᵀ 0 0 = d from (et 0).trans e)
    (h.move ht.transpose) Finset.univ
  let B := U.submatrix Fin.succ Fin.succ
  have eb : U = block d B := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      rw [eu]
      cases j using Fin.cases with
      | zero => exact (et 0).trans e
      | succ j => simpa using ct j (Finset.mem_univ _)
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa using cu i (Finset.mem_univ _)
      | succ j => simp [B]
  rw [eb] at hu
  have g := ht.transpose.trans hu
  refine ⟨d,B,ha.trans g,pos,?_⟩
  intro i j
  let o := Op.add 0 i.succ (Fin.succ_ne_zero _).symm 1
  have step := (h.move (g.trans (.row _ o))).transpose
  have ed : (o.act (block d B))ᵀ 0 0 = d := by simp [o,Op.act]
  simpa [o,Op.act] using dividesCol pos ed step j

end

structure Smith (D : Mat m n) (r : ℕ) : Prop where
  size : r ≤ min m n
  support : ∀ i j, D i j ≠ 0 ↔ i.val = j.val ∧ i.val < r
  nonneg : ∀ i j, 0 ≤ D i j
  chain : ∀ (i : Fin m) (j : Fin n) (a : Fin m) (b : Fin n), i.val = j.val → a.val = b.val → i ≤ a → D i j ∣ D a b

lemma Smith.zero : Smith (0 : Mat m n) 0 :=
  ⟨Nat.zero_le _,by simp,by simp,by simp⟩

lemma Smith.extend {r : ℕ} (h : Smith B r) {d : ℤ} (pos : 0 < d) (hd : ∀ i j, d ∣ B i j) :
    Smith (block d B) (r+1) := by
  refine ⟨by have := h.size; omega,?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pos.ne', h.support]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pos.le,h.nonneg]
  · intro i j a b
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      cases a using Fin.cases <;> cases b using Fin.cases <;> simp [hd]
    exact h.chain _ _ _ _

lemma diagonalise (A : Mat m n) : ∃ D r, Moves A D ∧ Smith D r := by
  induction m generalizing n with
  | zero =>
    have e : A = 0 := Matrix.ext (fun i => Fin.elim0 i)
    exact ⟨A,0,.refl _,e.symm ▸ Smith.zero⟩
  | succ m ih =>
    cases n with
    | zero =>
      have e : A = 0 := Matrix.ext (fun _ j => Fin.elim0 j)
      exact ⟨A,0,.refl _,e.symm ▸ Smith.zero⟩
    | succ n =>
      by_cases e : A = 0
      · exact ⟨A,0,.refl _,e.symm ▸ Smith.zero⟩
      obtain ⟨d,B,h,pos,hb⟩ := reduce e
      obtain ⟨D,r,g,hs⟩ := ih B
      exact ⟨_,_,h.trans (g.block d),hs.extend pos (g.dvd hb)⟩

theorem smallestEntryToTheCorner (A : Mat m n) :
    ∃ (P : Mat m m) (Q : Mat n n) (D : Mat m n) (r : ℕ),
      IsUnit P ∧ IsUnit Q ∧ Product P ∧ Product Q ∧ D = P * A * Q ∧ Moves A D ∧
      Smith D r ∧ (A.map (Int.cast : ℤ → ℚ)).rank = r := by
  obtain ⟨D,r,h,s⟩ := diagonalise A
  obtain ⟨P,Q,hp,hq,ep,eq,e⟩ := h.products
  exact ⟨P,Q,D,r,hp,hq,ep,eq,e,h,s,Rank.rank A D P Q hp hq e s.size s.support⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner
