import Mathlib
import Arche.Lessons.Partitions.Basic

namespace Arche.Lessons.Partitions.Major
noncomputable section

open Finset
def inv : List ℕ → ℕ
  | [] => 0
  | x::xs => (xs.filter (· < x)).length + inv xs

def maj (a p : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (if p > x then a else 0) + maj (a+1) x xs

def desc (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (if p > x then 1 else 0) + desc x xs

lemma advance (l : List ℕ) (a p : ℕ) : maj (a+1) p l = maj a p l + desc p l := by
  induction l generalizing a p with
  | nil => simp [maj,desc]
  | cons x l ih => simp only [maj,desc,ih (a+1) x]; split <;> omega

lemma inversions (l : List ℕ) (m i : ℕ) (h : ∀ x ∈ l, x < m) (hi : i ≤ l.length) :
    inv (l.insertIdx i m) = inv l + (l.length-i) := by
  induction l generalizing i with
  | nil => have : i = 0 := by simpa using hi
           simp [this,inv]
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    cases i with
    | zero =>
      have f : l.filter (· < m) = l := List.filter_eq_self.mpr (by simpa using h.2)
      simp [inv,h.1,f,add_comm]
    | succ i =>
      have b : i ≤ l.length := by simpa using hi
      have per : (l.insertIdx i m).Perm (m::l) := by
        exact List.perm_insertIdx _ _ b
      have e := (per.filter (fun y => decide (y < x))).length_eq
      simp [show ¬ m < x by omega] at e
      simp [inv,ih i h.2 b,e,add_assoc]

variable {R : Type*} [CommRing R] (q : R)
def block (n : ℕ) := ∑ j ∈ range n, q^(j+1)

lemma more (n : ℕ) : block q (n+1) = block q n + q^(n+1) :=
  sum_range_succ _ _

lemma slide (n : ℕ) : q * block q n = block q n + q^(n+1) - q := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [more q n,mul_add,ih,pow_succ q (n+1)]; ring

-- The two blocks correspond to descents and non-descents, with starting offset a.
lemma slots (l : List ℕ) (m a p : ℕ) (h : ∀ x ∈ l, x < m) (hp : p ≤ m) :
    (∑ i ∈ range l.length, q^maj a p (l.insertIdx i m)) =
      q^maj a p l * (block q (desc p l) +
        q^a * (block q l.length - block q (desc p l))) := by
  induction l generalizing a p with
  | nil => simp [block,desc]
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.length_cons,sum_range_succ']
    simp only [List.insertIdx_succ_cons,List.insertIdx_zero,maj,desc,
      ite_eq_right (show ¬ p > m by omega),ite_eq_left h.1,zero_add,advance l (a+1) x]
    simp_rw [pow_add,← mul_sum]
    rw [ih (a+1) x h.2 h.1.le,more q l.length]
    split
    · rw [add_comm 1,more]
      simp only [pow_add,pow_one]
      linear_combination q^a * q^maj (a+1) x l * q^a * (slide q l.length - slide q (desc x l))
    · simp only [zero_add,pow_zero,pow_add,pow_one]
      linear_combination q^maj (a+1) x l * q^a * (slide q l.length - slide q (desc x l))

lemma atEnd (l : List ℕ) (m a p : ℕ) (h : ∀ x ∈ l, x < m) (hp : p ≤ m) :
    maj a p (l.insertIdx l.length m) = maj a p l := by
  induction l generalizing a p with
  | nil => simp [maj,show ¬ p > m by omega]
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.length_cons,List.insertIdx_succ_cons,maj,ih (a+1) x h.2 h.1.le]

lemma factor (l : List ℕ) (m : ℕ) (h : ∀ x ∈ l, x < m) :
    (∑ i ∈ range (l.length+1), q^maj 0 0 (l.insertIdx i m)) =
      q^maj 0 0 l * ∑ i ∈ range (l.length+1), q^i := by
  rw [sum_range_succ,slots q l m 0 0 h (Nat.zero_le _),atEnd l m 0 0 h (Nat.zero_le _),
    sum_range_succ' (fun i => q^i)]
  unfold block
  ring

abbrev Code (n : ℕ) := ∀ i : Fin n, Fin (i.val+1)
def extend (n : ℕ) : Fin (n+1) × Code n ≃ Code (n+1) :=
  Fin.snocEquiv (fun i => Fin (i.val+1))
def word : (n : ℕ) → Code n → List ℕ
  | 0,_ => []
  | n+1,c => let t := (extend n).symm c
             (word n t.2).insertIdx t.1.val (n+1)

lemma decode (n : ℕ) (i : Fin (n+1)) (c : Code n) :
    word (n+1) (extend n (i,c)) = (word n c).insertIdx i.val (n+1) := by
  rw [word]; simp

lemma valid (n : ℕ) (c : Code n) :
    (word n c).length = n ∧ ∀ x ∈ word n c, x < n+1 := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    obtain ⟨⟨i,d⟩,rfl⟩ := (extend n).surjective c
    rw [decode]
    obtain ⟨len,h⟩ := ih d
    have e := List.perm_insertIdx (n+1) (word n d) (show i.val ≤ _ by omega)
    rw [e.length_eq]
    refine ⟨by simp [len],fun x hx => ?_⟩
    rcases List.mem_cons.mp (e.mem_iff.mp hx) with rfl | g
    · omega
    · exact Nat.lt_succ_of_lt (h x g)

lemma invFactor (l : List ℕ) (m : ℕ) (h : ∀ x ∈ l, x < m) :
    (∑ i ∈ range (l.length+1), q^inv (l.insertIdx i m)) =
      q^inv l * ∑ i ∈ range (l.length+1), q^i := by
  rw [← sum_range_reflect (fun j => q^j),mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [inversions l m i h (Nat.le_of_lt_succ (mem_range.mp hi)),pow_add,Nat.add_sub_cancel]

lemma iterate (s : List ℕ → ℕ) (base : s [] = 0)
    (step : ∀ l : List ℕ, ∀ m : ℕ, (∀ x ∈ l, x < m) →
      (∑ i ∈ range (l.length+1), q^s (l.insertIdx i m)) =
      q^s l * ∑ i ∈ range (l.length+1), q^i) (n : ℕ) :
    (∑ c : Code n, q^s (word n c)) =
      ∏ j ∈ range n, ∑ i ∈ range (j+1), q^i := by
  induction n with
  | zero => simp [word,base,Code]
  | succ n ih =>
    rw [← Equiv.sum_comp (extend n),Fintype.sum_prod_type,sum_comm,prod_range_succ,← ih,sum_mul]
    apply sum_congr rfl
    intro c _
    simp only [decode]
    obtain ⟨len,h⟩ := valid n c
    have e := step _ _ h
    rw [len] at e
    rw [Fin.sum_univ_eq_sum_range (fun i => q^s ((word n c).insertIdx i (n+1)))]
    exact e

/-- comb.partitions.major.proof, permutations indexed by successive insertion positions. -/
theorem major (n : ℕ) :
    (∑ c : Code n, q^inv (word n c)) = (∑ c : Code n, q^maj 0 0 (word n c)) ∧
    (∑ c : Code n, q^maj 0 0 (word n c)) =
      ∏ j ∈ range n, ∑ i ∈ range (j+1), q^i := by
  have i := iterate q inv rfl (invFactor q) n
  have m := iterate q (maj 0 0) rfl (factor q) n
  exact ⟨i.trans m.symm,m⟩

/-- comb.partitions.major.proof, coefficient form. -/
theorem counts (n k : ℕ) :
    #{c : Code n | inv (word n c) = k} = #{c : Code n | maj 0 0 (word n c) = k} := by
  have e := congrArg (fun f : PowerSeries ℤ => PowerSeries.coeff k f)
    (major PowerSeries.X n).1
  simp [map_sum,PowerSeries.coeff_X_pow] at e
  simpa only [@eq_comm ℕ k] using e

def standard : ℕ → List ℕ
  | 0 => []
  | n+1 => (n+1)::standard n

lemma belongs (n : ℕ) (c : Code n) : (word n c).Perm (standard n) := by
  induction n with
  | zero => simp [word,standard]
  | succ n ih =>
    obtain ⟨⟨i,d⟩,rfl⟩ := (extend n).surjective c
    rw [decode,standard]
    have len := (valid n d).1
    exact (List.perm_insertIdx _ _ (by omega)).trans ((ih d).cons _)

lemma position (l : List ℕ) (m i : ℕ) (h : ∀ x ∈ l, x < m) (hi : i ≤ l.length) :
    (l.insertIdx i m).idxOf m = i := by
  induction l generalizing i with
  | nil => simp at hi; simp [hi]
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.insertIdx_succ_cons]
      rw [List.idxOf_cons_ne _ h.1.ne,ih i h.2 (by simpa using hi)]

lemma codes (n : ℕ) : Function.Injective (word n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro c d e
    obtain ⟨⟨i,u⟩,rfl⟩ := (extend n).surjective c
    obtain ⟨⟨j,v⟩,rfl⟩ := (extend n).surjective d
    rw [decode,decode] at e
    obtain ⟨lu,hu⟩ := valid n u
    obtain ⟨lv,hv⟩ := valid n v
    have ij : i=j := Fin.ext (by
      rw [← position _ _ _ hu (show i.val ≤ _ by omega),e,position _ _ _ hv (by omega)])
    subst j
    rw [ih (List.insertIdx_injective _ _ e)]

def perms (n : ℕ) := (standard n).permutations.toFinset

/-- comb.partitions.major.proof, completeness of the insertion indexing. -/
theorem enumeration (n : ℕ) : univ.image (word n) = perms n := by
  have len : (standard n).length = n := by induction n <;> simp_all [standard]
  have nodup : (standard n).Nodup := by
    induction n with
    | zero => simp [standard]
    | succ n ih =>
      have c : Code n := fun i => ⟨0,by omega⟩
      rw [standard,List.nodup_cons]
      refine ⟨fun g => ?_,ih (by simpa [standard] using len)⟩
      exact (valid n c).2 _ ((belongs n c).mem_iff.mpr g) |>.false
  have card : Fintype.card (Code n) = n.factorial := by
    clear len nodup
    induction n with
    | zero => simp [Code]
    | succ n ih => rw [← Fintype.card_congr (extend n),Fintype.card_prod,Fintype.card_fin,ih,
        Nat.factorial_succ]
  apply eq_of_subset_of_card_le
  · intro l hl
    obtain ⟨c,_,rfl⟩ := mem_image.mp hl
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (belongs n c))
  · rw [perms,List.toFinset_card_of_nodup (List.nodup_permutations _ nodup),
      List.length_permutations,len,card_image_of_injective _ (codes n),card_univ,card]

/-- comb.partitions.major.proof, both sums and all level sets on permutation words. -/
theorem distribution (n : ℕ) :
    (∑ l ∈ perms n, q^inv l) = (∑ l ∈ perms n, q^maj 0 0 l) ∧
    (∑ l ∈ perms n, q^maj 0 0 l) = (∏ j ∈ range n, ∑ i ∈ range (j+1), q^i) ∧
    ∀ k, #{l ∈ perms n | inv l = k} = #{l ∈ perms n | maj 0 0 l = k} := by
  rw [← enumeration,sum_image (codes n).injOn,sum_image (codes n).injOn]
  refine ⟨(major q n).1,(major q n).2,fun k => ?_⟩
  rw [filter_image,filter_image,card_image_of_injective _ (codes n),
    card_image_of_injective _ (codes n)]
  exact counts n k
