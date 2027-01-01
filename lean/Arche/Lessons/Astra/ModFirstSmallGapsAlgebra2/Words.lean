import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Relations

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Words
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared


variable {m : ℕ}

theorem ins_append (a b : Word m) : ins (a++b) = ins a * ins b := by
  induction a with
  | nil => simp [ins]
  | cons i a h => rw [List.cons_append,ins,ins,h,mul_assoc]

theorem del_append (a b : Word m) : del (a++b) = del b * del a := by
  induction a with
  | nil => simp [del]
  | cons i a h => rw [List.cons_append,del,del,h,mul_assoc]

theorem cancel (a : Word m) : del a * ins a = 1 := by
  induction a with
  | nil => simp [ins,del]
  | cons i a h =>
    rw [del,ins,mul_assoc,← mul_assoc (P i),Relations.pi_sj,ite_eq_left rfl,one_mul,h]

theorem first (a t : Word m) : del a * ins (a++t) = ins t := by
  rw [ins_append,← mul_assoc,cancel,one_mul]

theorem second (a t : Word m) : del (a++t) * ins a = del t := by
  rw [del_append,mul_assoc,cancel,mul_one]

theorem mismatch (a b : Word m) (l : ¬∃ t, b = a++t) (r : ¬∃ t, a = b++t) :
    del a * ins b = 0 := by
  induction a generalizing b with
  | nil => exact (l ⟨b,rfl⟩).elim
  | cons i a ih =>
    cases b with
    | nil => exact (r ⟨i::a,rfl⟩).elim
    | cons j b =>
      rw [del,ins,mul_assoc,← mul_assoc (P i),Relations.pi_sj]
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl,one_mul]
        exact ih b (fun ⟨t,e⟩ => l ⟨t,by rw [e,List.cons_append]⟩)
          (fun ⟨t,e⟩ => r ⟨t,by rw [e,List.cons_append]⟩)
      · rw [ite_eq_right h,zero_mul,mul_zero]

theorem times_right (a b d t : Word m) :
    term a b * term (b++t) d = term (a++t) d := by
  unfold term
  rw [← mul_assoc,mul_assoc (ins a),first,ins_append]

theorem times_left (a c d t : Word m) :
    term a (c++t) * term c d = term a (d++t) := by
  unfold term
  rw [← mul_assoc,mul_assoc (ins a),second,del_append,mul_assoc]

theorem times_zero (a b c d : Word m) (l : ¬∃ t, c = b++t) (r : ¬∃ t, b = c++t) :
    term a b * term c d = 0 := by
  unfold term
  rw [← mul_assoc,mul_assoc (ins a),mismatch _ _ l r,mul_zero,zero_mul]

lemma product (a b c d : Word m) : SumForm (term a b * term c d) := by
  by_cases l : ∃ t, c = b++t
  · obtain ⟨t,rfl⟩ := l
    rw [times_right]; exact .single _ _
  by_cases r : ∃ t, b = c++t
  · obtain ⟨t,rfl⟩ := r
    rw [times_left]; exact .single _ _
  rw [times_zero _ _ _ _ l r]; exact .zero

lemma mult {x y : R m} (h : SumForm x) (k : SumForm y) : SumForm (x*y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | single a b =>
    induction k with
    | zero => rw [mul_zero]; exact .zero
    | single c d => exact product a b c d
    | add _ _ u v => rw [mul_add]; exact .add u v
  | add _ _ u v => rw [add_mul]; exact .add u v
lemma repeated {x : R m} (h : SumForm x) (n : ℕ) : SumForm (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul]; exact .add ih h

lemma negative (hm : 3 ≤ m) {x : R m} (h : SumForm x) : SumForm (-x) := by
  let : NeZero (m-1) := ⟨by omega⟩
  let n := (-1 : K m).val
  have v : n • x = -x := by
    apply Subtype.ext
    change n • (x : E m) = -(x : E m)
    rw [← Nat.cast_smul_eq_nsmul (K m),show (n : K m) = -1 from
      ZMod.natCast_zmod_val _]
    exact neg_one_smul (K m) (x : E m)
  rw [← v]; exact repeated h n

@[simp] lemma empty : term ([] : Word m) [] = 1 := by rw [term,ins,del,one_mul]

theorem normal (hm : 3 ≤ m) (x : R m) : SumForm x := by
  obtain ⟨f,h⟩ := x
  refine Subring.closure_induction (s := gens m) (p := fun f h => SumForm (⟨f,h⟩ : R m))
    ?_ (show SumForm (0 : R m) from .zero) ?_ ?_ ?_ ?_ h
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · change SumForm (S i)
      simpa only [term,ins,del,mul_one] using (SumForm.single [i] [])
    · change SumForm (P i)
      simpa only [term,ins,del,one_mul] using (SumForm.single [] [i])
  · change SumForm (1 : R m)
    rw [← empty]; exact .single _ _
  · exact fun _ _ _ _ u v => .add u v
  · exact fun _ _ u => negative hm u
  · exact fun _ _ _ _ u v => mult u v

lemma representation (hm : 3 ≤ m) (x : R m) :
    ∃ l : List (Word m × Word m), (l.map (fun d => term d.1 d.2)).sum = x := by
  induction normal hm x with
  | zero => exact ⟨[],rfl⟩
  | single a b => exact ⟨[(a,b)],by simp⟩
  | add _ _ h k =>
    obtain ⟨l,rfl⟩ := h
    obtain ⟨u,rfl⟩ := k
    exact ⟨l++u,by rw [List.map_append,List.sum_append]⟩

end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Words
