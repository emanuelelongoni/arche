import Mathlib
import Arche.Lessons.Designs.Symmetric

namespace Arche.Lessons.Designs.Hadamard
open Finset Matrix Design Arche.Lessons.Designs.Symmetric FisherVariance
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

structure Had (H : Matrix X X ℚ) : Prop where
  sign : ∀ i j, H i j = 1 ∨ H i j = -1
  orth : ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0

lemma transposeHad {H : Matrix X X ℚ} (h : Had H) [Nonempty X] : Had Hᵀ := by
  let v : ℚ := Fintype.card X
  have pos : v ≠ 0 := by unfold v; positivity
  have gram : H * Hᵀ = v • (1 : Matrix X X ℚ) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
    simp only [transpose_apply,smul_eq_mul]
    by_cases e : i = j
    · subst j
      have sq (k) : H i k * H i k = 1 := by rcases h.sign i k with a|a <;> simp [a]
      simp [sq,v]
    simp [e,h.orth i j e]
  have inv : H * (v⁻¹ • Hᵀ) = 1 := by rw [Matrix.mul_smul,gram,inv_smul_smul₀ pos]
  have back := mul_eq_one_comm.mp inv
  rw [Matrix.smul_mul] at back
  refine ⟨fun i j => h.sign j i,fun i j e => ?_⟩
  have q := congrArg (fun M : Matrix X X ℚ => M i j) back
  simpa [Matrix.smul_apply,Matrix.mul_apply,Matrix.one_apply,e,pos] using q

omit [DecidableEq X] in
lemma normalize {H : Matrix (Option X) (Option X) ℚ} (h : Had H) :
    ∃ M : Matrix (Option X) (Option X) ℚ, Had M ∧ (∀ i, M i none = 1) ∧
      ∀ j, M none j = 1 := by
  let M := Matrix.of fun i j => H i none * H i j * H none j * H none none
  refine ⟨M,⟨?_,?_⟩,?_,?_⟩
  · intro i j
    simp only [M,of_apply]
    rcases h.sign i none with a|a <;> rcases h.sign i j with b|b <;>
      rcases h.sign none j with c|c <;> rcases h.sign none none with d|d <;> norm_num [a,b,c,d]
  · intro i j ne
    have eq (k) : M i k * M j k = (H i none * H j none) * (H i k * H j k) := by
      simp only [M,of_apply]
      rcases h.sign none k with a|a <;> rcases h.sign none none with b|b <;> rw [a,b] <;> ring
    simp_rw [eq,← mul_sum,h.orth i j ne,mul_zero]
  · intro i
    rcases h.sign i none with a|a <;> rcases h.sign none none with b|b <;> norm_num [M,a,b]
  · intro j
    rcases h.sign none j with a|a <;> rcases h.sign none none with b|b <;> norm_num [M,a,b]

def sgn (S : Finset X) (x : X) : ℚ := if x ∈ S then 1 else -1

lemma balance (S : Finset X) : ∑ x, sgn S x = 2 * S.card - (Fintype.card X : ℚ) := by
  have eq (x) : sgn S x = 2 * (if x ∈ S then (1:ℚ) else 0) - 1 := by
    by_cases h : x ∈ S <;> norm_num [sgn,h]
  simp [eq,sum_sub_distrib,mul_comm]

lemma overlap (S T : Finset X) : ∑ x, sgn S x * sgn T x =
    4 * (S ∩ T).card - 2*S.card - 2*T.card + (Fintype.card X : ℚ) := by
  have eq (x) : sgn S x * sgn T x =
      2 * sgn (S ∩ T) x - sgn S x - sgn T x + 1 := by
    by_cases s : x ∈ S <;> by_cases t : x ∈ T <;> norm_num [sgn,s,t]
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,balance,sum_const,card_univ,nsmul_eq_mul]
  ring

variable {n : ℕ}

lemma core (hn : 2 ≤ n) (v : Fintype.card X = 4*n-1)
    {M : Matrix (Option X) (Option X) ℚ} (h : Had M)
    (c : ∀ i, M i none = 1) (r : ∀ j, M none j = 1) :
    let B (i : X) := univ.filter fun j : X => M (some i) (some j) = 1
    (∀ i, (B i).card = 2*n-1) ∧ ∀ i j, i ≠ j → (B i ∩ B j).card = n-1 := by
  intro B
  have e (i j : X) : M (some i) (some j) = sgn (B i) j := by
    rcases h.sign (some i) (some j) with a|a <;> norm_num [sgn,B,a]
  have sz (i : X) : (B i).card = 2*n-1 := by
    have q := h.orth (some i) none (by simp)
    rw [Fintype.sum_option] at q
    simp only [c,r,mul_one,e,balance] at q
    have p : 2 * (B i).card + 1 = Fintype.card X := by exact_mod_cast
      (show 2 * ((B i).card : ℚ) + 1 = Fintype.card X by linarith)
    omega
  refine ⟨sz,fun i j ne => ?_⟩
  have q := h.orth (some i) (some j) (by simpa)
  rw [Fintype.sum_option] at q
  simp only [c,mul_one,e,overlap] at q
  have p : 4*(B i ∩ B j).card + Fintype.card X + 1 = 2*(B i).card + 2*(B j).card := by
    exact_mod_cast (show 4*((B i ∩ B j).card : ℚ) + Fintype.card X + 1 =
      2*(B i).card + 2*(B j).card by linarith)
  rw [sz,sz] at p
  omega

/-- comb.designs.hadamard.proof (a), indexing the extra row and column by none. -/
theorem equivalence (hn : 2 ≤ n) (v : Fintype.card X = 4*n-1) :
    (∃ H : Matrix (Option X) (Option X) ℚ, Had H) ↔
      Nonempty (Family X X 2 (2*n-1) (n-1)) := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨M,a,c,r⟩ := normalize h
    have row := core hn v a c r
    have col := core hn v (transposeHad a) r c
    refine ⟨⟨_,by decide,by omega,by omega,by omega,row.1,?_⟩⟩
    intro T ht
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ht
    refine Eq.trans (congrArg Finset.card ?_) (col.2 x y ne)
    ext i
    simp [insert_subset_iff]
    have t (u : X) : M (some i) (some u) = 1 ↔
        i ∈ univ.filter (fun j : X => M (some j) (some u) = 1) := by simp
    exact and_congr (t x) (t y)
  rintro ⟨D⟩
  let M : Matrix (Option X) (Option X) ℚ := Matrix.of fun i j => match i,j with
    | some a,some b => sgn (D.block a) b
    | _,_ => 1
  refine ⟨M,⟨?_,?_⟩⟩
  · intro i j
    cases i <;> cases j <;> simp [M,sgn]; tauto
  intro i j ne
  have a : (Fintype.card X : ℚ) = 4*n-1 := by rw [v,Nat.cast_sub (by omega)]; push_cast; ring
  have b : ((2*n-1 : ℕ) : ℚ) = 2*n-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Fintype.sum_option]
  cases i <;> cases j
  · contradiction
  · simp [M,balance,D.size,a,b]; ring
  · simp [M,balance,D.size,a,b]; ring
  · rename_i i j
    have m : (D.block i ∩ D.block j).card = n-1 := (symmetric D rfl).2.1 i j (by simpa using ne)
    simp [M,overlap,m,D.size,a,b,Nat.cast_sub (show 1 ≤ n by omega)]
    ring


variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable section
def chi (x : K) : ℚ := quadraticChar K x

lemma correlation (odd : ringChar K ≠ 2) (d : K) (hd : d ≠ 0) :
    ∑ a : K, chi a * chi (a+d) = -1 := by
  let e := ((Equiv.inv K).trans (Equiv.mulLeft₀ d hd)).trans (Equiv.addLeft 1)
  have step (a : K) : chi a * chi (a+d) = chi (e a) - if a = 0 then 1 else 0 := by
    change _ = chi (1+d*a⁻¹) - _
    by_cases h : a = 0
    · simp [chi,h]
    have eq : a+d = a*(1+d*a⁻¹) := by field_simp
    rw [eq,ite_eq_right h,sub_zero]
    unfold chi
    rw [map_mul,Int.cast_mul,← mul_assoc,← sq,← Int.cast_pow,quadraticChar_sq_one h]
    simp
  simp_rw [step]
  rw [sum_sub_distrib,e.sum_comp]
  simp only [chi,← Int.cast_sum,quadraticChar_sum_zero odd,Int.cast_zero]; simp

def C : Option K → Option K → ℚ
  | none,none => 0
  | some _,none | none,some _ => 1
  | some a,some b => chi (a-b)

lemma symmetricC (q : Fintype.card K % 4 = 1) (i j : Option K) : C i j = C j i := by
  cases i <;> cases j <;> try rfl
  rename_i a b
  have neg : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (by simp)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  change chi (a-b) = chi (b-a)
  rw [show a-b = (-1)*(b-a) by ring]
  unfold chi
  rw [map_mul,neg,one_mul]

lemma orthC (q : Fintype.card K % 4 = 1) (i j : Option K) (ne : i ≠ j) :
    ∑ k, C i k * C j k = 0 := by
  have odd : ringChar K ≠ 2 := fun h => by
    have := FiniteField.even_card_of_char_two h
    omega
  have zero (a : K) : ∑ b, chi (a-b) = 0 := by
    refine ((Equiv.subLeft a).sum_comp chi).trans ?_
    simp only [chi,← Int.cast_sum,quadraticChar_sum_zero odd,Int.cast_zero]
  rw [Fintype.sum_option]
  cases i <;> cases j
  · contradiction
  · simp [C,zero]
  · simp [C,zero]
  rename_i a b
  have t := (Equiv.subLeft a).sum_comp (fun x => chi x * chi (x+(b-a)))
  rw [correlation odd _ (sub_ne_zero.mpr (by grind))] at t
  have eq (x) : (Equiv.subLeft a) x + (b-a) = b-x := by change a-x+_ = _; abel
  simp_rw [eq] at t
  change 1*1 + ∑ x, chi (a-x)*chi (b-x) = 0
  rw [show ∑ x, chi (a-x)*chi (b-x) = -1 from t]
  norm_num

abbrev Two := Fin 2
def P : Matrix Two Two ℚ := !![1,1;1,-1]
def Q : Matrix Two Two ℚ := !![1,-1;-1,-1]
def double : Matrix (Option K × Two) (Option K × Two) ℚ :=
  Matrix.of fun i j => C i.1 j.1 * P i.2 j.2 + if i.1 = j.1 then Q i.2 j.2 else 0

lemma blockDot (i j k : Option K) (a b : Two) :
    ∑ t, double (i,a) (k,t) * double (j,b) (k,t) =
    C i k * C j k * (if a=b then 2 else 0) +
    (if i=k then C j k * (∑ t, Q a t * P b t) else 0) +
    (if j=k then C i k * (∑ t, P a t * Q b t) else 0) +
    (if i=k then if j=k then if a=b then 2 else 0 else 0 else 0) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_two,double,P,Q] <;> split_ifs <;> ring

/-- comb.designs.hadamard.proof (b), Paley doubling over the field of order q. -/
theorem paley (q : Fintype.card K % 4 = 1) :
    Fintype.card (Option K × Two) = 2*(Fintype.card K+1) ∧ Had (double (K := K)) := by
  refine ⟨by simp [Two,mul_comm],?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i = j
    · subst j
      have z : C i i = 0 := by cases i <;> simp [C,chi]
      fin_cases a <;> fin_cases b <;> norm_num [double,Q,z]
    have sign : C i j = 1 ∨ C i j = -1 := by
      cases i <;> cases j <;> simp [C] at *
      rename_i x y
      unfold chi
      exact_mod_cast quadraticChar_dichotomy (sub_ne_zero.mpr e)
    rcases sign with s|s <;> fin_cases a <;> fin_cases b <;> norm_num [double,P,e,s]
  rintro ⟨i,a⟩ ⟨j,b⟩ ne
  rw [Fintype.sum_prod_type]
  simp_rw [blockDot]
  have anti : (∑ t, Q a t * P b t) + (∑ t, P a t * Q b t) = 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two,P,Q]
  simp only [sum_add_distrib,← sum_mul,sum_ite_eq,mem_univ,ite_true]
  rw [symmetricC q j i,add_assoc (_ * _) (_ * _) (_ * _),← mul_add,anti]
  by_cases h : i = j
  · have d : a ≠ b := by grind
    simp [d]
  simp [orthC q i j h,Ne.symm h]

/-- comb.designs.hadamard.proof (b), prime-power existence. -/
theorem primePower (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (q : p^m % 4 = 1) :
    ∃ (Y : Type) (_inst : Fintype Y), Fintype.card Y = 2*(p^m+1) ∧
      ∃ H : Matrix Y Y ℚ, Had H := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p m
  let _ : Fintype K := Fintype.ofFinite _
  have v : Fintype.card K = p^m := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m hm
  obtain ⟨c,h⟩ := paley (K := K) (by rwa [v])
  exact ⟨_,inferInstance,c.trans (by rw [v]),_,h⟩

end

/-- comb.designs.hadamard.proof. Equivalence and Paley existence together. -/
theorem certificate :
    (∀ n : ℕ, 2 ≤ n → Fintype.card X = 4*n-1 →
      ((∃ H : Matrix (Option X) (Option X) ℚ, Had H) ↔
        Nonempty (Family X X 2 (2*n-1) (n-1)))) ∧
    ∀ p m : ℕ, p.Prime → m ≠ 0 → p^m % 4 = 1 →
      ∃ (Y : Type) (_inst : Fintype Y), Fintype.card Y = 2*(p^m+1) ∧
        ∃ H : Matrix Y Y ℚ, Had H :=
  ⟨fun _ => equivalence,primePower⟩

end Arche.Lessons.Designs.Hadamard
