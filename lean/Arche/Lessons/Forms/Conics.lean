import Mathlib

namespace Arche.Lessons.Forms.Conics
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {a b c : K}

omit [Fintype K] [DecidableEq K] in
lemma two (h : ringChar K ≠ 2) : (2 : K) ≠ 0 :=
  fun e => h (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using e))

-- The two-to-one map away from zero in lin.forms.finite-values.proof.
lemma squares (h : ringChar K ≠ 2) :
    2 * (univ.image (fun x : K => x^2)).card = Fintype.card K + 1 := by
  let S := univ.image (fun x : K => x^2)
  have hz : (0 : K) ∈ S := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  let f := fun u : K => #{x : K | x^2 = u}
  have total : ∑ u ∈ S, f u = Fintype.card K := by
    simpa [f] using sum_fiberwise_of_maps_to (s := univ) (t := S)
      (g := fun x : K => x^2) (fun x hx => mem_image_of_mem _ hx) (fun _ => (1 : ℕ))
  have pairs : ∑ u ∈ S.erase 0, f u = (S.card - 1) * 2 := by
    rw [← card_erase_of_mem hz, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hn, hm⟩ := mem_erase.mp hu
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    have ne : x ≠ -x := by
      intro e
      have z : 2*x = 0 := by rw [two_mul, ← sub_neg_eq_add, ← e, sub_self]
      exact hn (by rw [(mul_eq_zero.mp z).resolve_left (two h)]; simp)
    have E : (univ.filter fun y : K => y^2 = x^2) = ({x,-x} : Finset K) := by
      ext y
      simp [sq_eq_sq_iff_eq_or_eq_neg]
    simp [f, E, ne]
  have z : f 0 = 1 := by simp [f,filter_eq']
  rw [← sum_erase_add _ _ hz, pairs, z] at total
  change 2 * S.card = _
  have := card_pos.mpr ⟨_, hz⟩
  omega

lemma binary (h : ringChar K ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    ∃ x y : K, a*x^2+b*y^2=c := by
  let S := univ.image (fun x : K => x^2)
  let A := S.image (a * ·)
  let D := S.image (fun x => c-b*x)
  have hA : A.card = S.card := card_image_of_injective _ (mul_right_injective₀ ha)
  have hD : D.card = S.card := card_image_of_injective _
    ((Equiv.subLeft c).injective.comp (mul_right_injective₀ hb))
  have meet : ¬ Disjoint A D := by
    intro e
    have m := card_le_univ (A ∪ D)
    rw [card_union_of_disjoint e, hA, hD] at m
    have t : 2*S.card = _ := squares h
    omega
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp meet
  simp only [A,D,S,mem_image,mem_univ,true_and] at hz hz'
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hz
  obtain ⟨_,⟨y,rfl⟩,e⟩ := hz'
  exact ⟨x,y,eq_sub_iff_add_eq.mp e.symm⟩

abbrev Points (a b c : K) := {p : K × K // a*p.1^2+b*p.2^2=c}
abbrev Roots (u : K) := {x : K // x^2=u}

lemma roots (h : ringChar K ≠ 2) (u : K) :
    (Fintype.card (Roots u) : ℤ) = quadraticChar K u + 1 := by
  simpa [Roots, Fintype.card_subtype] using quadraticChar_card_sqrts h u

lemma divSign (h : a ≠ 0) (u : K) :
    quadraticChar K (u/a) = quadraticChar K u * quadraticChar K a := by
  calc
    _ = quadraticChar K (u/a) * quadraticChar K (a^2) := by rw [quadraticChar_sq_one' h, mul_one]
    _ = _ := by rw [← map_mul, ← map_mul]; congr 1; field_simp

lemma casesCount (ha : a ≠ 0) (hb : b ≠ 0)
    (e : (Fintype.card (Points a b c) : ℤ) = Fintype.card K - quadraticChar K (-a*b)) :
    (IsSquare (-a*b) → Fintype.card (Points a b c) = Fintype.card K - 1) ∧
    (¬ IsSquare (-a*b) → Fintype.card (Points a b c) = Fintype.card K + 1) := by
  constructor
  · intro hs
    rw [(quadraticChar_one_iff_isSquare (mul_ne_zero (neg_ne_zero.mpr ha) hb)).mpr hs] at e
    omega
  · intro hs
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs] at e
    omega

/-- lin.forms.conic-count.proof-by-characters -/
theorem characters (h : ringChar K ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (IsSquare (-a*b) → Fintype.card (Points a b c) = Fintype.card K - 1) ∧
    (¬ IsSquare (-a*b) → Fintype.card (Points a b c) = Fintype.card K + 1) := by
  let χ := quadraticChar K
  have zero : ∑ u, χ u = 0 := quadraticChar_sum_zero h
  have shift : ∑ u, χ (c-u) = 0 := ((Equiv.subLeft c).sum_comp χ).trans zero
  have step1 : (Fintype.card (Points a b c) : ℤ) =
      Fintype.card K + χ (a*b) * ∑ u, χ u * χ (c-u) := by
    let E : Points a b c ≃ Σ u : K, Roots (u/a) × Roots ((c-u)/b) :=
      { toFun := fun ⟨⟨x,y⟩,e⟩ => ⟨a*x^2, ⟨x, by simp [ha]⟩,
          ⟨y, by rw [← e, add_sub_cancel_left]; simp [hb]⟩⟩
        invFun := fun ⟨u,⟨x,hx⟩,⟨y,hy⟩⟩ => ⟨(x,y), by rw [hx,hy]; field_simp; ring⟩
        left_inv := by intro p; rfl
        right_inv := by
                         rintro ⟨u,⟨x,hx⟩,⟨y,hy⟩⟩
                         have e : u = a*x^2 := by rw [hx]; field_simp
                         subst u; rfl }
    rw [Fintype.card_congr E, Fintype.card_sigma, Nat.cast_sum]
    simp only [Fintype.card_prod, Nat.cast_mul, roots h, divSign ha, divSign hb]
    have expand (u : K) : (χ u * χ a + 1)*(χ (c-u)*χ b + 1) =
        1 + χ a * χ u + χ b * χ (c-u) + χ (a*b)*(χ u*χ (c-u)) := by rw [map_mul]; ring
    simp only [show quadraticChar K = χ from rfl, expand, sum_add_distrib, ← mul_sum,
      zero, shift, mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have step2 : ∑ u, χ u * χ (c-u) = -χ (-1) := by
    have perm := ((Equiv.divLeft₀ c hc).trans (Equiv.subRight 1)).sum_comp χ
    change ∑ u, χ (c/u-1) = _ at perm
    rw [zero, ← sum_erase_add _ _ (mem_univ (0 : K))] at perm
    rw [← sum_erase_add _ _ (mem_univ (0 : K)), show χ 0 = 0 from quadraticChar_zero, zero_mul, add_zero]
    convert eq_neg_of_add_eq_zero_left perm using 1
    · apply sum_congr rfl
      intro u hu
      have hn := (mem_erase.mp hu).1
      rw [← map_mul, show u*(c-u) = u^2*(c/u-1) by field_simp,
        map_mul, show χ (u^2) = 1 from quadraticChar_sq_one' hn, one_mul]
    · simp
  apply casesCount ha hb
  rw [step1, step2, mul_neg, ← map_mul, show a*b*(-1) = -a*b by ring]
  rfl


def X : Option K → K | none => 1 | some x => x
def Y : Option K → K | none => 0 | some _ => 1

omit [Fintype K] [DecidableEq K] in
lemma direction (u v : K) (hn : u ≠ 0 ∨ v ≠ 0) :
    ∃! d : Option K, u*X d + v*Y d = 0 := by
  by_cases hu : u = 0
  · have hv := hn.resolve_left (not_not.mpr hu)
    exact ⟨none, by simp [X,Y,hu], by rintro (_|x) <;> simp [X,Y,hu,hv]⟩
  refine ⟨some (-v/u), by simp only [X,Y]; field_simp; ring, ?_⟩
  rintro (_|x) he
  · simp [X,Y,hu] at he
  · simp only [X,Y,mul_one] at he
    congr 1
    rw [eq_div_iff hu,mul_comm]
    exact eq_neg_of_add_eq_zero_left he

/-- lin.forms.conic-count.proof-by-lines -/
theorem lines (h : ringChar K ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (IsSquare (-a*b) → Fintype.card (Points a b c) = Fintype.card K - 1) ∧
    (¬ IsSquare (-a*b) → Fintype.card (Points a b c) = Fintype.card K + 1) := by
  obtain ⟨p,q,hp⟩ := binary h ha hb c
  let Q := fun d : Option K => a*X d^2 + b*Y d^2
  let B := fun d : Option K => a*p*X d + b*q*Y d
  let L := fun d => -(2*B d)/Q d
  have line (d : Option K) (t : K) :
      a*(p+t*X d)^2+b*(q+t*Y d)^2-c = t*(2*B d+t*Q d) := by
    rw [← hp]; unfold B Q; ring
  have regular (d) (e : B d = 0) : Q d ≠ 0 := by
    intro z
    have det : p*Y d-q*X d = 0 := by
      have m : a*b*(p*Y d-q*X d)^2 = c*Q d-(B d)^2 := by rw [← hp]; unfold Q B; ring
      rw [z,e] at m
      simpa [ha,hb] using m
    have vanish : c*Y d = 0 := by
      rw [← hp]
      linear_combination a*p*det + q*e
    cases d with
    | some x => simp [Y,hc] at vanish
    | none =>
      simp [Q,X,Y,ha] at z
  have second (d) (t : K) (ht : t ≠ 0)
      (e : a*(p+t*X d)^2+b*(q+t*Y d)^2=c) : Q d ≠ 0 ∧ L d = t := by
    have m := (mul_eq_zero.mp ((line d t).symm.trans (sub_eq_zero.mpr e))).resolve_left ht
    have n : Q d ≠ 0 := by
      intro z
      rw [z,mul_zero,add_zero] at m
      exact regular d ((mul_eq_zero.mp m).resolve_left (two h)) z
    exact ⟨n,(div_eq_iff n).mpr (by linear_combination -m)⟩
  have bad : (Fintype.card {d // Q d = 0} : ℤ) = quadraticChar K (-a*b)+1 := by
    let E : Roots ((-b)/a) ≃ {d // Q d = 0} := Equiv.ofBijective
      (fun x => ⟨some x.val, by
        simp only [Q,X,Y,one_pow,mul_one,x.property]; field_simp; ring⟩) (by
          constructor
          · intro x y e; exact Subtype.ext (Option.some.inj (congrArg Subtype.val e))
          · rintro ⟨_|x,e⟩
            · simp [Q,X,Y,ha] at e
            · simp only [Q,X,Y,one_pow,mul_one] at e
              exact ⟨⟨x,(eq_div_iff ha).mpr (by linear_combination e)⟩,rfl⟩)
    rw [← Fintype.card_congr E, roots h, divSign ha, ← map_mul, show -b*a = -a*b by ring]
  let D := {d // Q d ≠ 0}
  let F : D → Points a b c := fun ⟨d,hd⟩ =>
    ⟨(p+L d*X d,q+L d*Y d), sub_eq_zero.mp (by
      rw [line]; unfold L; rw [div_mul_cancel₀ _ hd, add_neg_cancel,mul_zero])⟩
  have bij : Function.Bijective F := by
    apply (Function.bijective_iff_existsUnique F).mpr
    rintro ⟨⟨x,y⟩,he⟩
    by_cases atP : x=p ∧ y=q
    · obtain ⟨rfl,rfl⟩ := atP
      have hn : a*x ≠ 0 ∨ b*y ≠ 0 := by
        by_contra! h0
        simp [ha,hb] at h0
        simp [h0.1,h0.2,Ne.symm hc] at he
      obtain ⟨d,hd,uniq⟩ := direction _ _ hn
      change B d = 0 at hd
      refine ⟨⟨d,regular d hd⟩, Subtype.ext (by simp [F,L,hd]), ?_⟩
      rintro ⟨j,hj⟩ hj'
      apply Subtype.ext
      apply uniq
      have m := congrArg Subtype.val hj'
      change B j = 0
      have t : L j = 0 := by cases j <;> simp [F,X,Y] at m <;> tauto
      simpa [L,div_eq_zero_iff,hj,two h] using t
    · have hn : y-q ≠ 0 ∨ -(x-p) ≠ 0 := by simp [sub_eq_zero]; tauto
      obtain ⟨d,hd,uniq⟩ := direction _ _ hn
      obtain ⟨t,tx,ty⟩ : ∃ t, p+t*X d=x ∧ q+t*Y d=y := by
        cases d with
        | none =>
          simp [X,Y,sub_eq_zero] at hd
          exact ⟨x-p,by simp [X],by simp [Y,hd]⟩
        | some z =>
          simp only [X,Y,mul_one] at hd
          exact ⟨y-q,by simp only [X]; linear_combination hd,by simp [Y]⟩
      have ht : t ≠ 0 := by intro z; simp [z] at tx ty; exact atP ⟨tx.symm,ty.symm⟩
      obtain ⟨nd,ld⟩ := second d t ht (by rw [tx,ty]; exact he)
      refine ⟨⟨d,nd⟩, Subtype.ext (by simp [F,ld,tx,ty]), ?_⟩
      rintro ⟨j,hj⟩ hj'
      apply Subtype.ext
      apply uniq
      have m := congrArg Subtype.val hj'
      simp only [F,Prod.mk.injEq] at m
      rw [← m.1, ← m.2]; ring
  apply casesCount ha hb
  have count := Fintype.card_congr (Equiv.ofBijective F bij)
  have bd := Fintype.card_subtype_le (fun d => Q d = 0)
  unfold D at count
  rw [Fintype.card_subtype_compl (fun d => Q d = 0), Fintype.card_option] at count
  rw [Fintype.card_option] at bd
  omega

end Arche.Lessons.Forms.Conics
