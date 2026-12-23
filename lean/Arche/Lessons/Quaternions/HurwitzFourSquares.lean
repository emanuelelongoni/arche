import Mathlib
open Quaternion Real
namespace Arche.Lessons.Quaternions.HurwitzFourSquares
noncomputable section

def H (x : ℍ) := ∃ a b c d : ℤ, x = ⟨a/2, a/2+b, a/2+c, a/2+d⟩

lemma integral (a b c d : ℤ) : H ⟨a,b,c,d⟩ := by
  refine ⟨2*a,b-a,c-a,d-a,?_⟩
  ext <;> simp

lemma scalar (a : ℤ) : H ((a:ℝ) : ℍ) := by
  convert integral a 0 0 0 using 1
  ext <;> simp

lemma addH {x y : ℍ} (u : H x) (v : H y) : H (x+y) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨e,f,g,k,rfl⟩ := v
  refine ⟨a+e,b+f,c+g,d+k,?_⟩
  ext <;> simp <;> ring

lemma starH {x : ℍ} (u : H x) : H (star x) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  refine ⟨a,-a-b,-a-c,-a-d,?_⟩
  ext <;> simp <;> ring

-- Expand the multiplication table in the basis h,i,j,k.
lemma mulH {x y : ℍ} (u : H x) (v : H y) : H (x*y) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨e,f,g,k,rfl⟩ := v
  refine ⟨- a*e - a*f - a*g - a*k - b*e - 2*b*f - c*e - 2*c*g - d*e - 2*d*k,
    a*e + a*f + a*k + b*e + b*f + c*e + c*g + c*k - d*g + d*k,
    a*e + a*f + a*g + b*f - b*k + c*e + c*g + d*e + d*f + d*k,
    a*e + a*g + a*k + b*e + b*f + b*g - c*f + c*g + d*e + d*k,?_⟩
  ext <;> simp <;> ring

lemma natural {x : ℍ} (u : H x) : ∃ n : ℕ, normSq x = n := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  let n := a^2+a*(b+c+d)+b^2+c^2+d^2
  have e : normSq (⟨a/2,a/2+b,a/2+c,a/2+d⟩ : ℍ) = (n:ℝ) := by
    simp [normSq_def',n]; ring
  have hn : (0:ℝ) ≤ n := e ▸ normSq_nonneg
  exact ⟨n.toNat,by rw [e]; norm_cast; exact (Int.toNat_of_nonneg (by exact_mod_cast hn)).symm⟩

lemma near (x : ℝ) : ∃ n : ℤ, (x-n)^2 ≤ 1/4 ∧ ((x-n)^2 = 1/4 → ∃ k : ℤ, x = k+1/2) := by
  obtain ⟨l,r⟩ := abs_le.mp (abs_sub_round x)
  refine ⟨round x,by nlinarith,fun e => ?_⟩
  rcases eq_or_lt_of_le l with u|u
  · exact ⟨round x-1, by push_cast; linarith⟩
  · exact ⟨round x, by nlinarith⟩

lemma approxH (x : ℍ) : ∃ q, H q ∧ normSq (x-q) < 1 := by
  obtain ⟨a,ha,ea⟩ := near x.re
  obtain ⟨b,hb,eb⟩ := near x.imI
  obtain ⟨c,hc,ec⟩ := near x.imJ
  obtain ⟨d,hd,ed⟩ := near x.imK
  by_cases h : normSq (x-⟨a,b,c,d⟩) < 1
  · exact ⟨_,integral a b c d,h⟩
  simp only [normSq_def',re_sub,imI_sub,imJ_sub,imK_sub,not_lt] at h
  obtain ⟨i,hi⟩ := ea (by linarith)
  obtain ⟨j,hj⟩ := eb (by linarith)
  obtain ⟨k,hk⟩ := ec (by linarith)
  obtain ⟨l,hl⟩ := ed (by linarith)
  refine ⟨x,⟨2*i+1,j-i,k-i,l-i,?_⟩,by simp⟩
  ext <;> simp [hi,hj,hk,hl] <;> ring

-- A nonzero left ideal has a generator of smallest positive norm.
lemma principal (I : ℍ → Prop) (sub : ∀ x y, I x → I y → I (x-y))
    (mul : ∀ x y, H x → I y → I (x*y)) (inside : ∀ x, I x → H x)
    (nz : ∃ x, I x ∧ x ≠ 0) : ∃ δ, I δ ∧ δ ≠ 0 ∧ ∀ x, I x → ∃ q, H q ∧ x = q*δ := by
  classical
  have ex : ∃ n : ℕ, ∃ x, I x ∧ x ≠ 0 ∧ normSq x = n := by
    obtain ⟨x,h,e⟩ := nz
    obtain ⟨n,w⟩ := natural (inside _ h)
    exact ⟨n,x,h,e,w⟩
  obtain ⟨δ,u,v,w⟩ := Nat.find_spec ex
  refine ⟨δ,u,v,fun x hx => ?_⟩
  obtain ⟨q,hq,h⟩ := approxH (x*δ⁻¹)
  refine ⟨q,hq,?_⟩
  by_contra ne
  have t := sub _ _ hx (mul _ _ hq u)
  obtain ⟨m,hm⟩ := natural (inside _ t)
  have low : (Nat.find ex : ℝ) ≤ m := by
    exact_mod_cast Nat.find_min' ex (show ∃ y, I y ∧ y ≠ 0 ∧ normSq y = m from
      ⟨_,t,sub_ne_zero.mpr ne,hm⟩)
  have pos := lt_of_le_of_ne (normSq_nonneg (a := δ)) (normSq_ne_zero.mpr v).symm
  have lt := mul_lt_mul_of_pos_right h pos
  rw [← map_mul,sub_mul,mul_assoc,inv_mul_cancel₀ v,mul_one,one_mul,hm,w] at lt
  exact lt.not_ge low

lemma subH {x y : ℍ} (u : H x) (v : H y) : H (x-y) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨e,f,g,k,rfl⟩ := v
  refine ⟨a-e,b-f,c-g,d-k,?_⟩
  ext <;> simp <;> ring

open Finset Polynomial in
lemma collide (p : ℕ) [hp : Fact p.Prime] (big : 2 < p) :
    ∃ a b : ℕ, (a:ℤ)^2 + (b:ℤ)^2 ≡ -1 [ZMOD (p:ℤ)] := by
  let S := univ.image (fun x : ZMod p => x^2)
  let T := univ.image (fun x : ZMod p => -(x^2 - (-1)))
  have odd : p % 2 = 1 := by
    obtain ⟨k,h⟩ := hp.out.odd_of_ne_two big.ne'
    omega
  have count (f : (ZMod p)[X]) (hf : f.degree = 2) :
      p ≤ 2 * (univ.image (fun x => f.eval x)).card := by
    have e := FiniteField.card_image_polynomial_eval (p := f) (by rw [hf]; decide)
    rwa [ZMod.card,natDegree_eq_of_degree_eq_some hf] at e
  have s : p ≤ 2*S.card := by simpa [S] using count (X^2) (degree_X_pow 2)
  have t : p ≤ 2*T.card := by
    have e : (fun x : ZMod p => (-(X^2-C (-1)) : (ZMod p)[X]).eval x) =
        (fun x => -(x^2 - (-1))) := by
      funext x
      rw [eval_neg,eval_sub,eval_pow,eval_X,eval_C]
    unfold T
    rw [← e]
    exact count (-(X^2-C (-1))) (by rw [degree_neg,degree_X_pow_sub_C two_pos]; norm_num)
  have meet : ¬ Disjoint S T := by
    intro dis
    have le := card_le_univ (S ∪ T)
    rw [card_union_of_disjoint dis,ZMod.card] at le
    omega
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp meet
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  obtain ⟨b,_,hb⟩ := mem_image.mp hy
  refine ⟨a.val,b.val,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ha,← hb]
  ring

lemma oddPrime (p : ℕ) (hp : p.Prime) (big : 2 < p) :
    ∃ δ, H δ ∧ normSq δ = (p:ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := collide p big
  obtain ⟨k,hk⟩ := hab.symm.dvd
  let α : ℍ := ⟨1,a,b,0⟩
  let P : ℍ := ↑(p:ℝ)
  have pa : H α := by simpa [α] using integral 1 a b 0
  have pp : H P := by simpa [P] using scalar p
  have pn : P ≠ 0 := by
    intro e
    have := congrArg (fun x : ℍ => x.re) e
    simp [P,hp.ne_zero] at this
  have na : (↑(normSq α) : ℍ) = ((k:ℝ):ℍ)*P := by
    unfold P
    rw [← Quaternion.coe_mul, mul_comm (k:ℝ)]
    congr 1
    have e : (a:ℝ)^2 + (b:ℝ)^2 - (-1) = p*(k:ℝ) := by exact_mod_cast hk
    simp [α,normSq_def']
    linarith
  have impossible (x y : ℍ) (hx : x.re = 1) (hy : H y) (e : x = y*P) : False := by
    obtain ⟨n,i,j,l,rfl⟩ := hy
    rw [e] at hx
    simp [P] at hx
    have w : (p:ℤ)*n = 2 := by
      have u : (p:ℝ)*n = 2 := by linarith
      exact_mod_cast u
    have pos : 0 < n := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) h
      omega
    nlinarith
  let I (z : ℍ) := ∃ x y, H x ∧ H y ∧ z = x*P+y*α
  have sub (x y : ℍ) (u : I x) (v : I y) : I (x-y) := by
    obtain ⟨s,t,hs,ht,rfl⟩ := u
    obtain ⟨l,m,hl,hm,rfl⟩ := v
    exact ⟨_,_,subH hs hl,subH ht hm,by rw [sub_mul,sub_mul]; abel⟩
  have mul (x y : ℍ) (u : H x) (v : I y) : I (x*y) := by
    obtain ⟨s,t,hs,ht,rfl⟩ := v
    exact ⟨_,_,mulH u hs,mulH u ht,by rw [mul_add,mul_assoc,mul_assoc]⟩
  have inside (x : ℍ) (u : I x) : H x := by
    obtain ⟨s,t,hs,ht,rfl⟩ := u
    exact addH (mulH hs pp) (mulH ht pa)
  have ho : H 1 := by simpa using scalar 1
  have hz : H 0 := by simpa using scalar 0
  have ip : I P := ⟨1,0,ho,hz,by simp⟩
  have ia : I α := ⟨0,1,hz,ho,by simp⟩
  obtain ⟨δ,id',_,gen⟩ := principal I sub mul inside ⟨P,ip,pn⟩
  have hd := inside δ id'
  obtain ⟨β,hβ,eβ⟩ := gen P ip
  obtain ⟨γ,hγ,eγ⟩ := gen α ia
  obtain ⟨m,hm⟩ := natural hβ
  obtain ⟨n,hn⟩ := natural hd
  have prod : p^2 = m*n := by
    have u := congrArg normSq eβ
    rw [map_mul,hm,hn] at u
    unfold P at u
    rw [normSq_coe] at u
    exact_mod_cast u
  obtain ⟨r,hr,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show n ∣ p^2 from ⟨m,prod.trans (mul_comm _ _)⟩)
  interval_cases r
  · have one : I 1 := by
      have u := mul _ _ (starH hd) id'
      simpa [star_mul_self,hn] using u
    obtain ⟨s,t,hs,ht,e⟩ := one
    exfalso
    apply impossible (star α) _ (by simp [α]) (addH (mulH hs (starH pa)) (mulH ht (scalar k)))
    calc
      _ = (s*P+t*α)*star α := by rw [← e,one_mul]
      _ = _ := by
        rw [add_mul,mul_assoc,mul_assoc,self_mul_star,na,add_mul,mul_assoc,mul_assoc]
        rw [show P*star α = star α*P from Quaternion.coe_commutes _ _]
  · exact ⟨δ,hd,by simpa using hn⟩
  · have u : m = 1 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by simpa using prod.symm)
    have one : star β * β = 1 := by simp [star_mul_self,hm,u]
    exfalso
    apply impossible α _ rfl (mulH hγ (starH hβ))
    rw [eβ,← mul_assoc (γ*star β), mul_assoc γ (star β),one,mul_one,eγ]


def Four (n : ℝ) := ∃ a b c d : ℤ, n = (a:ℝ)^2 + (b:ℝ)^2 + (c:ℝ)^2 + (d:ℝ)^2

lemma sign (n : ℤ) (h : n % 2 = 1) :
    ∃ s m : ℤ, (s:ℝ)^2 = 1 ∧ (n:ℝ) = s + 4*m := by
  by_cases e : n % 4 = 1
  · exact ⟨1,n/4,by norm_num,by exact_mod_cast (show n = 1+4*(n/4) by omega)⟩
  · exact ⟨-1,n/4+1,by norm_num,by exact_mod_cast (show n = -1+4*(n/4+1) by omega)⟩

lemma removeHalves {δ : ℍ} (h : H δ) : Four (normSq δ) := by
  obtain ⟨a,b,c,d,eq⟩ := h
  by_cases e : a % 2 = 1
  · obtain ⟨r,x,hr,hx⟩ := sign a e
    obtain ⟨s,y,hs,hy⟩ := sign (a+2*b) (by omega)
    obtain ⟨t,z,ht,hz⟩ := sign (a+2*c) (by omega)
    obtain ⟨u,w,hu,hw⟩ := sign (a+2*d) (by omega)
    push_cast at hy hz hw
    let ε : ℍ := ⟨r/2,s/2,t/2,u/2⟩
    let ζ : ℍ := ⟨x,y,z,w⟩
    have unit : normSq ε = 1 := by
      simp only [ε,normSq_def',div_pow]; linarith
    have de : δ = ε + (2:ℍ)*ζ := by
      rw [eq]; ext <;> simp [ε,ζ,show (2:ℍ) = 1+1 by norm_num,add_mul] <;> linarith
    have prod : star ε * δ = 1 + (star ε * 2)*ζ := by
      rw [de,mul_add,star_mul_self,unit,coe_one,mul_assoc]
    have same : normSq (star ε * δ) = normSq δ := by rw [map_mul,normSq_star,unit,one_mul]
    rw [← same,prod]
    have coords : 1 + (star ε * 2)*ζ = (⟨↑(1+r*x+s*y+t*z+u*w),
        ↑(r*y-s*x-t*w+u*z),↑(r*z+s*w-t*x-u*y),↑(r*w-s*z+t*y-u*x)⟩ : ℍ) := by
      ext <;> simp [ε,ζ,show (2:ℍ) = 1+1 by norm_num,add_mul,mul_add] <;> ring
    rw [coords]
    exact ⟨_,_,_,_,normSq_def' _⟩
  · have u : (a:ℝ) = 2*↑(a/2 : ℤ) := by exact_mod_cast (show a = 2*(a/2) by omega)
    refine ⟨a/2,a/2+b,a/2+c,a/2+d,?_⟩
    rw [eq,normSq_def']
    simp [u]

lemma euler {m n : ℝ} (hm : Four m) (hn : Four n) : Four (m*n) := by
  obtain ⟨a,b,c,d,rfl⟩ := hm
  obtain ⟨e,f,g,k,rfl⟩ := hn
  refine ⟨a*e-b*f-c*g-d*k,a*f+b*e+c*k-d*g,a*g-b*k+c*e+d*f,a*k+b*g-c*f+d*e,?_⟩
  push_cast
  ring

/-- nt.squares.four-squares.proof-by-hurwitz-quaternions. -/
theorem fourSquares (n : ℤ) (hn : 0 ≤ n) :
    ∃ a b c d : ℤ, n = a^2+b^2+c^2+d^2 := by
  have all (m : ℕ) : Four m := by
    induction m using Nat.recOnMul with
    | zero => exact ⟨0,0,0,0,by norm_num⟩
    | one => exact ⟨1,0,0,0,by norm_num⟩
    | prime p hp =>
      by_cases h : p = 2
      · exact ⟨1,1,0,0,by norm_num [h]⟩
      obtain ⟨δ,u,v⟩ := oddPrime p hp (lt_of_le_of_ne hp.two_le (Ne.symm h))
      rw [← v]
      exact removeHalves u
    | mul a b ha hb => rw [Nat.cast_mul]; exact euler ha hb
  obtain ⟨a,b,c,d,e⟩ := all n.toNat
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hn] at e
  exact ⟨a,b,c,d,by exact_mod_cast e⟩
end
end Arche.Lessons.Quaternions.HurwitzFourSquares






