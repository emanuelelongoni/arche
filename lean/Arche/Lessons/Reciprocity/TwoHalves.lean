import Mathlib
namespace Arche.Lessons.Reciprocity.TwoHalves
open Finset
variable {p q : ℕ} [P : Fact p.Prime] [Q : Fact q.Prime]

private abbrev X (p q : ℕ) := ZMod p × ZMod q
private def good (x : X p q) := x.1 ≠ 0 ∧ x.2 ≠ 0
private def Half (s : Finset (X p q)) :=
  (∀ x ∈ s, good x) ∧ ∀ x, good x → (-x ∈ s ↔ x ∉ s)

-- Step 1. Match each representative with its signed copy.
private lemma compareHalves {s t : Finset (X p q)} (hs : Half s) (ht : Half t) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ (∏ x ∈ t, x) = (d : X p q) * ∏ x ∈ s, x := by
  classical
  let f (x : X p q) := if x ∈ t then x else -x
  have inv (x) (hx : x ∈ s) : (if f x ∈ s then f x else -f x) = x := by
    have := (hs.2 x (hs.1 x hx)).not.mpr (not_not.mpr hx)
    by_cases h : x ∈ t <;> simp [f,h,hx,this]
  have e : (∏ x ∈ s, f x) = ∏ y ∈ t, y := by
    refine prod_nbij f ?_ ?_ ?_ (by intros; rfl)
    · intro x hx
      unfold f
      split
      · assumption
      · exact (ht.2 x (hs.1 x hx)).mpr ‹_›
    · intro x hx y hy eq
      exact (inv x hx).symm.trans ((congrArg (fun z => if z ∈ s then z else -z) eq).trans (inv y hy))
    · intro y hy
      by_cases h : y ∈ s
      · exact ⟨y,h,ite_eq_left hy⟩
      · have n := (ht.2 y (ht.1 y hy)).not.mpr (not_not.mpr hy)
        exact ⟨-y,(hs.2 y (ht.1 y hy)).mpr h,by simp [f,n]⟩
  refine ⟨(-1)^#{x ∈ s | x ∉ t}, neg_one_pow_eq_or _ _, ?_⟩
  rw [← e, Int.cast_pow, Int.cast_neg, Int.cast_one, ← prod_const, prod_filter,
    ← prod_mul_distrib]
  exact prod_congr rfl fun x _ => by by_cases h : x ∈ t <;> simp [f,h]

private def I (n : ℕ) := Ico 1 (n+1)
private def F (p n : ℕ) := ∏ k ∈ I n, (k : ZMod p)

private lemma wilson : F p (p-1) = -1 := by
  unfold F I
  rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial, ZMod.wilsons_lemma]

private lemma square (o : Odd p) : F p (p/2)^2 = -(-1)^(p/2) := by
  have po := Nat.odd_iff.mp o
  have upper : (∏ k ∈ Ico (p/2+1) p, (k : ZMod p)) =
      ∏ k ∈ I (p/2), -(k : ZMod p) := by
    refine prod_nbij (fun k => p-k) ?_ ?_ ?_ ?_
    · simp [I]; intros; omega
    · intro x hx y hy e
      simp at hx hy e; omega
    · intro x hx
      simp [I] at hx
      exact ⟨p-x,mem_Ico.mpr (by omega),by dsimp; omega⟩
    · intro x hx
      rw [Nat.cast_sub (mem_Ico.mp hx).2.le, ZMod.natCast_self, zero_sub, neg_neg]
  have w := wilson (p := p)
  unfold F I at w
  rw [show p-1+1 = p by omega, ← prod_Ico_consecutive _ (by omega : 1 ≤ p/2+1)
    (by omega : p/2+1 ≤ p), upper, prod_neg] at w
  have card : #(I (p/2)) = p/2 := by simp [I]
  rw [card] at w
  change F p (p/2) * ((-1)^(p/2) * F p (p/2)) = -1 at w
  calc
    _ = (-1 : ZMod p)^(p/2) * (F p (p/2) * ((-1)^(p/2) * F p (p/2))) := by
      rw [show ∀ x y : ZMod p, x*(y*(x*y)) = (x^2)*y^2 by intros; ring,
        ← pow_mul, mul_comm (p/2) 2, pow_mul]; simp
    _ = _ := by rw [w]; ring

private def L (p n : ℕ) := (I n).image (fun i : ℕ => (i : ZMod p))
private lemma low {n : ℕ} (h : n < p) (x : ZMod p) :
    x ∈ L p n ↔ x ≠ 0 ∧ x.val ≤ n := by
  simp only [L,I,mem_image,mem_Ico]
  constructor
  · rintro ⟨i,⟨a,b⟩,rfl⟩
    rw [← ZMod.val_ne_zero, ZMod.val_cast_of_lt (by omega : i < p)]
    omega
  · rintro ⟨a,b⟩
    rw [← ZMod.val_ne_zero] at a
    exact ⟨x.val,⟨by omega,by omega⟩,ZMod.natCast_zmod_val _⟩

private lemma lowProd {n : ℕ} (h : n < p) :
    #(L p n) = n ∧ (∏ i ∈ L p n, i) = F p n := by
  have inj : Set.InjOn (fun i : ℕ => (i : ZMod p)) ↑(I n) := by
    intro x hx y hy e
    simp [I] at hx hy
    simpa [ZMod.val_cast_of_lt (by omega : x < p), ZMod.val_cast_of_lt (by omega : y < p)]
      using congrArg ZMod.val e
  exact ⟨(card_image_of_injOn inj).trans (by simp [I]), prod_image inj⟩

private lemma opposite {n : ℕ} [NeZero n] (o : Odd n) (x : ZMod n) (hx : x ≠ 0) :
    (-x).val ≤ n/2 ↔ ¬x.val ≤ n/2 := by
  let : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero]
  have := Nat.odd_iff.mp o
  omega

-- Step 2
private def rect (p q : ℕ) := L p (p-1) ×ˢ L q (q/2)

private lemma rectangle (u : Odd p) (v : Odd q) :
    Half (rect p q) ∧ (∏ x ∈ rect p q, x) =
    ((-1)^(q/2), (-1)^(p/2)*(-1)^(p/2*(q/2))) := by
  have pp := P.out.pos
  have qq := Q.out.pos
  have a : p-1 < p := by omega
  have b : q/2 < q := by omega
  constructor
  · have mem (x : X p q) : x ∈ rect p q ↔ good x ∧ x.2.val ≤ q/2 := by
      have := x.1.val_lt
      simp [rect, low a, low b, good, show x.1.val ≤ p-1 by omega, and_assoc]
    refine ⟨fun x hx => ((mem x).mp hx).1, fun x hx => ?_⟩
    have hn : good (-x) := by simpa [good] using hx
    simp [mem, hx, hn, opposite v x.2 hx.2]
  · have po := Nat.odd_iff.mp u
    apply Prod.ext
    · rw [Prod.fst_prod, rect, prod_product_right]
      simp [lowProd a, lowProd b, wilson]
    · rw [Prod.snd_prod, rect, prod_product]
      simp only [(lowProd b).2, prod_const, (lowProd a).1]
      rw [show p-1 = 2*(p/2) by omega, pow_mul, square v, neg_eq_neg_one_mul,
        mul_pow, ← pow_mul, mul_comm (q/2)]


-- Step 3. Replace multiples of p by neutral factors.
private def term (p k : ℕ) : ZMod p := if p ∣ k then 1 else k
omit P in
private lemma shortRun (n : ℕ) (h : n < p) :
    ∏ k ∈ I n, term p k = F p n := by
  refine prod_congr rfl fun k hk => ite_eq_right ?_
  simp [I] at hk
  exact Nat.not_dvd_of_pos_of_lt hk.1 (by omega)

private lemma blocks (l : ℕ) :
    ∏ k ∈ I (l*p+p/2), term p k = (-1)^l * F p (p/2) := by
  have pp := P.out.pos
  have first : ∏ k ∈ I p, term p k = -1 := by
    unfold I
    rw [prod_Ico_succ_top pp, show term p p = 1 by simp [term], mul_one,
      ← show I (p-1) = Ico 1 p by simp [I, Nat.sub_add_cancel pp],
      shortRun _ (by omega), wilson]
  induction l with
  | zero => simpa using shortRun (p := p) (p/2) (by omega)
  | succ l ih =>
    let n := l*p+p/2
    have period (k : ℕ) : term p (p+k) = term p k := by simp [term]
    have shift := prod_Ico_add (term p) 1 (n+1) p
    simp_rw [period] at shift
    rw [show (l+1)*p+p/2 = n+p by unfold n; ring]
    unfold I
    rw [← prod_Ico_consecutive _ (by omega : 1 ≤ p+1) (by omega : p+1 ≤ n+p+1),
      show n+p+1 = n+1+p by omega, add_comm p 1, ← shift, add_comm 1 p]
    change (∏ k ∈ I p, term p k) * (∏ k ∈ I (l*p+p/2), term p k) = _
    rw [first, ih, pow_succ]; ring

private def K (p q : ℕ) := {k ∈ I (p*q/2) | ¬ p ∣ k ∧ ¬ q ∣ k}

omit P Q in
private lemma splitN (_u : Odd p) (v : Odd q) : p*q/2 = q/2*p+p/2 := by
  have a : q = 2*(q/2)+1 := by have := Nat.odd_iff.mp v; omega
  have b : p*q = 2*(q/2*p)+p := by
    calc
      _ = p*(2*(q/2)+1) := congrArg (p * ·) a
      _ = _ := by ring
  omega

private lemma coordinate (u : Odd p) (v : Odd q) (c : p.Coprime q) :
    ∏ k ∈ K p q, (k : ZMod p) = (-1)^(q/2) * (legendreSym p q : ZMod p) := by
  have pp := P.out.pos
  have qq := Q.out.pos
  have a : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (P.out.coprime_iff_not_dvd.mp c)
  have nz (i) (hi : i ∈ I (p/2)) : (i : ZMod p) ≠ 0 := by
    simp [I] at hi
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hi.1 (by omega)
  let s := {k ∈ I (p*q/2) | ¬ p ∣ k}
  have run : ∏ k ∈ s, (k : ZMod p) = (-1)^(q/2)* F p (p/2) := by
    unfold s
    rw [prod_filter, splitN u v, ← blocks]
    simp [term]
  have size : p*q/2 = p/2*q+q/2 := by rw [mul_comm p q]; exact splitN v u
  have mult : ∏ k ∈ s with q ∣ k, (k : ZMod p) = (q : ZMod p)^(p/2)*F p (p/2) := by
    have h : ∏ i ∈ I (p/2), (q : ZMod p)*i = ∏ k ∈ s with q ∣ k, (k : ZMod p) := by
      refine prod_nbij (fun i => q*i) ?_ ?_ ?_ (by simp)
      · intro i hi
        have nn := mul_ne_zero a (nz i hi)
        rw [← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff] at nn
        simp [I] at hi
        have le := Nat.mul_le_mul_right q hi.2
        simp only [mem_filter,s,I,mem_Ico]
        exact ⟨⟨⟨Nat.mul_pos qq hi.1,by rw [mul_comm]; omega⟩,nn⟩,dvd_mul_right _ _⟩
      · exact fun _ _ _ _ e => mul_left_cancel₀ qq.ne' e
      · intro k hk
        obtain ⟨hk,i,rfl⟩ := mem_filter.mp hk
        have hki := mem_Ico.mp (mem_filter.mp hk).1
        refine ⟨i,mem_Ico.mpr ⟨?_,?_⟩,rfl⟩
        · by_contra! h
          simp [show i = 0 by omega] at hki
        · by_contra! h
          have := Nat.mul_le_mul_left q h
          rw [Nat.mul_add, mul_one, mul_comm q (p/2)] at this
          omega
    rw [← h, prod_mul_distrib, prod_const, show #(I (p/2)) = p/2 by simp [I]]
    rfl
  have eq := prod_filter_mul_prod_filter_not s (fun k => q ∣ k) (fun k => (k : ZMod p))
  rw [run, mult, filter_filter] at eq
  have euler := legendreSym.eq_pow p q
  rw [Int.cast_natCast] at euler
  rw [← euler] at eq
  have cancel := prod_ne_zero_iff.mpr nz
  have hsq := congrArg (fun z : ℤ => (z : ZMod p))
    (legendreSym.sq_one p (a := q) (by simpa))
  push_cast at hsq
  apply mul_right_cancel₀ cancel
  change _ * F p (p/2) = _ * F p (p/2)
  rw [mul_right_comm _ (legendreSym p q : ZMod p), ← eq]
  unfold s at *
  unfold K
  linear_combination -(∏ k ∈ {k ∈ I (p*q/2) | ¬p ∣ k ∧ ¬q ∣ k}, (k : ZMod p)) * F p (p/2) * hsq


private lemma initial (u : Odd p) (v : Odd q) (c : p.Coprime q) :
    ∃ t : Finset (X p q), Half t ∧ (∏ x ∈ t, x) =
      ((-1)^(q/2)*(legendreSym p q : ZMod p), (-1)^(p/2)*(legendreSym q p : ZMod q)) := by
  classical
  let e := ZMod.chineseRemainder c
  let t := univ.filter (fun x : X p q => good x ∧ (e.symm x).val ≤ p*q/2)
  have mem (x) : x ∈ t ↔ good x ∧ (e.symm x).val ≤ p*q/2 := by simp [t]
  have nz (x) (hx : good x) : e.symm x ≠ 0 := by
    intro h
    have z : x = 0 := e.symm.injective (h.trans (map_zero _).symm)
    exact hx.1 (by rw [z]; rfl)
  refine ⟨t, ⟨fun x hx => ((mem x).mp hx).1, ?_⟩, ?_⟩
  · intro x hx
    have hn : good (-x) := by simpa [good] using hx
    simp [mem, hx, hn, opposite (u.mul v) _ (nz x hx)]
  have bound (k) (hk : k ∈ K p q) : k < p*q := by
    have := mem_Ico.mp (mem_filter.mp hk).1
    omega
  have prodEq : (∏ k ∈ K p q, (k : X p q)) = ∏ x ∈ t, x := by
    refine prod_nbij (fun k : ℕ => e k) ?_ ?_ ?_ (by simp)
    · intro k hk
      obtain ⟨h,a,b⟩ := mem_filter.mp hk
      rw [mem, e.symm_apply_apply, ZMod.val_cast_of_lt (bound k hk), map_natCast]
      exact ⟨⟨mt (ZMod.natCast_eq_zero_iff k p).mp a,
        mt (ZMod.natCast_eq_zero_iff k q).mp b⟩,Nat.le_of_lt_succ (mem_Ico.mp h).2⟩
    · intro i hi j hj h
      simpa [ZMod.val_cast_of_lt (bound i hi), ZMod.val_cast_of_lt (bound j hj)]
        using congrArg ZMod.val (e.injective h)
    · intro x hx
      obtain ⟨g,b⟩ := (mem x).mp hx
      have h : e ((e.symm x).val : ZMod (p*q)) = x := by simp
      refine ⟨(e.symm x).val, mem_filter.mpr ⟨mem_Ico.mpr
        ⟨Nat.pos_of_ne_zero (by rw [ZMod.val_ne_zero]; exact nz x g),by omega⟩,?_⟩,h⟩
      rw [map_natCast] at h
      rw [← h] at g
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
      exact g
  rw [← prodEq]
  apply Prod.ext
  · rw [Prod.fst_prod]; exact coordinate u v c
  · rw [Prod.snd_prod, show K p q = K q p by simp [K,mul_comm p q,and_comm]]
    exact coordinate v u c.symm

private lemma liftSign (o : Odd p) {a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (e : (a : ZMod p) = b) : a = b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [ZMod.ne_neg_self o one_ne_zero, (ZMod.ne_neg_self o one_ne_zero).symm] at e ⊢

/-- nt.reciprocity.reciprocity.proof-one-product-from-two-halves -/
theorem reciprocity (hp : p ≠ 2) (hq : q ≠ 2) (d : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1)^((p/2)*(q/2)) := by
  have u := P.out.odd_of_ne_two hp
  have v := Q.out.odd_of_ne_two hq
  have c := (Nat.coprime_primes P.out Q.out).mpr d
  obtain ⟨r,er⟩ := rectangle u v
  obtain ⟨t,ht,et⟩ := initial u v c
  obtain ⟨δ,hd,e⟩ := compareHalves r ht
  rw [er,et] at e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_intCast,Prod.snd_intCast] at a b
  rw [mul_comm (δ : ZMod p)] at a
  rw [mul_left_comm (δ : ZMod q)] at b
  have first : legendreSym p q = δ := by
    apply liftSign u _ hd (mul_left_cancel₀ (by simp) a)
    apply legendreSym.eq_one_or_neg_one
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact P.out.coprime_iff_not_dvd.mp c
  have second : legendreSym q p = δ*(-1)^((p/2)*(q/2)) := by
    apply liftSign v
    · apply legendreSym.eq_one_or_neg_one
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact Q.out.coprime_iff_not_dvd.mp c.symm
    · rcases hd with rfl|rfl <;> rcases neg_one_pow_eq_or ℤ (p/2*(q/2)) with h|h <;> simp [h]
    · push_cast
      exact mul_left_cancel₀ (by simp) b
  rw [first, second]
  rcases hd with rfl|rfl <;> ring
end Arche.Lessons.Reciprocity.TwoHalves
