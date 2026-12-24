import Mathlib
namespace Arche.Lessons.Reciprocity.Cards
open Finset Equiv Equiv.Perm
variable {p q : ℕ} [P : Fact p.Prime] [Q : Fact q.Prime]

private lemma pairs (n : ℕ) : ∑ i : Fin n, #(Iio i) = n.choose 2 := by
  simp_rw [Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, sum_range_id, Nat.choose_two_right]

omit P in
private lemma half (o : Odd p) : p.choose 2 = p*(p/2) := by
  have := Nat.odd_iff.mp o
  rw [Nat.choose_two_right, Nat.mul_div_assoc _ (by omega : 2 ∣ p-1),
    show (p-1)/2 = p/2 by omega]

private lemma castFin (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => apply ZMod.val_injective; rw [ZMod.val_cast_of_lt i.isLt]; rfl

-- Zolotarev by the alternating product of differences.
private lemma zolotarev (hp : p ≠ 2) (a : ℕ) (ha : (a : ZMod p) ≠ 0)
    (σ : Perm (Fin p)) (act : ∀ i, ZMod.finEquiv p (σ i) = a * ZMod.finEquiv p i) :
    (σ.sign : ℤ) = legendreSym p a := by
  let f (i j : Fin p) := ZMod.finEquiv p i - ZMod.finEquiv p j
  have vand := σ.prod_Iio_comp_eq_sign_mul_prod (f := f) (by intros; unfold f; ring)
  have non : (∏ j, ∏ i ∈ Iio j, f i j) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j _ => prod_ne_zero_iff.mpr fun i hi => ?_
    exact sub_ne_zero.mpr ((ZMod.finEquiv p).injective.ne (mem_Iio.mp hi).ne)
  have scale (i j) : f (σ i) (σ j) = a * f i j := by simp [f, act, mul_sub]
  simp_rw [scale, prod_mul_distrib, prod_const] at vand
  rw [prod_pow_eq_pow_sum, pairs, half (P.out.odd_of_ne_two hp), pow_mul,
    ZMod.pow_card] at vand
  have eq : ((σ.sign : ℤ) : ZMod p) = (legendreSym p a : ZMod p) := by
    rw [legendreSym.eq_pow, Int.cast_natCast]
    exact (mul_right_cancel₀ non vand).symm
  have ha' : ((a : ℤ) : ZMod p) ≠ 0 := by simpa
  rcases Int.units_eq_one_or σ.sign with h|h <;>
    rcases legendreSym.eq_one_or_neg_one p ha' with g|g <;>
    simp [h,g,ZMod.ne_neg_self (P.out.odd_of_ne_two hp) one_ne_zero,
      (ZMod.ne_neg_self (P.out.odd_of_ne_two hp) one_ne_zero).symm] at eq ⊢

private noncomputable def actFin (p : ℕ) [Fact p.Prime] (s : Perm (ZMod p)) : Perm (Fin p) :=
  ((ZMod.finEquiv p).toEquiv.trans s).trans (ZMod.finEquiv p).toEquiv.symm

private lemma acts (s : Perm (ZMod p)) (i : Fin p) :
    ZMod.finEquiv p (actFin p s i) = s (ZMod.finEquiv p i) :=
  (ZMod.finEquiv p).apply_symm_apply _

private noncomputable def affine (a : ℕ) (ha : (a : ZMod p) ≠ 0) (b : ℕ) :=
  actFin p (Equiv.addLeft (b : ZMod p)) * actFin p (Equiv.mulLeft₀ _ ha)

private lemma affineSign (hp : p ≠ 2) (a : ℕ) (ha : (a : ZMod p) ≠ 0) (b : ℕ) :
    ((affine a ha b).sign : ℤ) = legendreSym p a := by
  let t := actFin p (Equiv.addLeft (b : ZMod p))
  -- Every orbit of a translation has length dividing p, hence 1 or p.
  have period : t^p = 1 := by
    have iter (n : ℕ) (i : Fin p) :
        ZMod.finEquiv p ((t^n) i) = n * (b : ZMod p) + ZMod.finEquiv p i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, acts]; change (b : ZMod p) + ZMod.finEquiv p ((t^n) i) = _; rw [ih, Nat.cast_succ]; ring
    apply Equiv.ext
    intro i
    apply (ZMod.finEquiv p).injective
    simp [iter]
  have evenT : t.sign = 1 := by
    have u := congrArg sign period
    rw [map_pow, map_one] at u
    rcases Int.units_eq_one_or t.sign with e|e
    · exact e
    rw [e, (P.out.odd_of_ne_two hp).neg_one_pow] at u
    exact e.trans u
  unfold affine
  rw [map_mul, evenT, one_mul]
  exact zolotarev hp a ha _ (acts (Equiv.mulLeft₀ _ ha))

-- Step 1
private def R (p q : ℕ) : Fin p × Fin q ≃ Fin (p*q) := finProdFinEquiv
private def C (p q : ℕ) : Fin p × Fin q ≃ Fin (p*q) :=
  ((prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm q p))
private noncomputable def D (c : p.Coprime q) : Fin p × Fin q ≃ Fin (p*q) :=
  (((ZMod.finEquiv p).toEquiv.prodCongr (ZMod.finEquiv q).toEquiv).trans
    (ZMod.chineseRemainder c).symm.toEquiv).trans (ZMod.finEquiv _).symm.toEquiv

private lemma diagonal (c : p.Coprime q) (k : Fin (p*q)) :
    (ZMod.finEquiv p ((D c).symm k).1, ZMod.finEquiv q ((D c).symm k).2) =
      ((k.val : ZMod p), (k.val : ZMod q)) := by
  change (ZMod.finEquiv p ((ZMod.finEquiv p).symm _),
    ZMod.finEquiv q ((ZMod.finEquiv q).symm _)) = _
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  change (ZMod.chineseRemainder c) (ZMod.finEquiv _ k) = _
  rw [castFin, map_natCast]
  rfl


private lemma move (a : ℕ) (ha : (a : ZMod p) ≠ 0) (b : ℕ) (i : Fin p) :
    ZMod.finEquiv p (affine a ha b i) = b + (a : ZMod p)*i.val := by
  unfold affine
  rw [Equiv.Perm.mul_apply, acts, acts, castFin]
  rfl

-- Steps 2 and 3. Each fibre contributes one copy of the symbol.
private lemma columns (c : p.Coprime q) (ha : (q : ZMod p) ≠ 0) :
    (R p q).trans (D c).symm = prodCongrLeft (fun j : Fin q => affine q ha j.val) := by
  apply Equiv.ext
  rintro ⟨i,j⟩
  have e := diagonal c (R p q (i,j))
  change _ = ((↑(j.val + q*i.val) : ZMod p), (↑(j.val + q*i.val) : ZMod q)) at e
  apply Prod.ext
  · apply (ZMod.finEquiv p).injective
    change ZMod.finEquiv p ((D c).symm _).1 = ZMod.finEquiv p (affine q ha j.val i)
    rw [move]; simpa using congrArg Prod.fst e
  · apply (ZMod.finEquiv q).injective
    change ZMod.finEquiv q ((D c).symm _).2 = ZMod.finEquiv q j
    rw [castFin q j]; simpa using congrArg Prod.snd e

private lemma rows (c : p.Coprime q) (ha : (p : ZMod q) ≠ 0) :
    (C p q).trans (D c).symm = prodCongrRight (fun i : Fin p => affine p ha i.val) := by
  apply Equiv.ext
  rintro ⟨i,j⟩
  have e := diagonal c (C p q (i,j))
  change _ = ((↑(i.val + p*j.val) : ZMod p), (↑(i.val + p*j.val) : ZMod q)) at e
  apply Prod.ext
  · apply (ZMod.finEquiv p).injective
    change ZMod.finEquiv p ((D c).symm _).1 = ZMod.finEquiv p i
    rw [castFin p i]; simpa using congrArg Prod.fst e
  · apply (ZMod.finEquiv q).injective
    change ZMod.finEquiv q ((D c).symm _).2 = ZMod.finEquiv q (affine p ha i.val j)
    rw [move]; simpa using congrArg Prod.snd e

private lemma fibres (hp : p ≠ 2) (hq : q ≠ 2) (ha : (q : ZMod p) ≠ 0) :
    ((∏ j : Fin q, (affine q ha j.val).sign : ℤˣ) : ℤ) = legendreSym p q := by
  rw [Units.coe_prod]
  simp_rw [affineSign hp, prod_const, card_univ, Fintype.card_fin]
  rcases legendreSym.eq_one_or_neg_one p (a := q) (by simpa) with e|e
  · simp [e]
  rw [e, (Q.out.odd_of_ne_two hq).neg_one_pow]

-- Step 4. Inversions are choices of a smaller row and a larger column.
private lemma lex {m n : ℕ} (i k : Fin m) (j l : Fin n) (h : i < k) :
    j.val + n*i.val < l.val + n*k.val := by
  have := Nat.mul_le_mul_left n (show i.val+1 ≤ k.val from h)
  rw [Nat.mul_add, mul_one] at this
  omega

omit P Q in
private lemma invPair (x y : Fin p × Fin q) :
    (R p q x < R p q y ∧ ¬ C p q x < C p q y) ↔ x.1 < y.1 ∧ y.2 < x.2 := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  change (j.val + q*i.val < l.val + q*k.val ∧ ¬ i.val + p*j.val < k.val + p*l.val) ↔
    i < k ∧ l < j
  constructor
  · rintro ⟨u,v⟩
    have a : i ≤ k := le_of_not_gt fun h => (lex k i l j h).not_gt u
    have b : l ≤ j := le_of_not_gt fun h => v (lex j l i k h)
    constructor
    · exact lt_of_le_of_ne a (by rintro rfl; omega)
    · exact lt_of_le_of_ne b (by
        rintro rfl
        have : i = k := le_antisymm a (by omega)
        subst k
        omega)
  · exact fun ⟨a,b⟩ => ⟨lex i k j l a, (lex l j k i b).not_gt⟩

omit P Q in
private lemma inversions :
    sign ((C p q).trans (R p q).symm) = (-1 : ℤˣ)^(p.choose 2 * q.choose 2) := by
  let σ : Perm (Fin (p*q)) := (R p q).symm.trans (C p q)
  have rename : sign ((C p q).trans (R p q).symm) = σ.sign :=
    sign_eq_sign_of_equiv _ _ (R p q) (by intro x; simp [σ])
  let w (a b : Fin (p*q)) : ℕ := if a < b ∧ ¬ σ a < σ b then 1 else 0
  have formula : σ.sign = (-1 : ℤˣ)^(∑ b, ∑ a, w a b) := by
    rw [sign_eq_prod_prod_Iio, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun b _ => ?_
    rw [← prod_pow_eq_pow_sum]
    have eq : Iio b = univ.filter (fun a => a < b) := by ext; simp
    rw [eq, prod_filter]
    refine prod_congr rfl fun a _ => ?_
    by_cases h : a < b <;> by_cases g : σ a < σ b <;> simp [h,g,w]
  have count : (∑ b, ∑ a, w a b) = p.choose 2 * q.choose 2 := by
    rw [← (R p q).sum_comp]
    simp_rw [← (R p q).sum_comp (fun a => w a _)]
    have test (x y : Fin p × Fin q) :
        w (R p q x) (R p q y) = if x.1 < y.1 ∧ y.2 < x.2 then 1 else 0 := by
      simp only [w, σ, trans_apply, symm_apply_apply, invPair]
    simp_rw [test, Fintype.sum_prod_type]
    have inner (k : Fin p) (l : Fin q) :
        (∑ i : Fin p, ∑ j : Fin q, if i < k ∧ l < j then 1 else 0 : ℕ) =
        #(Iio k) * #(Ioi l) := by
      rw [← card_product]
      have eq : Iio k ×ˢ Ioi l = univ.filter
          (fun x : Fin p × Fin q => x.1 < k ∧ l < x.2) := by ext; simp
      rw [eq, ← Nat.cast_id (#_), ← sum_boole, Fintype.sum_prod_type]
    simp_rw [inner]
    simp_rw [← mul_sum]
    rw [← sum_mul, pairs, ← pairs q]
    congr 1
    have u (i : Fin q) : #(Ioi i) = #(Iio i.rev) := by rw [Fin.card_Ioi, Fin.card_Iio, Fin.val_rev]; omega
    simp_rw [u]
    exact Equiv.sum_comp (Fin.revPerm) (fun i => #(Iio i))
  rw [rename, formula, count]


/-- nt.reciprocity.reciprocity.proof-dealing-cards -/
theorem reciprocity (hp : p ≠ 2) (hq : q ≠ 2) (d : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1)^((p/2)*(q/2)) := by
  have c := (Nat.coprime_primes P.out Q.out).mpr d
  have a : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (P.out.coprime_iff_not_dvd.mp c)
  have b : (p : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (Q.out.coprime_iff_not_dvd.mp c.symm)
  have col : (sign ((R p q).trans (D c).symm) : ℤ) = legendreSym p q := by
    rw [columns c a, sign_prodCongrLeft, fibres hp hq]
  have row : (sign ((C p q).trans (D c).symm) : ℤ) = legendreSym q p := by
    rw [rows c b, sign_prodCongrRight, fibres hq hp]
  have swapSign : (sign ((C p q).trans (R p q).symm) : ℤ) = (-1)^((p/2)*(q/2)) := by
    have u := P.out.odd_of_ne_two hp
    have v := Q.out.odd_of_ne_two hq
    rw [inversions, half u, half v, mul_mul_mul_comm, pow_mul]
    simp only [Units.val_pow_eq_pow_val]
    change ((-1 : ℤ)^(p*q))^_ = _
    rw [(u.mul v).neg_one_pow]
  have comp : (C p q).trans (D c).symm =
      ((R p q).trans (D c).symm : Perm _) * ((C p q).trans (R p q).symm : Perm _) := by
    apply Equiv.ext
    intro x
    simp
  rw [← row, comp, map_mul, Units.val_mul, col, swapSign, mul_right_comm, ← sq,
    legendreSym.sq_one p (by simpa), one_mul]
end Arche.Lessons.Reciprocity.Cards
