import Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Heisenberg

open Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup
open scoped commutatorElement

abbrev X : FreeGroup (Fin 3) := .of 0
abbrev Y : FreeGroup (Fin 3) := .of 1
abbrev Z : FreeGroup (Fin 3) := .of 2

/-- At m = 0 there are just the three commutator relators. -/
def rels (m : ℕ) : Set (FreeGroup (Fin 3)) :=
  {⁅X,Y⁆ * Z⁻¹, ⁅X,Z⁆, ⁅Y,Z⁆} ∪ {w | m ≠ 0 ∧ ∃ i : Fin 3, w = FreeGroup.of i ^ m}

abbrev G (m : ℕ) := PresentedGroup (rels m)
def a (m : ℕ) : G m := PresentedGroup.of 0
def b (m : ℕ) : G m := PresentedGroup.of 1
def c (m : ℕ) : G m := PresentedGroup.of 2
def word (m : ℕ) (i j k : ℤ) := a m ^ i * b m ^ j * c m ^ k

variable (m : ℕ)

lemma rules : ⁅a m, b m⁆ = c m ∧ Commute (a m) (c m) ∧ Commute (b m) (c m) := by
  have ha := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels m)
    (x := ⁅X,Y⁆) (y := Z) (Or.inl (by simp))
  have hb := PresentedGroup.one_of_mem (rels := rels m) (x := ⁅X,Z⁆) (Or.inl (by simp))
  have hc := PresentedGroup.one_of_mem (rels := rels m) (x := ⁅Y,Z⁆) (Or.inl (by simp))
  rw [map_commutatorElement] at ha hb hc
  exact ⟨ha, commutatorElement_eq_one_iff_mul_comm.mp hb,
    commutatorElement_eq_one_iff_mul_comm.mp hc⟩

lemma period (i : Fin 3) : (PresentedGroup.of i : G m) ^ m = 1 := by
  by_cases h : m = 0
  · subst m; exact pow_zero _
  have e := PresentedGroup.one_of_mem (rels := rels m) (x := FreeGroup.of i ^ m)
    (Or.inr ⟨h,i,rfl⟩)
  rw [map_pow] at e
  exact e

/-- H2, moving an entire block past another, including negative powers. -/
lemma move (j l : ℤ) : b m ^ j * a m ^ l = a m ^ l * b m ^ j * c m ^ (-j*l) := by
  obtain ⟨h,ac,bc⟩ := rules m
  have t : b m * a m * (b m)⁻¹ = a m * (c m)⁻¹ := by
    rw [ac.inv_right.eq, ← h, commutatorElement_def]
    group
  have s : b m * a m ^ l = (a m ^ l * c m ^ (-l)) * b m := by
    rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, t, ac.inv_right.mul_zpow, inv_zpow, zpow_neg]
  have u : (a m ^ l)⁻¹ * b m * a m ^ l = b m * c m ^ (-l) := by
    rw [mul_assoc, s, mul_assoc, inv_mul_cancel_left, (bc.zpow_right _).eq]
  have v := congrArg (fun x : G m => x ^ j) u
  change ((a m ^ l)⁻¹ * b m * a m ^ l) ^ j = (b m * c m ^ (-l)) ^ j at v
  rw [show ((a m ^ l)⁻¹ * b m * a m ^ l) ^ j = (a m ^ l)⁻¹ * b m ^ j * a m ^ l by
        simpa using (conj_zpow (a := (a m ^ l)⁻¹) (b := b m) (i := j)),
      (bc.zpow_right _).mul_zpow, ← zpow_mul, show -l*j = -j*l by ring, mul_assoc] at v
  rw [mul_assoc, ← v, mul_inv_cancel_left]

lemma product (i j k l r s : ℤ) :
    word m i j k * word m l r s = word m (i+l) (j+r) (k+s-j*l) := by
  obtain ⟨_,ac,bc⟩ := rules m
  have h : Commute (c m ^ k) (word m l r s) :=
    (((ac.symm.zpow_right l).mul_right (bc.symm.zpow_right r)).mul_right
      ((Commute.refl _).zpow_right s)).zpow_left k
  change a m ^ i * b m ^ j * c m ^ k * word m l r s = _
  rw [mul_assoc, h.eq]
  unfold word
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (a m ^ i) (b m ^ j), move]
  rw [mul_assoc (a m ^ i), mul_assoc _ (c m ^ (-j*l)) (b m ^ r),
    ((bc.symm.zpow_right r).zpow_left _).eq]
  rw [show k+s-j*l = -j*l+s+k by ring, zpow_add, zpow_add, zpow_add, zpow_add]
  simp only [mul_assoc]

/-- Collecting words: the sorted forms contain the letters and are closed
under multiplication and inversion by the block interchange rule. -/
lemma normal (g : G m) : ∃ i j k : ℤ, g = word m i j k := by
  let S : Subgroup (G m) := {
    carrier := {x | ∃ i j k : ℤ, x = word m i j k}
    one_mem' := ⟨0,0,0,by simp [word]⟩
    mul_mem' := by
      rintro _ _ ⟨i,j,k,rfl⟩ ⟨l,r,s,rfl⟩
      exact ⟨_,_,_,product m i j k l r s⟩
    inv_mem' := by
      rintro _ ⟨i,j,k,rfl⟩
      refine ⟨-i,-j,-k-j*i,?_⟩
      apply inv_eq_of_mul_eq_one_right
      rw [product, show k + (-k - j*i) - j * -i = 0 by ring]
      simp [word] }
  refine PresentedGroup.generated_by (rels m) S (fun i => ?_) g
  fin_cases i
  · exact ⟨1,0,0,by simp [word,a]⟩
  · exact ⟨0,1,0,by simp [word,b]⟩
  · exact ⟨0,0,1,by simp [word,c]⟩

section Matrices
variable {R : Type*} [CommRing R]

private lemma powers (f : R → heis R) (hf : ∀ x y, f (x+y) = f x * f y) (i : ℤ) :
    f 1 ^ i = f i := by
  let φ : Multiplicative ℤ →* heis R := MonoidHom.mk' (fun t => f t.toAdd)
    (fun x y => by simp [hf])
  simpa [φ] using (MonoidHom.apply_mint _ φ (.ofAdd i)).symm

lemma powerA (i : ℤ) : el (1:R) 0 0 ^ i = el (R := R) i 0 0 :=
  powers (R := R) (fun x => el x 0 0) (by intros; rw [el_mul, el_inj]; simp) i
lemma powerB (i : ℤ) : el 0 (1:R) 0 ^ i = el (R := R) 0 i 0 :=
  powers (R := R) (fun x => el 0 x 0) (by intros; rw [el_mul, el_inj]; simp) i
lemma powerC (i : ℤ) : el 0 0 (1:R) ^ i = el (R := R) 0 0 i :=
  powers (R := R) (fun x => el 0 0 x) (by intros; rw [el_mul, el_inj]; simp) i

end Matrices

def letters : Fin 3 → heis (ZMod m) := ![el 1 0 0, el 0 1 0, el 0 0 1]

def model : G m →* heis (ZMod m) :=
  PresentedGroup.toGroup (f := letters m) (by
    rintro r ((rfl | rfl | rfl) | ⟨_,i,rfl⟩)
    · simp [X,Y,Z,letters,el_comm]
    · simp [X,Z,letters,el_comm,el_one]
    · simp [Y,Z,letters,el_comm,el_one]
    · rw [map_pow, FreeGroup.lift_apply_of, ← zpow_natCast]
      fin_cases i <;> simp [-zpow_natCast,letters,powerA,powerB,powerC,el_one])

lemma image (i j k : ℤ) :
    model m (word m i j k) = el (i : ZMod m) j ((i : ZMod m)*j + k) := by
  simp [model,word,a,b,c,letters,powerA,powerB,powerC,el_mul]

lemma reduce (t : Fin 3) {i j : ℤ} (h : (i : ZMod m) = j) :
    (PresentedGroup.of t : G m) ^ i = PresentedGroup.of t ^ j := by
  obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i j m).mp h
  symm
  rw [← mul_inv_eq_one, ← zpow_sub, hq, zpow_mul, zpow_natCast, period, one_zpow]

lemma same (i j k l r s : ℤ) :
    word m i j k = word m l r s ↔
      (i : ZMod m) = l ∧ (j : ZMod m) = r ∧ (k : ZMod m) = s := by
  constructor
  · intro h
    have e := congrArg (model m) h
    rw [image,image,el_inj] at e
    rcases e with ⟨u,v,w⟩
    rw [u,v] at w
    exact ⟨u,v,add_left_cancel w⟩
  · rintro ⟨hi,hj,hk⟩
    unfold word a b c
    rw [reduce m 0 hi,reduce m 1 hj,reduce m 2 hk]


lemma bijective : Function.Bijective (model m) := by
  constructor
  · intro x y
    obtain ⟨i,j,k,rfl⟩ := normal m x
    obtain ⟨l,r,s,rfl⟩ := normal m y
    rw [image,image,el_inj,same]
    rintro ⟨u,v,w⟩
    rw [u,v] at w
    exact ⟨u,v,add_left_cancel w⟩
  · intro g
    obtain ⟨x,y,z,rfl⟩ := exists_el g
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective x
    obtain ⟨j,hj⟩ := ZMod.intCast_surjective y
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective (z-x*y)
    exact ⟨word m i j k,by rw [image,hi,hj,hk,add_sub_cancel]⟩

def Realised (R : Type) [CommRing R] : Prop :=
  ∃ e : G m ≃* heis R, e (a m) = el 1 0 0 ∧ e (b m) = el 0 1 0 ∧ e (c m) = el 0 0 1

lemma realised : Realised m (ZMod m) := by
  refine ⟨MulEquiv.ofBijective (model m) (bijective m),?_,?_,?_⟩
  · change model m (a m) = _
    simp [model,a,letters]
  · change model m (b m) = _
    simp [model,b,letters]
  · change model m (c m) = _
    simp [model,c,letters]

def form (v : Fin m × Fin m × Fin m) : G m := word m v.1.val v.2.1.val v.2.2.val

lemma forms [NeZero m] : Function.Bijective (form m) := by
  constructor
  · rintro ⟨i,j,k⟩ ⟨l,r,s⟩ h
    have eq (x y : Fin m) (e : ((x.val : ℤ) : ZMod m) = (y.val : ℤ)) : x = y := by
      apply Fin.ext
      simpa only [Int.cast_natCast, ZMod.val_natCast_of_lt x.isLt,
        ZMod.val_natCast_of_lt y.isLt] using congrArg ZMod.val e
    obtain ⟨u,v,w⟩ := (same m i.val j.val k.val l.val r.val s.val).mp h
    rw [eq i l u,eq j r v,eq k s w]
  · intro g
    obtain ⟨i,j,k,rfl⟩ := normal m g
    let rep (x : ℤ) : Fin m := ⟨(x : ZMod m).val, (x : ZMod m).val_lt⟩
    refine ⟨(rep i,rep j,rep k),?_⟩
    simp [form,same,rep]

theorem certificate :
    (∀ (R : Type) [CommRing R] (x y z u v w : R),
      el x y z * el u v w = el (x+u) (y+v) (z+w+x*v) ∧
      (el x y z)⁻¹ = el (-x) (-y) (-z+x*y)) ∧
    Realised 0 ℤ ∧
    Function.Bijective (fun p : ℤ × ℤ × ℤ => word 0 p.1 p.2.1 p.2.2) ∧
    (∀ i j k l r s : ℤ, word 0 i j k * word 0 l r s = word 0 (i+l) (j+r) (k+s-j*l)) ∧
    (∀ n : ℕ, 1 ≤ n → Realised n (ZMod n) ∧ Nat.card (G n) = n^3 ∧
      Function.Bijective (form n)) ∧
    (∀ p : ℕ, p.Prime → Realised p (ZMod p) ∧ Nat.card (G p) = p^3) := by
  have finite (n : ℕ) (hn : 1 ≤ n) : Realised n (ZMod n) ∧ Nat.card (G n) = n^3 ∧
      Function.Bijective (form n) := by
    have : NeZero n := ⟨by omega⟩
    refine ⟨realised n,?_,forms n⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ (forms n)), Nat.card_prod, Nat.card_prod,
      Nat.card_fin]
    ring
  refine ⟨fun _ _ _ _ _ _ _ _ => ⟨el_mul ..,el_inv ..⟩,realised 0,⟨?_,?_⟩,product 0,finite,
    fun p hp => ⟨realised p,(finite p hp.pos).2.1⟩⟩
  · rintro ⟨i,j,k⟩ ⟨l,r,s⟩ h
    obtain ⟨u,v,w⟩ := (same 0 i j k l r s).mp h
    change i = l at u
    change j = r at v
    change k = s at w
    rw [u,v,w]
  · intro g
    obtain ⟨i,j,k,h⟩ := normal 0 g
    exact ⟨(i,j,k),h.symm⟩

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Heisenberg
