import Arche.Lessons.Astra.AbelianDivisible1.Prufer

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Chain
open Arche.Lessons.Astra.AbelianDivisible1.Shared Arche.Lessons.Astra.AbelianDivisible1.Prufer
open AddSubgroup QuotientAddGroup

variable {A : Type*} [AddCommGroup A] {p : ℕ}

/-- Index zero denotes the first root, of order p. -/
structure Roots (p : ℕ) (c : ℕ → A) : Prop where
  ne : c 0 ≠ 0
  kill : p • c 0 = 0
  next : ∀ i, p • c (i+1) = c i

def C (c : ℕ → A) : AddSubgroup A := closure (Set.range c)

lemma choose_roots (hp : p.Prime) (ha : Divisible A) (a : A) (h : a ≠ 0) (z : p • a = 0) :
    ∃ c : ℕ → A, Roots p c ∧ c 0 = a := by
  choose f hf using ha p hp.pos
  let c : ℕ → A := Nat.rec a (fun _ x => f x)
  exact ⟨c,⟨h,z,fun i => hf (c i)⟩,rfl⟩

variable {c : ℕ → A}

lemma Roots.raise (r : Roots p c) (i t : ℕ) : p^t • c (i+t) = c i := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,mul_smul,← Nat.add_assoc,r.next,ih]

lemma Roots.ord (r : Roots p c) (hp : p.Prime) (i : ℕ) : addOrderOf (c i) = p^(i+1) := by
  have : Fact p.Prime := ⟨hp⟩
  have e : p^i • c i = c 0 := by simpa using r.raise 0 i
  apply addOrderOf_eq_prime_pow
  · exact e ▸ r.ne
  · rw [pow_succ',mul_smul,e,r.kill]

def frac (p n : ℕ) (a : ℤ) : ℚ := (a : ℚ)/(p:ℚ)^(n+1)

lemma raise_frac (hp : p.Prime) (n t : ℕ) (a : ℤ) :
    frac p (n+t) (a * p^t) = frac p n a := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold frac
  rw [show n+t+1 = n+1+t by omega,pow_add]
  push_cast
  exact mul_div_mul_right _ _ (pow_ne_zero _ hn)

lemma common (hp : p.Prime) (n m : ℕ) (a b : ℤ) :
    ∃ k u v, frac p n a = frac p k u ∧ frac p m b = frac p k v ∧
      ∀ {B : Type*} [AddCommGroup B] {t : ℕ → B}, Roots p t →
        a • t n = u • t k ∧ b • t m = v • t k := by
  refine ⟨n+m,a*p^m,b*p^n,(raise_frac hp _ _ _).symm,by rw [add_comm n m,raise_frac hp],?_⟩
  intro B _ t h
  constructor
  · rw [mul_smul,← Nat.cast_pow,natCast_zsmul,h.raise]
  · rw [mul_smul,← Nat.cast_pow,natCast_zsmul,add_comm n m,h.raise]

def D (hp : p.Prime) : AddSubgroup ℚ where
  carrier := {x | ∃ n a, x = frac p n a}
  zero_mem' := ⟨0,0,by simp [frac]⟩
  neg_mem' := by rintro _ ⟨n,a,rfl⟩; exact ⟨n,-a,by simp [frac,neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨n,a,rfl⟩ ⟨m,b,rfl⟩
    obtain ⟨k,u,v,e,f,_⟩ := common.{0} hp n m a b
    exact ⟨k,u+v,by rw [e,f]; simp only [frac,Int.cast_add,add_div]⟩

def elt (hp : p.Prime) (n : ℕ) (a : ℤ) : D hp := ⟨frac p n a,n,a,rfl⟩

lemma agrees (hp : p.Prime) (r : Roots p c) {n m : ℕ} {a b : ℤ}
    (e : frac p n a = frac p m b) : a • c n = b • c m := by
  obtain ⟨k,u,v,h,t,w⟩ := common hp n m a b
  have eq := h.symm.trans (e.trans t)
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have huv : u = v := by
    have he := (div_left_inj₀ (pow_ne_zero (k+1) hn)).mp eq
    exact_mod_cast he
  rw [(w r).1,(w r).2,huv]

lemma maps (hp : p.Prime) (r : Roots p c) :
    ∃ f : D hp →+ A, ∀ n a, f (elt hp n a) = a • c n := by
  choose n a e using (fun x : D hp => show ∃ n a, x.val = frac p n a from x.2)
  let F : D hp → A := fun x => a x • c (n x)
  have rule (j b) : F (elt hp j b) = b • c j := agrees hp r (e (elt hp j b)).symm
  have repr (x : D hp) : ∃ j b, x = elt hp j b := ⟨_,_,Subtype.ext (e x)⟩
  refine ⟨⟨⟨F,?_⟩,?_⟩,rule⟩
  · have eq : (0 : D hp) = elt hp 0 0 := Subtype.ext (by simp [elt,frac])
    change F 0 = 0
    rw [eq,rule,zero_smul]
  · intro x y
    obtain ⟨j,b,rfl⟩ := repr x
    obtain ⟨l,z,rfl⟩ := repr y
    obtain ⟨k,u,v,h,t,w⟩ := common hp j l b z
    have eq : elt hp j b + elt hp l z = elt hp k (u+v) := by
      apply Subtype.ext
      change frac p j b + frac p l z = _
      rw [h,t]; simp [elt,frac,add_div]
    change F (_ + _) = F _ + F _
    rw [eq,rule,rule,rule,add_smul,(w r).1,(w r).2]

def reduce (hp : p.Prime) : D hp →+ P p where
  toFun x := ⟨(x.1 : Q),by
    obtain ⟨n,a,h⟩ := x.2
    exact ⟨n+1,(killed p hp _ _).mpr ⟨a,congrArg (fun z : ℚ => (z : Q)) h⟩⟩⟩
  map_zero' := Subtype.ext (AddCircle.coe_zero _)
  map_add' x y := Subtype.ext (AddCircle.coe_add _ x.1 y.1)

lemma reduce_elt (hp : p.Prime) (n : ℕ) (a : ℤ) :
    reduce hp (elt hp n a) = a • gen p hp (n+1) := by
  apply Subtype.ext
  change (((a : ℚ)/p^(n+1) : ℚ) : Q) = a • (((1 : ℚ)/p^(n+1) : ℚ) : Q)
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]

lemma onto (hp : p.Prime) : Function.Surjective (reduce hp) := by
  intro x
  obtain ⟨k,h⟩ := x.2
  have mem : x ∈ L p hp (k+1) := (layer _ _ _ _).mpr
    (by rw [pow_succ',mul_smul,show p^k • x = 0 from Subtype.ext h,smul_zero])
  obtain ⟨a,ha⟩ := mem_zmultiples_iff.mp mem
  exact ⟨elt hp k a,(reduce_elt hp k a).trans ha⟩

lemma first_iso {B D' : Type*} [AddCommGroup B] [AddCommGroup D']
    (f : B →+ A) (g : B →+ D') (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : g.ker = f.ker) : ∃ e : D' ≃+ A, ∀ x, e (g x) = f x := by
  let a := quotientKerEquivOfSurjective g hg
  let b := quotientKerEquivOfSurjective f hf
  refine ⟨a.symm.trans ((quotientAddEquivOfEq h).trans b),fun x => ?_⟩
  change b (quotientAddEquivOfEq h (a.symm (a (QuotientAddGroup.mk x)))) = f x
  rw [a.symm_apply_apply]
  rfl

lemma iso (hp : p.Prime) (r : Roots p c) :
    ∃ e : P p ≃+ C c, ∀ n, (e (gen p hp (n+1))).val = c n := by
  obtain ⟨f,hf⟩ := maps hp r
  have range : f.range = C c := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨n,a,h⟩ := x.2
      rw [show x = elt hp n a from Subtype.ext h,hf]
      exact (C c).zsmul_mem (subset_closure (Set.mem_range_self _)) _
    · apply (closure_le _).mpr
      rintro _ ⟨n,rfl⟩
      exact ⟨elt hp n 1,by rw [hf,one_smul]⟩
  let t := f.codRestrict (C c) fun x => range.le ⟨x,rfl⟩
  have st : Function.Surjective t := by
    intro x
    obtain ⟨z,hz⟩ := range.ge x.2
    exact ⟨z,Subtype.ext hz⟩
  have ker : (reduce hp).ker = t.ker := by
    ext x
    obtain ⟨n,a,h⟩ := x.2
    change reduce hp x = 0 ↔ t x = 0
    rw [show x = elt hp n a from Subtype.ext h,reduce_elt]
    conv_rhs => rw [Subtype.ext_iff]
    change a • gen p hp (n+1) = 0 ↔ f (elt hp n a) = 0
    rw [hf,← addOrderOf_dvd_iff_zsmul_eq_zero,← addOrderOf_dvd_iff_zsmul_eq_zero,
      order,r.ord hp]
  obtain ⟨e,he⟩ := first_iso t _ st (onto hp) ker
  refine ⟨e,fun n => ?_⟩
  have eq := congrArg Subtype.val (he (elt hp n 1))
  rw [reduce_elt,one_smul] at eq
  exact eq.trans ((hf n 1).trans (one_smul _ _))

lemma killed_part (hp : p.Prime) (r : Roots p c) (x : A) :
    (x ∈ C c ∧ p • x = 0) ↔ x ∈ zmultiples (c 0) := by
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨e,he⟩ := iso hp r
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    have h₁ : y ∈ L p hp 1 := by
      rw [layer,pow_one,← e.injective.eq_iff,map_nsmul,map_zero,hy]
      exact Subtype.ext h
    obtain ⟨a,rfl⟩ := mem_zmultiples_iff.mp h₁
    refine mem_zmultiples_iff.mpr ⟨a,?_⟩
    rw [map_zsmul] at hy
    rw [← he 0]
    exact congrArg Subtype.val hy
  · rintro hx
    obtain ⟨a,rfl⟩ := mem_zmultiples_iff.mp hx
    exact ⟨(C c).zsmul_mem (subset_closure (Set.mem_range_self _)) _,
      by rw [smul_comm,r.kill,smul_zero]⟩

lemma digits (hp : p.Prime) (r : Roots p c) (x : A) :
    x ∈ zmultiples (c 0) ↔ ∃ j : ℕ, j < p ∧ j • c 0 = x := by
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := mem_zmultiples_iff.mp hx
    have pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    refine ⟨(a % p).toNat,?_,?_⟩
    · exact (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)
    · rw [← natCast_zsmul,Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'),
        zsmul_eq_zsmul_iff_modEq,r.ord hp,pow_one]
      exact Int.mod_modEq _ _
  · rintro ⟨j,_,rfl⟩
    exact mem_zmultiples_iff.mpr ⟨j,by simp⟩

theorem recognition (hp : p.Prime) (r : Roots p c) :
    (∀ n, addOrderOf (c n) = p^(n+1)) ∧
    (∃ e : P p ≃+ C c, ∀ n, (e (gen p hp (n+1))).val = c n) ∧
    (∀ x : A, (x ∈ C c ∧ p • x = 0) ↔ x ∈ zmultiples (c 0)) ∧
    (∀ x : A, x ∈ zmultiples (c 0) ↔ ∃ j : ℕ, j < p ∧ j • c 0 = x) ∧
    (Divisible A → ∀ a : A, addOrderOf a = p → ∃ t : ℕ → A, Roots p t ∧ t 0 = a) := by
  refine ⟨r.ord hp,iso hp r,killed_part hp r,digits hp r,fun ha a h =>
    choose_roots hp ha a ?_ (addOrderOf_dvd_iff_nsmul_eq_zero.mp h.dvd)⟩
  rintro rfl
  exact hp.ne_one (by simpa using h.symm)


theorem certificate (A : Type*) [AddCommGroup A] (hp : p.Prime) :
    (Divisible A → ∀ a : A, addOrderOf a = p → ∃ t : ℕ → A, Roots p t ∧ t 0 = a) ∧
    ∀ c : ℕ → A, Roots p c →
      (∀ n, addOrderOf (c n) = p^(n+1)) ∧
      (∃ e : P p ≃+ C c, ∀ n, (e (gen p hp (n+1))).val = c n) ∧
      (∀ x : A, (x ∈ C c ∧ p • x = 0) ↔ x ∈ zmultiples (c 0)) ∧
      (∀ x : A, x ∈ zmultiples (c 0) ↔ ∃ j : ℕ, j < p ∧ j • c 0 = x) := by
  refine ⟨fun ha a h => choose_roots hp ha a ?_ (addOrderOf_dvd_iff_nsmul_eq_zero.mp h.dvd),?_⟩
  · rintro rfl
    exact hp.ne_one (by simpa using h.symm)
  · intro c hc
    obtain ⟨h,e,k,d,-⟩ := recognition hp hc
    exact ⟨h,e,k,d⟩

end Arche.Lessons.Astra.AbelianDivisible2.Chain
