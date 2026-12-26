import Arche.Lessons.Astra.AbelianDivisible1.Closure

namespace Arche.Lessons.Astra.AbelianDivisible1.Prufer

open AddSubgroup

noncomputable section

abbrev Q := AddCircle (1 : ℚ)

variable (p : ℕ) (hp : p.Prime)

def torsionPart (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∃ k : ℕ, p^k • x = 0}
  zero_mem' := ⟨0,by simp⟩
  neg_mem' := by rintro x ⟨k,hk⟩; exact ⟨k,by rw [smul_neg,hk,neg_zero]⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨k+l,by rw [smul_add,pow_add,mul_smul _ _ y,hl,smul_zero,add_zero,
      mul_comm,mul_smul,hk,smul_zero]⟩

abbrev P := torsionPart p Q

theorem denominator (x : ℚ) : addOrderOf (x : Q) = x.den := by
  simpa using AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := x)

include hp in
lemma killed (x : Q) (k : ℕ) :
    p^k • x = 0 ↔ ∃ a : ℤ, x = (((a : ℚ) / p^k : ℚ) : Q) := by
  constructor
  · intro h
    obtain ⟨m,_,e⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (pow_pos hp.pos k)).mp h
    exact ⟨m,by simpa using e.symm⟩
  · rintro ⟨a,rfl⟩
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Nat.cast_pow,mul_div_cancel₀ _ (pow_ne_zero _ h)]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨a,by simp⟩

include hp in
lemma member (x : Q) : x ∈ P p ↔ ∃ k : ℕ, addOrderOf x = p^k := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    exact ⟨m,e⟩
  · rintro ⟨k,h⟩
    exact ⟨k,addOrderOf_dvd_iff_nsmul_eq_zero.mp h.dvd⟩

def gen (hp : p.Prime) (k : ℕ) : P p :=
  ⟨((1 / (p : ℚ)^k : ℚ) : Q),k,(killed p hp _ _).mpr ⟨1,by simp⟩⟩

def L (hp : p.Prime) (k : ℕ) := zmultiples (gen p hp k)

lemma layer (k : ℕ) (x : P p) : x ∈ L p hp k ↔ p^k • x = 0 := by
  rw [Subtype.ext_iff]
  change _ ↔ p^k • x.val = 0
  rw [killed p hp, L,mem_zmultiples_iff]
  apply exists_congr
  intro a
  rw [Subtype.ext_iff]
  change a • (((1 : ℚ) / p^k : ℚ) : Q) = x.val ↔ _
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div,eq_comm]

lemma order (k : ℕ) : addOrderOf (gen p hp k) = p^k := by
  rw [← addOrderOf_injective (P p).subtype Subtype.val_injective]
  change addOrderOf (((1 : ℚ) / p^k : ℚ) : Q) = _
  simpa using AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (pow_pos hp.pos k)

lemma card (k : ℕ) : Nat.card (L p hp k) = p^k := by rw [L,Nat.card_zmultiples,order]

open Shared

def E : ℚ →+ Additive ℂˣ where
  toFun x := Additive.ofMul (Units.mk0 (Complex.exp (x * (2 * Real.pi * Complex.I))) (Complex.exp_ne_zero _))
  map_zero' := by apply Additive.toMul.injective; apply Units.ext; simp
  map_add' x y := by
    apply Additive.toMul.injective
    apply Units.ext
    simp [add_mul,Complex.exp_add]

lemma kerE (x : ℚ) : E x = 0 ↔ (x : Q) = 0 := by
  rw [← Additive.toMul.injective.eq_iff,Units.ext_iff]
  change Complex.exp (x * (2 * Real.pi * Complex.I)) = 1 ↔ _
  rw [Complex.exp_eq_one_iff,AddCircle.coe_eq_zero_iff]
  have ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  apply exists_congr
  intro a
  rw [mul_left_inj' ne,zsmul_one,eq_comm]
  norm_cast

def expQ : Q →+ Additive ℂˣ :=
  QuotientAddGroup.lift (zmultiples (1 : ℚ)) E fun x hx =>
    (kerE x).mpr (QuotientAddGroup.eq_zero_iff _ |>.mpr hx)

lemma expQ_inj : Function.Injective expQ := by
  apply (injective_iff_map_eq_zero expQ).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H x => exact (kerE x).mp

lemma expQ_frac (a : ℤ) (k : ℕ) :
    ((expQ (((a : ℚ) / p^k : ℚ) : Q)).toMul : ℂ) =
    Complex.exp ((a : ℂ) / p^k * (2 * Real.pi * Complex.I)) := by
  change Complex.exp (((((a : ℚ) / p^k : ℚ) : ℂ)) * _) = _
  push_cast
  rfl

abbrev roots := torsionPart p (Additive ℂˣ)

lemma root_iff (x : Additive ℂˣ) (n : ℕ) :
    n • x = 0 ↔ (x.toMul : ℂ)^n = 1 := by
  rw [← Additive.toMul.injective.eq_iff,Units.ext_iff]
  simp

include hp in
lemma expOnto (z : Additive ℂˣ) (k : ℕ) (hz : p^k • z = 0) :
    ∃ x : P p, expQ x.val = z := by
  let w : ℂ := z.toMul
  have hw : w ≠ 0 := z.toMul.ne_zero
  have e : Complex.exp (↑(p^k : ℕ) * Complex.log w) = 1 := by
    rw [Complex.exp_natCast_mul,Complex.exp_log hw]
    exact (root_iff z _).mp hz
  obtain ⟨a,ha⟩ := Complex.exp_eq_one_iff.mp e
  have nz : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_pow] at ha
  have f : (a : ℂ) / p^k * (2 * Real.pi * Complex.I) = Complex.log w := by
    rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ nz),mul_comm (Complex.log _)]
    exact ha.symm
  refine ⟨⟨_,k,(killed p hp _ _).mpr ⟨a,rfl⟩⟩,?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  rw [expQ_frac,f,Complex.exp_log hw]

theorem exponential :
    (∀ q : ℚ, addOrderOf (q : Q) = q.den) ∧
    (∀ x : Q, x ∈ P p ↔ ∃ (a : ℤ) (n : ℕ), x = (((a : ℚ) / p^n : ℚ) : Q)) ∧
    (∀ x : Q, x ∈ P p ↔ ∃ n : ℕ, addOrderOf x = p^n) ∧
    (∀ z : Additive ℂˣ, z ∈ roots p ↔ ∃ n : ℕ, (z.toMul : ℂ)^(p^n) = 1) ∧
    ∃ e : P p ≃+ roots p,
      (∀ q : ℚ, ∀ h : (q : Q) ∈ P p, ((e ⟨q,h⟩).val.toMul : ℂ) =
        Complex.exp (q * (2 * Real.pi * Complex.I))) ∧
      (∀ k (x : P p), x ∈ L p hp k ↔ ((e x).val.toMul : ℂ)^(p^k) = 1) := by
  let f : P p →+ roots p := (expQ.comp (P p).subtype).codRestrict _ (by
    rintro ⟨x,k,h⟩
    exact ⟨k,show p^k • expQ x = 0 by rw [← map_nsmul,h,map_zero]⟩)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (expQ_inj (congrArg Subtype.val h))
    · rintro ⟨z,k,hz⟩
      obtain ⟨x,hx⟩ := expOnto p hp z k hz
      exact ⟨x,Subtype.ext hx⟩
  let e := AddEquiv.ofBijective f bij
  refine ⟨denominator,?_,member p hp,?_,e,fun _ _ => rfl,?_⟩
  · intro x
    exact ⟨fun ⟨n,h⟩ => let ⟨a,e⟩ := (killed p hp x n).mp h; ⟨a,n,e⟩,
      fun ⟨a,n,h⟩ => ⟨n,(killed p hp x n).mpr ⟨a,h⟩⟩⟩
  · intro z
    exact exists_congr fun n => root_iff z (p^n)
  · intro k x
    rw [layer,← root_iff,← e.injective.eq_iff,map_nsmul,map_zero,Subtype.ext_iff]
    rfl

include hp in
lemma primary (x : P p) : ∃ k : ℕ, addOrderOf x = p^k := by
  rw [← addOrderOf_injective (P p).subtype Subtype.val_injective]
  exact (member p hp _).mp x.property

include hp in
lemma divP : Divisible (P p) := by
  apply (Closure.primary hp (A := P p) (fun x => by
    obtain ⟨k,h⟩ := x.property
    exact ⟨k,Subtype.ext h⟩)).2.mpr
  rintro ⟨x,k,h⟩
  obtain ⟨a,rfl⟩ := (killed p hp _ _).mp h
  refine ⟨⟨_,k+1,(killed p hp _ _).mpr ⟨a,rfl⟩⟩,Subtype.ext ?_⟩
  change p • (((a : ℚ)/p^(k+1) : ℚ) : Q) = _
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  congr 1
  have ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring


lemma strict : StrictMono (L p hp) := by
  apply Monotone.strictMono_of_injective
  · intro i j h x hx
    rw [layer,← addOrderOf_dvd_iff_nsmul_eq_zero] at hx ⊢
    exact hx.trans (pow_dvd_pow p h)
  · intro i j h
    have e := congrArg (fun H : AddSubgroup (P p) => Nat.card H) h
    rw [card,card] at e
    exact Nat.pow_right_injective hp.two_le e

lemma cover (x : P p) : ∃ k, x ∈ L p hp k := by
  obtain ⟨k,h⟩ := x.property
  exact ⟨k,(layer p hp _ _).mpr (Subtype.ext h)⟩

lemma finiteL (k : ℕ) : Finite (L p hp k) :=
  Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ hp.ne_zero)

lemma zeroL : L p hp 0 = ⊥ := by ext x; simp [layer]

lemma proper (H : AddSubgroup (P p)) (hh : H ≠ ⊤) : ∃ k, H = L p hp k := by
  classical
  have omitted : ∃ k, ¬ L p hp k ≤ H := by
    by_contra! h
    apply hh
    refine eq_top_iff.mpr (fun x _ => ?_)
    obtain ⟨k,hk⟩ := cover p hp x
    exact h k hk
  obtain ⟨k,hk⟩ : ∃ k, Nat.find omitted = k+1 := Nat.exists_eq_succ_of_ne_zero fun e => by
    apply Nat.find_spec omitted
    rw [e,zeroL]
    exact bot_le
  refine ⟨k, le_antisymm ?_ (not_not.mp (Nat.find_min omitted (by omega)))⟩
  intro x hx
  obtain ⟨j,hj⟩ := primary p hp x
  have mem := (layer p hp j x).mpr (addOrderOf_dvd_iff_nsmul_eq_zero.mp hj.dvd)
  have := finiteL p hp j
  have eg : zmultiples x = L p hp j := eq_of_le_of_card_ge (zmultiples_le.mpr mem)
    (by rw [Nat.card_zmultiples,hj,card])
  have e : j ≤ k := by
    by_contra! h
    apply Nat.find_spec omitted
    refine ((strict p hp).monotone (show Nat.find omitted ≤ j by omega)).trans ?_
    rwa [← eg,zmultiples_le]
  exact (strict p hp).monotone e mem

include hp in
lemma count (x : P p) (n : ℕ) (hn : 0 < n) :
    Nat.card {y : P p // n • y = x} = p^(n.factorization p) := by
  obtain ⟨z,hz⟩ := divP p hp n hn x
  change n • z = x at hz
  rw [← card p hp (n.factorization p)]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.subRight z) (fun y => ?_)
  change n • y = x ↔ y-z ∈ L p hp _
  obtain ⟨k,e⟩ := primary p hp (y-z)
  rw [layer,← addOrderOf_dvd_iff_nsmul_eq_zero,e,Nat.pow_dvd_pow_iff_le_right hp.one_lt,
    ← hp.pow_dvd_iff_le_factorization hn.ne',← e,addOrderOf_dvd_iff_nsmul_eq_zero,smul_sub,hz,
    sub_eq_zero]

lemma quotient (k : ℕ) : Nonempty ((P p ⧸ L p hp k) ≃+ P p) := by
  let f := nsmulAddMonoidHom (α := P p) (p^k)
  have e : L p hp k = f.ker := AddSubgroup.ext (layer p hp k)
  rw [e]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f (divP p hp _ (pow_pos hp.pos _))⟩

include hp in
lemma divisible_iff (H : AddSubgroup (P p)) : Divisible H ↔ H = ⊥ ∨ H = ⊤ := by
  constructor
  · intro h
    by_cases t : H = ⊤
    · exact Or.inr t
    obtain ⟨k,rfl⟩ := proper p hp H t
    left
    refine eq_bot_iff.mpr (fun x hx => mem_bot.mpr ?_)
    obtain ⟨y,hy⟩ := h (p^k) (pow_pos hp.pos _) ⟨x,hx⟩
    exact (congrArg Subtype.val hy).symm.trans ((layer p hp k y.val).mp y.property)
  · rintro (rfl|rfl) n hn x
    · exact ⟨0,Subsingleton.elim _ _⟩
    · obtain ⟨y,hy⟩ := divP p hp n hn x.val
      exact ⟨⟨y,mem_top _⟩,Subtype.ext hy⟩

lemma contains_one (H : AddSubgroup (P p)) (h : H ≠ ⊥) : L p hp 1 ≤ H := by
  by_cases t : H = ⊤
  · rw [t]; exact le_top
  obtain ⟨k,rfl⟩ := proper p hp H t
  exact (strict p hp).monotone (Nat.one_le_iff_ne_zero.mpr fun e => h (e ▸ zeroL p hp))

theorem largestOrderPresent :
    (∀ k, addOrderOf (gen p hp k) = p^k ∧ IsAddCyclic (L p hp k) ∧
      Nat.card (L p hp k) = p^k ∧ ∀ x : P p, x ∈ L p hp k ↔ p^k • x = 0) ∧
    StrictMono (L p hp) ∧ (∀ x : P p, ∃ k, x ∈ L p hp k) ∧
    (∀ x : P p, ∃ k : ℕ, addOrderOf x = p^k) ∧ Infinite (P p) ∧
    Nat.card {x : P p // p • x = 0} = p ∧ Divisible (P p) ∧
    (∀ x : P p, ∀ n : ℕ, 0 < n → Nat.card {y : P p // n • y = x} = p^(n.factorization p)) ∧
    (∀ H : AddSubgroup (P p), H ≠ ⊤ → (∃ k, H = L p hp k) ∧ Finite H ∧ IsAddCyclic H) ∧
    (∀ H : AddSubgroup (P p), Divisible H ↔ H = ⊥ ∨ H = ⊤) ∧
    (∀ H K : AddSubgroup (P p), H ≠ ⊥ → K ≠ ⊥ → ¬ Disjoint H K) ∧
    ∀ k, Nonempty ((P p ⧸ L p hp k) ≃+ P p) := by
  refine ⟨fun k => ⟨order p hp k,isAddCyclic_zmultiples _,card p hp k,layer p hp k⟩,
    strict p hp,cover p hp,primary p hp,?_,?_,divP p hp,count p hp,?_,divisible_iff p hp,
    ?_,quotient p hp⟩
  · apply Infinite.of_injective (gen p hp)
    intro i j e
    exact (strict p hp).injective (congrArg zmultiples e)
  · simpa [hp.factorization_self] using count p hp 0 p hp.pos
  · intro H ht
    obtain ⟨k,rfl⟩ := proper p hp H ht
    exact ⟨⟨k,rfl⟩,finiteL p hp k,isAddCyclic_zmultiples _⟩
  · intro H K hh hk dis
    have h := dis (contains_one p hp H hh) (contains_one p hp K hk)
    exact ((strict p hp) zero_lt_one).not_ge (by rw [zeroL]; exact h)

end

end Arche.Lessons.Astra.AbelianDivisible1.Prufer
