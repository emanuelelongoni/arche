import Arche.Lessons.Rings.Euclid

namespace Arche.NormChanges
open Arche.Lessons.Rings.Euclid
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

def RealPair (v : Nonzero R → ℝ) : Prop :=
  (∀ a b : Nonzero R, v a ≤ v ⟨a.val*b.val,mul_ne_zero a.property b.property⟩) ∧
  ∀ (a : Nonzero R) (b : R), ∃ q r : R, b = q*a.val+r ∧
    (r = 0 ∨ ∃ h : r ≠ 0, v ⟨r,h⟩ < v a)

theorem toReal {δ : Nonzero R → ℕ} (h : IsPair δ) :
    RealPair (fun a => (δ a : ℝ)) := by
  refine ⟨fun a b => Nat.cast_le.mpr (h.1 a b),?_⟩
  intro a b
  obtain ⟨q,r,he,hr⟩ := h.2 a b
  refine ⟨q,r,he,?_⟩
  rcases hr with h0|⟨hne,lt⟩
  · exact Or.inl h0
  exact Or.inr ⟨hne,Nat.cast_lt.mpr lt⟩

section Changes

variable {δ : Nonzero R → ℕ}

theorem reindex (e : Nonzero R → ℕ)
    (h : ∀ a b, δ a ≤ δ b ↔ e a ≤ e b) : IsPair δ ↔ IsPair e := by
  have move {d f : Nonzero R → ℕ} (ht : ∀ a b, d a ≤ d b ↔ f a ≤ f b)
      (hp : IsPair d) : IsPair f := by
    refine ⟨fun a b => (ht _ _).mp (hp.1 a b),?_⟩
    intro a b
    obtain ⟨q,r,he,hr⟩ := hp.2 a b
    refine ⟨q,r,he,?_⟩
    rcases hr with hz|⟨hne,hl⟩
    · exact Or.inl hz
    exact Or.inr ⟨hne,lt_of_not_ge (fun hh => hl.not_ge ((ht _ _).mpr hh))⟩
  exact ⟨move h,move (fun a b => (h a b).symm)⟩

theorem compose (δ : Nonzero R → ℕ) {f : ℕ → ℕ} (hf : StrictMono f) :
    IsPair δ ↔ IsPair (fun a => f (δ a)) :=
  reindex _ (fun _ _ => hf.le_iff_le.symm)

theorem scales (hp : IsPair δ) (k : ℕ) (hk : 0 < k) :
    IsPair (fun a => k*δ a) ∧ IsPair (fun a => δ a+k) ∧
    Function.Injective (fun n : ℕ => fun a => δ a+n) := by
  refine ⟨(compose δ (f := fun t => k*t) (fun _ _ h => Nat.mul_lt_mul_of_pos_left h hk)).mp hp,
    (compose δ (f := fun t => t+k) (fun _ _ h => Nat.add_lt_add_right h k)).mp hp,?_⟩
  intro i j h
  exact Nat.add_left_cancel (congrFun h ⟨1,one_ne_zero⟩)

def Mult (δ : Nonzero R → ℕ) : Prop :=
  ∀ a b : Nonzero R, δ ⟨a.val*b.val,mul_ne_zero a.property b.property⟩ = δ a * δ b

theorem positive (h : ∀ a, 0 < δ a) (hm : Mult δ) : IsNorm δ := by
  intro a b
  rw [hm]
  exact Nat.le_mul_of_pos_right _ (h b)

theorem positiveInsufficient :
    (∀ a : Nonzero ℤ, 0 < (fun _ => 1 : Nonzero ℤ → ℕ) a) ∧
      Mult (fun _ : Nonzero ℤ => 1) ∧ IsNorm (fun _ : Nonzero ℤ => 1) ∧
      ¬ HasDivision (fun _ : Nonzero ℤ => 1) :=
  ⟨fun _ => Nat.zero_lt_one,fun _ _ => rfl,constant,missing⟩

theorem integersQR (a b : ℤ) (ha : a ≠ 0) :
    ∃! p : ℤ × ℤ, b = p.1*a+p.2 ∧ 0 ≤ p.2 ∧ p.2 < |a| := by
  refine ⟨(b/a,b%a),⟨?_,Int.emod_nonneg _ ha,Int.emod_lt_abs _ ha⟩,?_⟩
  · rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  rintro ⟨q,r⟩ ⟨he,hlo,hhi⟩
  obtain ⟨hq,hr⟩ := (Int.ediv_emod_unique'' (a := b) (q := q) (r := r) ha).mpr
    ⟨by rw [add_comm,mul_comm]; exact he.symm,hlo,hhi⟩
  exact Prod.ext hq.symm hr.symm

theorem absolute : IsPair (fun a : Nonzero ℤ => a.val.natAbs) ∧
    Mult (fun a : Nonzero ℤ => a.val.natAbs) :=
  ⟨integers,fun _ _ => Int.natAbs_mul _ _⟩

theorem twoRemainders :
    (5:ℤ) = 2*2+1 ∧ (5:ℤ) = 3*2+(-1) ∧ |(1:ℤ)| < |(2:ℤ)| ∧
    |(-1:ℤ)| < |(2:ℤ)| ∧ (1:ℤ) ≠ -1 ∧ (2:ℤ) ≠ 3 ∧
    (∃! p : ℤ × ℤ, 5 = p.1*2+p.2 ∧ 0 ≤ p.2 ∧ p.2 < |(2:ℤ)|) :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,integersQR 2 5 (by decide)⟩

open Polynomial in
theorem polynomials (F : Type*) [Field F] :
    IsPair (fun a : Nonzero F[X] => a.val.natDegree) ∧
    ¬Mult (fun a : Nonzero F[X] => a.val.natDegree) ∧
    IsPair (fun a : Nonzero F[X] => 2^a.val.natDegree) ∧
    Mult (fun a : Nonzero F[X] => 2^a.val.natDegree) := by
  have h : IsPair (fun a : Nonzero F[X] => a.val.natDegree) := by
    constructor
    · intro a b
      change a.val.natDegree ≤ (a.val*b.val).natDegree
      rw [natDegree_mul a.property b.property]
      omega
    intro a b
    refine ⟨b/a.val,b%a.val,(EuclideanDomain.div_add_mod' _ _).symm,?_⟩
    by_cases hr : b%a.val = 0
    · exact Or.inl hr
    exact Or.inr ⟨hr,natDegree_lt_natDegree hr (degree_mod_lt _ a.property)⟩
  refine ⟨h,?_,(compose _ (f := fun t => 2^t) (pow_right_strictMono₀ (by decide))).mp h,?_⟩
  · intro hm
    have hh := hm ⟨X,X_ne_zero⟩ ⟨X,X_ne_zero⟩
    change ((X:F[X])*X).natDegree = (X:F[X]).natDegree * (X:F[X]).natDegree at hh
    simp [natDegree_mul X_ne_zero X_ne_zero] at hh
  intro a b
  change 2^(a.val*b.val).natDegree = 2^a.val.natDegree*2^b.val.natDegree
  rw [natDegree_mul a.property b.property,pow_add]

theorem prescribe (hp : IsPair δ) (n : ℕ) :
    let e := fun a => δ a - δ ⟨1,one_ne_zero⟩ + n
    IsPair e ∧ ∀ a, e a = n ↔ IsUnit a.val := by
  let o : Nonzero R := ⟨1,one_ne_zero⟩
  have least (a : Nonzero R) : δ o ≤ δ a := by
    have h := hp.1 o a
    simpa [o] using h
  have iffUnit (a : Nonzero R) : δ a = δ o ↔ IsUnit a.val := by
    constructor
    · intro h
      obtain ⟨q,r,he,hr⟩ := hp.2 a 1
      rcases hr with hz|⟨hne,hl⟩
      · exact isUnit_of_dvd_one ⟨q,by rw [hz,add_zero,mul_comm] at he; exact he⟩
      rw [h] at hl
      exact (hl.not_ge (least _)).elim
    intro hu
    obtain ⟨b,hb⟩ := (hu.dvd : a.val ∣ (1:R))
    have hne : b ≠ 0 := by intro he; simp [he] at hb
    have h := hp.1 a ⟨b,hne⟩
    exact le_antisymm (h.trans_eq (congrArg δ (Subtype.ext hb.symm))) (least a)
  intro e
  constructor
  · apply (reindex (δ := δ) e ?_).mp hp
    intro a b
    have := least a
    have := least b
    change δ a ≤ δ b ↔ δ a - δ o + n ≤ δ b - δ o + n
    omega
  intro a
  rw [← iffUnit]
  change δ a - δ o + n = n ↔ δ a = δ o
  have := least a
  omega

end Changes

def sizes (d : Nonzero R → ℕ) (s : Nonzero R) : Set ℕ :=
  {k | ∃ x : Nonzero R, d ⟨x.val*s.val,mul_ne_zero x.property s.property⟩ = k}

def leastMultiple (d : Nonzero R → ℕ) (s : Nonzero R) := sInf (sizes d s)

theorem repair {d : Nonzero R → ℕ} (hd : HasDivision d) :
    (∀ s, IsLeast (sizes d s) (leastMultiple d s)) ∧ IsPair (leastMultiple d) := by
  have self (s : Nonzero R) : d s ∈ sizes d s := by
    refine ⟨⟨1,one_ne_zero⟩,?_⟩
    exact congrArg d (Subtype.ext (one_mul s.val))
  have hl (s : Nonzero R) : IsLeast (sizes d s) (leastMultiple d s) :=
    ⟨Nat.sInf_mem ⟨_,self s⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨hl,?_,?_⟩
  · intro a b
    obtain ⟨x,hx⟩ := (hl ⟨a.val*b.val,mul_ne_zero a.property b.property⟩).1
    apply (hl a).2
    refine ⟨⟨x.val*b.val,mul_ne_zero x.property b.property⟩,?_⟩
    refine Eq.trans (congrArg d (Subtype.ext ?_)) hx
    change x.val*b.val*a.val = x.val*(a.val*b.val)
    ring
  intro a b
  by_cases hab : a.val ∣ b
  · obtain ⟨q,hq⟩ := hab
    exact ⟨q,0,by rw [add_zero,mul_comm,hq],Or.inl rfl⟩
  obtain ⟨x,hx⟩ := (hl a).1
  obtain ⟨q,r,he,hr⟩ := hd ⟨x.val*a.val,mul_ne_zero x.property a.property⟩ b
  change b = q*(x.val*a.val)+r at he
  rw [← mul_assoc] at he
  refine ⟨q*x.val,r,he,?_⟩
  rcases hr with hz|⟨hne,lt⟩
  · apply (hab _).elim
    exact ⟨q*x.val,by rw [hz,add_zero,mul_comm] at he; exact he⟩
  exact Or.inr ⟨hne,lt_of_le_of_lt ((hl _).2 (self _)) (lt.trans_eq hx)⟩

def below (v : Nonzero R → ℝ) (t : ℝ) := Set.range v ∩ Set.Iio t

theorem discretise {v : Nonzero R → ℝ} (hv : RealPair v)
    (hf : ∀ t, (below v t).Finite) :
    IsPair (fun a => (below v (v a)).ncard) := by
  have inc {x y : ℝ} (h : x ≤ y) : below v x ⊆ below v y :=
    fun _ hz => ⟨hz.1,lt_of_lt_of_le hz.2 h⟩
  refine ⟨fun a b => Set.ncard_le_ncard (inc (hv.1 a b)) (hf _),?_⟩
  intro a b
  obtain ⟨q,r,h,hr⟩ := hv.2 a b
  refine ⟨q,r,h,?_⟩
  rcases hr with hz|⟨hne,hl⟩
  · exact Or.inl hz
  let c : Nonzero R := ⟨r,hne⟩
  refine Or.inr ⟨hne,Set.ncard_lt_ncard ⟨inc hl.le,?_⟩ (hf _)⟩
  intro hsub
  have hm : v c ∈ below v (v a) := ⟨⟨c,rfl⟩,hl⟩
  exact (lt_irrefl (v c)) (hsub hm).2


abbrev K := HahnSeries ℚ ℚ
open HahnSeries

def V : Subring K where
  carrier := {x | 0 ≤ x.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change 0 ≤ (x+y).order
    by_cases h : x+y = 0
    · simp [h]
    exact (le_min hx hy).trans (min_order_le_order_add h)
  neg_mem' := by
    intro x hx
    change 0 ≤ (-x).order
    rw [order_neg]
    exact hx
  mul_mem' := by
    intro x y hx hy
    change 0 ≤ (x*y).order
    by_cases h : x = 0
    · simp [h]
    by_cases g : y = 0
    · simp [g]
    rw [order_mul h g]
    exact add_nonneg hx hy

def val (x : V) : ℚ := x.val.order

theorem nz {x : V} (h : x ≠ 0) : x.val ≠ 0 := fun he => h (Subtype.ext he)

theorem val_mul {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    val (x*y) = val x + val y := order_mul (nz hx) (nz hy)

theorem exactDiv {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (h : val a ≤ val b) :
    ∃ c : V, b = c*a := by
  have he := div_mul_cancel₀ b.val (nz ha)
  have ho := order_mul (div_ne_zero (nz hb) (nz ha)) (nz ha)
  rw [he] at ho
  change a.val.order ≤ b.val.order at h
  exact ⟨⟨b.val/a.val,show 0 ≤ (b.val/a.val).order by linarith⟩,Subtype.ext he.symm⟩

def ν (a : Nonzero V) : ℝ := val a.val

theorem realDivision : RealPair ν := by
  constructor
  · intro a b
    change (val a.val : ℝ) ≤ val (a.val*b.val)
    rw [val_mul a.property b.property]
    exact_mod_cast le_add_of_nonneg_right (show 0 ≤ val b.val from b.val.property)
  intro a b
  by_cases hb : b = 0
  · exact ⟨0,0,by simp [hb],Or.inl rfl⟩
  rcases le_or_gt (val a.val) (val b) with h|h
  · obtain ⟨c,hc⟩ := exactDiv a.property hb h
    exact ⟨c,0,by rw [add_zero,hc],Or.inl rfl⟩
  exact ⟨0,b,by simp,Or.inr ⟨hb,Rat.cast_lt.mpr h⟩⟩

def pos : Ideal V where
  carrier := {x | x = 0 ∨ 0 < val x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl|hx) (rfl|hy)
    · exact Or.inl (zero_add _)
    · rw [zero_add]; exact Or.inr hy
    · rw [add_zero]; exact Or.inr hx
    by_cases h : x+y = 0
    · exact Or.inl h
    exact Or.inr ((lt_min hx hy).trans_le (min_order_le_order_add (nz h)))
  smul_mem' := by
    intro x y hy
    change x*y = 0 ∨ 0 < val (x*y)
    by_cases h : x*y = 0
    · exact Or.inl h
    have hx : x ≠ 0 := left_ne_zero_of_mul h
    have he : y ≠ 0 := right_ne_zero_of_mul h
    rw [val_mul hx he]
    exact Or.inr (add_pos_of_nonneg_of_pos x.property (hy.resolve_left he))

theorem maximal : pos.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  have vo : val 1 = 0 := order_one
  constructor
  · change ¬ ((1:V) = 0 ∨ 0 < val 1)
    simp [vo]
  intro J x _ hx hJ
  change ¬(x = 0 ∨ 0 < val x) at hx
  push Not at hx
  obtain ⟨c,hc⟩ := exactDiv hx.1 one_ne_zero (hx.2.trans_eq vo.symm)
  rw [hc]
  exact J.mul_mem_left c hJ

theorem mono (d : ℚ) (hd : 0 < d) : ∃ t : V, t ≠ 0 ∧ val t = d := by
  let t : K := single d 1
  have ht : t.order = d := order_single one_ne_zero
  have hm : t ∈ V := show 0 ≤ t.order by rw [ht]; exact hd.le
  refine ⟨⟨t,hm⟩,?_,ht⟩
  intro he
  exact single_ne_zero (one_ne_zero : (1:ℚ) ≠ 0) (congrArg Subtype.val he)

theorem nonzeroPos : pos ≠ ⊥ := by
  obtain ⟨t,ht,he⟩ := mono 1 zero_lt_one
  have hm : t ∈ pos := Or.inr (he.symm ▸ zero_lt_one)
  intro h
  rw [h] at hm
  exact ht hm

theorem notPrincipal : ¬pos.IsPrincipal := by
  rintro ⟨a,ha⟩
  change pos = Ideal.span {a} at ha
  have h : a ≠ 0 := by
    intro he
    rw [he,Ideal.span_singleton_eq_bot.mpr rfl] at ha
    exact nonzeroPos ha
  have hm : a ∈ pos := by rw [ha]; exact Ideal.mem_span_singleton_self _
  have hp : 0 < val a := (show a = 0 ∨ 0 < val a from hm).resolve_left h
  obtain ⟨t,ht,he⟩ := mono (val a/2) (by linarith)
  have htm : t ∈ pos := Or.inr (show 0 < val t by rw [he]; linarith)
  rw [ha] at htm
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp htm
  have hn : b ≠ 0 := by intro h0; rw [hb,h0,mul_zero] at ht; contradiction
  rw [hb,val_mul h hn] at he
  have hb0 : 0 ≤ val b := b.property
  linarith

theorem counterexample :
    IsDomain V ∧ RealPair ν ∧ pos.IsMaximal ∧ ¬pos.IsPrincipal ∧ ¬IsEuclideanDomain V := by
  refine ⟨inferInstance,realDivision,maximal,notPrincipal,?_⟩
  intro h
  obtain ⟨a,ha,_⟩ := (generator V).2 h pos
  exact notPrincipal ⟨a,ha⟩

theorem rounding :
    (∃ a b : Nonzero V, ν a = 1/4 ∧ ν b = 1/2 ∧ ν a < ν b ∧
      ⌈ν a⌉₊ = 1 ∧ ⌈ν b⌉₊ = 1) ∧
    IsNorm (fun a => ⌈ν a⌉₊) ∧ ¬ HasDivision (fun a => ⌈ν a⌉₊) := by
  have h : IsNorm (fun a => ⌈ν a⌉₊) := fun a b => Nat.ceil_mono (realDivision.1 a b)
  refine ⟨?_,h,fun hd => counterexample.2.2.2.2 ⟨_,h,hd⟩⟩
  obtain ⟨a,ha,ea⟩ := mono (1/4) (by norm_num)
  obtain ⟨b,hb,eb⟩ := mono (1/2) (by norm_num)
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_⟩
  norm_num [ν,ea,eb]

theorem realExercise (δ : Nonzero R → ℕ) :
    (IsPair δ → RealPair (fun a => (δ a : ℝ))) ∧
    (RealPair ν ∧ ¬IsEuclideanDomain V) ∧
    (IsNorm (fun a => ⌈ν a⌉₊) ∧ ¬ HasDivision (fun a => ⌈ν a⌉₊)) ∧
    (∀ v : Nonzero R → ℝ, RealPair v → (∀ t, (below v t).Finite) →
      IsPair (fun a => (below v (v a)).ncard)) :=
  ⟨toReal,⟨realDivision,counterexample.2.2.2.2⟩,rounding.2,fun _ hv hf => discretise hv hf⟩

end
end Arche.NormChanges
