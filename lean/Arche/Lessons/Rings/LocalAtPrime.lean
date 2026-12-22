import Mathlib

noncomputable section
namespace Arche.Rings.LocalAtPrime
variable {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) [hp : P.IsPrime]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

local notation "j" => algebraMap R F

omit [IsDomain R] hp in
theorem nz {d : R} (h : d ∉ P) : j d ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.mp (fun e => h (e ▸ P.zero_mem))

omit [IsDomain R] in
theorem outside : (1:R) ∉ P := (Ideal.ne_top_iff_one P).mp hp.ne_top

def fractions : Subring F where
  carrier := {x | ∃ a d : R, d ∉ P ∧ x = j a / j d}
  one_mem' := ⟨1,1,outside P,by simp⟩
  zero_mem' := ⟨0,1,outside P,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,d,hd,rfl⟩
    exact ⟨-a,d,hd,by rw [map_neg,neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨a,d,hd,rfl⟩ ⟨b,e,he,rfl⟩
    refine ⟨a*e+d*b,d*e,hp.mul_notMem hd he,?_⟩
    rw [div_add_div _ _ (nz P F hd) (nz P F he),map_add,map_mul,map_mul,map_mul]
  mul_mem' := by
    rintro _ _ ⟨a,d,hd,rfl⟩ ⟨b,e,he,rfl⟩
    exact ⟨a*b,d*e,hp.mul_notMem hd he,by rw [div_mul_div_comm,map_mul,map_mul]⟩

omit [IsDomain R] in
theorem same {a d b e : R} (hd : d ∉ P) (he : e ∉ P)
    (h : j a / j d = j b / j e) : a ∈ P ↔ b ∈ P := by
  have cross := (div_eq_div_iff (nz P F hd) (nz P F he)).mp h
  rw [← map_mul,← map_mul] at cross
  have eq := IsFractionRing.injective R F cross
  constructor
  · intro ha
    have mem := P.mul_mem_right e ha
    rw [eq] at mem
    exact (hp.mem_or_mem mem).resolve_right hd
  · intro hb
    have mem := P.mul_mem_right d hb
    rw [← eq] at mem
    exact (hp.mem_or_mem mem).resolve_right he

def numerators : Ideal (fractions P F) where
  carrier := {x | ∃ a d : R, a ∈ P ∧ d ∉ P ∧ (x:F) = j a / j d}
  zero_mem' := ⟨0,1,P.zero_mem,outside P,by simp⟩
  add_mem' := by
    rintro x y ⟨a,d,ha,hd,hx⟩ ⟨b,e,hb,he,hy⟩
    refine ⟨a*e+d*b,d*e,P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_left _ hb),
      hp.mul_notMem hd he,?_⟩
    change (x:F) + (y:F) = _
    rw [hx,hy,div_add_div _ _ (nz P F hd) (nz P F he),map_add,map_mul,map_mul,map_mul]
  smul_mem' := by
    rintro x y ⟨b,e,hb,he,hy⟩
    obtain ⟨a,d,hd,hx⟩ := x.property
    refine ⟨a*b,d*e,P.mul_mem_left _ hb,hp.mul_notMem hd he,?_⟩
    change (x:F) * (y:F) = _
    rw [hx,hy,div_mul_div_comm,map_mul,map_mul]

omit [IsDomain R] in
theorem test (x : fractions P F) (a d : R) (hd : d ∉ P) (h : (x:F) = j a / j d) :
    x ∈ numerators P F ↔ a ∈ P := by
  constructor
  · rintro ⟨b,e,hb,he,hy⟩
    exact (same P F hd he (h.symm.trans hy)).mpr hb
  · exact fun ha => ⟨a,d,ha,hd,h⟩

omit [IsDomain R] in
theorem invert (x : fractions P F) (hx : x ∉ numerators P F) : IsUnit x := by
  obtain ⟨a,d,hd,h⟩ := x.property
  have ha := mt (test P F x a d hd h).mpr hx
  let y : fractions P F := ⟨j d / j a, d,a,ha,rfl⟩
  apply IsUnit.of_mul_eq_one y
  apply Subtype.ext
  change (x:F) * (j d / j a) = 1
  rw [h, div_mul_div_comm,mul_comm (j d), div_self (mul_ne_zero (nz P F ha) (nz P F hd))]

omit [IsDomain R] in
theorem identify :
    ∃ e : Localization P.primeCompl ≃+* fractions P F,
      ∀ a : R, ∀ d : P.primeCompl, (e (Localization.mk a d) : F) = j a / j d := by
  have units : ∀ d : P.primeCompl, IsUnit (j d) :=
    fun d => isUnit_iff_ne_zero.mpr (nz P F d.property)
  let f : Localization P.primeCompl →+* F := IsLocalization.lift units
  have val (a : R) (d : P.primeCompl) : f (Localization.mk a d) = j a / j d := by
    rw [Localization.mk_eq_mk'_apply]
    apply (IsLocalization.lift_mk'_spec units _ _ _).mpr
    rw [mul_comm,div_mul_cancel₀ _ (nz P F d.property)]
  have reps (x : Localization P.primeCompl) : ∃ a : R, ∃ d : P.primeCompl,
      x = Localization.mk a d := Localization.induction_on x fun _ => ⟨_,_,rfl⟩
  let g := f.codRestrict (fractions P F) (by
    intro x
    obtain ⟨a,d,rfl⟩ := reps x
    exact ⟨a,d,d.property,val a d⟩)
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      obtain ⟨a,d,rfl⟩ := reps x
      obtain ⟨b,e,rfl⟩ := reps y
      have hh : f (Localization.mk a d) = f (Localization.mk b e) := congrArg Subtype.val he
      rw [val,val] at hh
      have cross := (div_eq_div_iff (nz P F d.property) (nz P F e.property)).mp hh
      rw [← map_mul,← map_mul] at cross
      have h := IsFractionRing.injective R F cross
      rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
      exact ⟨1,by simpa [mul_comm] using h⟩
    · intro y
      obtain ⟨a,d,hd,hy⟩ := y.property
      exact ⟨Localization.mk a ⟨d,hd⟩,Subtype.ext ((val a ⟨d,hd⟩).trans hy.symm)⟩
  exact ⟨RingEquiv.ofBijective g bij,val⟩

omit [IsDomain R] in
theorem localRing :
    (∃ e : Localization P.primeCompl ≃+* fractions P F,
      ∀ a : R, ∀ d : P.primeCompl, (e (Localization.mk a d) : F) = j a / j d) ∧
    (∀ x : F, x ∈ fractions P F ↔ ∃ a d : R, d ∉ P ∧ x = j a / j d) ∧
    (∀ x : fractions P F, ∀ a d : R, d ∉ P → (x:F) = j a / j d →
      (x ∈ numerators P F ↔ a ∈ P)) ∧
    (∀ x : fractions P F, x ∉ numerators P F → IsUnit x) ∧
    (∀ a d : R, a ∉ P → d ∉ P → j d / j a ∈ fractions P F ∧
      (j a / j d) * (j d / j a) = 1) ∧
    (numerators P F).IsMaximal ∧
    ∀ J : Ideal (fractions P F), J.IsMaximal → J = numerators P F := by
  have proper : numerators P F ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one _).mpr
    exact mt (test P F 1 1 1 (outside P) (by simp)).mp (outside P)
  have greatest (J : Ideal (fractions P F)) (h : J ≠ ⊤) : J ≤ numerators P F := by
    intro x hx
    by_contra hn
    exact h (Ideal.eq_top_of_isUnit_mem J hx (invert P F x hn))
  refine ⟨identify P F,fun _ => Iff.rfl,test P F,invert P F,?_,Ideal.isMaximal_def.mpr ⟨proper,?_⟩,
    fun J h => h.eq_of_le proper (greatest J h.ne_top)⟩
  · intro a d ha hd
    refine ⟨⟨d,a,ha,rfl⟩,?_⟩
    rw [div_mul_div_comm,mul_comm (j d), div_self (mul_ne_zero (nz P F ha) (nz P F hd))]
  exact fun J h => Classical.byContradiction fun hj => h.not_ge (greatest J hj)

end Arche.Rings.LocalAtPrime
