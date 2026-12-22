import Mathlib

namespace Arche.LocalCriteria

variable {R : Type*} [CommRing R]

def Local (A : Type*) [CommRing A] := ∃! M : Ideal A, M.IsMaximal
def Captures (M : Ideal R) := ∀ x : R, x ∈ M ↔ ¬IsUnit x
def Together (A : Type*) [CommRing A] := ∃ M : Ideal A, Captures M
def Closed (A : Type*) [CommRing A] := ∀ x y : A, ¬IsUnit x → ¬IsUnit y → ¬IsUnit (x+y)
def Choice (A : Type*) [CommRing A] := ∀ x : A, IsUnit x ∨ IsUnit (1-x)

theorem excludes {I : Ideal R} (h : I ≠ ⊤) {x : R} (hx : x ∈ I) : ¬IsUnit x :=
  fun hu => h (Ideal.eq_top_of_isUnit_mem _ hx hu)

theorem localMembers (h : Local R) : ∃ M : Ideal R, M.IsMaximal ∧ Captures M := by
  obtain ⟨M, hM, uniq⟩ := h
  refine ⟨M,hM,fun x => ⟨excludes hM.ne_top, fun hx => ?_⟩⟩
  have proper : Ideal.span {x} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hx
  obtain ⟨J,hJ,hsub⟩ := Ideal.exists_le_maximal _ proper
  rw [← uniq J hJ]
  exact hsub (Ideal.subset_span (by simp))

theorem fromMembers {M : Ideal R} (h : Captures M) :
    M.IsMaximal ∧ ∀ J : Ideal R, J.IsMaximal → J = M := by
  have proper : M ≠ ⊤ := fun e => (h 1).mp (by rw [e]; trivial) isUnit_one
  have le (J : Ideal R) (hj : J ≠ ⊤) : J ≤ M :=
    fun x hx => (h x).mpr (excludes hj hx)
  refine ⟨Ideal.isMaximal_def.mpr ⟨proper, ?_⟩, fun J hj => hj.eq_of_le proper (le J hj.ne_top)⟩
  intro J hJ
  exact by_contra fun hn => hJ.not_ge (le J hn)

theorem two : Local R ↔ Together R := by
  constructor
  · intro h
    obtain ⟨M,_,hm⟩ := localMembers h
    exact ⟨M,hm⟩
  · rintro ⟨M,hm⟩
    exact ⟨M,fromMembers hm⟩

theorem add (h : Together R) : Closed R := by
  obtain ⟨M,hM⟩ := h
  exact fun x y hx hy => (hM _).mp (M.add_mem ((hM x).mpr hx) ((hM y).mpr hy))

theorem choose (h : Closed R) : Choice R := by
  intro x
  by_cases hx : IsUnit x
  · exact Or.inl hx
  right
  exact by_contra fun hn => h x (1-x) hx hn (by rw [add_sub_cancel]; exact isUnit_one)

theorem back [Nontrivial R] (h : Choice R) : Together R := by
  have hzero : (⊥ : Ideal R) ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr one_ne_zero
  obtain ⟨M,hM,_⟩ := Ideal.exists_le_maximal _ hzero
  refine ⟨M,fun x => ⟨excludes hM.ne_top, fun hx => ?_⟩⟩
  by_contra hn
  have h1 := (Ideal.isMaximal_iff.mp hM).2 (Ideal.span {x} ⊔ M) x le_sup_right hn
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
  obtain ⟨r,m,hm,e⟩ := Ideal.mem_span_singleton_sup.mp h1
  have bad : ¬IsUnit (r*x) := fun hu => hx (IsUnit.mul_iff.mp hu).2
  have inM : 1-r*x ∈ M := by rw [← e,add_sub_cancel_left]; exact hm
  exact excludes hM.ne_top inM ((h _).resolve_left bad)

theorem four [Nontrivial R] :
    (Local R ↔ Together R) ∧ (Together R ↔ Closed R) ∧ (Closed R ↔ Choice R) :=
  ⟨two,⟨add,fun h => back (choose h)⟩,⟨choose,fun h => add (back h)⟩⟩

theorem fieldCase (K : Type*) [Field K] : Local K ∧ Captures (⊥ : Ideal K) := by
  have h : Captures (⊥ : Ideal K) := fun x => by simp [isUnit_iff_ne_zero]
  exact ⟨two.mpr ⟨_,h⟩,h⟩

theorem primeCase {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    Local (ZMod (p^n)) ∧ Captures (Ideal.span {(p : ZMod (p^n))}) := by
  let : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have test (a : ℕ) : IsUnit (a : ZMod (p^n)) ↔ ¬p ∣ a := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hn, Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
  have h : Captures (Ideal.span {(p : ZMod (p^n))}) := by
    intro x
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r,rfl⟩ hu
      exact (test p).mp (IsUnit.mul_iff.mp hu).1 (dvd_refl p)
    · intro hx
      have hd : p ∣ x.val := by
        by_contra he
        have hu : IsUnit (x.val : ZMod (p^n)) := (test x.val).mpr he
        exact hx (by simpa using hu)
      simpa using (map_dvd (Nat.castRingHom (ZMod (p^n))) hd)
  exact ⟨two.mpr ⟨_,h⟩,h⟩

open Filter Topology
noncomputable section

abbrev G := Germ (𝓝 (0 : ℝ)) ℝ

def germs : Subring G where
  carrier := {u | ∃ f : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t) ∧ (f : G) = u}
  zero_mem' := ⟨0,Eventually.of_forall fun _ => continuousAt_const, rfl⟩
  one_mem' := ⟨1,Eventually.of_forall fun _ => continuousAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,(hf.and hg).mono fun _ h => h.1.add h.2,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,hf.mono fun _ h => h.neg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,(hf.and hg).mono fun _ h => h.1.mul h.2,rfl⟩

theorem germUnit (x : germs) (f : ℝ → ℝ) (hf : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t)
    (e : (f : G) = x.val) : IsUnit x ↔ f 0 ≠ 0 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨g,_,eg⟩ := y.property
    have eq : ((f*g : ℝ → ℝ) : G) = ((1 : ℝ → ℝ) : G) := by
      rw [Germ.coe_mul,e,eg,Germ.coe_one]
      exact congrArg Subtype.val hy
    have at0 : f 0 * g 0 = 1 := (Germ.coe_eq.mp eq).self_of_nhds
    exact fun h => by simp [h] at at0
  intro hn
  have ne := hf.self_of_nhds.eventually_ne hn
  let y : germs := ⟨(f⁻¹ : G), f⁻¹, (hf.and ne).mono fun _ h => h.1.inv₀ h.2, rfl⟩
  refine ⟨y,Subtype.ext ?_⟩
  change x.val * (↑(f⁻¹) : G) = 1
  rw [← e,← Germ.coe_mul, ← Germ.coe_one]
  exact Germ.coe_eq.mpr (ne.mono fun _ h => mul_inv_cancel₀ h)

theorem germsLocal : Local germs := by
  have cl : Closed germs := by
    intro x y hx hy
    obtain ⟨f,hf,e⟩ := x.property
    obtain ⟨g,hg,d⟩ := y.property
    have fx := not_not.mp (mt (germUnit x f hf e).mpr hx)
    have gy := not_not.mp (mt (germUnit y g hg d).mpr hy)
    have eq : (↑(f+g) : G) = (x+y).val := by rw [Germ.coe_add,e,d]; rfl
    rw [germUnit _ _ ((hf.and hg).mono fun _ h => h.1.add h.2) eq]
    simp [fx,gy]
  exact two.mpr (back (choose cl))

open PowerSeries Finset in
theorem recurrence (f : PowerSeries R) : IsUnit f ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun h => h.map constantCoeff, ?_⟩
  rintro ⟨u,hu⟩
  let b := invOfUnit f u
  refine isUnit_iff_exists_inv.mpr ⟨b, ?_⟩
  ext n
  by_cases hn : n = 0
  · subst n
    simp [b, ← hu]
  let term (p : ℕ × ℕ) := coeff p.1 f * coeff p.2 b
  let lower := (antidiagonal n).erase (0, n)
  have tail : (∑ p ∈ antidiagonal n, if p.2 < n then term p else 0) =
      ∑ p ∈ lower, term p := by
    rw [← add_sum_erase _ _ (show (0, n) ∈ antidiagonal n by simp)]
    simp only [lt_self_iff_false, ite_false, zero_add]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hne, hm⟩ := mem_erase.mp hp
    have e := mem_antidiagonal.mp hm
    exact ite_eq_left (show p.2 < n by by_contra h; apply hne; ext <;> omega)
  have bn : coeff n b = -↑u⁻¹ * ∑ p ∈ lower, term p := by
    rw [← tail]
    exact (coeff_invOfUnit n f u).trans (ite_eq_right hn)
  have split : coeff n (f * b) = constantCoeff f * coeff n b + ∑ p ∈ lower, term p := by
    rw [coeff_mul, ← add_sum_erase _ _ (show (0, n) ∈ antidiagonal n by simp)]
    simp only [term, lower, coeff_zero_eq_constantCoeff_apply]
  rw [split, bn, ← hu, ← mul_assoc, mul_neg, Units.mul_inv, neg_one_mul, neg_add_cancel]
  simp [coeff_one, hn]

theorem series (h : Local R) : Local (PowerSeries R) := by
  have : Nontrivial R := by
    obtain ⟨M,hm,_⟩ := h
    exact ⟨⟨1,0,fun e => excludes hm.ne_top (show (1 : R) ∈ M by rw [e]; exact M.zero_mem) isUnit_one⟩⟩
  have cl : Closed (PowerSeries R) := by
    intro f g hf hg
    rw [recurrence] at hf hg ⊢
    rw [map_add]
    exact add (two.mp h) _ _ hf hg
  exact two.mpr (back (choose cl))

lemma oddNZ {b : ℤ} (hb : Odd b) : (b : ℚ) ≠ 0 := by
  obtain ⟨k,hk⟩ := hb; exact_mod_cast (show b ≠ 0 by omega)

def oddDen : Subring ℚ where
  carrier := {x | ∃ a b : ℤ, Odd b ∧ (a : ℚ) / b = x}
  zero_mem' := ⟨0,1,odd_one,by simp⟩
  one_mem' := ⟨1,1,odd_one,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,hb,rfl⟩
    exact ⟨-a,b,hb,by simp [neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    refine ⟨a*d+c*b,b*d,hb.mul hd,?_⟩
    push_cast
    rw [div_add_div _ _ (oddNZ hb) (oddNZ hd),mul_comm (c : ℚ) (b : ℚ)]
  mul_mem' := by
    rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    exact ⟨a*c,b*d,hb.mul hd,by push_cast; rw [div_mul_div_comm]⟩

theorem oddUnit (x : oddDen) {a b : ℤ} (hb : Odd b) (e : (a : ℚ) / b = x.val) :
    IsUnit x ↔ Odd a := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨c,d,hd,ey⟩ := y.property
    have eq : (a : ℚ) / b * (c / (d : ℚ)) = 1 := by
      rw [e,ey]
      exact congrArg Subtype.val hy
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero (oddNZ hb) (oddNZ hd)),one_mul] at eq
    have prod : a*c = b*d := by exact_mod_cast eq
    by_contra hn
    have ev := Int.even_mul.mpr (Or.inl (Int.not_odd_iff_even.mp hn) : Even a ∨ Even c)
    rw [prod] at ev
    exact Int.not_odd_iff_even.mpr ev (hb.mul hd)
  intro ha
  refine ⟨⟨(b : ℚ)/a,b,a,ha,rfl⟩,Subtype.ext ?_⟩
  change x.val * ((b : ℚ) / a) = 1
  rw [← e,div_mul_div_comm,mul_comm (a : ℚ),div_self (mul_ne_zero (oddNZ hb) (oddNZ ha))]

theorem oddLocal : Local oddDen ∧ ∃ M : Ideal oddDen, M.IsMaximal ∧
    ∀ x : oddDen, ∀ a b : ℤ, Odd b → (a : ℚ) / b = x.val → (x ∈ M ↔ Even a) := by
  have cl : Closed oddDen := by
    intro x y hx hy
    obtain ⟨a,b,hb,e⟩ := x.property
    obtain ⟨c,d,hd,f⟩ := y.property
    have ha := Int.not_odd_iff_even.mp (mt (oddUnit x hb e).mpr hx)
    have hc := Int.not_odd_iff_even.mp (mt (oddUnit y hd f).mpr hy)
    have eq : ((a*d+c*b : ℤ) : ℚ) / (↑(b*d) : ℚ) = (x+y).val := by
      change _ = x.val + y.val
      rw [← e,← f]
      push_cast
      rw [div_add_div _ _ (oddNZ hb) (oddNZ hd),mul_comm (c : ℚ) (b : ℚ)]
    rw [oddUnit _ (hb.mul hd) eq]
    exact Int.not_odd_iff_even.mpr ((ha.mul_right d).add (hc.mul_right b))
  have loc := two.mpr (back (choose cl))
  obtain ⟨M,hm,h⟩ := localMembers loc
  refine ⟨loc,M,hm,fun x a b hb e => ?_⟩
  rw [h x,oddUnit x hb e,Int.not_odd_iff_even]

end
end Arche.LocalCriteria

namespace Arche.LocalCriteria
open Filter Topology
theorem germCase : Local germs ∧ ∃ M : Ideal germs, M.IsMaximal ∧
    ∀ x : germs, ∀ f : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t) →
      (f : G) = x.val → (x ∈ M ↔ f 0 = 0) := by
  obtain ⟨M,hm,h⟩ := localMembers germsLocal
  refine ⟨germsLocal,M,hm,fun x f hf e => ?_⟩
  rw [h x, germUnit x f hf e,not_not]
end Arche.LocalCriteria

namespace Arche.LocalCriteria
theorem identified {R : Type*} [CommRing R] :
    (Local R ↔ Together R) ∧ (∀ M : Ideal R, Captures M →
      M.IsMaximal ∧ ∀ J : Ideal R, J.IsMaximal → J = M) :=
  ⟨two,fun _ h => fromMembers h⟩
end Arche.LocalCriteria

namespace Arche.LocalCriteria
variable {R : Type*} [CommRing R]

theorem seriesCase (h : Local R) (M : Ideal R) (hm : M.IsMaximal) :
    Local (PowerSeries R) ∧ ∃ J : Ideal (PowerSeries R), J.IsMaximal ∧
      ∀ f : PowerSeries R, f ∈ J ↔ PowerSeries.constantCoeff f ∈ M := by
  obtain ⟨K,_,hk⟩ := localMembers h
  have em : M = K := (fromMembers hk).2 M hm
  obtain ⟨J,hj,cj⟩ := localMembers (series h)
  refine ⟨series h,J,hj,fun f => ?_⟩
  rw [cj f,recurrence,em,hk _]

theorem oddCase :
    (∀ x : oddDen, ∀ a b : ℤ, Odd b → (a : ℚ) / b = x.val → (IsUnit x ↔ Odd a)) ∧
    Local oddDen ∧ ∃ M : Ideal oddDen, M.IsMaximal ∧
      ∀ x : oddDen, ∀ a b : ℤ, Odd b → (a : ℚ) / b = x.val → (x ∈ M ↔ Even a) :=
  ⟨fun x _ _ hb e => oddUnit x hb e,oddLocal⟩
end Arche.LocalCriteria
