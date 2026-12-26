import Mathlib
namespace Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.CircleGroup
open Real
noncomputable section
abbrev T := AddCircle (1 : ℝ)

def E : ℝ →+ Additive Circle where
  toFun t := Additive.ofMul (Circle.exp (2 * π * t))
  map_zero' := by simp
  map_add' s t := by simp [mul_add,Circle.exp_add]


lemma onto : Function.Surjective E := by
  intro z
  obtain ⟨x,hx⟩ := Circle.exp_surjective z.toMul
  refine ⟨x / (2 * π),?_⟩
  change Additive.ofMul (Circle.exp (2 * π * (x / (2 * π)))) = z
  rw [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0),hx]
  rfl

lemma kernel : E.ker = AddSubgroup.zmultiples (1 : ℝ) := by
  ext t
  rw [AddMonoidHom.mem_ker,AddSubgroup.mem_zmultiples_iff]
  change Circle.exp (2 * π * t) = 1 ↔ _
  rw [Circle.exp_eq_one,mul_comm]
  simp only [zsmul_eq_mul,mul_one,mul_left_inj' (by positivity : 2 * π ≠ 0)]
  exact exists_congr fun _ => eq_comm

def e : T ≃+ Additive Circle :=
  (QuotientAddGroup.quotientAddEquivOfEq kernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective E onto)

lemma e_apply (t : ℝ) : (e (t : T)).toMul = Circle.exp (2 * π * t) := rfl

theorem exponential :
    Function.Surjective E ∧ E.ker = AddSubgroup.zmultiples (1 : ℝ) ∧
    ∃ f : T ≃+ Additive Circle, ∀ t : ℝ,
      ((f (t : T)).toMul : ℂ) = Complex.exp (2 * π * Complex.I * t) := by
  refine ⟨onto,kernel,e,fun t => ?_⟩
  rw [e_apply,Circle.coe_exp]
  push_cast
  congr 1
  ring


def frac (n : ℕ) : T := ((1 / (n:ℝ) : ℝ) : T)
def den (n : ℕ) := AddSubgroup.zmultiples (frac n)
def zeta (n : ℕ) : Circle := (e (frac n)).toMul
def mu (n : ℕ) : Subgroup Circle where
  carrier := {z | z^n = 1}
  one_mem' := one_pow _
  mul_mem' := by intro x y hx hy; rw [Set.mem_ofPred_eq,mul_pow,show x^n = 1 from hx,show y^n = 1 from hy,one_mul]
  inv_mem' := by intro x hx; rw [Set.mem_ofPred_eq, inv_pow,show x^n = 1 from hx,inv_one]

variable {n d : ℕ}
lemma card_den (hn : 0 < n) : Nat.card (den n) = n := by
  rw [den,Nat.card_zmultiples,frac,AddCircle.addOrderOf_period_div hn]

lemma fraction (n k : ℕ) : k • frac n = ((k / (n:ℝ) : ℝ) : T) := by
  simpa [frac] using (AddCircle.natCast_div_mul_eq_nsmul (1 : ℝ) n 1 k).symm

lemma killed (hn : 0 < n) (x : T) : n • x = 0 ↔ x ∈ den n := by
  constructor
  · intro hx
    obtain ⟨k,_,hk⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hx
    rw [mul_one] at hk
    rw [← hk,← fraction]
    exact (den n).nsmul_mem (AddSubgroup.mem_zmultiples _) _
  · rintro ⟨k,rfl⟩
    have h : n • frac n = 0 := by
      rw [fraction,div_self (by positivity : (n:ℝ) ≠ 0)]
      exact (AddCircle.coe_eq_zero_iff _).mpr ⟨1,one_smul _ _⟩
    rw [smul_comm,h,smul_zero]

lemma kill_mu (n : ℕ) (x : T) : (e x).toMul ∈ mu n ↔ n • x = 0 := by
  change (e x).toMul^n = 1 ↔ _
  rw [← e.injective.eq_iff,map_nsmul,map_zero]
  rfl

lemma image (hn : 0 < n) :
    (mu n : Set Circle) = (fun x => (e x).toMul) '' (den n : Set T) := by
  ext z
  obtain ⟨x,hx⟩ := e.surjective (Additive.ofMul z)
  constructor
  · intro hz
    exact ⟨x,(killed hn x).mp ((kill_mu n x).mp (by rw [hx]; exact hz)), by dsimp only; rw [hx]; rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact (kill_mu n y).mpr ((killed hn y).mpr hy)

lemma generated (hn : 0 < n) : mu n = Subgroup.zpowers (zeta n) := by
  ext z
  change z ∈ (mu n : Set Circle) ↔ _
  rw [image hn,Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x,⟨k,rfl⟩,rfl⟩
    exact ⟨k,by dsimp only; rw [map_zsmul]; rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k • frac n,⟨k,rfl⟩,by dsimp only; rw [map_zsmul]; rfl⟩

lemma zeta_order (hn : 0 < n) : orderOf (zeta n) = n := by
  rw [← addOrderOf_ofMul_eq_orderOf]
  exact (e.addOrderOf_eq (frac n)).trans (AddCircle.addOrderOf_period_div hn)

lemma size (hn : 0 < n) : Nat.card (mu n) = n := by
  rw [generated hn,Nat.card_zpowers,zeta_order hn]

lemma part (hd : 0 < d) (hn : 0 < n) : mu d ≤ mu n ↔ d ∣ n := by
  constructor
  · intro h
    have hz : zeta d ∈ mu d := by rw [generated hd]; exact Subgroup.mem_zpowers _
    simpa [zeta_order hd,size hn] using (mu n).orderOf_dvd_natCard (h hz)
  · rintro ⟨m,rfl⟩ z hz
    change z^(d*m) = 1
    rw [pow_mul,show z^d = 1 from hz,one_pow]


lemma order_pow (hn : 0 < n) (k : ℕ) :
    orderOf (zeta n ^ k) = n / Nat.gcd k n := by
  have h : zeta n ^ k = (e (k • frac n)).toMul := by rw [map_nsmul]; rfl
  rw [h,← addOrderOf_ofMul_eq_orderOf]
  change addOrderOf (e (k • frac n)) = _
  have hf : IsOfFinAddOrder (frac n) := by rw [← addOrderOf_pos_iff,frac,AddCircle.addOrderOf_period_div hn]; exact hn
  rw [e.addOrderOf_eq,hf.addOrderOf_nsmul,frac,AddCircle.addOrderOf_period_div hn,Nat.gcd_comm]

lemma formula (n k : ℕ) :
    (↑(zeta n ^ k) : ℂ) = Complex.exp (2 * π * Complex.I * k / n) := by
  have h : zeta n ^ k = (e (k • frac n)).toMul := by rw [map_nsmul]; rfl
  rw [h,fraction,e_apply,Circle.coe_exp]
  push_cast
  congr 1
  ring

lemma members (hn : 0 < n) (z : Circle) :
    z ∈ mu n ↔ ∃ k : ℕ, k < n ∧ zeta n ^ k = z := by
  classical
  have hf : IsOfFinOrder (zeta n) := by rw [← orderOf_pos_iff,zeta_order hn]; exact hn
  rw [generated hn,hf.mem_zpowers_iff_mem_range_orderOf,Finset.mem_image,zeta_order hn]
  simp only [Finset.mem_range]

lemma complex_roots (hn : 0 < n) (z : ℂ) :
    z^n = 1 ↔ ∃ k : ℕ, k < n ∧ z = Complex.exp (2 * π * Complex.I * k / n) := by
  constructor
  · intro hz
    let w : Circle := ⟨z,by change dist z 0 = 1; simpa [Metric.mem_sphere,dist_zero_right] using Complex.norm_eq_one_of_pow_eq_one hz hn.ne'⟩
    have hw : w ∈ mu n := by
      change w^n = 1
      apply Subtype.ext
      rw [Circle.coe_pow,Circle.coe_one]
      exact hz
    obtain ⟨k,hk,e⟩ := (members hn w).mp hw
    exact ⟨k,hk,by rw [← formula,e]⟩
  · rintro ⟨k,hk,rfl⟩
    have h : (zeta n ^ k)^n = 1 := (members hn _).mpr ⟨k,hk,rfl⟩
    rw [← formula,← Circle.coe_pow,h,Circle.coe_one]

lemma cyclic_mu (hn : 0 < n) : IsCyclic (mu n) := by
  rw [generated hn]; infer_instance

theorem roots (n : ℕ) (hn : 0 < n) :
    (↑(zeta n) : ℂ) = Complex.exp (2 * π * Complex.I / n) ∧
    (∀ z : ℂ, z^n = 1 ↔ ∃ k : ℕ, k < n ∧ z = Complex.exp (2 * π * Complex.I * k / n)) ∧
    (∀ z : Circle, z ∈ mu n ↔ ∃ k : ℕ, k < n ∧ zeta n ^ k = z) ∧
    Nat.card (mu n) = n ∧ IsCyclic (mu n) ∧ mu n = Subgroup.zpowers (zeta n) ∧
    (mu n : Set Circle) = (fun x => (e x).toMul) '' (den n : Set T) ∧
    (∀ k : ℕ, (↑(zeta n ^ k) : ℂ) = Complex.exp (2 * π * Complex.I * k / n) ∧
      orderOf (zeta n ^ k) = n / Nat.gcd k n) ∧
    (∀ d : ℕ, 0 < d → (mu d ≤ mu n ↔ d ∣ n)) ∧
    (∀ p : ℕ, p.Prime → ∀ a : ℕ, Nat.card (mu (p^a)) = p^a ∧ IsCyclic (mu (p^a)) ∧
      ∀ b : ℕ, a ≤ b → mu (p^a) ≤ mu (p^b)) := by
  exact ⟨by simpa using formula n 1, complex_roots hn,members hn,size hn,cyclic_mu hn,generated hn,
    image hn,fun k => ⟨formula n k,order_pow hn k⟩,fun _ hd => part hd hn,
    fun p hp a => ⟨size (pow_pos hp.pos _),cyclic_mu (pow_pos hp.pos _),
      fun b hab => (part (pow_pos hp.pos a) (pow_pos hp.pos b)).mpr (pow_dvd_pow p hab)⟩⟩

end
end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.CircleGroup
