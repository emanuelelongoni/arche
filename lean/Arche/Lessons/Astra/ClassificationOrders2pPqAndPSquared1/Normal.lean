import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal

open Subgroup

noncomputable section

variable {G H : Type*} [Group G] [Group H] {a b : G} {a' b' : H}
  {m n : ℕ} {t t' : ℤ}

def word (a b : G) (x : Fin m × Fin n) : G := a ^ x.1.val * b ^ x.2.val

lemma separate (hd : Disjoint (zpowers a) (zpowers b)) {i j k l : ℤ}
    (h : a^i * b^j = a^k * b^l) : a^i = a^k ∧ b^j = b^l := by
  have eq : (a^k)⁻¹ * a^i = b^l * (b^j)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,eq_mul_inv_iff_mul_eq,h]
  have hA : (a^k)⁻¹ * a^i ∈ zpowers a :=
    mul_mem (inv_mem (zpow_mem (mem_zpowers _) _)) (zpow_mem (mem_zpowers _) _)
  have hB : (a^k)⁻¹ * a^i ∈ zpowers b := by
    rw [eq]
    exact mul_mem (zpow_mem (mem_zpowers _) _) (inv_mem (zpow_mem (mem_zpowers _) _))
  have hk := disjoint_def.mp hd hA hB
  exact ⟨(inv_mul_eq_one.mp hk).symm,(mul_inv_eq_one.mp (eq.symm.trans hk)).symm⟩

theorem normal_form (hm : 0 < m) (hn : 0 < n) (hg : Nat.card G = m*n)
    (ha : orderOf a = m) (hb : orderOf b = n)
    (hd : Disjoint (zpowers a) (zpowers b)) :
    Function.Bijective (word (m := m) (n := n) a b) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hg]; positivity)
  have inj : Function.Injective (word (m := m) (n := n) a b) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change a ^ i.val * b ^ j.val = a ^ k.val * b ^ l.val at h
    simp only [← zpow_natCast] at h
    obtain ⟨e,f⟩ := separate hd h
    simp only [zpow_natCast] at e f
    exact Prod.ext (Fin.ext (pow_injOn_Iio_orderOf (ha.symm ▸ i.isLt) (ha.symm ▸ k.isLt) e))
      (Fin.ext (pow_injOn_Iio_orderOf (hb.symm ▸ j.isLt) (hb.symm ▸ l.isLt) f))
  exact inj.bijective_of_nat_card_le (by rw [hg,Nat.card_prod,Nat.card_fin,Nat.card_fin])

lemma move (ht : b * a * b⁻¹ = a ^ t) (k : ℤ) (j : ℕ) :
    b^j * a^k = a^(t^j * k) * b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step (z : ℤ) : b * a^z = a^(t*z) * b := by
      rw [zpow_mul,← ht,conj_zpow,inv_mul_cancel_right]
    rw [pow_succ' b,mul_assoc,ih,← mul_assoc,step,pow_succ' t,mul_assoc t,mul_assoc]

theorem multiply (ht : b * a * b⁻¹ = a ^ t) (i k : ℤ) (j l : ℕ) :
    (a^i*b^j)*(a^k*b^l) = a^(i+t^j*k)*b^(j+l) := by
  rw [← mul_assoc,mul_assoc (a^i),move ht,zpow_add,pow_add]
  simp only [mul_assoc]

theorem iso (hm : 0 < m) (hn : 0 < n) (hg : Nat.card G = m*n)
    (ha : orderOf a = m) (hb : orderOf b = n)
    (hd : Disjoint (zpowers a) (zpowers b)) (ht : b*a*b⁻¹ = a^t)
    (hg' : Nat.card H = m*n) (ha' : orderOf a' = m) (hb' : orderOf b' = n)
    (hd' : Disjoint (zpowers a') (zpowers b')) (ht' : b'*a'*b'⁻¹ = a'^t')
    (he : t' ≡ t [ZMOD (m : ℤ)]) :
    ∃ e : G ≃* H, ∀ i j : ℤ, e (a^i*b^j) = a'^i*b'^j := by
  let d := Equiv.ofBijective _ (normal_form hm hn hg ha hb hd)
  let d' := Equiv.ofBijective _ (normal_form hm hn hg' ha' hb' hd')
  let f := d.symm.trans d'
  have act (i j : ℤ) : f (a^i*b^j) = a'^i*b'^j := by
    obtain ⟨⟨k,l⟩,h⟩ := d.surjective (a^i*b^j)
    rw [← h]
    change d' (d.symm (d (k,l))) = _
    rw [d.symm_apply_apply]
    change a ^ k.val * b ^ l.val = _ at h
    change a' ^ k.val * b' ^ l.val = _
    simp only [← zpow_natCast] at h ⊢
    obtain ⟨x,y⟩ := separate hd h
    rw [zpow_eq_zpow_iff_modEq,ha.trans ha'.symm,← zpow_eq_zpow_iff_modEq] at x
    rw [zpow_eq_zpow_iff_modEq,hb.trans hb'.symm,← zpow_eq_zpow_iff_modEq] at y
    rw [x,y]
  have fm (x y : G) : f (x*y) = f x * f y := by
    obtain ⟨⟨i,j⟩,rfl⟩ := d.surjective x
    obtain ⟨⟨k,l⟩,rfl⟩ := d.surjective y
    have act' (v : ℤ) (w : ℕ) : f (a^v*b^w) = a'^v*b'^w := by
      simpa using act v (w : ℤ)
    change f ((a ^ i.val * b ^ j.val) * (a ^ k.val * b ^ l.val)) =
      f (a ^ i.val * b ^ j.val) * f (a ^ k.val * b ^ l.val)
    rw [← zpow_natCast a i.val,← zpow_natCast a k.val,multiply ht,act',act',act',multiply ht']
    apply congrArg (· * b' ^ (j.val + l.val))
    rw [zpow_eq_zpow_iff_modEq,ha']
    exact (((he.pow j.val).mul_right _).add_left _).symm
  exact ⟨{ f with map_mul' := fm },act⟩

theorem certificate (hm : 0 < m) (hn : 0 < n) (hg : Nat.card G = m*n)
    (ha : orderOf a = m) (hb : orderOf b = n)
    (hd : Disjoint (zpowers a) (zpowers b)) (ht : b*a*b⁻¹ = a^t) :
    (∀ g : G, ∃! x : Fin m × Fin n, a^x.1.val * b^x.2.val = g) ∧
    (∀ (i k : ℤ) (j l : ℕ), (a^i*b^j)*(a^k*b^l) = a^(i+t^j*k)*b^(j+l)) ∧
    (∀ (K : Type*) [Group K] (x y : K) (z : ℤ), Nat.card K = m*n →
      orderOf x = m → orderOf y = n → Disjoint (zpowers x) (zpowers y) →
      y*x*y⁻¹ = x^z → z ≡ t [ZMOD (m : ℤ)] →
      ∃ e : G ≃* K, ∀ i j : ℤ, e (a^i*b^j) = x^i*y^j) := by
  refine ⟨?_,multiply ht,fun _ _ _ _ _ => iso hm hn hg ha hb hd ht⟩
  intro g
  have bij := normal_form hm hn hg ha hb hd
  obtain ⟨x,hx⟩ := bij.2 g
  exact ⟨x,hx,fun y hy => bij.1 (hy.trans hx.symm)⟩


end
end Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal
