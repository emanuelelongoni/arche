import Arche.Lessons.Classification.SplitData

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral

open Subgroup DihedralGroup Arche.Lessons.Classification.SplitData
variable {G K : Type*} [Group G] [Group K] {n : ℕ}

def gen (x : G) : zpowers x := ⟨x,mem_zpowers x⟩

lemma generates (x : G) (y : zpowers x) : y ∈ zpowers (gen x) := by
  obtain ⟨i,h⟩ := mem_zpowers_iff.mp y.property
  exact mem_zpowers_iff.mpr ⟨i,Subtype.ext h⟩

lemma closure_gen (x : G) : closure {gen x} = ⊤ := by
  rw [← zpowers_eq_closure]
  exact top_unique fun y _ => generates x y

lemma transport {x : G} {y : K} (h : orderOf x = orderOf y) :
    ∃ f : zpowers x ≃* zpowers y, f (gen x) = gen y := by
  have eq : orderOf (gen x) = orderOf (gen y) := by
    rw [gen,gen,Subgroup.orderOf_mk,Subgroup.orderOf_mk,h]
  exact ⟨mulEquivOfOrderOfEq (generates x) (generates y) eq,
    mulEquivOfOrderOfEq_apply_gen _ _ _⟩

lemma duo [Finite G] {x y : G} (c : Nat.card G = 2) (nx : x ≠ 1) (ny : y ≠ 1) : x = y := by
  classical
  let := Fintype.ofFinite G
  have h : ({1,x} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair nx.symm,← Nat.card_eq_fintype_card,c]
  have : y ∈ ({1,x} : Finset G) := by rw [h];simp
  simpa [ny,eq_comm] using this

lemma outside (hn : 3 ≤ n) {ρ σ : G} (hr : orderOf ρ = n)
    (inv : σ * ρ * σ⁻¹ = ρ⁻¹) : σ ∉ zpowers ρ := by
  intro h
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp h
  rw [(Commute.refl ρ).zpow_left k |>.eq,mul_inv_cancel_right] at inv
  have h2 : ρ^2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr inv
  have := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one h2)
  omega

lemma parts (hn : 3 ≤ n) (card : Nat.card G = 2*n) {ρ σ : G} (hr : orderOf ρ = n)
    (hs : orderOf σ = 2) (out : σ ∉ zpowers ρ) :
    (zpowers ρ).Normal ∧ zpowers ρ ⊓ zpowers σ = ⊥ ∧
      ∀ g : G, ∃ a : zpowers ρ, ∃ b : zpowers σ, (a : G) * b = g := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have idx : (zpowers ρ).index = 2 := by
    rw [index_eq_card_div,Nat.card_zpowers,hr,card,Nat.mul_div_cancel _ (by omega)]
  have norm := normal_of_index_eq_two idx
  have ne : σ ≠ 1 := fun eq => out (eq.symm ▸ (one_mem _))
  refine ⟨norm,le_bot_iff.mp ?_,?_⟩
  · rintro g ⟨hg,hg'⟩
    rw [mem_bot]
    by_contra ng
    have e : (⟨g,hg'⟩ : zpowers σ) = gen σ :=
      duo (by rw [Nat.card_zpowers,hs]) (fun eq => ng (congrArg Subtype.val eq))
        (fun eq => ne (congrArg Subtype.val eq))
    exact out ((show g = σ from congrArg Subtype.val e) ▸ hg)
  · intro g
    by_cases hg : g ∈ zpowers ρ
    · exact ⟨⟨g,hg⟩,1,mul_one g⟩
    let q := QuotientGroup.mk' (zpowers ρ)
    have e : q g = q σ := duo idx
      (fun eq => hg ((QuotientGroup.eq_one_iff _).mp eq))
      (fun eq => out ((QuotientGroup.eq_one_iff _).mp eq))
    have mem : g * σ⁻¹ ∈ zpowers ρ := (QuotientGroup.eq_one_iff _).mp
      (show q (g * σ⁻¹) = 1 by rw [map_mul,map_inv,e,mul_inv_cancel])
    exact ⟨⟨_,mem⟩,gen σ,inv_mul_cancel_right g σ⟩

theorem recognise (hn : 3 ≤ n) (card : Nat.card G = 2*n) {ρ σ : G} (hr : orderOf ρ = n)
    (hs : orderOf σ = 2) (inv : σ * ρ * σ⁻¹ = ρ⁻¹) :
    σ ∉ zpowers ρ ∧ ∃ f : G ≃* DihedralGroup n, f ρ = r 1 ∧ f σ = sr 0 := by
  have out := outside hn hr inv
  have dr : orderOf (r 1 : DihedralGroup n) = n := orderOf_r_one
  have ds : orderOf (sr 0 : DihedralGroup n) = 2 := orderOf_sr _
  have di : (sr 0 : DihedralGroup n) * r 1 * (sr 0)⁻¹ = (r 1)⁻¹ := by simp
  obtain ⟨nr,dis,cover⟩ := parts hn card hr hs out
  obtain ⟨nr',dis',cover'⟩ := parts hn DihedralGroup.nat_card dr ds (outside hn dr di)
  obtain ⟨φ,hφ⟩ := transport (hr.trans dr.symm)
  obtain ⟨ψ,hψ⟩ := transport (hs.trans ds.symm)
  obtain ⟨_,make,check⟩ := forcedMultiplication _ _ _ _ dis dis' cover cover' φ ψ
  have eq : MulAut.conjNormal σ (gen ρ) = (gen ρ)⁻¹ := Subtype.ext inv
  have eq' : MulAut.conjNormal (sr 0 : DihedralGroup n) (gen (r 1)) = (gen (r 1))⁻¹ :=
    Subtype.ext di
  have ok := check {gen ρ} {gen σ} (closure_gen _) (closure_gen _) (by
    rintro x (rfl : x = _) y (rfl : y = _)
    rw [hψ,hφ]
    change φ (MulAut.conjNormal σ (gen ρ)) =
      MulAut.conjNormal (sr 0 : DihedralGroup n) (gen (r 1))
    rw [eq,map_inv,hφ,eq'])
  obtain ⟨f,hf⟩ := make ok
  exact ⟨out,f,by simpa [hφ] using! hf (gen ρ) 1,by simpa [hψ] using! hf 1 (gen σ)⟩

theorem two (hn : 3 ≤ n) (card : Nat.card G = 2*n) {α β : G}
    (ha : orderOf α = 2) (hb : orderOf β = 2) (hr : orderOf (α*β) = n) :
    Nonempty (G ≃* DihedralGroup n) := by
  have aa : α * α = 1 := by rw [← sq,← ha,pow_orderOf_eq_one]
  have bb : β * β = 1 := by rw [← sq,← hb,pow_orderOf_eq_one]
  have inv : α * (α*β) * α⁻¹ = (α*β)⁻¹ := by
    rw [← mul_assoc,aa,one_mul,mul_inv_rev,← mul_eq_one_iff_eq_inv.mp bb]
  obtain ⟨f,_⟩ := (recognise hn card hr ha inv).2
  exact ⟨f⟩

private lemma ord {x : G} {k : ℕ} (pos : 0 < k) (h : x^k = 1)
    (lo : ∀ i : Fin k, 0 < i.val → x^i.val ≠ 1) : orderOf x = k :=
  (orderOf_eq_iff pos).mpr ⟨h,fun i hi => lo ⟨i,hi⟩⟩

abbrev Q := QuaternionGroup 3
def x : Q := .a 2
def y : Q := .xa 0
def c := x*y^2

/-- The dicyclic group with its order-three and order-four generators. -/
lemma without_flip_order :
    Nat.card Q = 12 ∧ orderOf x = 3 ∧ orderOf y = 4 ∧ y*x*y⁻¹ = x^2 ∧
    (∀ q : Q, ∃ i : Fin 3, ∃ j : Fin 4, x^i.val * y^j.val = q) ∧
    orderOf c = 6 ∧ y*c*y⁻¹ = c⁻¹ ∧ ¬ Nonempty (Q ≃* DihedralGroup 6) := by
  refine ⟨?_,ord (by decide) (by decide) (by decide),QuaternionGroup.orderOf_xa _,
    by decide,by decide +kernel,ord (by decide) (by decide) (by decide),by decide,?_⟩
  · rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
  · rintro ⟨f⟩
    have h : ∀ z : DihedralGroup 6, z^6 = 1 := by decide +kernel
    exact (by decide : y^6 ≠ 1) (f.injective (by rw [map_pow,h,map_one]))

abbrev C (k : ℕ) := Multiplicative (ZMod k)
abbrev B := C 6 × C 2
def a : B := (.ofAdd 1,1)
def b : B := (.ofAdd 3,1)
def s : B := (1,.ofAdd 1)

lemma without_inversion_or_rotation_order :
    Nat.card B = 12 ∧ orderOf s = 2 ∧
    (orderOf a = 6 ∧ s*a*s⁻¹ = a ∧ s*a*s⁻¹ ≠ a⁻¹) ∧
    (orderOf b = 2 ∧ s*b*s⁻¹ = b⁻¹) ∧ ¬ Nonempty (B ≃* DihedralGroup 6) := by
  refine ⟨?_,ord (by decide) (by decide) (by decide),
    ⟨ord (by decide) (by decide) (by decide),by decide,by decide⟩,
    ⟨ord (by decide) (by decide) (by decide),by decide⟩,?_⟩
  · rw [Nat.card_prod]
    exact congrArg₂ (· * ·) (Nat.card_zmod 6) (Nat.card_zmod 2)
  · rintro ⟨f⟩
    exact (by decide : (r 1 : DihedralGroup 6)*sr 0 ≠ sr 0*r 1)
      (f.symm.injective (by rw [map_mul,map_mul,mul_comm]))

lemma without_card :
    let ρ := (r 1 : DihedralGroup 6)^2
    let σ := (sr 0 : DihedralGroup 6)
    Nat.card (DihedralGroup 6) = 12 ∧ orderOf ρ = 3 ∧ orderOf σ = 2 ∧
    σ*ρ*σ⁻¹ = ρ⁻¹ ∧ ¬ Nonempty (DihedralGroup 6 ≃* DihedralGroup 3) := by
  dsimp only
  refine ⟨nat_card,ord (by decide) (by decide) (by decide),orderOf_sr _,by decide,?_⟩
  rintro ⟨f⟩
  have h := Nat.card_congr f.toEquiv
  rw [nat_card,nat_card] at h
  contradiction

lemma without_lower_bound :
    let z : C 4 := .ofAdd 1
    let u := z^2
    Nat.card (C 4) = 4 ∧ orderOf z = 4 ∧ orderOf u = 2 ∧ u*u*u⁻¹ = u⁻¹ ∧
    u ∈ zpowers u ∧ ¬ Nonempty (C 4 ≃* DihedralGroup 2) := by
  dsimp only
  refine ⟨Nat.card_zmod 4,ord (by decide) (by decide) (by decide),
    ord (by decide) (by decide) (by decide),by decide,mem_zpowers _,?_⟩
  rintro ⟨f⟩
  have h : ∀ z : DihedralGroup 2, z^2 = 1 := by decide +kernel
  exact (by decide : (Multiplicative.ofAdd 1 : C 4)^2 ≠ 1)
    (f.injective (by rw [map_pow,h,map_one]))


theorem certificate (hn : 3 ≤ n) (card : Nat.card G = 2*n) :
    (∀ ρ σ : G, orderOf ρ = n → orderOf σ = 2 → σ * ρ * σ⁻¹ = ρ⁻¹ →
      σ ∉ zpowers ρ ∧ ∃ f : G ≃* DihedralGroup n, f ρ = r 1 ∧ f σ = sr 0) ∧
    (∀ α β : G, orderOf α = 2 → orderOf β = 2 → orderOf (α*β) = n →
      Nonempty (G ≃* DihedralGroup n)) ∧
    (Nat.card Q = 12 ∧ orderOf x = 3 ∧ orderOf y = 4 ∧ y*x*y⁻¹ = x^2 ∧
      (∀ q : Q, ∃ i : Fin 3, ∃ j : Fin 4, x^i.val * y^j.val = q) ∧
      orderOf c = 6 ∧ y*c*y⁻¹ = c⁻¹ ∧ ¬ Nonempty (Q ≃* DihedralGroup 6)) ∧
    (Nat.card B = 12 ∧ orderOf s = 2 ∧
      (orderOf a = 6 ∧ s*a*s⁻¹ = a ∧ s*a*s⁻¹ ≠ a⁻¹) ∧
      (orderOf b = 2 ∧ s*b*s⁻¹ = b⁻¹) ∧ ¬ Nonempty (B ≃* DihedralGroup 6)) ∧
    (let ρ := (r 1 : DihedralGroup 6)^2
      let σ := (sr 0 : DihedralGroup 6)
      Nat.card (DihedralGroup 6) = 12 ∧ orderOf ρ = 3 ∧ orderOf σ = 2 ∧
      σ*ρ*σ⁻¹ = ρ⁻¹ ∧ ¬ Nonempty (DihedralGroup 6 ≃* DihedralGroup 3)) ∧
    (let z : C 4 := .ofAdd 1
      let u := z^2
      Nat.card (C 4) = 4 ∧ orderOf z = 4 ∧ orderOf u = 2 ∧ u*u*u⁻¹ = u⁻¹ ∧
      u ∈ zpowers u ∧ ¬ Nonempty (C 4 ≃* DihedralGroup 2)) :=
  ⟨fun _ _ => recognise hn card,fun _ _ => two hn card,without_flip_order,
    without_inversion_or_rotation_order,without_card,without_lower_bound⟩

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral
