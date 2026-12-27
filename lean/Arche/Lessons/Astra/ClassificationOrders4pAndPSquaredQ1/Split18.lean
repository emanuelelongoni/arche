import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Models

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Split18

open Models Models.Label Arche.Drills.Items.TwoRunsPSquaredQ

variable {P : Type*} [Group P]

def Fits (β : MulAut P) : Prop :=
  ∃ (i : Label) (e : P ≃* K i), ∀ v, e (β v) = act i (e v)

lemma trivialCase (size : Nat.card P = 9) (β : MulAut P) (h : ∀ v, β v = v) :
    Fits β := by
  rcases order_sq Nat.prime_three size with ⟨⟨e⟩⟩|⟨⟨e⟩⟩
  · exact ⟨cyclic,e,fun v => congrArg e (h v)⟩
  · exact ⟨abelian,e,fun v => congrArg e (h v)⟩

lemma inversionCase (size : Nat.card P = 9) (β : MulAut P) (h : ∀ v, β v = v⁻¹) :
    Fits β := by
  rcases order_sq Nat.prime_three size with ⟨⟨e⟩⟩|⟨⟨e⟩⟩
  · exact ⟨polygon,e,fun v => (congrArg e (h v)).trans (map_inv e v)⟩
  · exact ⟨inverted,e,fun v => (congrArg e (h v)).trans (map_inv e v)⟩

universe u

def Result (G : Type u) [Group G] : Prop :=
  (type_of% Models.certificate) ∧ (∃! i : Label, Nonempty (G ≃* M i)) ∧
  ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9 ∧
    ∀ x : G, orderOf x = 2 → ∃ β : MulAut N,
      (∀ y : N, (β y : G) = x * y * x⁻¹) ∧ (∀ y, β (β y) = y) ∧ Fits β

lemma classify
    (solve : ∀ {P : Type u} [CommGroup P], Nat.card P = 9 → ∀ β : MulAut P,
      (∀ v, β (β v) = v) → Fits β)
    {G : Type u} [Group G] (hG : Nat.card G = 18) : Result G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨N,cN⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := 2) (by rw [hG]; decide)
  have size : Nat.card N = 9 := cN
  have normal : N.Normal := Subgroup.normal_of_index_eq_two (by
    have := N.card_mul_index
    rw [size,hG] at this
    omega)
  let : CommGroup N := IsPGroup.commGroupOfCardEqPrimeSq cN
  let ψ := MulAut.conjNormal (H := N)
  have all (x : G) (hx : orderOf x = 2) : ∀ y, ψ x (ψ x y) = y := by
    intro y
    have eq : x * x = 1 := by rw [← sq,← hx,pow_orderOf_eq_one]
    change (ψ x * ψ x) y = y
    rw [← map_mul,eq,map_one]; rfl
  refine ⟨Models.certificate,?_,N,normal,size,fun x hx =>
    ⟨ψ x,fun _ => rfl,all x hx,solve size _ (all x hx)⟩⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 (G := G) (by rw [hG]; decide)
  let H := Subgroup.zpowers a
  have cH : Nat.card H = 2 := (Nat.card_zpowers _).trans ha
  have comp : N.IsComplement' H := Subgroup.isComplement'_of_coprime
    (by rw [size,cH,hG]) (by rw [size,cH]; decide)
  obtain ⟨f⟩ := equiv_C Nat.prime_two cH
  let φ := N.normalizerMonoidHom.comp
    (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top : H ≤ _))
  have g : orderOf ((f.symm b : H) : G) = 2 := by
    rw [Subgroup.orderOf_coe,f.symm.orderOf_eq]
    exact ZMod.addOrderOf_one _
  obtain ⟨i,e,h⟩ := solve size _ (all _ g)
  let t : (N ⋊[φ] H) ≃* M i := SemidirectProduct.congr e f (by
    intro x
    apply MulEquiv.ext
    intro y
    change e (φ x y) = action i (f x) (e y)
    rcases two (f x) with hx|hx
    · have : x = 1 := f.injective (hx.trans (map_one f).symm)
      rw [hx,this,map_one,map_one]; rfl
    · rw [hx,atB,show x = f.symm b by rw [← hx,f.symm_apply_apply]]
      exact h y)
  let iso : G ≃* M i := (SemidirectProduct.mulEquivSubgroup comp).symm.trans t
  exact ⟨i,⟨iso⟩,fun j ⟨e'⟩ => different j i (e'.symm.trans iso)⟩

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Split18
