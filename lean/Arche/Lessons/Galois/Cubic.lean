import Mathlib
namespace Arche.Lessons.Galois.Cubic
noncomputable section
open Polynomial IntermediateField Module Equiv Equiv.Perm
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def delta (a : Fin 3 → L) := (a 0-a 1)*(a 0-a 2)*(a 1-a 2)

lemma exchange (a : Fin 3 → L) (i j : Fin 3) (h : i ≠ j) :
    delta (a ∘ swap i j) = -delta a := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [delta,swap_apply_def,Fin.ext_iff]; ring

lemma parity (a : Fin 3 → L) (π : Perm (Fin 3)) :
    delta (a ∘ π) = if sign π = 1 then delta a else -delta a := by
  induction π using swap_induction_on' with
  | one => simp
  | mul_swap π i j h ih =>
    rw [show a ∘ ⇑(π * swap i j) = (a ∘ π) ∘ swap i j from rfl,exchange _ _ _ h,ih,
      map_mul,sign_swap h]
    rcases Int.units_eq_one_or (sign π) with e|e <;> simp [e]

def action (f : K[X]) (e : Fin 3 ≃ f.rootSet L) [IsSplittingField K L f] :
    (L ≃ₐ[K] L) →* Perm (Fin 3) :=
  have : Fact (f.map (algebraMap K L)).Splits := ⟨IsSplittingField.splits L f⟩
  (permCongrHom e.symm).toMonoidHom.comp
    ((Gal.galActionHom f L).comp (Gal.restrict f L))

lemma acts (f : K[X]) (e : Fin 3 ≃ f.rootSet L) [IsSplittingField K L f]
    (σ : L ≃ₐ[K] L) (i : Fin 3) : (e (action f e σ i)).val = σ (e i) := by
  have : Fact (f.map (algebraMap K L)).Splits := ⟨IsSplittingField.splits L f⟩
  change (e (e.symm (Gal.galActionHom f L (Gal.restrict f L σ) (e i)))).val = _
  rw [apply_symm_apply, Gal.galActionHom_restrict]

lemma faithful (f : K[X]) (e : Fin 3 ≃ f.rootSet L) [IsSplittingField K L f] :
    Function.Injective (action f e) := by
  intro σ τ h
  have eq : σ.toAlgHom = τ.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L f)
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have H := (acts f e σ i).symm.trans (show (e (action f e σ i)).val = τ (e i) by rw [h]; exact acts f e τ i)
    rw [hi] at H
    exact H
  exact AlgEquiv.ext fun x => DFunLike.congr_fun eq x

lemma classification {G : Type*} [Group G] (ρ : G →* Perm (Fin 3))
    (inj : Function.Injective ρ) (hd : 3 ∣ Nat.card G) :
    (ρ.range ≤ alternatingGroup (Fin 3) → Nat.card G = 3 ∧ IsCyclic G) ∧
    (¬ ρ.range ≤ alternatingGroup (Fin 3) → Nonempty (G ≃* Perm (Fin 3))) := by
  have card := Nat.card_congr (MonoidHom.ofInjective inj).toEquiv
  have prod := ρ.range.index_mul_card
  rw [← card,show Nat.card (Perm (Fin 3)) = 6 by simp [Nat.card_eq_fintype_card, Fintype.card_perm,Nat.factorial]] at prod
  have dv : Nat.card G ∣ 6 := ⟨ρ.range.index,by rw [mul_comm,prod]⟩
  have cases : Nat.card G = 3 ∨ Nat.card G = 6 := by
    have := Nat.le_of_dvd (by decide : 0 < 6) dv
    have := Nat.pos_of_dvd_of_pos dv (by decide)
    omega
  constructor
  · intro sub
    have le := Subgroup.card_le_of_le sub
    rw [← card,nat_card_alternatingGroup] at le
    norm_num [Nat.factorial] at le
    have three : Nat.card G = 3 := by omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact ⟨three,isCyclic_of_prime_card three⟩
  · intro h
    rcases cases with eq|eq <;> rw [eq] at prod
    · exact (h (eq_alternatingGroup_of_index_eq_two (by omega)).le).elim
    · exact ⟨MulEquiv.ofBijective ρ ⟨inj,MonoidHom.range_eq_top.mp
        (Subgroup.index_eq_one.mp (by omega))⟩⟩

/-- fld.galois.cubic.proof, steps 1 and 2, with the three roots numbered by e. -/
theorem criterion (f : K[X]) [IsSplittingField K L f] (irr : Irreducible f)
    (sep : f.Separable) (deg : f.natDegree = 3) (mon : f.Monic) (two : (2:K) ≠ 0)
    (e : Fin 3 ≃ f.rootSet L) :
    ∃ D : K, algebraMap K L D = delta (fun i => (e i).val)^2 ∧
      (IsSquare D → Nat.card (L ≃ₐ[K] L) = 3 ∧ IsCyclic (L ≃ₐ[K] L)) ∧
      (¬ IsSquare D → Nonempty ((L ≃ₐ[K] L) ≃* Perm (Fin 3))) := by
  classical
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field sep
  let a := fun i => (e i).val
  let ρ := action f e
  have signRule (σ : L ≃ₐ[K] L) :
      σ (delta a) = if sign (ρ σ) = 1 then delta a else -delta a := by
    rw [← parity]
    simp [delta,ρ,a,acts]
  have fixed : delta a ^ 2 ∈ Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [map_pow,signRule]; split <;> ring
  obtain ⟨D,hD⟩ := fixed
  have hm := minpoly.eq_of_irreducible_of_monic irr (mem_rootSet.mp (e 0).property).2 mon
  have dvd : 3 ∣ Nat.card (L ≃ₐ[K] L) := by
    rw [IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank K K⟮a 0⟯ L,
      adjoin.finrank (IsIntegral.of_finite K (a 0))]
    change 3 ∣ (minpoly K (e 0).val).natDegree * _
    rw [← hm,deg]; exact dvd_mul_right _ _
  have cls := classification ρ (faithful f e) dvd
  have ia : Function.Injective a := Subtype.val_injective.comp e.injective
  have nz : delta a ≠ 0 := by
    unfold delta
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ia.ne (by decide)))
      (sub_ne_zero.mpr (ia.ne (by decide)))) (sub_ne_zero.mpr (ia.ne (by decide)))
  have diff : -delta a ≠ delta a := by
    have t : (2:L) ≠ 0 := by simpa only [map_ofNat] using ((_root_.map_ne_zero (algebraMap K L)).mpr two)
    intro h
    exact mul_ne_zero t nz (by linear_combination -h)
  have iff : ρ.range ≤ alternatingGroup (Fin 3) ↔ IsSquare D := by
    rw [show (ρ.range ≤ alternatingGroup (Fin 3)) ↔ delta a ∈ Set.range (algebraMap K L) by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      constructor
      · intro sub σ
        rw [signRule,ite_eq_left (mem_alternatingGroup.mp (sub ⟨σ,rfl⟩))]
      · rintro h _ ⟨σ,rfl⟩
        apply mem_alternatingGroup.mpr
        by_contra hn
        exact diff ((ite_eq_right hn).symm.trans ((signRule σ).symm.trans (h σ)))]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,(algebraMap K L).injective (by rw [hD,map_mul,hy,pow_two])⟩
    · rintro ⟨y,hy⟩
      rw [hy,map_mul,← pow_two] at hD
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with h|h
      · exact ⟨y,h⟩
      · exact ⟨-y,by rw [map_neg,h,neg_neg]⟩
  exact ⟨D,hD,cls.1 ∘ iff.mpr,cls.2 ∘ iff.not.mpr⟩

section Formula
variable {R : Type*} [CommRing R]

def disc (x y z : R) := ((x-y)*(x-z)*(y-z))^2

lemma productIdentity (x y z p q : R) (s : x+y+z=0)
    (t : x*y+x*z+y*z=p) (u : x*y*z = -q) :
    q*(disc x y z + 4*p^3+27*q^2) = 0 := by
  let d := fun a => 3*a^2+p
  have der (a b c : R) (hs : a+b+c=0) (ht : a*b+a*c+b*c=p) :
      d a = (a-b)*(a-c) := by
    unfold d
    linear_combination 2*a*hs - ht
  have prod : d x*d y*d z = -disc x y z := by
    rw [der x y z s t,der y x z (by linear_combination s) (by linear_combination t),
      der z x y (by linear_combination s) (by linear_combination t)]
    unfold disc; ring
  have rel (a b c : R) (hs : a+b+c=0) (ht : a*b+a*c+b*c=p) (hu : a*b*c= -q) :
      a*d a = -(2*p*a+3*q) := by
    have root : a^3 = -p*a-q := by linear_combination a^2*hs - a*ht + hu
    unfold d
    linear_combination 3*root
  have lhs : q*disc x y z = (x*d x)*(y*d y)*(z*d z) := by
    rw [show (x*d x)*(y*d y)*(z*d z) = x*y*z*(d x*d y*d z) by ring,prod,u]; ring
  rw [rel x y z s t u,rel y x z (by linear_combination s) (by linear_combination t)
    (by linear_combination u),rel z x y (by linear_combination s) (by linear_combination t)
    (by linear_combination u)] at lhs
  linear_combination lhs - 8*p^3*u - 12*p^2*q*t - 18*p*q^2*s

lemma universal (x y : R) :
    disc x y (-x-y) = -4*(x*y+x*(-x-y)+y*(-x-y))^3-27*(-(x*y*(-x-y)))^2 := by
  let A := MvPolynomial Bool ℤ
  let a : A := MvPolynomial.X true
  let b : A := MvPolynomial.X false
  let c := -a-b
  let Q := -(a*b*c)
  have nz : Q ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval fun _ : Bool => (1:ℤ)) h
    norm_num [Q,c,a,b] at e
  have prod := productIdentity a b c (a*b+a*c+b*c) Q (by unfold c; ring) rfl (by simp [Q])
  have eq := (mul_eq_zero.mp prod).resolve_left nz
  have spec := congrArg (MvPolynomial.aeval (fun i : Bool => if i then x else y)) eq
  simp [disc,Q,c,a,b] at spec
  unfold disc
  linear_combination spec
end Formula

/-- fld.galois.cubic.proof, step 3. Vieta from the three distinct root equations. -/
theorem formula (x y z p q : L) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : x^3+p*x+q=0) (hy : y^3+p*y+q=0) (hz : z^3+p*z+q=0) :
    disc x y z = -4*p^3-27*q^2 := by
  have hxy : x^2+x*y+y^2+p = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
    linear_combination hx - hy
  have hxz : x^2+x*z+z^2+p = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xz)
    linear_combination hx - hz
  have s : x+y+z=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr yz)
    linear_combination hxy - hxz
  have t : x*y+x*z+y*z=p := by linear_combination (x+y)*s - hxy
  have u : x*y*z= -q := by linear_combination hx - x^2*s + x*t
  rw [← t,show q = -(x*y*z) by linear_combination u,show z = -x-y by linear_combination s]
  exact universal x y
