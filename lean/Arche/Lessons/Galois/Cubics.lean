import Mathlib
namespace Arche.Lessons.Galois.Cubics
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

/-- Auxiliary discriminant criterion for fld.galois.eg-cubics, steps 1 and 2, with the three roots numbered by e. -/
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

-- Here the discriminant formula is a cited result. Check its specialization directly.
lemma universal (x y : R) :
    disc x y (-x-y) = -4*(x*y+x*(-x-y)+y*(-x-y))^3-27*(-(x*y*(-x-y)))^2 := by
  unfold disc
  ring
end Formula

/-- Auxiliary discriminant criterion for fld.galois.eg-cubics, step 3. Vieta from the three distinct root equations. -/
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
lemma eis (n : ℕ) (hn : 0 < n) : Irreducible (X^n-C 2 : ℚ[X]) := by
  let g : ℤ[X] := X^n-C 2
  have hm : g.Monic := monic_X_pow_sub_C _ hn.ne'
  have hd : g.degree = n := degree_X_pow_sub_C hn 2
  have hp := (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr Int.prime_two
  have hi : Irreducible g := by
    refine irreducible_of_eisenstein_criterion hp ?_ ?_ (by rw [hd]; exact_mod_cast hn) ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro i h
      rw [hd] at h
      have h' : i < n := by exact_mod_cast h
      by_cases e : i = 0 <;> simp [g,coeff_X_pow,e,h'.ne,hn.ne]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [g,coeff_sub,coeff_X_pow,coeff_C,hn.ne,hn.ne']
  rw [map_ofNat]
  simpa [g] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi


section Examples
variable {F : Type*} [Field F] [CharZero F]
def poly (p q : F) : F[X] := X^3+C p*X+C q

lemma degree3 (p q : F) : (poly p q).natDegree = 3 := by unfold poly; compute_degree!
lemma test (p q : F) (irr : Irreducible (poly p q)) :
    (IsSquare (-4*p^3-27*q^2) → Nat.card (poly p q).Gal = 3 ∧ IsCyclic (poly p q).Gal) ∧
    (¬ IsSquare (-4*p^3-27*q^2) → Nonempty ((poly p q).Gal ≃* Perm (Fin 3))) := by
  classical
  let f := poly p q
  let E := f.SplittingField
  let e : Fin 3 ≃ f.rootSet E := (Fintype.equivFinOfCardEq
    ((card_rootSet_eq_natDegree irr.separable (IsSplittingField.splits E f)).trans (degree3 p q))).symm
  obtain ⟨D,hD,h1,h2⟩ := criterion f irr irr.separable (degree3 p q)
    (by unfold f poly; monicity!) (by norm_num) e
  have root (i : Fin 3) : (e i).val^3+algebraMap F E p*(e i).val+algebraMap F E q=0 := by
    simpa [f,poly] using (mem_rootSet.mp (e i).property).2
  have inj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  have eq : D = -4*p^3-27*q^2 := by
    apply (algebraMap F E).injective
    rw [hD,map_sub,map_mul,map_mul,map_neg,map_pow,map_pow,map_ofNat,map_ofNat]
    exact formula _ _ _ _ _ (inj.ne (by decide : (0:Fin 3) ≠ 1))
      (inj.ne (by decide : (0:Fin 3) ≠ 2)) (inj.ne (by decide : (1:Fin 3) ≠ 2))
      (root 0) (root 1) (root 2)
  rw [eq] at h1 h2
  exact ⟨h1,h2⟩

lemma firstIrr : Irreducible (poly (-3:ℚ) 1) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degree3]; decide)
  intro x hx
  let g : ℤ[X] := X^3-C 3*X+1
  have h : aeval x g = 0 := by
    norm_num [IsRoot,poly] at hx
    simp only [g,map_add,map_sub,map_pow,map_mul,aeval_X,map_ofNat,map_one]
    linear_combination hx
  obtain ⟨z,rfl,hz⟩ := exists_integer_of_is_root_of_monic (p := g) (by unfold g; monicity!) h
  have d : z ∣ 1 := by simpa [g,coeff_add,coeff_sub,coeff_X_pow] using hz
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one d) with rfl|rfl <;> norm_num [poly,IsRoot] at hx

omit [CharZero F] in
/-- fld.galois.eg-cubics, the square discriminant and the explicit second root. -/
theorem firstExample :
    (Nat.card (poly (-3:ℚ) 1).Gal = 3 ∧ IsCyclic (poly (-3:ℚ) 1).Gal) ∧
    ∀ x : F, x^3-3*x+1=0 → (x^2-2)^3-3*(x^2-2)+1=0 := by
  refine ⟨(test _ _ firstIrr).1 ⟨9,by norm_num⟩,?_⟩
  intro x h
  linear_combination (x^3-3*x-1)*h

open Real in
/-- fld.galois.eg-cubics, the three trigonometric roots and the doubling rule. -/
theorem angles :
    (∀ t : ℝ, 2*cos (2*t) = (2*cos t)^2-2) ∧
    ∀ t ∈ ({2*π/9,4*π/9,8*π/9} : Set ℝ), (2*cos t)^3-3*(2*cos t)+1=0 := by
  have dbl (t : ℝ) : 2*cos (2*t) = (2*cos t)^2-2 := by rw [cos_two_mul]; ring
  have ha : (2*cos (2*π/9))^3-3*(2*cos (2*π/9))+1=0 := by
    have e := cos_three_mul (2*π/9)
    rw [show 3*(2*π/9) = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at e
    linear_combination -2*e
  have hb := firstExample.2 _ ha
  rw [← dbl,show 2*(2*π/9) = 4*π/9 by ring] at hb
  have hc := firstExample.2 _ hb
  rw [← dbl,show 2*(4*π/9) = 8*π/9 by ring] at hc
  refine ⟨dbl,?_⟩
  simp [ha,hb,hc]

lemma secondIrr : Irreducible (poly (0:ℚ) (-2)) := by
  have h : Irreducible (X^3-C 2 : ℚ[X]) := eis 3 (by decide)
  simpa [poly,sub_eq_add_neg] using h

/-- fld.galois.eg-cubics, the full group and the group after adjoining a square root of -3. -/
theorem secondExample (r : F) (hr : r^2 = -3) :
    Nonempty ((poly (0:ℚ) (-2)).Gal ≃* Perm (Fin 3)) ∧
    Nat.card (poly (0:ℚ⟮r⟯) (-2)).Gal = 3 ∧ IsCyclic (poly (0:ℚ⟮r⟯) (-2)).Gal := by
  refine ⟨(test _ _ secondIrr).2 ?_,?_⟩
  · rintro ⟨x,h⟩
    nlinarith [sq_nonneg x]
  let B := ℚ⟮r⟯
  have mon : Monic (X^2+C 3 : ℚ[X]) := by monicity!
  have ev : aeval r (X^2+C 3 : ℚ[X]) = 0 := by rw [map_add,map_pow,aeval_X,aeval_C,map_ofNat,hr]; ring
  have hi : IsIntegral ℚ r := ⟨_,mon,ev⟩
  have := adjoin.finiteDimensional hi
  have le : finrank ℚ B ≤ 2 := by
    rw [adjoin.finrank hi]
    exact (natDegree_le_natDegree (minpoly.min ℚ r mon ev)).trans (by compute_degree!)
  have irr : Irreducible (poly (0:B) (-2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degree3]; decide)
    intro x hx
    have e : aeval x (poly (0:ℚ) (-2)) = 0 := by
      norm_num [IsRoot,poly] at hx
      norm_num [poly]; exact hx
    have hm := minpoly.eq_of_irreducible_of_monic secondIrr e (by unfold poly; monicity!)
    have d := minpoly.natDegree_le (A := ℚ) x
    rw [← hm,degree3] at d
    exact (by decide : ¬(3:ℕ) ≤ 2) (d.trans le)
  apply (test _ _ irr).1
  let s : B := AdjoinSimple.gen ℚ r
  have hs : s^2 = -3 := by apply Subtype.ext; exact hr
  exact ⟨6*s,by linear_combination -36*hs⟩
end Examples


/-- fld.galois.eg-cubics, each root generates the cyclic splitting field. -/
theorem generates (E : Type*) [Field E] [CharZero E]
    [IsSplittingField ℚ E (poly (-3) 1)] (x : E) (hx : aeval x (poly (-3:ℚ) 1) = 0) :
    ℚ⟮x⟯ = ⊤ := by
  let f := poly (-3:ℚ) 1
  have := IsSplittingField.finiteDimensional E f
  have : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field firstIrr.separable
  have d : finrank ℚ E = 3 := by
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq,
      ← IsGalois.card_aut_eq_finrank]
    exact (firstExample (F := ℚ)).1.1
  apply eq_of_le_of_finrank_eq le_top
  rw [adjoin.finrank (IsIntegral.of_finite ℚ x),← minpoly.eq_of_irreducible_of_monic
    firstIrr hx (by unfold poly; monicity!),degree3,finrank_top',d]


open Real in
/-- fld.galois.eg-cubics, the three given real numbers exhaust the roots. -/
theorem allRoots (x : ℝ) : x^3-3*x+1 = 0 ↔
    x = 2*cos (2*π/9) ∨ x = 2*cos (4*π/9) ∨ x = 2*cos (8*π/9) := by
  let a := 2*cos (2*π/9)
  let b := 2*cos (4*π/9)
  let c := 2*cos (8*π/9)
  have ha : a^3-3*a+1=0 := angles.2 _ (by simp)
  have hb : b^3-3*b+1=0 := angles.2 _ (by simp)
  have hc : c^3-3*c+1=0 := angles.2 _ (by simp)
  have h : 0 < π := Real.pi_pos
  have ba : b < a := mul_lt_mul_of_pos_left
    (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num)
  have cb : c < b := mul_lt_mul_of_pos_left
    (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num)
  constructor
  · intro hx
    by_cases e : x = a
    · exact Or.inl e
    right
    by_cases d : x = b
    · exact Or.inl d
    right
    have sum (y : ℝ) (hy : y^3-3*y+1=0) (ya : y ≠ a) (yb : y ≠ b) : y+a+b=0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ya)
        (sub_ne_zero.mpr yb)) (sub_ne_zero.mpr ba.ne'))
      linear_combination (a-b)*hy - (y-b)*ha + (y-a)*hb
    exact add_right_cancel (add_right_cancel
      ((sum x hx e d).trans (sum c hc (cb.trans ba).ne cb.ne).symm))
  · rintro (rfl|rfl|rfl)
    · exact ha
    · exact hb
    · exact hc


open Real in
/-- fld.galois.eg-cubics. Both group calculations, including the quadratic base change. -/
theorem examples (F : Type*) [Field F] [CharZero F] (r : F) (hr : r^2 = -3) :
    (Nat.card (poly (-3:ℚ) 1).Gal = 3 ∧ IsCyclic (poly (-3:ℚ) 1).Gal) ∧
    (∀ x : ℝ, x^3-3*x+1 = 0 ↔
      x = 2*cos (2*π/9) ∨ x = 2*cos (4*π/9) ∨ x = 2*cos (8*π/9)) ∧
    Nonempty ((poly (0:ℚ) (-2)).Gal ≃* Perm (Fin 3)) ∧
    Nat.card (poly (0:ℚ⟮r⟯) (-2)).Gal = 3 ∧ IsCyclic (poly (0:ℚ⟮r⟯) (-2)).Gal :=
  ⟨(firstExample (F := ℚ)).1,allRoots,secondExample r hr⟩
