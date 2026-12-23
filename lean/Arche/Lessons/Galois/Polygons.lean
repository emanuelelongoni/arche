import Mathlib

namespace Arche.Lessons.Galois.Polygons

open IntermediateField Module Polynomial
open scoped ComplexConjugate

-- In a finite ambient field E the equality [E:F] = 2[E:G] says [G:F] = 2.
inductive Tower (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] :
    IntermediateField ℚ E → Prop
  | last : Tower E ⊤
  | step {F G : IntermediateField ℚ E} (le : F ≤ G)
      (degree : finrank F E = 2 * finrank G E) (tail : Tower E G) : Tower E F

-- The real embedding of the final field restricts to every preceding field.
def InRealTower (x : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : FiniteDimensional ℚ E)
    (j : E →ₐ[ℚ] ℂ), (∀ y, conj (j y) = j y) ∧ Tower E ⊥ ∧ (x : ℂ) ∈ Set.range j

private lemma degreePower {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {F : IntermediateField ℚ E} (h : Tower E F) : ∃ k : ℕ, finrank F E = 2^k := by
  induction h with
  | last => exact ⟨0,IntermediateField.finrank_top⟩
  | step _ d _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,by rw [d,hk,pow_succ']⟩

private lemma chain {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (H : Subgroup Gal(E/ℚ)) {k : ℕ} (card : Nat.card H = 2^k) :
    Tower E (fixedField H) := by
  induction k generalizing H with
  | zero =>
    rw [H.eq_bot_of_card_eq (by simpa using card),fixedField_bot]
    exact .last
  | succ k ih =>
    obtain ⟨J,cj,le⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two
      (n := k) H (by rw [card,pow_succ]; exact dvd_mul_right _ _)
    refine .step (fixedField_le le) ?_ (ih J cj)
    rw [finrank_fixedField_eq_card,finrank_fixedField_eq_card,card,cj,pow_succ']

private lemma criterion {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (j : E →ₐ[ℚ] ℂ) (real : ∀ y, conj (j y) = j y)
    (x : ℝ) (mem : (x : ℂ) ∈ Set.range j)
    (deg : (minpoly ℚ (x : ℂ)).natDegree = finrank ℚ E) (n : ℕ)
    (tot : n.totient = finrank ℚ E * 2) :
    InRealTower x ↔ ∃ k : ℕ, n.totient = 2^k := by
  constructor
  · rintro ⟨B,_,_,_,f,_,T,b,hb⟩
    obtain ⟨k,hk⟩ := degreePower T
    rw [finrank_bot'] at hk
    have d : finrank ℚ E ∣ 2^k := by
      rw [← deg,← hb,minpoly.algHom_eq f f.injective,← adjoin.finrank (.of_finite ℚ b),← hk]
      exact finrank_dvd_finrank_right ℚ ℚ⟮b⟯ B
    obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    exact ⟨l+1,by rw [tot,hl,pow_succ]⟩
  · rintro ⟨k,hk⟩
    obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show finrank ℚ E ∣ 2^k by rw [← hk,tot]; exact dvd_mul_right _ _)
    refine ⟨E,inferInstance,‹Algebra ℚ E›,‹FiniteDimensional ℚ E›,j,real,?_,mem⟩
    rw [← IsGalois.fixedField_top]
    exact chain ⊤ (Subgroup.card_top.trans ((IsGalois.card_aut_eq_finrank ℚ E).trans hl))

private lemma quadratic {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (j : L →ₐ[ℚ] ℂ) (z : L) (gen : ℚ⟮z⟯ = ⊤) (nz : z ≠ 0)
    (nonreal : conj (j z) ≠ j z) (x : ℝ) (cx : j ((z+z⁻¹)/2) = x)
    (n : ℕ) (degree : finrank ℚ L = n.totient) [IsAbelianGalois ℚ L] :
    InRealTower x ↔ ∃ k : ℕ, n.totient = 2^k := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let c := (z+z⁻¹)/2
  let F := ℚ⟮c⟯
  have real (y : F) : conj (j y) = j y := by
    refine adjoin_induction ℚ (s := {c}) (motive := fun t _ => conj (j t) = j t)
      ?_ ?_ ?_ ?_ ?_ y.property
    · rintro _ (rfl : _ = c)
      rw [show j c = x from cx,Complex.conj_ofReal]
    · intro q; simp
    · intro a b _ _ ha hb; rw [map_add,map_add,ha,hb]
    · intro a _ ha; rw [map_inv₀,map_inv₀,ha]
    · intro a b _ _ ha hb; rw [map_mul,map_mul,ha,hb]
  have top : F⟮z⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top ℚ gen
  have two : finrank F L = 2 := by
    let a : F := AdjoinSimple.gen ℚ c
    let P : F[X] := X^2 - C (2*a)*X + 1
    have pd : P.natDegree = 2 := by
      unfold P
      rw [show X^2 - C (2*a)*X + 1 = X^2 - (C (2*a)*X - 1) by ring]
      rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
      rw [natDegree_X_pow]
      compute_degree!
    have van : aeval z P = 0 := by
      simp only [P,map_add,map_sub,map_pow,aeval_X,map_mul,aeval_C,map_one,map_ofNat]
      change z^2-2*((z+z⁻¹)/2)*z+1 = 0
      field_simp
      ring
    have bound := natDegree_le_of_dvd (minpoly.dvd F z van)
      (show P ≠ 0 by intro h; simp [h] at pd)
    rw [pd,← adjoin.finrank (.of_finite F z)] at bound
    have ne : finrank F F⟮z⟯ ≠ 1 := by
      intro one
      obtain ⟨b,hb⟩ := (finrank_adjoin_simple_eq_one_iff.mp one)
      exact nonreal (hb ▸ real b)
    have pos : 0 < finrank F F⟮z⟯ := finrank_pos
    have eq : finrank F F⟮z⟯ = 2 := by omega
    rwa [top,finrank_top'] at eq
  have tot := degree.symm.trans (finrank_mul_finrank ℚ F L).symm
  rw [two] at tot
  let : Algebra ℚ F := F.algebra'
  refine criterion (E := F) (j.comp F.val) real x ⟨AdjoinSimple.gen ℚ c,cx⟩ ?_ n tot
  rw [← cx,minpoly.algHom_eq j j.injective,adjoin.finrank (.of_finite ℚ c)]

/-- fld.galois.polygons.proof. Constructibility is expressed by the real quadratic tower criterion. -/
theorem polygons (n : ℕ) (hn : 3 ≤ n) :
    InRealTower (Real.cos (2*Real.pi/n)) ↔ ∃ k : ℕ, n.totient = 2^k := by
  have : NeZero n := ⟨by omega⟩
  let w := 2 * (Real.pi : ℂ) * Complex.I / n
  let z := Complex.exp w
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n (by omega)
  let L := ℚ⟮z⟯
  have cyc := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  have := IsCyclotomicExtension.isAbelianGalois {n} ℚ L
  have int : IsIntegral ℚ z := (hz.isIntegral (NeZero.pos n)).tower_top
  let a := AdjoinSimple.gen ℚ z
  have gen : ℚ⟮a⟯ = ⊤ := by
    apply (eq_adjoin_of_eq_algebra_adjoin ℚ {a} ⊤ _).symm
    simpa [a] using (adjoin.powerBasis int).adjoin_gen_eq_top.symm
  have nz := hz.ne_zero (NeZero.ne n)
  apply quadratic L.val a gen (fun h => nz (congrArg L.val h)) _ _ _ n
    (IsCyclotomicExtension.finrank L (cyclotomic.irreducible_rat (NeZero.pos n)))
  · change conj z ≠ z
    have e : conj z = z⁻¹ := by
      unfold z
      rw [← Complex.exp_conj,← Complex.exp_neg]
      simp [w,map_ofNat,neg_div]
    rw [e]
    intro h
    have d := hz.dvd_of_pow_eq_one 2 (by rw [sq]; simpa only [h] using inv_mul_cancel₀ nz )
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  · rw [map_div₀,map_add,map_inv₀,map_ofNat]
    change (z+z⁻¹)/2 = _
    rw [Complex.ofReal_cos,Complex.cos,neg_mul,Complex.exp_neg]
    push_cast
    rw [div_mul_eq_mul_div]

/-- fld.galois.polygons.proof. The three numerical applications. -/
theorem examples :
    InRealTower (Real.cos (2*Real.pi/17)) ∧ ¬InRealTower (Real.cos (2*Real.pi/7)) ∧
    ¬InRealTower (Real.cos (2*Real.pi/9)) := by
  have no : ¬∃ k : ℕ, 6 = 2^k := by
    rintro ⟨k,hk⟩
    have d : 3 ∣ 2^k := hk ▸ (by decide : 3 ∣ 6)
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  have ex := polygons 17 (by decide)
  have a := polygons 7 (by decide)
  have b := polygons 9 (by decide)
  norm_num at ex a b
  rw [show Nat.totient 7 = 6 by decide] at a
  rw [show Nat.totient 9 = 6 by decide] at b
  exact ⟨ex.mpr ⟨4,by decide⟩,mt a.mp no,mt b.mp no⟩

/-- fld.galois.polygons.proof. Criterion together with all three applications. -/
theorem gaussWantzel :
    (∀ n : ℕ, 3 ≤ n → (InRealTower (Real.cos (2*Real.pi/n)) ↔ ∃ k : ℕ, n.totient = 2^k)) ∧
    InRealTower (Real.cos (2*Real.pi/17)) ∧ ¬InRealTower (Real.cos (2*Real.pi/7)) ∧
    ¬InRealTower (Real.cos (2*Real.pi/9)) :=
  ⟨polygons,examples⟩

end Arche.Lessons.Galois.Polygons
