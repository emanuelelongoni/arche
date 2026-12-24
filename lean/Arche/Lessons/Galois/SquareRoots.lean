import Mathlib
namespace Arche.Lessons.Galois.SquareRoots
noncomputable section
open IntermediateField Polynomial Module
variable (s : Finset ℕ)
def root (n : ℕ) := Real.sqrt n
abbrev L := adjoin ℚ (root '' (s : Set ℕ))
abbrev G := L s ≃ₐ[ℚ] L s
def r (i : s) : L s := ⟨root i,subset_adjoin _ _ ⟨i,i.property,rfl⟩⟩
lemma sq (i : s) : r s i ^ 2 = (i.val : L s) := by
  apply (L s).val.injective
  rw [map_pow,map_natCast]
  exact Real.sq_sqrt (by positivity)

def P (i : ℕ) : ℚ[X] := X^2-C (i:ℚ)

lemma splitting : IsSplittingField ℚ (L s) (∏ i ∈ s, P i) := by
  have nz (i : ℕ) : P i ≠ 0 := (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
  have sp : ((∏ i ∈ s, P i).map (algebraMap ℚ ℝ)).Splits := by
    rw [Polynomial.map_prod]
    apply Splits.prod
    intro i _
    have e : (P i).map (algebraMap ℚ ℝ) = (X-C (root i))*(X-C (-root i)) := by
      unfold P
      rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_natCast,map_neg]
      rw [← show root i ^ 2 = (i:ℝ) from Real.sq_sqrt (by positivity),map_pow]
      ring
    rw [e]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have eq : L s = adjoin ℚ ((∏ i ∈ s, P i).rootSet ℝ) := by
    rw [rootSet_prod P s (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)]
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨i,hi,rfl⟩
      apply subset_adjoin
      exact Set.mem_iUnion₂.mpr ⟨i,hi,mem_rootSet.mpr ⟨nz i,by simp [P,root,Real.sq_sqrt]⟩⟩
    · apply adjoin_le_iff.mpr
      intro x hx
      obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hx
      have e : x^2 = root i ^ 2 := by
        simpa [root,Real.sq_sqrt,P,sub_eq_zero] using (mem_rootSet.mp he).2
      have h : root i ∈ L s := subset_adjoin _ _ ⟨i,hi,rfl⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|rfl
      · exact h
      · exact neg_mem h
  rw [eq]
  exact adjoin_rootSet_isSplittingField sp

lemma signs (σ : G s) (i : s) : σ (r s i) = r s i ∨ σ (r s i) = -r s i :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,sq,map_natCast])

lemma extRoots (σ τ : G s) (h : ∀ i, σ (r s i) = τ (r s i)) : σ = τ := by
  have eq : σ.toAlgHom = τ.toAlgHom := by
    apply adjoin_algHom_ext ℚ
    rintro _ ⟨i,hi,rfl⟩
    exact h ⟨i,hi⟩
  exact AlgEquiv.ext fun x => DFunLike.congr_fun eq x

def code (σ : G s) (i : s) : Bool := by
  classical
  exact decide (σ (r s i) = r s i)

lemma upper : Function.Injective (code s) := by
  intro σ τ e
  apply extRoots
  intro i
  have iff : σ (r s i) = r s i ↔ τ (r s i) = r s i := by
    simpa [code] using congrFun e i
  by_cases h : σ (r s i) = r s i
  · exact h.trans (iff.mp h).symm
  exact ((signs s σ i).resolve_left h).trans ((signs s τ i).resolve_left (mt iff.mpr h)).symm

def d (t : s.powerset) := ∏ i ∈ t.val, i
def v (t : s.powerset) : L s :=
  ⟨∏ i ∈ t.val, root i, prod_mem fun i hi =>
    subset_adjoin _ _ ⟨i,Finset.mem_powerset.mp t.property hi,rfl⟩⟩

lemma vSq (t : s.powerset) : v s t ^ 2 = (d s t : L s) := by
  apply (L s).val.injective
  rw [map_pow,map_natCast]
  change (∏ i ∈ t.val, root i)^2 = _
  simp [← Finset.prod_pow,d,root,Real.sq_sqrt]


-- An index-two stabilizer is encoded by its unique nonzero binary functional.
-- The empty subset gives the zero functional.
def bit (a : L s) (h : ∀ σ : G s, σ a = a ∨ σ a = -a) :
    Additive (G s) →+ ZMod 2 := by
  classical
  refine { toFun := fun σ => if σ.toMul a = a then 0 else 1
           map_zero' := by simp
           map_add' := ?_ }
  intro σ τ
  change (if σ.toMul (τ.toMul a) = a then _ else _) = _
  by_cases e : τ.toMul a = a
  · simp [e]
  have en := (h τ.toMul).resolve_left e
  have ne : -a ≠ a := by rw [← en]; exact e
  by_cases d : σ.toMul a = a
  · simp [en,map_neg,d,ne]
  · simp [en,map_neg,(h σ.toMul).resolve_left d,ne]
    decide

lemma involution (σ : G s) : σ * σ = 1 := by
  apply extRoots
  intro i
  change σ (σ (r s i)) = r s i
  rcases signs s σ i with h|h <;> simp [h]

lemma commutes (σ τ : G s) : σ * τ = τ * σ := by
  have inv (g : G s) : g⁻¹ = g := inv_eq_of_mul_eq_one_right (involution s g)
  exact (inv (σ*τ)).symm.trans (by rw [mul_inv_rev,inv σ,inv τ])

lemma dualCount [Finite (G s)] :
    Nat.card (Additive (G s) →+ ZMod 2) = Nat.card (G s) := by
  let : CommGroup (G s) := { (inferInstance : Group (G s)) with mul_comm := commutes s }
  let : Module (ZMod 2) (Additive (G s)) :=
    AddCommGroup.zmodModule (fun x => by rw [two_smul]; exact congrArg Additive.ofMul (involution s x.toMul))
  let e : (Additive (G s) →+ ZMod 2) ≃+ Module.Dual (ZMod 2) (Additive (G s)) :=
    AddMonoidHom.toZModLinearMapEquiv 2
  let d : Module.Dual (ZMod 2) (Additive (G s)) ≃ₗ[ZMod 2] Additive (G s) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  exact Nat.card_congr (e.toEquiv.trans d.toEquiv)

lemma vsign (t : s.powerset) (σ : G s) : σ (v s t) = v s t ∨ σ (v s t) = -v s t :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,vSq,map_natCast])

variable (hp : ∀ i ∈ s, Nat.Prime i)
include hp
lemma nonzero (t : s.powerset) : v s t ≠ 0 := by
  have hd : 0 < d s t := Finset.prod_pos fun i hi =>
    (hp i (Finset.mem_powerset.mp t.property hi)).pos
  intro h
  have e := vSq s t
  simp [h] at e
  exact (Nat.cast_ne_zero.mpr hd.ne') e.symm

lemma distinct [FiniteDimensional ℚ (L s)] [IsGalois ℚ (L s)] :
    Function.Injective (fun t => bit s (v s t) (vsign s t)) := by
  intro t u e
  have fix : v s t * v s u ∈ Set.range (algebraMap ℚ (L s)) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have h := DFunLike.congr_fun e (Additive.ofMul σ)
    change (if σ (v s t) = v s t then (0 : ZMod 2) else 1) =
      (if σ (v s u) = v s u then 0 else 1) at h
    rw [map_mul]
    by_cases a : σ (v s t) = v s t <;> by_cases b : σ (v s u) = v s u
    · rw [a,b]
    · simp [a,b] at h
    · simp [a,b] at h
    · rw [(vsign s t σ).resolve_left a,(vsign s u σ).resolve_left b,neg_mul_neg]
  obtain ⟨q,hq⟩ := fix
  have square : IsSquare (d s t * d s u) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨q,(algebraMap ℚ (L s)).injective ?_⟩
    rw [Nat.cast_mul,map_mul,map_natCast,map_natCast,map_mul,hq,← pow_two,mul_pow,vSq,vSq]
  have pf (w : s.powerset) : (d s w).primeFactors = w.val :=
    Nat.primeFactors_prod fun i hi => hp _ (Finset.mem_powerset.mp w.property hi)
  have sf (w : s.powerset) : Squarefree (d s w) := by
    have h := Nat.squarefree_prod_primeFactors (d s w)
    rw [pf] at h
    exact h
  have eq := associated_iff_eq.mp ((sf t).associated_of_isSquare_mul (sf u) square)
  exact Subtype.ext (by rw [← pf t,← pf u,eq])

/-- x.fld.galois.square-roots.solution. Count sign characters including the trivial one. -/
theorem degree : finrank ℚ (L s) = 2^s.card ∧ Function.Bijective (code s) := by
  classical
  have := splitting s
  have := IsSplittingField.finiteDimensional (L s) (∏ i ∈ s, P i)
  have := Normal.of_isSplittingField (F := ℚ) (E := L s) (∏ i ∈ s, P i)
  have : IsGalois ℚ (L s) := ⟨⟩
  let := Fintype.ofFinite (G s)
  have : Finite (Additive (G s) →+ ZMod 2) := Nat.finite_of_card_ne_zero (by rw [dualCount]; exact Nat.card_pos.ne')
  have low := Nat.card_le_card_of_injective _ (distinct s hp)
  rw [dualCount] at low
  have high := Fintype.card_le_of_injective _ (upper s)
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset] at low
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at high
  have eq := high.antisymm low
  refine ⟨?_,(Fintype.bijective_iff_injective_and_card _).mpr ⟨upper s,by simpa using eq⟩⟩
  rw [← IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card]
  exact eq

omit hp in
/-- x.fld.galois.square-roots.solution. Positivity makes the stabilizer trivial. -/
theorem generates : ℚ⟮∑ i : s, r s i⟯ = ⊤ := by
  have := splitting s
  have := IsSplittingField.finiteDimensional (L s) (∏ i ∈ s, P i)
  have := Normal.of_isSplittingField (F := ℚ) (E := L s) (∏ i ∈ s, P i)
  have : IsGalois ℚ (L s) := ⟨⟩
  let M := ℚ⟮∑ i : s, r s i⟯
  have bot : M.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ h
    have eq := (mem_fixingSubgroup_iff M σ).mp h _ (mem_adjoin_simple_self _ _)
    rw [map_sum] at eq
    have le (i : s) (_ : i ∈ Finset.univ) : (L s).val (σ (r s i)) ≤ (L s).val (r s i) := by
      rcases signs s σ i with e|e <;> rw [e]
      rw [map_neg]
      exact neg_le_self (Real.sqrt_nonneg _)
    have h' := congrArg (L s).val eq
    rw [map_sum,map_sum] at h'
    exact Subgroup.mem_bot.mpr (extRoots s σ 1 fun i => (L s).val.injective
      ((Finset.sum_eq_sum_iff_of_le le).mp h' i (Finset.mem_univ _)))
  exact (IsGalois.fixedField_fixingSubgroup M).symm.trans (by rw [bot,fixedField_bot])


/-- x.fld.galois.square-roots.solution, independent signs as a group isomorphism. -/
theorem signGroup :
    ∃ e : Additive (G s) ≃+ (s → ZMod 2), ∀ σ i,
      e σ i = 0 ↔ σ.toMul (r s i) = r s i := by
  classical
  let f : Additive (G s) →+ (s → ZMod 2) := AddMonoidHom.pi fun i =>
    bit s (r s i) (fun σ => signs s σ i)
  have spec (σ : Additive (G s)) (i : s) : f σ i = 0 ↔ σ.toMul (r s i) = r s i := by
    change (if σ.toMul (r s i) = r s i then (0 : ZMod 2) else 1) = 0 ↔ _
    simp
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro σ h
    exact congrArg Additive.ofMul (extRoots s σ.toMul 1 fun i =>
      (spec σ i).mp (congrFun h i))
  have card : Nat.card (Additive (G s)) = Nat.card (s → ZMod 2) := by
    change Nat.card (G s) = _
    rw [Nat.card_congr (Equiv.ofBijective _ (degree s hp).2)]
    simp [ZMod.card]
  exact ⟨AddEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj,card⟩),spec⟩

/-- x.fld.galois.square-roots.solution, each nonempty subset yields an index-two stabilizer. -/
theorem quadratic (t : s.powerset) (ht : t.val.Nonempty) :
    finrank ℚ ℚ⟮v s t⟯ = 2 ∧ (ℚ⟮v s t⟯).fixingSubgroup.index = 2 := by
  classical
  have := splitting s
  have := IsSplittingField.finiteDimensional (L s) (∏ i ∈ s, P i)
  have := Normal.of_isSplittingField (F := ℚ) (E := L s) (∏ i ∈ s, P i)
  have : IsGalois ℚ (L s) := ⟨⟩
  let u : s.powerset := ⟨∅,by simp⟩
  have vu : v s u = 1 := by apply Subtype.ext; simp [v,u]
  have ne : finrank ℚ ℚ⟮v s t⟯ ≠ 1 := by
    intro eq
    have mem := finrank_adjoin_simple_eq_one_iff.mp eq
    have fix := (IsGalois.mem_bot_iff_fixed _).mp mem
    have et : t = u := by
      apply distinct s hp
      ext σ
      simp [bit,vu,fix]
    exact ht.ne_empty (congrArg Subtype.val et)
  have mon := monic_X_pow_sub_C (d s t : ℚ) (by decide : 2 ≠ 0)
  have ev : aeval (v s t) (X^2-C (d s t : ℚ)) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,map_natCast,vSq,sub_self]
  have le : finrank ℚ ℚ⟮v s t⟯ ≤ 2 := by
    rw [adjoin.finrank (show IsIntegral ℚ (v s t) from ⟨_,mon,ev⟩)]
    exact (natDegree_le_natDegree (minpoly.min ℚ _ mon ev)).trans (natDegree_X_pow_sub_C ..).le
  have pos : 0 < finrank ℚ ℚ⟮v s t⟯ := finrank_pos
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  omega

/-- x.fld.galois.square-roots.solution. Degree, sign action and primitive element. -/
theorem solution :
    finrank ℚ (L s) = 2^s.card ∧
    (∃ e : Additive (G s) ≃+ (s → ZMod 2), ∀ σ i,
      e σ i = 0 ↔ σ.toMul (r s i) = r s i) ∧
    ℚ⟮∑ i : s, r s i⟯ = ⊤ :=
  ⟨(degree s hp).1,signGroup s hp,generates s⟩
