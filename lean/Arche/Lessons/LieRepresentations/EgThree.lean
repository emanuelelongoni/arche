import Arche.Lessons.LieRepresentations.SlThree

set_option linter.unusedSectionVars false
namespace Arche.Lessons.LieRepresentations.EgThree
open LieModule Module Sl3 Highest SlThree
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- If a vector of highest weight generates V, then V is irreducible. -/
lemma irreducible_of_gen [FiniteDimensional ℂ V] {v : V} {a b : ℂ} (hv : IsHighest v a b)
    (g : gen hv = ⊤) : IsIrreducible ℂ L V := by
  have := irreducible hv
  rw [g] at this
  exact Maps.irreducible_of_equiv (LieModuleEquiv.ofTop ℂ L V)

/-- The set of the weights of V. -/
def weights (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] : Set (ℂ × ℂ) :=
  {p | ∃ v : V, v ≠ 0 ∧ Weight v p.1 p.2}

/-- If each vector of a basis has a weight, there are no other weights. -/
lemma weights_basis {ι : Type*} (B : Basis ι ℂ V) (p : ι → ℂ × ℂ)
    (h : ∀ i, Weight (B i) (p i).1 (p i).2) : weights V = Set.range p := by
  have coord (y : L) (r : ι → ℂ) (hy : ∀ i, ⁅y,B i⁆ = r i • B i) (v : V) (i : ι) :
      B.coord i ⁅y,v⁆ = r i * B.coord i v := by
    suffices B.coord i ∘ₗ toEnd ℂ L V y = r i • B.coord i from LinearMap.congr_fun this v
    apply B.ext
    intro j
    rw [LinearMap.comp_apply,toEnd_apply_apply,hy,map_smul,LinearMap.smul_apply]
    by_cases q : j = i
    · subst j; rfl
    · simp [Basis.coord_apply,q]
  ext ⟨a,b⟩
  constructor
  · rintro ⟨v,nv,w1,w2⟩
    obtain ⟨i,hi⟩ : ∃ i, B.coord i v ≠ 0 := by
      by_contra c; push Not at c
      exact nv (B.ext_elem fun i => by rw [map_zero]; exact c i)
    refine ⟨i,Prod.ext ?_ ?_⟩
    · have t := coord h₁ _ (fun i => (h i).1) v i
      rw [w1,map_smul] at t
      exact (mul_right_cancel₀ hi t).symm
    · have t := coord h₂ _ (fun i => (h i).2) v i
      rw [w2,map_smul] at t
      exact (mul_right_cancel₀ hi t).symm
  · rintro ⟨i,q⟩
    have t := h i
    rw [q] at t
    exact ⟨B i,B.ne_zero i,t⟩

/-! ### (a) The column vectors -/
lemma f₁u₀ : ⁅f₁,u 0⁆ = u 1 := by columns
lemma f₂u₁ : ⁅f₂,u 1⁆ = u 2 := by columns
lemma wu₁ : Weight (u 1) (-1) 1 := ⟨by columns,by columns⟩
lemma wu₂ : Weight (u 2) 0 (-1) := ⟨by columns,by columns⟩

lemma column_mem (N : LieSubmodule ℂ L Column) (m : ∀ i, u i ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have t : x = ∑ i, x i • u i := by
    ext j; simp [u,Finset.sum_apply,Pi.single_apply]
  rw [t]
  exact sum_mem fun i _ => N.smul_mem _ (m i)

lemma u_gen : gen u_highest = ⊤ := by
  have m0 := mem_gen u_highest
  have m1 : u 1 ∈ gen u_highest := by rw [← f₁u₀]; exact LieSubmodule.lie_mem _ m0
  have m2 : u 2 ∈ gen u_highest := by rw [← f₂u₁]; exact LieSubmodule.lie_mem _ m1
  apply column_mem
  intro i; fin_cases i
  exacts [m0,m1,m2]

instance column_irreducible : IsIrreducible ℂ L Column := irreducible_of_gen u_highest u_gen

lemma column_iso : Nonempty (Column ≃ₗ⁅ℂ,L⁆ (Vab 1 0).V) := by
  obtain ⟨v,hv⟩ := Vab_highest 1 0
  exact same_weight u_highest (by simpa using hv)

lemma column_weights : weights Column = {(1,0),(-1,1),(0,-1)} := by
  rw [weights_basis (Pi.basisFun ℂ (Fin 3)) ![(1,0),(-1,1),(0,-1)]]
  · ext x; simp; tauto
  · intro i
    rw [Pi.basisFun_apply]
    fin_cases i
    exacts [u_highest.2.1,wu₁,wu₂]

/-! ### (b) The dual space -/
lemma f₂ζ₂ : ⁅f₂,ζ 2⁆ = -ζ 1 := by rows
lemma f₁ζ₁ : ⁅f₁,ζ 1⁆ = -ζ 0 := by rows
lemma wζ₁ : Weight (ζ 1) 1 (-1) := ⟨by rows,by rows⟩
lemma wζ₀ : Weight (ζ 0) (-1) 0 := ⟨by rows,by rows⟩

lemma row_sum (φ : Row) : φ = ∑ i, φ (u i) • ζ i := by
  apply (Pi.basisFun ℂ (Fin 3)).ext
  intro j
  rw [Pi.basisFun_apply]
  simp [u,ζ,LinearMap.sum_apply,Pi.single_apply]

lemma ζ_gen : gen ζ_highest = ⊤ := by
  have m2 := mem_gen ζ_highest
  have m1 : ζ 1 ∈ gen ζ_highest := by
    rw [← neg_neg (ζ 1),← f₂ζ₂]; exact neg_mem (LieSubmodule.lie_mem _ m2)
  have m0 : ζ 0 ∈ gen ζ_highest := by
    rw [← neg_neg (ζ 0),← f₁ζ₁]; exact neg_mem (LieSubmodule.lie_mem _ m1)
  rw [eq_top_iff]
  intro φ _
  rw [row_sum φ]
  apply sum_mem
  intro i _
  apply (gen ζ_highest).smul_mem
  fin_cases i
  exacts [m0,m1,m2]

instance row_irreducible : IsIrreducible ℂ L Row := irreducible_of_gen ζ_highest ζ_gen

lemma row_iso : Nonempty (Row ≃ₗ⁅ℂ,L⁆ (Vab 0 1).V) := by
  obtain ⟨v,hv⟩ := Vab_highest 0 1
  exact same_weight ζ_highest (by simpa using hv)

lemma row_weights : weights Row = {(0,1),(1,-1),(-1,0)} := by
  have c (i) : (Pi.basisFun ℂ (Fin 3)).dualBasis i = ζ i := by
    apply LinearMap.ext; intro w
    rw [Basis.dualBasis_apply]; rfl
  refine (weights_basis (Pi.basisFun ℂ (Fin 3)).dualBasis ![(-1,0),(1,-1),(0,1)] ?_).trans ?_
  · intro i
    rw [c]
    fin_cases i
    exacts [wζ₀,wζ₁,ζ_highest.2.1]
  · ext x; simp

/-! ### (c) The algebra itself -/
/-- E₁₃ and E₃₁. -/
def E₁₃ : L := E 0 2 (by decide)
def E₃₁ : L := E 2 0 (by decide)
lemma E₁₃_eq : E₁₃ = ⁅e₁,e₂⁆ := e₁e₂.symm
lemma h₁E : ⁅h₁,E₁₃⁆ = E₁₃ := by
  rw [E₁₃_eq,leibniz_lie,h₁e₁,h₁e₂,smul_lie,lie_smul]; module
lemma h₂E : ⁅h₂,E₁₃⁆ = E₁₃ := by
  rw [E₁₃_eq,leibniz_lie,h₂e₁,h₂e₂,smul_lie,lie_smul]; module
lemma E₁₃_val : E₁₃.val = !![0,0,1;0,0,0;0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₃,E_val]
macro "adjoint" : tactic => `(tactic| (
  apply Subtype.ext
  change _ = ((_ : L) : Matrix (Fin 3) (Fin 3) ℂ)
  simp only [LieAlgebra.SpecialLinear.sl_bracket,E₁₃_val,h₁_val,h₂_val,e₁_val,e₂_val,f₁_val,f₂_val,
    val_smul,val_zero,NegMemClass.coe_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]))
lemma e₁E : ⁅e₁,E₁₃⁆ = 0 := by adjoint
lemma e₂E : ⁅e₂,E₁₃⁆ = 0 := by adjoint
lemma f₁E : ⁅f₁,E₁₃⁆ = e₂ := by adjoint
lemma f₂E : ⁅f₂,E₁₃⁆ = -e₁ := by adjoint
lemma f₂e₂ : ⁅f₂,e₂⁆ = -h₂ := by rw [← lie_skew,e₂f₂]
lemma f₁e₁ : ⁅f₁,e₁⁆ = -h₁ := by rw [← lie_skew,e₁f₁]
lemma f₁h₁ : ⁅f₁,h₁⁆ = (2:ℂ) • f₁ := by rw [← lie_skew,h₁f₁]; module
lemma f₂h₂ : ⁅f₂,h₂⁆ = (2:ℂ) • f₂ := by rw [← lie_skew,h₂f₂]; module

lemma E_highest : IsHighest E₁₃ 1 1 := by
  refine ⟨fun z => ?_,⟨by rw [h₁E,one_smul],by rw [h₂E,one_smul]⟩,e₁E,e₂E⟩
  have := congrFun (congrFun (congrArg Subtype.val z) 0) 2
  rw [E₁₃_val,val_zero] at this
  simp at this

lemma E_gen : gen E_highest = ⊤ := by
  have step {y x : L} (m : x ∈ gen E_highest) : ⁅y,x⁆ ∈ gen E_highest := LieSubmodule.lie_mem _ m
  have m := mem_gen E_highest
  have a2 : e₂ ∈ gen E_highest := by rw [← f₁E]; exact step m
  have a1 : e₁ ∈ gen E_highest := by rw [← neg_neg e₁,← f₂E]; exact neg_mem (step m)
  have b2 : h₂ ∈ gen E_highest := by rw [← neg_neg h₂,← f₂e₂]; exact neg_mem (step a2)
  have b1 : h₁ ∈ gen E_highest := by rw [← neg_neg h₁,← f₁e₁]; exact neg_mem (step a1)
  have half {y : L} (t : (2:ℂ) • y ∈ gen E_highest) : y ∈ gen E_highest :=
    ((gen E_highest).toSubmodule.smul_mem_iff two_ne_zero).mp t
  have c1 : f₁ ∈ gen E_highest := half (by rw [← f₁h₁]; exact step b1)
  have c2 : f₂ ∈ gen E_highest := half (by rw [← f₂h₂]; exact step b2)
  rw [eq_top_iff]
  intro x _
  rw [expand x]
  have s (c : ℂ) {y : L} (hy : y ∈ gen E_highest) : c • y ∈ gen E_highest :=
    (gen E_highest).smul_mem c hy
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (s _ b1) (s _ b2)) (s _ a1)) (s _ a2)) (s _ c1)) (s _ c2)) (s _ (step a2))) (s _ (step c1))

instance adjoint_irreducible : IsIrreducible ℂ L L := irreducible_of_gen E_highest E_gen

lemma adjoint_iso : Nonempty (L ≃ₗ⁅ℂ,L⁆ (Vab 1 1).V) := by
  obtain ⟨v,hv⟩ := Vab_highest 1 1
  exact same_weight E_highest (by simpa using hv)

/-- The algebra is simple. -/
lemma isSimple : LieAlgebra.IsSimple ℂ L where
  eq_bot_or_eq_top I := eq_bot_or_eq_top (α := LieSubmodule ℂ L L) I
  non_abelian := by
    intro ab
    have t : ⁅h₁,E₁₃⁆ = 0 := trivial_lie_zero L L _ _
    rw [h₁E] at t
    exact E_highest.1 t

/-- The vectors of the weight (0,0) are the combinations of h₁ and h₂. -/
lemma zero_weight (x : L) : Weight x 0 0 ↔ x ∈ Submodule.span ℂ {h₁,h₂} := by
  constructor
  · rintro ⟨w,-⟩
    rw [zero_smul] at w
    have t (i j) : (h₁.val * x.val - x.val * h₁.val) i j = 0 := by
      rw [← LieAlgebra.SpecialLinear.sl_bracket,w]; rfl
    simp only [h₁_val,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_three] at t
    have a := t 0 1
    have b := t 1 2
    have c := t 1 0
    have d := t 2 1
    have p := t 0 2
    have q := t 2 0
    simp at a b c d p q
    have c : x.val 1 0 = 0 := by linear_combination -c/2
    rw [expand x,a,b,c,d,p,q]
    simp only [zero_smul,add_zero]
    exact Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩
  · intro m
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp m
    have k : ⁅h₂,h₁⁆ = 0 := by rw [← lie_skew,h₁h₂,neg_zero]
    constructor <;> rw [lie_add,lie_smul,lie_smul,lie_self] <;> simp [h₁h₂,k]

lemma zero_weight_dim : finrank ℂ (Submodule.span ℂ {h₁,h₂}) = 2 := by
  have li : LinearIndependent ℂ ![h₁,h₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have e := congrArg Subtype.val e
    rw [val_add,val_smul,val_smul,h₁_val,h₂_val] at e
    have a := congrFun (congrFun e 0) 0
    have b := congrFun (congrFun e 2) 2
    exact ⟨by simpa [val_zero] using a,by simpa [val_zero] using b⟩
  have r : Set.range ![h₁,h₂] = {h₁,h₂} := by simp [Set.pair_comm]
  rw [← r,finrank_span_eq_card li]; simp

/-- ring.lie-representations.eg-three. All claims of the three parts. -/
theorem eg_three :
    -- (a)
    ((IsIrreducible ℂ L Column ∧ Nonempty (Column ≃ₗ⁅ℂ,L⁆ (Vab 1 0).V)) ∧
      IsHighest (u 0) 1 0 ∧ ⁅f₁,u 0⁆ = u 1 ∧ ⁅f₂,u 1⁆ = u 2 ∧
      Submodule.span ℂ (Set.range (word (u 0))) = ⊤ ∧
      weights Column = {(1,0),(-1,1),(0,-1)}) ∧
    -- (b)
    ((∀ (x : L) (φ : Row) (w : Column), ⁅x,φ⁆ w = -φ (x.val.mulVec w)) ∧
      (IsIrreducible ℂ L Row ∧ Nonempty (Row ≃ₗ⁅ℂ,L⁆ (Vab 0 1).V)) ∧
      IsHighest (ζ 2) 0 1 ∧ ⁅f₂,ζ 2⁆ = -ζ 1 ∧ ⁅f₁,ζ 1⁆ = -ζ 0 ∧
      weights Row = {(0,1),(1,-1),(-1,0)} ∧ weights Row = Neg.neg '' weights Column) ∧
    -- (c)
    ((IsIrreducible ℂ L L ∧ Nonempty (L ≃ₗ⁅ℂ,L⁆ (Vab 1 1).V)) ∧
      ⁅h₁,E₁₃⁆ = E₁₃ ∧ ⁅h₂,E₁₃⁆ = E₁₃ ∧ ⁅e₁,E₁₃⁆ = 0 ∧ ⁅e₂,E₁₃⁆ = 0 ∧
      ⁅f₁,E₁₃⁆ = e₂ ∧ ⁅f₂,E₁₃⁆ = -e₁ ∧ ⁅f₂,e₂⁆ = -h₂ ∧ ⁅f₁,e₁⁆ = -h₁ ∧
      ⁅f₁,h₁⁆ = (2:ℂ) • f₁ ∧ ⁅f₂,h₂⁆ = (2:ℂ) • f₂ ∧ ⁅f₂,f₁⁆ = E₃₁ ∧
      Submodule.span ℂ (Set.range (word E₁₃)) = ⊤ ∧ LieAlgebra.IsSimple ℂ L ∧
      (∀ x : L, Weight x 0 0 ↔ x ∈ Submodule.span ℂ {h₁,h₂}) ∧
      finrank ℂ (Submodule.span ℂ {h₁,h₂}) = 2) := by
  refine ⟨⟨⟨inferInstance,column_iso⟩,u_highest,f₁u₀,f₂u₁,congrArg LieSubmodule.toSubmodule u_gen,
      column_weights⟩,⟨fun _ _ _ => rfl,⟨inferInstance,row_iso⟩,ζ_highest,f₂ζ₂,f₁ζ₁,row_weights,?_⟩,
    ⟨⟨inferInstance,adjoint_iso⟩,h₁E,h₂E,e₁E,e₂E,f₁E,f₂E,f₂e₂,f₁e₁,f₁h₁,f₂h₂,f₂f₁,
      congrArg LieSubmodule.toSubmodule E_gen,isSimple,zero_weight,zero_weight_dim⟩⟩
  rw [row_weights,column_weights]
  simp only [Set.image_insert_eq,Set.image_singleton,Prod.neg_mk,neg_zero,neg_neg]
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto
end
end Arche.Lessons.LieRepresentations.EgThree
