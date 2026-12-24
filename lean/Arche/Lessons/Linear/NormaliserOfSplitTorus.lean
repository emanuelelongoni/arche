import Mathlib
import Arche.Lessons.Linear.SplitTorus

namespace Arche.Lessons.Linear.NormaliserOfSplitTorus
open Matrix Subgroup SplitTorus
noncomputable section

-- conjugate-normaliser: test the equality of conjugates element by element.
theorem conjugateNormaliser {A : Type*} [Group A] (P : A) (H : Subgroup A) :
    normalizer (H.map (MulAut.conj P).toMonoidHom) =
      (normalizer H).map (MulAut.conj P).toMonoidHom := by
  ext x
  rw [mem_map_equiv, mem_normalizer_iff, mem_normalizer_iff]
  let y := (MulAut.conj P).symm x
  have hx : x = P*y*P⁻¹ := ((MulAut.conj P).apply_symm_apply x).symm
  have calcConj (h : A) : x * (P*h*P⁻¹) * x⁻¹ = P*(y*h*y⁻¹)*P⁻¹ := by
    rw [hx]
    group
  have cancel (t : A) :
      P*t*P⁻¹ ∈ H.map (MulAut.conj P).toMonoidHom ↔ t ∈ H := by
    rw [mem_map_equiv, ← MulAut.conj_apply, MulEquiv.symm_apply_apply]
  constructor
  · intro hn h
    simpa only [calcConj,cancel] using hn (P*h*P⁻¹)
  · intro hn h
    obtain ⟨t,rfl⟩ := (MulAut.conj P).surjective h
    rw [MulAut.conj_apply,calcConj,cancel,cancel]
    exact hn t

variable {F : Type*} [Field F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ
local notation "D" => MonoidHom.range (diagPair (F := F))

-- monomial. quoted result: grp.linear.monomial-group, parts 3 and 1 for two coordinates.
def swap : G :=
  ⟨!![0,1;1,0],!![0,1;1,0],by ext i j; fin_cases i <;> fin_cases j <;> simp,by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

theorem square : (swap : G) * swap = 1 := Units.ext (swap (F := F)).val_inv

theorem diag (x : G) : x ∈ D ↔ x.val 0 1 = 0 ∧ x.val 1 0 = 0 := by
  rw [memDiag]
  constructor
  · rintro ⟨d,h⟩
    simp [h]
  · rintro ⟨h,k⟩
    exact ⟨fun i => x.val i i, by ext i j; fin_cases i <;> fin_cases j <;> simp [h,k]⟩

theorem anti (x : G) : x*swap ∈ D ↔ x.val 0 0 = 0 ∧ x.val 1 1 = 0 := by
  rw [diag, Units.val_mul]
  simp [swap,Matrix.mul_apply,Fin.sum_univ_two]

theorem swapNormalizes : (swap : G) ∈ normalizer D := by
  rw [mem_normalizer_iff]
  intro x
  rw [diag,diag]
  change _ ↔ ((swap : G).val * x.val * (swap⁻¹ : G).val : M) 0 1 = 0 ∧
    ((swap : G).val * x.val * (swap⁻¹ : G).val : M) 1 0 = 0
  simp [swap, Matrix.mul_apply,Fin.sum_univ_two,vecMul,dotProduct,and_comm]

def Large (F : Type*) [Field F] := ∃ c : F, c ≠ 0 ∧ c ≠ 1

theorem monomial (hf : Large F) (x : G) :
    x ∈ normalizer D ↔ x ∈ D ∨ x*swap ∈ D := by
  constructor
  · intro hx
    obtain ⟨c,hc,hn⟩ := hf
    let d := diagPair (Units.mk0 c hc,1)
    have hd : d ∈ D := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ := (memDiag _).mp ((mem_normalizer_iff.mp hx d).mp hd)
    have eq : x.val * diagonal ![c,1] = diagonal t * x.val := by
      rw [← ht, ← Units.val_mul (x*d*x⁻¹) x]
      change (x*d).val = ((x*d*x⁻¹)*x).val
      rw [inv_mul_cancel_right]
    have row (i : Fin 2) : x.val i 0 = 0 ∨ x.val i 1 = 0 := by
      have l := congrArg (fun m : M => m i 0) eq
      have r := congrArg (fun m : M => m i 1) eq
      simp only [mul_diagonal,diagonal_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
        mul_one] at l r
      by_cases h : x.val i 1 = 0
      · exact Or.inr h
      have e : t i = 1 := mul_right_cancel₀ h (r.symm.trans (one_mul _).symm)
      rw [e,one_mul] at l
      exact Or.inl (by
        by_contra h₀
        exact hn (mul_left_cancel₀ h₀ (l.trans (mul_one _).symm)))
    have det := isUnit_iff_ne_zero.mp (x.val.isUnit_iff_isUnit_det.mp x.isUnit)
    rw [det_fin_two] at det
    rw [diag,anti]
    rcases row 0 with a|a <;> rcases row 1 with b|b
    · simp [a,b] at det
    · exact Or.inr ⟨a,b⟩
    · exact Or.inl ⟨a,b⟩
    · simp [a,b] at det
  · rintro (h|h)
    · exact le_normalizer h
    · have he : x*swap*swap ∈ normalizer D := by
        apply Subgroup.mul_mem
        · exact le_normalizer h
        · exact swapNormalizes
      rwa [mul_assoc,square,mul_one] at he

theorem indexTwo (hf : Large F) : (D).relIndex (normalizer D) = 2 := by
  refine relIndex_eq_two_iff.mpr ⟨swap,swapNormalizes,?_⟩
  intro b hb
  rw [xor_iff_or_and_not_and]
  refine ⟨((monomial hf b).mp hb).symm,?_⟩
  rintro ⟨h,k⟩
  have bad := (D).mul_mem ((D).inv_mem k) h
  rw [inv_mul_cancel_left,diag] at bad
  exact one_ne_zero bad.1

def Monomial (x : G) : Prop :=
  (∀ i, ∃! j, x.val i j ≠ 0) ∧ (∀ j, ∃! i, x.val i j ≠ 0)

theorem monomialEntries (hf : Large F) (x : G) : x ∈ normalizer D ↔ Monomial x := by
  rw [monomial hf,diag,anti]
  have two (f : Fin 2 → F) : (∃! i, f i ≠ 0) ↔
      (f 0 ≠ 0 ∧ f 1 = 0) ∨ (f 0 = 0 ∧ f 1 ≠ 0) := by
    constructor
    · rintro ⟨i,h,hu⟩
      fin_cases i
      · exact Or.inl ⟨h,by by_contra hn; exact one_ne_zero (hu 1 hn)⟩
      · exact Or.inr ⟨by by_contra hn; exact zero_ne_one (hu 0 hn),h⟩
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨0,a,fun i hi => by fin_cases i; rfl; exact (hi b).elim⟩
      · exact ⟨1,b,fun i hi => by fin_cases i; exact (hi a).elim; rfl⟩
  unfold Monomial
  simp only [Fin.forall_fin_two,two]
  constructor
  · have det := isUnit_iff_ne_zero.mp (x.val.isUnit_iff_isUnit_det.mp x.isUnit)
    rw [det_fin_two] at det
    rintro (⟨a,b⟩|⟨a,b⟩) <;> simp [a,b] at det ⊢ <;> tauto
  · rintro ⟨⟨h,k⟩,l,m⟩
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨b,(l.resolve_right (fun e => a e.1)).2⟩
    · exact Or.inr ⟨a,(m.resolve_right (fun e => b e.1)).2⟩

-- The second alternative means x = tσ, with t forced to be xσ.
theorem outside (hf : Large F) (x : G) :
    x ∈ normalizer D ∧ x ∉ D ↔ x*swap ∈ D := by
  rw [monomial hf]
  constructor
  · exact fun h => h.1.resolve_left h.2
  · intro h
    refine ⟨Or.inr h,fun k => ?_⟩
    have bad := (D).mul_mem ((D).inv_mem k) h
    rw [inv_mul_cancel_left,diag] at bad
    exact one_ne_zero bad.1

theorem cosets (hf : Large F) (x : G) :
    x ∈ normalizer D ↔ x ∈ D ∨ ∃ t ∈ D, x = t*swap := by
  rw [monomial hf]
  apply or_congr_right
  constructor
  · intro h
    exact ⟨x*swap,h,by rw [mul_assoc,square,mul_one]⟩
  · rintro ⟨t,ht,rfl⟩
    rwa [mul_assoc,square,mul_one]

-- normaliser
theorem normaliser (hf : Large F) (P : G) (T : Subgroup G)
    (ht : T = (D).map (MulAut.conj P).toMonoidHom) :
    normalizer T = (normalizer (D : Set G)).map (MulAut.conj P).toMonoidHom ∧
    (∀ x : G, x ∈ normalizer T ↔ x ∈ T ∨ ∃ t ∈ T, x = t * MulAut.conj P swap) ∧
    T.relIndex (normalizer T) = 2 := by
  subst T
  rw [conjugateNormaliser]
  refine ⟨rfl,?_,(relIndex_map_map_of_injective _ _ (MulAut.conj P).injective).trans
    (indexTwo hf)⟩
  intro x
  rw [mem_map_equiv,mem_map_equiv,cosets hf]
  apply or_congr_right
  let f := MulAut.conj P
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨f t,⟨t,ht,rfl⟩,by unfold f; rw [← map_mul,← he,MulEquiv.apply_symm_apply]⟩
  · rintro ⟨t,ht,rfl⟩
    rw [mem_map_equiv] at ht
    exact ⟨_,ht,by rw [map_mul,MulEquiv.symm_apply_apply]⟩

-- exchange: compare xP with P times the matrix whose columns are μe₂ and λe₁.
theorem exchangeColumns (x : M) (v w : Fin 2 → F) (l m : F) :
    x * columns v w = columns v w * !![0,l;m,0] ↔
      x *ᵥ v = m • w ∧ x *ᵥ w = l • v := by
  have entry (A B : M) : A = B ↔ ∀ i j, A i j = B i j :=
    ⟨fun h => by rw [h]; simp, Matrix.ext⟩
  rw [entry]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    columns, of_apply, funext_iff, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp [mul_comm, and_assoc, and_left_comm]

theorem exchange (hf : Large F) (P : G) (T : Subgroup G)
    (ht : T = (D).map (MulAut.conj P).toMonoidHom)
    {v w : Fin 2 → F} (hp : P.val = columns v w) (x : G) :
    x ∈ normalizer T ∧ x ∉ T ↔ ∃ m l : F, x.val *ᵥ v = m • w ∧ x.val *ᵥ w = l • v := by
  rw [(normaliser hf P T ht).1,ht,mem_map_equiv,mem_map_equiv,outside hf,
    MulAut.conj_symm_apply,anti]
  let y := P⁻¹*x*P
  have cmp (m l : F) : x.val *ᵥ v = m • w ∧ x.val *ᵥ w = l • v ↔
      y.val = !![0,l;m,0] := by
    rw [← exchangeColumns,← hp]
    have eq : x.val * P.val = P.val * y.val := by
      rw [← Units.val_mul, ← Units.val_mul]
      simp [y,mul_assoc]
    rw [eq]
    exact P.isUnit.mul_right_inj
  constructor
  · rintro ⟨a,b⟩
    refine ⟨y.val 1 0,y.val 0 1,(cmp _ _).mpr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact a
    · rfl
    · rfl
    · exact b
  · rintro ⟨m,l,h⟩
    have he := (cmp m l).mp h
    change y.val 0 0 = 0 ∧ y.val 1 1 = 0
    rw [he]
    exact ⟨rfl,rfl⟩

-- order
theorem order (T : Subgroup G) (hi : T.relIndex (normalizer T) = 2)
    (ho : Finite F → Nat.card T = (Nat.card F - 1)^2) (fin : Finite F) :
    Nat.card (normalizer (T : Set G)) = 2*(Nat.card F - 1)^2 := by
  rw [← relIndex_mul_card T (normalizer T), hi, inf_eq_left.mpr le_normalizer,ho fin]

theorem normaliserOfSplitTorus (hf : Large F) (g : G) {a b : F} {v w : Fin 2 → F}
    (hab : a ≠ b) (hv : v ≠ 0) (hw : w ≠ 0)
    (ha : g.val *ᵥ v = a • v) (hb : g.val *ᵥ w = b • w) :
    let T := centralizer {g}
    ∃ P : G, P.val = columns v w ∧ T = (D).map (MulAut.conj P).toMonoidHom ∧
      normalizer T = (normalizer (D : Set G)).map (MulAut.conj P).toMonoidHom ∧
      (∀ x : G, x ∈ normalizer D ↔ Monomial x) ∧
      (∀ x : G, x ∈ normalizer D ↔ x ∈ D ∨ ∃ t ∈ D, x = t*swap) ∧
      (∀ x : G, x ∈ normalizer T ↔ x ∈ T ∨ ∃ t ∈ T, x = t * MulAut.conj P swap) ∧
      T.relIndex (normalizer T) = 2 ∧
      (∀ x : G, x ∈ normalizer T ∧ x ∉ T ↔
        ∃ m l : F, x.val *ᵥ v = m • w ∧ x.val *ᵥ w = l • v) ∧
      (Finite F → Nat.card (normalizer (T : Set G)) = 2*(Nat.card F - 1)^2) := by
  obtain ⟨P,hp,_,ht,_,_,ho⟩ := splitTorus g hab hv hw ha hb
  obtain ⟨hn,hu,hi⟩ := normaliser hf P _ ht
  exact ⟨P,hp,ht,hn,monomialEntries hf,cosets hf,hu,hi,exchange hf P _ ht hp,order _ hi ho⟩

end
end Arche.Lessons.Linear.NormaliserOfSplitTorus
