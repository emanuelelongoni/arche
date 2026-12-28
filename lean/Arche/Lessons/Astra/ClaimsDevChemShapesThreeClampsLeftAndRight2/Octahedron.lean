import Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Geometry

namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Octahedron
open Arche.Lessons.Linear.RotationGroupsOfSolids Matrix
noncomputable section
local notation "V" => Fin 3 → ℝ
local notation "G" => Rot oct
local notation "X" => e 0
local notation "Y" => e 1
local notation "Z" => e 2

abbrev Arrangement := Set (Fin 3 → ℝ) × Set (Set (Fin 3 → ℝ))

def place (a b p q r s : V) : Arrangement :=
  ( {a,b}, {{p,q},{r,s}} )

-- Each unordered pair in the second set is a clamp. The six entries
-- cover the six vertices, hence there can be no repeated entries.
def Valid (opposite : Bool) (A : Arrangement) : Prop :=
  ∃ a b p q r s : V, A = place a b p q r s ∧
    oct = {a,b,p,q,r,s} ∧ p ⬝ᵥ q = 0 ∧ r ⬝ᵥ s = 0 ∧
    (if opposite then b = -a else a ⬝ᵥ b = 0)

def turnBy (g : G) (A : Arrangement) : Arrangement :=
  (g.val.val.mulVec '' A.1, Set.image g.val.val.mulVec '' A.2)

def orbitOf (A : Arrangement) := Set.range (fun g : G => turnBy g A)
def forms (opposite : Bool) := orbitOf '' {A | Valid opposite A}

lemma turnPlace (g : G) (a b p q r s : V) :
    turnBy g (place a b p q r s) =
    place (g.val.val *ᵥ a) (g.val.val *ᵥ b) (g.val.val *ᵥ p) (g.val.val *ᵥ q)
      (g.val.val *ᵥ r) (g.val.val *ᵥ s) := by simp [turnBy, place]

lemma turnEq (g : G) (A : Arrangement) : orbitOf A = orbitOf (turnBy g A) := by
  have h (k : G) : turnBy k (turnBy g A) = turnBy (k*g) A := by
    have e1 : k.val.val.mulVec ∘ g.val.val.mulVec = (k*g).val.val.mulVec :=
      funext fun v => mulVec_mulVec v _ _
    have e2 : Set.image k.val.val.mulVec ∘ Set.image g.val.val.mulVec =
        Set.image (k*g).val.val.mulVec := by
      funext t
      simp only [Function.comp_apply, Set.image_image]
      exact congrArg (fun f => f '' t) e1
    simp only [turnBy, ← Set.image_comp, e1, e2]
  exact Set.ext fun B => ⟨fun ⟨k,hk⟩ => ⟨k*g⁻¹, by simp [h,hk]⟩,
    fun ⟨k,hk⟩ => ⟨k*g, (h k).symm.trans hk⟩⟩

lemma turnCover (g : G) {a b p q r s : V} (h : oct = {a,b,p,q,r,s}) :
    oct = {g.val.val *ᵥ a, g.val.val *ᵥ b, g.val.val *ᵥ p, g.val.val *ᵥ q,
      g.val.val *ᵥ r, g.val.val *ᵥ s} := by
  have k := ((memRot _ _).mp g.property).symm
  replace k := k.trans (congrArg (Set.image g.val.val.mulVec) h)
  simpa only [Set.image_insert_eq, Set.image_singleton] using k

lemma corners : oct = {X,-X,Y,-Y,Z,-Z} := by
  ext v
  simp only [oct, Set.mem_ofPred_eq, Fin.exists_fin_succ, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  simp [or_assoc]

lemma distinct : X ≠ -X ∧ X ≠ Y ∧ X ≠ -Y ∧ X ≠ Z ∧ X ≠ -Z ∧
    -X ≠ Y ∧ -X ≠ -Y ∧ -X ≠ Z ∧ -X ≠ -Z ∧ Y ≠ -Y ∧ Y ≠ Z ∧ Y ≠ -Z ∧
    -Y ≠ Z ∧ -Y ≠ -Z ∧ Z ≠ -Z := by
  norm_num [funext_iff, Fin.forall_fin_succ, e, Pi.single_apply]

def transForm := place Z (-Z) X Y (-X) (-Y)
def leftForm := place X Y (-X) Z (-Y) (-Z)
def rightForm := place X Y (-X) (-Z) (-Y) Z

lemma validForms : Valid true transForm ∧ Valid false leftForm ∧ Valid false rightForm := by
  refine ⟨⟨Z,-Z,X,Y,-X,-Y,rfl,?_,?_,?_,rfl⟩,⟨X,Y,-X,Z,-Y,-Z,rfl,?_,?_,?_,?_⟩,
    ⟨X,Y,-X,-Z,-Y,Z,rfl,?_,?_,?_,?_⟩⟩
  all_goals first | (rw [corners]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
                  | norm_num [e, dotProduct, Fin.sum_univ_succ, Pi.single_apply]

lemma transNormal {a r s : V} (h : oct = {a,-a,X,Y,r,s}) :
    place a (-a) X Y r s = transForm := by
  have hc : ∀ v ∈ oct, v = a ∨ v = -a ∨ v = X ∨ v = Y ∨ v = r ∨ v = s := by
    rw [h]
    simp
  have h₁ := hc Z (by rw [corners]; simp)
  have h₂ := hc (-Z) (by rw [corners]; simp)
  have h₃ := hc (-X) (by rw [corners]; simp)
  have h₄ := hc (-Y) (by rw [corners]; simp)
  have hd := distinct
  have ha : a = Z ∨ a = -Z := by grind
  have hr : r = -X ∧ s = -Y ∨ r = -Y ∧ s = -X := by grind
  rcases ha with rfl|rfl <;> rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [transForm,place,neg_neg,Set.pair_comm]

lemma cisNormal {p q r s : V} (h : oct = {X,Y,p,q,r,s})
    (hp : p ⬝ᵥ q = 0) (hr : r ⬝ᵥ s = 0) :
    place X Y p q r s = leftForm ∨ place X Y p q r s = rightForm := by
  have hc : ∀ v ∈ oct, v = X ∨ v = Y ∨ v = p ∨ v = q ∨ v = r ∨ v = s := by
    rw [h]
    simp
  have h₁ := hc Z (by rw [corners]; simp)
  have h₂ := hc (-Z) (by rw [corners]; simp)
  have h₃ := hc (-X) (by rw [corners]; simp)
  have h₄ := hc (-Y) (by rw [corners]; simp)
  have hd := distinct
  have hn : Z ⬝ᵥ (-Z) ≠ 0 ∧ (-Z) ⬝ᵥ Z ≠ 0 := by
    norm_num [e, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  have hs (a b : V) : ({a,b} : Set (Fin 3 → ℝ)) = {b,a} := Set.pair_comm _ _
  have ht (a b : Set (Fin 3 → ℝ)) : ({a,b} : Set (Set (Fin 3 → ℝ))) = {b,a} :=
    Set.pair_comm _ _
  unfold leftForm rightForm place
  grind

lemma normalized (b : Bool) {A : Arrangement} (ha : Valid b A) :
    if b then orbitOf A = orbitOf transForm
    else orbitOf A = orbitOf leftForm ∨ orbitOf A = orbitOf rightForm := by
  have hx : X ∈ oct := ⟨0,.inl rfl⟩
  have hy : Y ∈ oct := ⟨1,.inl rfl⟩
  have he : X ⬝ᵥ Y = 0 := by norm_num [e, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  obtain ⟨u,v,p,q,r,s,rfl,h,hp,hr,hb⟩ := ha
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hb ⊢
  · obtain ⟨g,⟨gu,gv⟩,_⟩ := Geometry.sharp (by rw [h]; simp) (by rw [h]; simp) hx hy hb he
    have k := turnCover g h
    rw [gu,gv] at k
    rw [turnEq g, turnPlace,gu,gv]
    rcases cisNormal k ((dot g.val p q).trans hp) ((dot g.val r s).trans hr) with h'|h'
    · exact .inl (congrArg orbitOf h')
    · exact .inr (congrArg orbitOf h')
  · subst v
    obtain ⟨g,⟨gp,gq⟩,_⟩ := Geometry.sharp (by rw [h]; simp) (by rw [h]; simp) hx hy hp he
    have k := turnCover g h
    rw [gp,gq,mulVec_neg] at k
    rw [turnEq g, turnPlace,gp,gq,mulVec_neg,transNormal k]

lemma detCols (g : G) :
    (cols (g.val.val *ᵥ X) (g.val.val *ᵥ Y) (g.val.val *ᵥ Z)).det = 1 := by
  suffices cols (g.val.val *ᵥ X) (g.val.val *ᵥ Y) (g.val.val *ᵥ Z) = g.val.val by
    rw [this]
    exact (mem_specialOrthogonalGroup_iff.mp g.val.property).2
  ext i j
  fin_cases j <;> simp [cols, e]

lemma separate : orbitOf leftForm ≠ orbitOf rightForm := by
  intro h
  have hmem : rightForm ∈ orbitOf rightForm := by
    refine ⟨1, ?_⟩
    change turnBy 1 rightForm = _
    rw [rightForm,turnPlace]
    change place ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ _) (1 *ᵥ _) (1 *ᵥ _)
      (1 *ᵥ _) (1 *ᵥ _) (1 *ᵥ _) = _
    simp
  rw [← h] at hmem
  obtain ⟨g,hg⟩ := hmem
  change turnBy g leftForm = rightForm at hg
  rw [leftForm, rightForm, turnPlace] at hg
  simp only [place, Prod.mk.injEq, Set.pair_eq_pair_iff, mulVec_neg] at hg
  have hd := distinct
  have hd1 : (cols X Y (-Z)).det ≠ 1 := by
    norm_num [cols, det_fin_three,e,Pi.single_apply]
  have hd2 : (cols Y X Z).det ≠ 1 := by
    norm_num [cols, det_fin_three,e,Pi.single_apply]
  have det := detCols g
  grind

theorem certificate : Nat.card (Rot oct) = 24 ∧
    (forms true).ncard = 1 ∧ (forms false).ncard = 2 := by
  have ht : forms true = {orbitOf transForm} := by
    ext B
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact normalized true hA
    · rintro (rfl : B = orbitOf transForm)
      exact ⟨_,validForms.1,rfl⟩
  have hc : forms false = {orbitOf leftForm,orbitOf rightForm} := by
    ext B
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact normalized false hA
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl|rfl)
      · exact ⟨_,validForms.2.1,rfl⟩
      · exact ⟨_,validForms.2.2,rfl⟩
  rw [ht,hc]
  exact ⟨Geometry.card,Set.ncard_singleton _,Set.ncard_pair separate⟩
end
end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Octahedron
