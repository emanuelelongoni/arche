import Mathlib

namespace Arche.Lessons.Trees.AmalgamNormalForm

open Monoid PushoutI PushoutI.NormalWord
variable {G : Bool → Type*} [∀ i, Group (G i)] {A : Type*} [Group A]
  {φ : ∀ i, A →* G i} (d : Transversal φ)
open scoped Classical

-- Reconstruct the factor letter in the free product before taking its image.
noncomputable def raw (i : Bool) (w : NormalWord d) :=
  CoprodI.of (φ i w.head) • w.toWord

lemma update (i : Bool) (x : G i) (w : NormalWord d) :
    raw d i (x • w) = CoprodI.of x • raw d i w := by
  apply (CoprodI.Word.equivPair i).injective
  change (equivPair i (x • w)).toPair = _
  rw [summand_smul_def', Equiv.apply_symm_apply, CoprodI.Word.equivPair_smul_same]
  rfl

lemma rawProd (i : Bool) (w : NormalWord d) :
    ofCoprodI (φ := φ) (raw d i w).prod = w.prod := by
  rw [raw,CoprodI.Word.prod_smul,map_mul,ofCoprodI_of,of_apply_eq_base]
  rfl

-- The two factor actions use the pair coordinates (head, remaining tail).
lemma multiply (i : Bool) (x : G i) (w : NormalWord d) :
    (of (φ := φ) i x • w).prod = of i x * w.prod := by
  rw [of_smul_eq_smul, ← rawProd d i, update, CoprodI.Word.prod_smul, map_mul,
    ofCoprodI_of,rawProd]

lemma existsForm (p : PushoutI φ) : ∃ w : NormalWord d, w.prod = p := by
  have step (q : PushoutI φ) (w : NormalWord d) : (q • w).prod = q * w.prod := by
    induction q using PushoutI.induction_on generalizing w with
    | of i x => exact multiply d i x w
    | base a => exact prod_base_smul a w
    | mul x y hx hy => rw [mul_smul, hx, hy, mul_assoc]
  exact ⟨p • empty, by rw [step, prod_empty, mul_one]⟩

lemma agree (i : Bool) (a : A) (w : NormalWord d) :
    φ i a • w = { w with head := a * w.head } := by
  apply ext_smul i
  change raw d i (φ i a • w) = _
  rw [update,raw]
  simp only [map_mul,mul_smul]

noncomputable def act : PushoutI φ →* Function.End (NormalWord d) :=
  PushoutI.lift (fun _ => MulAction.toEndHom) MulAction.toEndHom (by
    intro i
    apply MonoidHom.ext
    intro a
    funext w
    exact agree d i a w)

lemma recover (w : NormalWord d) : act d w.prod empty = w := by
  induction w using consRecOn with
  | empty => rw [prod_empty, map_one]; rfl
  | cons i g w h hg hr hw ih =>
    rw [prod_cons,map_mul,show ∀ f g : Function.End (NormalWord d), (f*g) empty = f (g empty) from fun _ _ => rfl,ih]
    unfold act
    rw [lift_of]
    change g • w = _
    rw [cons_eq_smul,of_smul_eq_smul]
  | base a w hw ih =>
    change act d (a • w).prod empty = _
    rw [prod_base_smul,map_mul,show ∀ f g : Function.End (NormalWord d), (f*g) empty = f (g empty) from fun _ _ => rfl,ih]
    unfold act
    rw [lift_base]
    rfl

lemma uniqueForm : Function.Injective (prod : NormalWord d → PushoutI φ) := by
  intro u v h
  exact (recover d u).symm.trans ((congrArg (fun p => act d p empty) h).trans (recover d v))

/-- grp.trees.amalgam-normal-form.proof (a). -/
theorem normal (p : PushoutI φ) : ∃! w : NormalWord d, w.prod = p := by
  obtain ⟨w, rfl⟩ := existsForm d p
  exact ⟨w, rfl, fun _ h => uniqueForm d h⟩

def tags (w : NormalWord d) := w.toList.map Sigma.fst

lemma single (i : Bool) (x : G i) :
    ∃ w : NormalWord d, w.prod = of i x ∧
      (tags d w = [] ∨ tags d w = [i]) := by
  by_cases h : x ∈ (φ i).range
  · obtain ⟨a, rfl⟩ := h
    exact ⟨a • empty, by rw [prod_base_smul, prod_empty, mul_one, of_apply_eq_base], Or.inl rfl⟩
  · exact ⟨cons x empty (by exact nofun) h, by simp, Or.inr rfl⟩

include d in
/-- grp.trees.amalgam-normal-form.proof (b). -/
theorem factors (i j : Bool) (hne : i ≠ j) :
    Function.Injective (of (φ := φ) i) ∧
    (of i).range ⊓ (of j).range = (base φ).range := by
  constructor
  · intro x y he
    have eq := congrArg (· • (empty : NormalWord d)) he
    rw [summand_smul_def, summand_smul_def, EmbeddingLike.apply_eq_iff_eq] at eq
    exact mul_right_cancel (congrArg (fun p : Pair d i => p.head) eq)
  apply le_antisymm
  · rintro p ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨u, hu, tu⟩ := single d i x
    obtain ⟨v, hv, tv⟩ := single d j y
    have eq := uniqueForm d ((hu.trans hx).trans (hv.trans hy).symm)
    subst v
    have nil : tags d u = [] := by grind
    have hn : u.toList = [] := by simpa [tags] using nil
    exact ⟨u.head, by rw [← hx, ← hu]; simp [prod, CoprodI.Word.prod, hn]⟩
  · intro p hp
    obtain ⟨a, rfl⟩ := hp
    exact ⟨⟨φ i a, of_apply_eq_base φ i a⟩, ⟨φ j a, of_apply_eq_base φ j a⟩⟩

lemma reduce (w : CoprodI.Word G) (h : Reduced φ w) :
    ∃ u : NormalWord d, u.prod = ofCoprodI w.prod ∧ tags d u = w.toList.map Sigma.fst := by
  induction w using CoprodI.Word.consRecOn with
  | empty => exact ⟨empty, by simp, rfl⟩
  | cons i x w ht hx ih =>
    obtain ⟨u, hu, tu⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    have diff : u.fstIdx ≠ some i := by
      unfold tags at tu
      rwa [CoprodI.Word.fstIdx, ← List.head?_map, tu, List.head?_map]
    refine ⟨cons x u diff (h _ List.mem_cons_self), by simp [hu], ?_⟩
    exact congrArg (i :: ·) tu

/-- grp.trees.amalgam-normal-form.proof (c). -/
theorem reducedLength (w : CoprodI.Word G) (h : Reduced φ w) (hn : w.toList ≠ []) :
    ∃ u : NormalWord d, u.prod = ofCoprodI w.prod ∧ u.toList.length = w.toList.length ∧
      u.prod ∉ (base φ).range ∧ (2 ≤ w.toList.length → ∀ i, u.prod ∉ (of i).range) := by
  obtain ⟨u, hu, tu⟩ := reduce d w h
  have len : (tags d u).length = w.toList.length := by simp [tu]
  refine ⟨u, hu, by simpa [tags] using len, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have eq : a • (empty : NormalWord d) = u :=
      uniqueForm d (by rw [prod_base_smul, prod_empty, mul_one, ha])
    rw [← eq] at len
    exact hn (List.length_eq_zero_iff.mp len.symm)
  · rintro hl i ⟨x, hx⟩
    obtain ⟨v, hv, tv⟩ := single d i x
    rw [← uniqueForm d (hv.trans hx)] at len
    rcases tv with t | t <;> rw [t] at len <;> simp at len <;> omega

end Arche.Lessons.Trees.AmalgamNormalForm
