import Arche.Lessons.ModelsOfSetTheory.Shared
import TauCeti.ModelTheory.SetTheory.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.ModelTheory.Encoding

namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Levels
open ZFSet FirstOrder Language Cardinal Order Arche.Lessons.ModelsOfSetTheory
universe u
noncomputable section

def Def (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => Dfb (M := A) Set.univ fun v : Fin 1 → A => (v 0).1 ∈ y) (powerset A)

lemma mem_Def {A y : ZFSet.{u}} : y ∈ Def A ↔
    y ⊆ A ∧ Dfb (M := A) Set.univ (fun v : Fin 1 → A => (v 0).1 ∈ y) := by
  rw [Def, mem_sep, mem_powerset]

lemma subset_Def {A : ZFSet.{u}} (h : A.IsTransitive) : A ⊆ Def A := by
  intro y hy
  exact mem_Def.mpr ⟨h y hy,Dfb.mem (DfbF.proj 0) (DfbF.const (a := (⟨y,hy⟩ : A)) trivial)⟩

def L (o : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ a : Set.Iio o, Def (L a)
termination_by o
decreasing_by exact a.property

lemma mem_L {o : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ L o ↔ ∃ a < o, x ∈ Def (L a) := by rw [L]; simp

lemma mono : Monotone L.{u} := by
  intro o b h x hx
  obtain ⟨a,ha,hx⟩ := mem_L.mp hx
  exact mem_L.mpr ⟨a,ha.trans_le h,hx⟩

lemma transitive (o : Ordinal.{u}) : (L o).IsTransitive := by
  intro y hy
  obtain ⟨a,ha,hy⟩ := mem_L.mp hy
  exact fun _ hx => mono ha.le ((mem_Def.mp hy).1 hx)

lemma succ_L (o : Ordinal.{u}) : L (o+1) = Def (L o) := by
  apply ZFSet.ext
  intro x
  refine ⟨fun hx => ?_,fun h => mem_L.mpr ⟨o,lt_add_one _,h⟩⟩
  obtain ⟨a,ha,hx⟩ := mem_L.mp hx
  rcases (Order.lt_succ_iff.mp ha).eq_or_lt with rfl|h
  · assumption
  · exact subset_Def (transitive o) (mem_L.mpr ⟨a,h,hx⟩)

lemma continuous {o : Ordinal.{u}} (ho : IsSuccLimit o) (x : ZFSet.{u}) (hx : x ∈ L o) :
    ∃ a < o, x ∈ L a := by
  obtain ⟨a,ha,hx⟩ := mem_L.mp hx
  exact ⟨a+1, ho.succ_lt ha, (succ_L a).symm ▸ hx⟩

lemma subset_V (o : Ordinal.{u}) : L o ⊆ V_ o := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_L.mp hx
  exact mem_vonNeumann'.mpr ⟨a,ha,fun _ h => subset_V a ((mem_Def.mp hx).1 h)⟩
termination_by o

lemma ordinals (o : Ordinal.{u}) : o.toZFSet ⊆ L o := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  refine mem_L.mpr ⟨a,ha,mem_Def.mpr ⟨ordinals a,?_⟩⟩
  apply Dfb.congr (p := fun v : Fin 1 → L a => (v 0).1.IsOrdinal)
  · apply Set.Definable.mono (A := ∅) _ (Set.empty_subset _)
    refine Set.empty_definable_iff.mpr ⟨Language.set.isOrdinalFormula,?_⟩
    exact Set.ext fun v => ((transitive a).realize_isOrdinalFormula v).symm
  · intro v
    refine ⟨(isOrdinal_toZFSet a).mem,fun h => ?_⟩
    exact Ordinal.mem_toZFSet_iff.mpr ⟨_,mem_vonNeumann.mp (subset_V a (v 0).2),h.toZFSet_rank_eq⟩
termination_by o

abbrev Code (n : ℕ) := Language.set.Formula (Fin n ⊕ Fin 1)

private theorem codeCount (n : ℕ) : Countable (Code n) := by
  have : Countable Language.set.Symbols := by
    have : ∀ n, Countable (Language.set.Relations n) := fun n => Finite.to_countable
    have : ∀ n, Countable (Language.set.Functions n) := fun n =>
      inferInstanceAs (Countable Empty)
    exact inferInstanceAs (Countable ((Σ n, Language.set.Functions n) ⊕
      Σ n, Language.set.Relations n))
  unfold Code
  infer_instance

private def number (n : ℕ) : ℕ → Code n :=
  have := codeCount n
  (exists_surjective_nat (Code n)).choose

private lemma onto (n : ℕ) : Function.Surjective (number n) :=
  have := codeCount n
  (exists_surjective_nat (Code n)).choose_spec

def eval (A : ZFSet.{u}) {n : ℕ} (φ : Code n) (p : Fin n → A) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∃ h : y ∈ A, φ.Realize (Sum.elim p (fun _ => (⟨y,h⟩ : A)))) A

lemma eval_mem (A : ZFSet.{u}) {n : ℕ} (φ : Code n) (p : Fin n → A) (y : A) :
    y.val ∈ eval A φ p ↔ φ.Realize (Sum.elim p (fun _ => y)) := by
  rw [eval,mem_sep]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨y.property,y.property,h⟩⟩

lemma eval_Def (A : ZFSet.{u}) {n : ℕ} (φ : Code n) (p : Fin n → A) : eval A φ p ∈ Def A := by
  apply mem_Def.mpr
  refine ⟨fun _ h => (mem_sep.mp h).1,Set.definable_iff_exists_formula_sum.mpr ?_⟩
  refine ⟨φ.relabel (Sum.map (fun i => ⟨p i,trivial⟩) id),Set.ext fun v => ?_⟩
  change (v 0).val ∈ eval A φ p ↔ _
  simp only [Set.mem_ofPred_eq,Formula.realize_relabel,eval_mem]
  apply iff_of_eq; congr 1
  funext i
  rcases i with i|i
  · rfl
  · fin_cases i; rfl

lemma realizes (A : ZFSet.{u}) (x : Def A) :
    ∃ n, ∃ φ : Code n, ∃ p : Fin n → A, eval A φ p = x.val := by
  obtain ⟨hs,h⟩ := mem_Def.mp x.property
  obtain ⟨s,_,hs'⟩ := Set.definable_iff_finitely_definable.mp h
  obtain ⟨φ,hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs'
  let e := Fintype.equivFin ↥s
  let p := fun i => (e.symm i).val
  refine ⟨_,φ.relabel (Sum.map e id),p,ZFSet.ext fun y => ?_⟩
  by_cases hy : y ∈ A
  · let z : A := ⟨y,hy⟩
    change z.val ∈ _ ↔ z.val ∈ x.val
    rw [eval_mem, Formula.realize_relabel]
    have he := Set.ext_iff.mp hφ (fun _ => z)
    simp only [Set.mem_ofPred_eq] at he
    rw [he]
    apply iff_of_eq; congr 1
    funext j
    rcases j with j|j
    · simp [p]
    · rfl
  · exact iff_of_false (fun h => hy (mem_sep.mp h).1) (fun h => hy (hs h))

def decode (A : ZFSet.{u}) (c : ℕ × List ↥A) : ↥(Def A) :=
  ⟨eval A (number c.2.length c.1) c.2.get,eval_Def _ _ _⟩

lemma surj (A : ZFSet.{u}) : Function.Surjective (decode A) := by
  intro x
  obtain ⟨n,φ,p,h⟩ := realizes A x
  obtain ⟨i,rfl⟩ := onto n φ
  refine ⟨(i,List.ofFn p),Subtype.ext ?_⟩
  change eval A (number (List.ofFn p).length i) (List.ofFn p).get = _
  rw [← h]
  have hh : ∀ (l : List ↥A), ∀ (e : l.length = n),
      (∀ j : Fin l.length, l.get j = p (j.cast e)) →
      eval A (number l.length i) l.get = eval A (number n i) p := by
    intro l e
    subst n
    intro eq
    rw [show l.get = p from funext eq]
  exact hh _ (List.length_ofFn) (by simp; intro j; rfl)

theorem def_size (A : ZFSet.{u}) : (Def A).card ≤ max ℵ₀ A.card := by
  rw [← lift_le.{u+1}, ← cardinalMk_coe_sort]
  apply (mk_le_of_surjective (surj A)).trans
  rcases isEmpty_or_nonempty ↥A with h|h
  · exact mk_le_aleph0.trans (by rw [lift_max,lift_aleph0]; exact le_max_left _ _)
  rw [mk_prod,mk_nat, mk_list_eq_max_mk_aleph0,cardinalMk_coe_sort]
  simp only [lift_max,lift_aleph0,lift_lift]
  rw [max_comm _ ℵ₀]
  apply (mul_le_max_of_aleph0_le_left le_rfl).trans
  exact max_le (le_max_left _ _) le_rfl

theorem upper (o : Ordinal.{u}) : (L o).card ≤ max ℵ₀ o.card := by
  rw [L, ← lift_le.{u+1}]
  apply lift_card_iUnion_le_sum_card.trans
  refine (sum_le_sum _ (fun _ : Set.Iio o => max ℵ₀ o.card) (fun i =>
    (def_size _).trans ((max_le (le_max_left _ _) ((upper i.val).trans
      (max_le_max_left _ (Ordinal.card_le_card i.property.le))))))).trans ?_
  rw [sum_const,Ordinal.cardinalMk_Iio]
  simp only [lift_lift, lift_max, lift_aleph0]
  apply (mul_le_max_of_aleph0_le_right (le_max_left _ _)).trans
  exact max_le (le_max_right _ _) le_rfl
termination_by o
decreasing_by exact i.property

theorem stage_size (o : Ordinal.{u}) (h : ℵ₀ ≤ o.card) : (L o).card = o.card :=
  le_antisymm ((upper o).trans (max_eq_right h).le)
    (by simpa using card_mono (ordinals o))

theorem finite_stage (n : ℕ) : (L (n : Ordinal.{u})).card < ℵ₀ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,show L 0 = ∅ by ext; simp [mem_L],ZFSet.card_empty]
    exact aleph0_pos
  | succ n ih =>
    rw [Nat.cast_succ,succ_L]
    apply (card_mono (show Def (L (n : Ordinal.{u})) ⊆ powerset (L n) from
      fun _ hx => (mem_sep.mp hx).1)).trans_lt
    rw [card_powerset]
    exact power_lt_aleph0 (by simp) ih

theorem omega_size : (L (Ordinal.omega0.{u})).card = ℵ₀ := by
  rw [stage_size _ (by simp),Ordinal.card_omega0]

lemma cantor_step {κ : Cardinal.{u}} (h : 2^κ ≤ succ κ) : 2^κ = succ κ :=
  le_antisymm h (succ_le_of_lt (Cardinal.cantor κ))

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Levels
