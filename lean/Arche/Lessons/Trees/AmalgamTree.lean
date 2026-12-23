import Mathlib

namespace Arche.Lessons.Trees.AmalgamTree

open Monoid PushoutI PushoutI.NormalWord SimpleGraph
variable {G : Bool → Type*} [∀ i, Group (G i)] {A : Type*} [Group A]
  (φ : ∀ i, A →* G i)
abbrev K (i : Bool) := (of (φ := φ) i).range
abbrev V := Σ i : Bool, PushoutI φ ⧸ K φ i
def v (i : Bool) (x : PushoutI φ) : V φ := ⟨i, x⟩

lemma same (i : Bool) (x y : PushoutI φ) :
    v φ i x = v φ i y ↔ x⁻¹*y ∈ K φ i := by
  simp [v, QuotientGroup.eq]

def graph : SimpleGraph (V φ) where
  Adj a b := ∃ i x, a = v φ i x ∧ b = v φ (!i) x
  symm := by
    constructor
    rintro a b ⟨i,x,rfl,rfl⟩
    exact ⟨!i,x,rfl,by simp⟩
  loopless := by
    constructor
    rintro a ⟨i,x,rfl,h⟩
    have e : i = !i := congrArg Sigma.fst h
    cases i <;> contradiction

lemma edge (x y : PushoutI φ) (inj : ∀ i, Function.Injective (φ i)) :
    (v φ false x = v φ false y ∧ v φ true x = v φ true y) ↔
      (x : PushoutI φ ⧸ (base φ).range) = ↑y := by
  rw [same,same,QuotientGroup.eq, ← inf_of_range_eq_base_range inj (show false ≠ true by decide)]
  rfl

lemma cross (x : PushoutI φ) (i j : Bool) :
    (graph φ).Reachable (v φ i x) (v φ j x) := by
  by_cases h : i = j
  · subst j; exact .refl _
  have e : j = !i := by cases i <;> cases j <;> simp_all
  exact Adj.reachable ⟨i,x,rfl,by rw [e]⟩

lemma connected : (graph φ).Connected := by
  have move (p x : PushoutI φ) (i j : Bool) :
      (graph φ).Reachable (v φ i x) (v φ j (x*p)) := by
    induction p using PushoutI.induction_on generalizing x i j with
    | of k g =>
      have e : v φ k x = v φ k (x * of k g) :=
        (same φ _ _ _).mpr (by rw [inv_mul_cancel_left]; exact ⟨g,rfl⟩)
      exact (cross φ x i k).trans (e.symm ▸ cross φ (x * of k g) k j :
        (graph φ).Reachable (v φ k x) (v φ j (x * of k g)))
    | base a =>
      have e : v φ i x = v φ i (x * base φ a) :=
        (same φ _ _ _).mpr (by rw [inv_mul_cancel_left]; exact ⟨φ i a,of_apply_eq_base φ i a⟩)
      exact e.symm ▸ cross φ (x * base φ a) i j
    | mul p q hp hq =>
      rw [← mul_assoc]
      exact (hp x i i).trans (hq _ i j)
  let : Nonempty (V φ) := ⟨v φ false 1⟩
  constructor
  rintro ⟨i,u⟩ ⟨j,w⟩
  induction u using QuotientGroup.induction_on with
  | _ x =>
    induction w using QuotientGroup.induction_on with
    | _ y => simpa only [mul_inv_cancel_left,v] using move (x⁻¹*y) x i j

-- Start just after the first edge xA. Each change of edge gives one
-- new letter, in the factor indexed by the intervening vertex.
lemma tracePath (d : Transversal φ) {a b : V φ} (p : (graph φ).Walk a b)
    (ht : p.IsTrail) (x : PushoutI φ) (i : Bool) (ha : a = v φ i x)
    (prev : s(v φ (!i) x,a) ∉ p.edges) :
    ∃ w : NormalWord d, b = v φ b.1 (x*w.prod) ∧ w.toList.length = p.length ∧
      (w.fstIdx = none ∨ w.fstIdx = some i) := by
  induction p generalizing x i with
  | nil =>
    rw [ha]
    exact ⟨empty, by rw [prod_empty,mul_one]; rfl, rfl, Or.inl rfl⟩
  | @cons a c b h p ih =>
    obtain ⟨j,y,aj,cj⟩ := h
    have ij : i = j := congrArg Sigma.fst (ha.symm.trans aj)
    subst j
    obtain ⟨g,hg⟩ := (same φ i x y).mp (ha.symm.trans aj)
    have xy : x * of i g = y := by rw [hg,mul_inv_cancel_left]
    have out : g ∉ (φ i).range := by
      rintro ⟨z,hz⟩
      have eq : v φ (!i) x = v φ (!i) y := (same φ _ _ _).mpr
        ⟨φ (!i) z, by rw [← hg, ← hz, of_apply_eq_base, of_apply_eq_base]⟩
      apply prev
      change s(v φ (!i) x,a) ∈ s(a,c) :: p.edges
      rw [eq, ← cj, Sym2.eq_swap]
      exact List.mem_cons_self
    have no := (List.nodup_cons.mp ht.edges_nodup).1
    obtain ⟨w,hw,len,first⟩ := ih ht.of_cons y (!i) cj (by
      rw [Bool.not_not, ← aj]; exact no)
    have diff : w.fstIdx ≠ some i := by
      rcases first with e|e <;> rw [e] <;> cases i <;> decide
    refine ⟨cons g w diff out, ?_, ?_, Or.inr rfl⟩
    · rw [prod_cons, ← mul_assoc, xy]; exact hw
    · change w.toList.length + 1 = p.length + 1
      rw [len]

lemma short (d : Transversal φ) (w : NormalWord d) (i : Bool)
    (h : w.prod ∈ K φ i) : w.toList.length ≤ 1 := by
  obtain ⟨g,hg⟩ := h
  by_cases h : g ∈ (φ i).range
  · obtain ⟨z,rfl⟩ := h
    have e : w = z • (empty : NormalWord d) := prod_injective
      (by rw [prod_base_smul,prod_empty,mul_one,← hg,of_apply_eq_base])
    rw [e]; exact Nat.zero_le _
  · have e : w = cons g empty (by exact nofun) h := prod_injective
      (by rw [prod_cons,prod_empty,mul_one,hg])
    rw [e]; exact le_rfl

/-- grp.trees.amalgam-tree.proof, connectedness and exclusion of cycles. -/
theorem tree (inj : ∀ i, Function.Injective (φ i)) : (graph φ).IsTree := by
  refine ⟨connected φ, ?_⟩
  obtain ⟨d⟩ := transversal_nonempty φ inj
  intro a p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons h p =>
    obtain ⟨i,x,ha,hb⟩ := h
    obtain ⟨w,hw,len,_⟩ := tracePath φ d p hp.isTrail.of_cons x (!i) hb (by
      rw [Bool.not_not, ← ha]; exact (List.nodup_cons.mp hp.edges_nodup).1)
    rw [ha] at hw
    have mem := (same φ i x (x*w.prod)).mp hw
    rw [inv_mul_cancel_left] at mem
    have := short φ d w i mem
    have bound := hp.isCircuit.three_le_length
    change 3 ≤ p.length + 1 at bound
    omega

instance action : MulAction (PushoutI φ) (V φ) where
  smul y a := ⟨a.1,y • a.2⟩
  one_smul := by rintro ⟨i,x⟩; change Sigma.mk (β := fun j => PushoutI φ ⧸ K φ j) i ((1 : PushoutI φ) • x) = _; rw [one_smul]
  mul_smul := by
    rintro y z ⟨i,x⟩
    change Sigma.mk (β := fun j => PushoutI φ ⧸ K φ j) i ((y*z) • x) = Sigma.mk (β := fun j => PushoutI φ ⧸ K φ j) i (y • z • x)
    rw [mul_smul]

/-- grp.trees.amalgam-tree.proof, translations and vertex stabilizers. -/
theorem translations (y : PushoutI φ) :
    (∀ a b, (graph φ).Adj a b → (graph φ).Adj (y • a) (y • b) ∧ y • a ≠ b) ∧
    (∀ i x, y • v φ i x = v φ i x ↔ x⁻¹*y*x ∈ K φ i) := by
  constructor
  · rintro a b ⟨i,x,rfl,rfl⟩
    refine ⟨⟨i,y*x,rfl,rfl⟩, fun h => ?_⟩
    have e : i = !i := congrArg Sigma.fst h
    cases i <;> contradiction
  · intro i x
    change v φ i (y*x) = v φ i x ↔ _
    rw [eq_comm,same,mul_assoc]

end Arche.Lessons.Trees.AmalgamTree
