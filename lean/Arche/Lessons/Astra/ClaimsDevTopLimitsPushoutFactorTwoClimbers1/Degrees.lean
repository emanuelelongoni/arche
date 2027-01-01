import Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Corner
import Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Trails
import Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Local
import Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Geometry
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Degrees
open Shared Set Trails Corner Local
open scoped Classical
variable {f g : ℝ → ℝ}

lemma formula (hf : Hill f) (hg : Hill g) (p : Pt) (eq : f p.1 = g p.2)
    (k : knot p.1 ∨ knot p.2) :
    degree (inc f g) (edges f g) p =
      (up f p.1).card * (up g p.2).card + (down f p.1).card * (down g p.2).card := by
  let A := (up f p.1) ×ˢ (up g p.2)
  let B := (down f p.1) ×ˢ (down g p.2)
  have U (e : Cell) : e ∈ A ↔ onCell f g p e ∧ f p.1 < top f g e := by
    simp only [A,Finset.mem_product,mem_up,onCell,top,lt_min_iff,eq]
    tauto
  have D (e : Cell) : e ∈ B ↔ onCell f g p e ∧ bot f g e < f p.1 := by
    simp only [B,Finset.mem_product,mem_down,onCell,bot,max_lt_iff,eq]
    tauto
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e a b
    obtain ⟨w,t⟩ := (U e).mp a
    have l := ((D e).mp b).2
    rcases (end_iff hf hg p e w).mpr k with r|r <;> linarith
  have split : (edges f g).filter (inc f g p) = A ∪ B := by
    ext e
    simp only [edges, Finset.mem_filter,Finset.mem_univ,true_and,inc,Finset.mem_union,U,D]
    by_cases w : onCell f g p e
    · have b := (end_iff hf hg p e w).mpr k
      rcases b with h|h <;> simp only [w,true_and,h] <;> grind
    · simp [w]
  rw [degree, split, Finset.card_union_of_disjoint dis]
  simp [A,B]

lemma inside {i : I} {x : ℝ} (hx : x ∈ seg i) : x ∈ Icc (0:ℝ) 3 := by
  fin_cases i <;> norm_num [seg] at hx ⊢ <;> constructor <;> linarith

lemma oddEnds (hf : Hill f) (hg : Hill g) :
    degree (inc f g) (edges f g) (0,0) = 1 ∧
    degree (inc f g) (edges f g) (3,3) = 1 := by
  constructor
  · rw [formula hf hg _ (hf.start.trans hg.start.symm) (.inl (.inl rfl))]
    have a := counts hf 0 (by norm_num)
    have b := counts hg 0 (by norm_num)
    norm_num [hf.start,hg.start] at a b
    simp [a,b]
  · rw [formula hf hg _ (hf.finish.trans hg.finish.symm) (.inl (.inr (.inr (.inr rfl))))]
    have a := counts hf 3 (by norm_num)
    have b := counts hg 3 (by norm_num)
    norm_num [hf.finish,hg.finish] at a b
    simp [a,b]

lemma parity (a b c d : ℕ) (u : a + b = 2) (v : c + d = 2) :
    Even (a*c+b*d) := by
  have : a ≤ 2 := by omega
  interval_cases a <;> rw [even_iff_two_dvd] <;> grind

lemma other (hf : Hill f) (hg : Hill g) (z : Pt) (h₀ : z ≠ (0,0)) (h₃ : z ≠ (3,3)) :
    Even (degree (inc f g) (edges f g) z) := by
  by_cases h : ∃ e, inc f g z e
  · obtain ⟨e,w,q⟩ := h
    have eq := w.2.2
    rw [formula hf hg _ eq ((end_iff hf hg _ _ w).mp q)]
    rcases counts hf z.1 (inside w.1) with ⟨x,a,_⟩|⟨x,a,_⟩|⟨a,b,c⟩ <;>
      rcases counts hg z.2 (inside w.2.1) with ⟨y,d,_⟩|⟨y,d,_⟩|⟨d,k,l⟩
    all_goals first | exact (h₀ (Prod.ext x y)).elim | exact (h₃ (Prod.ext x y)).elim |
      exact parity _ _ _ _ c l | linarith
  · push Not at h
    simp [degree,h]

lemma cover {x : ℝ} (h : x ∈ Icc (0:ℝ) 3) : ∃ i, x ∈ seg i := by
  by_cases a : x ≤ 1
  · exact ⟨0, by norm_num [seg]; exact ⟨h.1,a⟩⟩
  by_cases b : x ≤ 2
  · exact ⟨1, by norm_num [seg]; exact ⟨by linarith,b⟩⟩
  exact ⟨2, by norm_num [seg]; exact ⟨by linarith,h.2⟩⟩

lemma finite (hf : Hill f) (hg : Hill g) :
    {p : Pt | ∃ e, inc f g p e}.Finite := by
  suffices ∀ e, {p : Pt | inc f g p e}.Finite by
    simpa only [Set.iUnion_ofPred] using Set.finite_iUnion this
  intro e
  obtain ⟨a,b,c,d,_,_,r⟩ := Geometry.parametrization hf hg e
  apply (Set.finite_singleton (a*bot f g e+b,c*bot f g e+d) |>.insert
    (a*top f g e+b,c*top f g e+d)).subset
  rintro p ⟨w,h|h⟩
  · exact Or.inr ((r _ p).mp ⟨w,h⟩).2
  · exact Or.inl ((r _ p).mp ⟨w,h⟩).2

theorem certificate (hf : Hill f) (hg : Hill g) :
    (∀ p : Pt, (p.1 ∈ Icc (0:ℝ) 3 ∧ p.2 ∈ Icc (0:ℝ) 3 ∧ f p.1 = g p.2) ↔
      ∃ e, onCell f g p e) ∧
    (∀ e : Cell, ∃ a b c d : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ ∀ (h : ℝ) (p : Pt),
      onCell f g p e ∧ f p.1 = h ↔
        h ∈ Icc (bot f g e) (top f g e) ∧ p = (a*h+b,c*h+d)) ∧
    {p : Pt | ∃ e, inc f g p e}.Finite ∧
    (∀ e ∈ edges f g, ∃ x y, x ≠ y ∧ ∀ z, inc f g z e ↔ z = x ∨ z = y) ∧
    degree (inc f g) (edges f g) (0,0) = 1 ∧
    degree (inc f g) (edges f g) (3,3) = 1 ∧
    (∀ z, z ≠ (0,0) → z ≠ (3,3) → Even (degree (inc f g) (edges f g) z)) ∧
    ∀ x U, Trail (inc f g) (edges f g) (0,0) x U →
      (∀ e ∈ edges f g, e ∉ U → ∀ w, w ≠ x → inc f g x e → ¬ inc f g w e) →
      x = (3,3) := by
  obtain ⟨a,b⟩ := oddEnds hf hg
  refine ⟨?_,Geometry.parametrization hf hg,finite hf hg,Geometry.ends hf hg,a,b,other hf hg,
    fun _ _ => maximal (by norm_num) a b (other hf hg) (Geometry.ends hf hg)⟩
  intro p
  constructor
  · rintro ⟨x,y,r⟩
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨j,hj⟩ := cover y
    exact ⟨(i,j),hi,hj,r⟩
  · rintro ⟨_,x,y,r⟩
    exact ⟨inside x,inside y,r⟩

end Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Degrees
