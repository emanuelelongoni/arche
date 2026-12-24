import Mathlib

namespace Arche.Lessons.ModularForms.E8
noncomputable section
abbrev V := Fin 8 → ℝ
def h : V := fun _ => 1/2
def grid (x : V) := ∀ i, ∃ a : ℤ, x i = a
def evenSum (x : V) := ∃ a : ℤ, ∑ i, x i = 2 * (a : ℝ)
def D (x : V) := grid x ∧ evenSum x
def E (x : V) := (grid x ∨ ∀ i, ∃ a : ℤ, x i = 1/2 + a) ∧ evenSum x

lemma sum_h : ∑ i, h i = 4 := by norm_num [h]

lemma cosets (x : V) : E x ↔ D x ∨ D (x - h) := by
  constructor
  · rintro ⟨g|g,a,ha⟩
    · exact Or.inl ⟨g,a,ha⟩
    right
    refine ⟨fun i => ?_,a-2,?_⟩
    · obtain ⟨b,hb⟩ := g i
      exact ⟨b, by simp [hb,h]⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_h, ha]
      push_cast
      ring
  · rintro (⟨g,s⟩|⟨g,a,ha⟩)
    · exact ⟨Or.inl g,s⟩
    refine ⟨Or.inr (fun i => ?_),a+2,?_⟩
    · obtain ⟨b,hb⟩ := g i
      simp only [Pi.sub_apply,h] at hb
      exact ⟨b, by linarith⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_h] at ha
      push_cast
      linarith

lemma twice : D (h+h) := by
  refine ⟨fun i => ⟨1,by norm_num [h]⟩,4,?_⟩
  norm_num [Pi.add_apply, Finset.sum_add_distrib, sum_h]

lemma subD {x y : V} (hx : D x) (hy : D y) : D (x-y) := by
  obtain ⟨g,a,ha⟩ := hx
  obtain ⟨f,b,hb⟩ := hy
  refine ⟨fun i => ?_,a-b,?_⟩
  · obtain ⟨c,hc⟩ := g i
    obtain ⟨d,hd⟩ := f i
    exact ⟨c-d,by simp [hc,hd]⟩
  · simp [Finset.sum_sub_distrib,ha,hb,mul_sub]

def latticeGroup : AddSubgroup V where
  carrier := {x | E x}
  zero_mem' := ⟨Or.inl (fun _ => ⟨0,by simp⟩),0,by simp⟩
  add_mem' := by
    have zero : D 0 := ⟨fun _ => ⟨0,by simp⟩,0,by simp⟩
    have add {x y} (a : D x) (b : D y) : D (x+y) := by
      simpa using subD a (subD zero b)
    intro x y hx hy
    apply (cosets _).mpr
    rcases (cosets x).mp hx with a|a <;> rcases (cosets y).mp hy with b|b
    · exact Or.inl (add a b)
    · right
      rw [add_sub_assoc]
      exact add a b
    · right
      rw [add_comm,add_sub_assoc]
      exact add b a
    · left
      convert add (add a b) twice using 1
      abel
  neg_mem' := by
    intro x hx
    have zero : D 0 := ⟨fun _ => ⟨0,by simp⟩,0,by simp⟩
    apply (cosets _).mpr
    rcases (cosets x).mp hx with a|a
    · left
      simpa using subD zero a
    · right
      convert subD (subD zero a) twice using 1
      abel

def e : V := Pi.single 0 1

/-- nt.modforms.e8.proof, step 1. Each ambient group consists of
two distinct cosets of D, represented by 0 and e or by 0 and h. -/
theorem indices :
    (∀ x, grid x ↔ D x ∨ D (x-e)) ∧ ¬ D e ∧
    (∀ x, E x ↔ D x ∨ D (x-h)) ∧ ¬ D h := by
  have ge : grid e := by
    intro i
    exact ⟨if i = 0 then 1 else 0, by simp [e,Pi.single_apply]⟩
  have se : ∑ i, e i = 1 := by simp [e,Pi.single_apply]
  refine ⟨?_,?_,cosets,?_⟩
  · intro x
    constructor
    · intro gx
      choose v hv using gx
      have total : ∑ i, x i = ((∑ i, v i : ℤ) : ℝ) := by simp [hv]
      rcases Int.even_or_odd (∑ i, v i) with ⟨a,ha⟩|⟨a,ha⟩
      · left
        refine ⟨fun i => ⟨v i,hv i⟩,a,?_⟩
        rw [total,ha]
        push_cast
        ring
      · right
        refine ⟨fun i => ?_,a,?_⟩
        · obtain ⟨b,hb⟩ := ge i
          exact ⟨v i-b,by simp [hv,hb]⟩
        · simp only [Pi.sub_apply,Finset.sum_sub_distrib,se,total,ha]
          push_cast
          ring
    · rintro (d|d)
      · exact d.1
      intro i
      obtain ⟨a,ha⟩ := d.1 i
      obtain ⟨b,hb⟩ := ge i
      simp only [Pi.sub_apply] at ha
      exact ⟨a+b,by push_cast; linarith⟩
  · rintro ⟨_,a,ha⟩
    rw [se] at ha
    have : (1 : ℤ) = 2*a := by exact_mod_cast ha
    omega
  · intro d
    obtain ⟨a,ha⟩ := d.1 0
    have : (1 : ℝ) = 2*a := by unfold h at ha; linarith
    have : (1 : ℤ) = 2*a := by exact_mod_cast this
    omega

lemma evenD {x : V} (hx : D x) : ∃ k : ℤ, x ⬝ᵥ x = 2 * (k : ℝ) := by
  obtain ⟨g,a,ha⟩ := hx
  choose v hv using g
  choose b hb using fun i => Int.even_mul_pred_self (v i)
  refine ⟨a + ∑ i, b i, ?_⟩
  have term (i) : x i * x i = x i + 2 * (b i : ℝ) := by
    have e : (v i : ℝ) * (v i - 1) = b i + (b i : ℝ) := by exact_mod_cast hb i
    rw [hv]
    linarith
  simp only [dotProduct,term,Finset.sum_add_distrib,← Finset.mul_sum,ha]
  push_cast
  ring

lemma evenE {x : V} (hx : E x) : ∃ k : ℤ, x ⬝ᵥ x = 2 * (k : ℝ) := by
  rcases (cosets x).mp hx with d|d
  · exact evenD d
  let y := x-h
  obtain ⟨a,ha⟩ := d.2
  obtain ⟨b,hb⟩ := evenD d
  have yh : y ⬝ᵥ h = (a : ℝ) := by
    change ∑ i, y i = _ at ha
    simp [dotProduct,h,← Finset.sum_mul,ha]
    ring
  have hh : h ⬝ᵥ h = 2 := by norm_num [dotProduct,h]
  change y ⬝ᵥ y = _ at hb
  refine ⟨b+a+1,?_⟩
  rw [show x = y+h by simp [y],add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm h y,hh,yh,hb]
  push_cast
  ring

/-- nt.modforms.e8.proof, step 1. Even norms and integral pairings by polarization. -/
theorem integral (x y : V) (hx : E x) (hy : E y) :
    (∃ k : ℤ, x ⬝ᵥ x = 2 * (k : ℝ)) ∧ ∃ k : ℤ, x ⬝ᵥ y = k := by
  refine ⟨evenE hx,?_⟩
  have hxy : E (x+y) := latticeGroup.add_mem hx hy
  obtain ⟨a,ha⟩ := evenE hx
  obtain ⟨b,hb⟩ := evenE hy
  obtain ⟨c,hc⟩ := evenE hxy
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x] at hc
  refine ⟨c-a-b,?_⟩
  push_cast
  linarith

end
end Arche.Lessons.ModularForms.E8
