import Arche.Lessons.Astra.ClaimsMeasure1.Cut

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsMeasure1.Octagon
noncomputable section

open Cut MeasureTheory Set
open scoped ENNReal

def vertex (x : C) (i : Fin 8) := x + -turn (i.val / 8)
def arc := turn '' Ioc 0 (1/8)

lemma avoid (B : Set C) (h : price B < 1/8) : ∃ x : C, ∀ i, vertex x i ∉ B := by
  rw [price_eq] at h
  by_contra! no
  let bad (i : Fin 8) := {x : C | vertex x i ∈ B}
  have eq (i : Fin 8) : volume (bad i) = volume B :=
    measure_preimage_add_right _ _ _
  have sub : (univ : Set C) ⊆ ⋃ i, bad i := fun x _ => mem_iUnion.mpr (no x)
  have le := (measure_mono sub).trans (measure_iUnion_fintype_le volume bad)
  simp only [UnitAddCircle.measure_univ,eq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at le
  exact h.not_ge ((ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by rwa [mul_comm]))

lemma test (t : ℝ) (ht : t ∈ Ioc 0 1) (i : Fin 8) :
    vertex (turn t) i ∈ arc ↔ i.val < 8*t ∧ 8*t ≤ (i.val:ℝ)+1 := by
  have bound : (i.val:ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,e⟩
    have eq : (turn (y + i.val/8)) = turn t := by
      rw [show turn (y + i.val/8) = turn y + turn (i.val/8) from AddCircle.coe_add _ _ _,e]
      simp [vertex]
    have same := (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (show y + i.val/8 ∈ Ioc 0 (0+1 : ℝ) from ⟨by positivity,by linarith⟩)
      (show t ∈ Ioc 0 (0+1 : ℝ) by simpa using ht)).mp eq
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨t - i.val/8,⟨by linarith,by linarith⟩,
      (AddCircle.coe_sub _ _ _).trans (sub_eq_add_neg _ _)⟩

lemma hit (x : C) : ∃! i, vertex x i ∈ arc := by
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ioc x
  have a := Nat.le_ceil (8*t)
  have b := Nat.ceil_lt_add_one (show 0 ≤ 8*t by linarith [ht.1])
  have c : ⌈8*t⌉₊ ≤ 8 := Nat.ceil_le.mpr (by norm_num;linarith [ht.2])
  have pos : 1 ≤ ⌈8*t⌉₊ := by
    by_contra! h
    rw [show ⌈8*t⌉₊ = 0 by omega] at a
    simp at a
    linarith [ht.1]
  let i : Fin 8 := ⟨⌈8*t⌉₊ - 1,by omega⟩
  have e : (i.val:ℝ) + 1 = ⌈8*t⌉₊ := by exact_mod_cast (show i.val+1=⌈8*t⌉₊ by simp [i,pos])
  refine ⟨i,(test t ht i).mpr ⟨by linarith,by linarith⟩,?_⟩
  intro j hj
  obtain ⟨l,r⟩ := (test t ht j).mp hj
  have p : j.val < i.val+1 := by exact_mod_cast (show (j.val:ℝ) < i.val+1 by linarith)
  have q : i.val < j.val+1 := by exact_mod_cast (show (i.val:ℝ) < j.val+1 by linarith)
  exact Fin.ext (by omega)

theorem certificate :
    (∀ B : Set C, price B < 1/8 → ∃ x : C, ∀ i, vertex x i ∉ B) ∧
    price arc = 1/8 ∧ ∀ x : C, ∃! i, vertex x i ∈ arc := by
  refine ⟨avoid,le_antisymm ?_ ?_,hit⟩
  · exact (real_cover _).trans (by rw [Real.volume_Ioc,sub_zero,ENNReal.ofReal_div_of_pos (by norm_num)];norm_num)
  · by_contra! h
    obtain ⟨x,hx⟩ := avoid arc h
    obtain ⟨i,hi,_⟩ := hit x
    exact hx i hi

end
end Arche.Lessons.Astra.ClaimsMeasure1.Octagon
