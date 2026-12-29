import Arche.Lessons.Simplicial.Torus
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns1.Cuts
open Arche.Lessons.Simplicial.Torus Module
noncomputable section

abbrev T := Fin 7 × Fin 2
def whole : Triangles := (fun _ => 1,fun _ => -1)

lemma kernel (t : Triangles) : faces t = 0 ↔ ∃ r : ℤ, t = r • whole := by
  rcases t with ⟨x,y⟩
  change (x + S (S y), S x + y, -x - y) = ((0:V),0,0) ↔ _
  rw [Prod.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,k⟩
    have yy := (sub_eq_zero.mp k).symm
    rw [yy,← sub_eq_add_neg] at h
    have hx := (constant x).mp (sub_eq_zero.mp h)
    refine ⟨x 0,Prod.ext ?_ ?_⟩
    · ext i; simpa [whole] using congrFun hx i
    · ext i; simp [whole, yy, congrFun hx i]
  · rintro ⟨r,h⟩
    rw [Prod.mk.injEq] at h
    simp only [h.1,h.2,whole]
    exact ⟨by ext i; simp [S],by ext i; simp [S],by ext i; simp⟩

/-- k is the set of removed triangles. Extend by zero at the removed indices. -/
abbrev Remaining (k : Finset T) := {i : T // i ∉ k} → ℤ
def extend (k : Finset T) : Remaining k →ₗ[ℤ] Triangles where
  toFun t := (fun i => if h : (i,0) ∉ k then t ⟨(i,0),h⟩ else 0,
              fun i => if h : (i,1) ∉ k then t ⟨(i,1),h⟩ else 0)
  map_add' u v := by ext i <;> simp <;> split <;> simp
  map_smul' r u := by ext i <;> simp

def bd (k : Finset T) := d₂.comp (extend k)
abbrev H1 (k : Finset T) := LinearMap.ker d₁ ⧸ LinearMap.range (bd k)
abbrev H2 (k : Finset T) := LinearMap.ker (bd k)

lemma inject {k : Finset T} (hk : k.Nonempty) : Function.Injective (bd k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t h
  have hf : faces (extend k t) = 0 := congrArg Subtype.val h
  obtain ⟨r,hr⟩ := (kernel _).mp hf
  obtain ⟨⟨i,j⟩,hi⟩ := hk
  have rz : r = 0 := by
    fin_cases j
    · change (i,0) ∈ k at hi
      simpa [extend,whole,hi] using (congrFun (congrArg Prod.fst hr) i).symm
    · change (i,1) ∈ k at hi
      simpa [extend,whole,hi] using (congrFun (congrArg Prod.snd hr) i).symm
  rw [rz,zero_smul] at hr
  ext ⟨⟨a,b⟩,h⟩
  fin_cases b
  · change (a,0) ∉ k at h
    simpa [extend,h] using congrFun (congrArg Prod.fst hr) a
  · change (a,1) ∉ k at h
    simpa [extend,h] using congrFun (congrArg Prod.snd hr) a

lemma one (i : T) : LinearMap.range (bd {i}) = LinearMap.range d₂ := by
  apply le_antisymm (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨t,rfl⟩
  let r := if i.2 = 0 then t.1 i.1 else -t.2 i.1
  let u := t - r • whole
  have h : faces u = faces t := by
    unfold u
    rw [map_sub, (kernel _).mpr ⟨r,rfl⟩,sub_zero]
  let v : Remaining {i} := fun j => if j.val.2 = 0 then u.1 j.val.1 else u.2 j.val.1
  have e : extend {i} v = u := by
    rcases i with ⟨a,b⟩
    fin_cases b <;> ext j <;> by_cases x : j = a <;> simp [extend,v,u,r,whole,x]
  exact ⟨v,Subtype.ext (by change faces (extend {i} v) = faces t; rw [e,h])⟩

theorem cut :
    (∀ t, faces t = 0 ↔ ∃ r : ℤ, t = r • whole) ∧
    Nonempty (LinearMap.ker faces ≃ₗ[ℤ] ℤ) ∧
    (∀ k : Finset T, k.Nonempty → Subsingleton (H2 k)) ∧
    ∀ i : T, Nonempty (H1 {i} ≃ₗ[ℤ] ℤ × ℤ) := by
  refine ⟨kernel,second,fun k hk => ?_,fun i => ?_⟩
  · exact ⟨fun x y => Subtype.ext (inject hk ((LinearMap.mem_ker.mp x.property).trans
      (LinearMap.mem_ker.mp y.property).symm))⟩
  · unfold H1
    rw [one]
    exact homology.2.2.2.2.1

theorem rank (k : Finset T) (hk : k.Nonempty) : finrank ℤ (H1 k) = k.card + 1 := by
  have r := (LinearMap.range (bd k)).finrank_quotient_add_finrank
  have e := LinearEquiv.ofInjective (bd k) (inject hk)
  rw [← e.finrank_eq] at r
  have h := (LinearMap.ker d₁).finrank_quotient_add_finrank
  rw [d₁.quotKerEquivRange.finrank_eq] at h
  have g := (LinearMap.range d₁).finrank_quotient_add_finrank
  obtain ⟨eq⟩ := homology.2.2.2.1
  rw [eq.finrank_eq] at g
  simp [V,Edges,finrank_prod] at h g
  have c : finrank ℤ (Remaining k) = 14 - k.card := by
    simp [Remaining,Fintype.card_subtype_compl,T]
  rw [c] at r
  have m : k.card ≤ 14 := by simpa [T] using Finset.card_le_univ k
  unfold H1
  have h6 : finrank ℤ (LinearMap.range d₁) = 6 := by linarith only [g]
  rw [h6] at h
  have h15 : finrank ℤ (LinearMap.ker d₁) = 15 := by linarith only [h]
  rw [h15] at r
  omega
end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns1.Cuts
