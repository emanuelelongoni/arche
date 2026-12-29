import Arche.Lessons.Simplicial.Torus

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns1.Edges
open Arche.Lessons.Simplicial.Torus
noncomputable section

/-- The two triangle relations already imply constancy in an arbitrary additive group. -/
lemma same {G : Type} [AddCommGroup G] (x y z : Fin 7 → G)
    (rel : ∀ i, z i = x i + y (i+1) ∧ z i = y i + x (i+2)) :
    ∀ i, y i - x i - x (i+1) = y 0 - x 0 - x (0+1) := by
  let u i := y i - x i - x (i+1)
  have step (i : Fin 7) : u (i+1) = u i := by
    have r := (rel i).1.symm.trans (rel i).2
    unfold u
    rw [add_assoc, show (1:Fin 7)+1 = 2 by decide]
    rw [show y (i+1) = y i + x (i+2) - x i by rw [← r]; abel]
    abel
  intro i
  change u i = u 0
  have a : u 1 = u 0 := step 0
  have b : u 2 = u 1 := step 1
  have c : u 3 = u 2 := step 2
  have d : u 4 = u 3 := step 3
  have e : u 5 = u 4 := step 4
  have g : u 6 = u 5 := step 5
  fin_cases i <;> norm_num <;> simp [a,b,c,d,e,g]

abbrev Q := Edges ⧸ LinearMap.range faces
abbrev H := LinearMap.ker d₁ ⧸ LinearMap.range d₂

def coord : Q ≃ₗ[ℤ] V × ℤ := by
  have ker : LinearMap.range faces = LinearMap.ker normal := by
    ext e
    exact (eliminate e).symm
  exact (Submodule.quotEquivOfEq _ _ ker).trans
    (normal.quotKerEquivOfSurjective fun ⟨x,r⟩ => ⟨rep x r,section_eq x r⟩)

def q : Edges →ₗ[ℤ] Q := (LinearMap.range faces).mkQ

lemma coord_q (e : Edges) : coord (q e) = normal e := rfl

def delta (i : Fin 7) : V := fun j => if j = i then 1 else 0
def x (i : Fin 7) : Edges := (delta i,0,0)
def y (i : Fin 7) : Edges := (0,delta i,0)
def z (i : Fin 7) : Edges := (0,0,delta i)
def u (i : Fin 7) := y i - x i - x (i+1)

lemma shift (i : Fin 7) : S (delta i) = delta (i+1) := by
  funext j
  change (if j-1 = i then (1:ℤ) else 0) = (if j = i+1 then 1 else 0)
  simp only [sub_eq_iff_eq_add]

lemma mass (i : Fin 7) : total (delta i) = 1 := by
  simp [total, LinearMap.sum_apply, delta]

lemma nx (i : Fin 7) : normal (x i) = (delta i,0) := by simp [normal,X,U,x]
lemma ny (i : Fin 7) : normal (y i) = (delta i + delta (i+1),1) := by
  simp [normal,X,U,y,shift,mass]
lemma nz (i : Fin 7) : normal (z i) = (delta i + delta (i+1) + delta (i+2),1) := by
  simp [normal,X,U,z,shift,mass,add_assoc,show (1:Fin 7)+1 = 2 by decide]

lemma rel (i : Fin 7) :
    q (z i) = q (x i) + q (y (i+1)) ∧ q (z i) = q (y i) + q (x (i+2)) := by
  constructor <;> apply coord.injective <;>
    simp [coord_q,nx,ny,nz,add_assoc,show (1:Fin 7)+1 = 2 by decide]

lemma nu (i : Fin 7) : normal (u i) = (0,1) := by
  rw [u,map_sub,map_sub,ny,nx,nx]
  apply Prod.ext <;> simp

def cyclesMap : LinearMap.ker d₁ →ₗ[ℤ] LinearMap.ker vertex :=
  (normal.comp (LinearMap.ker d₁).subtype).codRestrict _ fun e => e.property

def hom : H ≃ₗ[ℤ] LinearMap.ker vertex := by
  have ker : LinearMap.range d₂ = LinearMap.ker cyclesMap := by
    ext e
    change (∃ t, d₂ t = e) ↔ cyclesMap e = 0
    constructor
    · rintro ⟨t,rfl⟩
      exact Subtype.ext ((eliminate _).mpr ⟨t,rfl⟩)
    · intro h
      obtain ⟨t,ht⟩ := (eliminate e.val).mp (congrArg Subtype.val h)
      exact ⟨t,Subtype.ext ht⟩
  have onto : Function.Surjective cyclesMap := by
    rintro ⟨⟨a,b⟩,h⟩
    have g : rep a b ∈ LinearMap.ker d₁ := by
      apply LinearMap.mem_ker.mpr
      rw [d₁,LinearMap.comp_apply,section_eq]
      exact h
    exact ⟨⟨_,g⟩,Subtype.ext (section_eq a b)⟩
  exact (Submodule.quotEquivOfEq _ _ ker).trans (cyclesMap.quotKerEquivOfSurjective onto)

def cls (e : Edges) (h : d₁ e = 0) : H := Submodule.Quotient.mk (⟨e,h⟩ : LinearMap.ker d₁)

lemma co (e : Edges) (h : d₁ e = 0) : (hom (cls e h)).val = normal e := rfl

lemma cycle_u : d₁ (u 0) = 0 := by rw [d₁,LinearMap.comp_apply,nu]; rfl

def turn : Edges := ∑ i, x i
lemma once : (∑ i, delta i) = (1 : V) := by funext j; simp [Finset.sum_apply,delta]
lemma nt : normal turn = (1,0) := by
  apply Prod.ext <;> simp [turn,map_sum,nx,Prod.fst_sum,Prod.snd_sum,once]

lemma cycle_turn : d₁ turn = 0 := by
  rw [d₁,LinearMap.comp_apply,nt]
  change S 1 - 1 = 0
  exact sub_eq_zero.mpr rfl

lemma generators : Submodule.span ℤ ({cls (u 0) cycle_u,cls turn cycle_turn} : Set H) = ⊤ := by
  apply top_unique
  intro e _
  generalize eq : hom e = r
  obtain ⟨⟨a,b⟩, he⟩ := r
  have h : S a = a := sub_eq_zero.mp he
  have ca := (constant a).mp h
  apply Submodule.mem_span_pair.mpr
  refine ⟨b, a 0, ?_⟩
  apply hom.injective
  rw [map_add, map_smul, map_smul, eq]
  apply Subtype.ext
  change b • (hom (cls (u 0) cycle_u)).val + a 0 • (hom (cls turn cycle_turn)).val = _
  rw [co,co,nu,nt]
  apply Prod.ext
  · funext i
    simpa using (congrFun ca i).symm
  · simp

theorem without_map :
    (∀ i, q (z i) = q (x i) + q (y (i+1)) ∧ q (z i) = q (y i) + q (x (i+2))) ∧
    (∀ i, q (u i) = q (u 0)) ∧
    (∃ L : Q ≃ₗ[ℤ] V × ℤ, (∀ i, L (q (x i)) = (delta i,0)) ∧ L (q (u 0)) = (0,1)) ∧
    (∀ e : Edges, d₁ e = 0 ↔ (normal e).1 = fun _ => (normal e).1 0) ∧
    Submodule.span ℤ ({cls (u 0) cycle_u, cls turn cycle_turn} : Set H) = ⊤ := by
  refine ⟨rel, ?_, ⟨coord, nx, nu 0⟩, ?_, generators⟩
  · intro i
    simpa [u] using same (fun j => q (x j)) (fun j => q (y j)) (fun j => q (z j)) rel i
  · intro e
    change S (normal e).1 - (normal e).1 = 0 ↔ _
    rw [sub_eq_zero,constant]

def turnY : Edges := ∑ i, y i
def turnZ : Edges := ∑ i, z i

lemma tours :
    turn = (1,0,0) ∧ turnY = (0,1,0) ∧ turnZ = (0,0,1) := by
  simp [turn,turnY,turnZ,x,y,z,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,once]

lemma cycleY : d₁ turnY = 0 := by
  rw [tours.2.1,d₁,LinearMap.comp_apply,descends]
  simp [show S 1 = 1 by rfl]

lemma cycleZ : d₁ turnZ = 0 := by
  rw [tours.2.2,d₁,LinearMap.comp_apply,descends]
  simp [show S 1 = 1 by rfl]

def steps (c : H) : ℤ × ℤ :=
  (total (hom c).val.1 - 2 * (hom c).val.2, (hom c).val.2)

lemma massS (v : V) : total (S v) = total v := by
  rw [sum7,sum7]
  change v 6+v 0+v 1+v 2+v 3+v 4+v 5 = _
  abel

lemma step_formula (e : Edges) (he : d₁ e = 0) :
    steps (cls e he) = (total e.1 + total e.2.2, total e.2.1 + total e.2.2) := by
  unfold steps
  rw [co]
  simp [normal,X,U,massS]
  ring

def A : ℤ × ℤ := (2,-1)
def B : ℤ × ℤ := (1,3)
def T₁ := cls turn cycle_turn
def T₂ := cls turnY cycleY
def T₃ := cls turnZ cycleZ

lemma tour_values :
    steps T₁ = (7,0) ∧ steps T₂ = (0,7) ∧ steps T₃ = (7,7) := by
  have count : total 1 = 7 := by norm_num [sum7]
  simp [T₁,T₂,T₃,step_formula,tours.1,tours.2.1,tours.2.2,count]

def stepMap : H →ₗ[ℤ] ℤ × ℤ where
  toFun := steps
  map_add' c d := by
    simp [steps]
    ring
  map_smul' r c := by
    simp [steps,sum7]
    ring

lemma step_coords (c : H) :
    steps c = (7 * (hom c).val.1 0 - 2 * (hom c).val.2, (hom c).val.2) := by
  let a := (hom c).val.1
  have h : S a = a := sub_eq_zero.mp (hom c).property
  have ca := (constant a).mp h
  have ta : total a = 7 * a 0 := by
    calc
      _ = total (fun _ => a 0) := congrArg total ca
      _ = _ := by rw [sum7]; ring
  unfold steps
  rw [show total (hom c).val.1 = 7 * (hom c).val.1 0 from ta]

lemma faithful : Function.Injective steps := by
  intro c d e
  rw [step_coords, step_coords, Prod.mk.injEq] at e
  apply hom.injective
  apply Subtype.ext
  refine Prod.ext ?_ e.2
  have k (t : H) : (hom t).val.1 = fun _ => (hom t).val.1 0 :=
    (constant _).mp (sub_eq_zero.mp (hom t).property)
  funext i
  exact (congrFun (k c) i).trans
    ((show (hom c).val.1 0 = (hom d).val.1 0 by omega).trans (congrFun (k d) i).symm)

lemma lattice (a b : ℤ) : (∃ c : H, steps c = (a,b)) ↔ 7 ∣ a+2*b := by
  constructor
  · rintro ⟨c,h⟩
    rw [step_coords,Prod.mk.injEq] at h
    omega
  · rintro ⟨r,hr⟩
    let v : LinearMap.ker vertex := ⟨(fun _ => r,b),sub_eq_zero.mpr rfl⟩
    refine ⟨hom.symm v, ?_⟩
    rw [step_coords, LinearEquiv.apply_symm_apply]
    exact Prod.ext (show 7*r-2*b = a by omega) rfl

/-- In fact every subcollection of these tours fails to generate H₁. -/
lemma proper (s : Set H) (hs : s ⊆ {T₁,T₂,T₃}) : Submodule.span ℤ s ≠ ⊤ := by
  intro h
  obtain ⟨c,hc⟩ := (lattice 2 (-1)).mpr (by decide)
  have mem : c ∈ Submodule.span ℤ ({T₁,T₂,T₃} : Set H) :=
    Submodule.span_mono hs (show c ∈ Submodule.span ℤ s by rw [h]; trivial)
  obtain ⟨r,u,v,e⟩ := Submodule.mem_span_triple.mp mem
  have he := congrArg stepMap e
  simp only [map_add,map_smul] at he
  simp only [show ∀ z, stepMap z = steps z from fun _ => rfl,
    tour_values.1,tour_values.2.1,tour_values.2.2,hc] at he
  have hd := congrArg Prod.snd he
  simp at hd
  omega

theorem all_towns :
    (∀ s : Fin 7, s = 1 ∨ s = 2 ∨ s = 3 →
      (∀ i j : Fin 7, i*s = j*s → i = j) ∧ (∀ i : Fin 7, (i+1)*s = i*s+s) ∧ 7*s = 0) ∧
    (∀ e : Edges, ∀ he : d₁ e = 0,
      steps (cls e he) = (total e.1 + total e.2.2, total e.2.1 + total e.2.2)) ∧
    Function.Injective steps ∧
    (∀ a b, (∃ c : H, steps c = (a,b)) ↔ 7 ∣ a+2*b) ∧
    steps T₁ = (7,0) ∧ steps T₂ = (0,7) ∧ steps T₃ = (7,7) ∧
    steps T₁ = (3:ℤ) • A + B ∧ steps T₂ = -A + (2:ℤ) • B ∧
    steps T₃ = (2:ℤ) • A + (3:ℤ) • B ∧
    (∀ s : Set H, s ⊆ {T₁,T₂,T₃} → Submodule.span ℤ s ≠ ⊤) := by
  refine ⟨by decide +kernel, step_formula, faithful, lattice, tour_values.1, tour_values.2.1, tour_values.2.2,
    ?_, ?_, ?_, proper⟩
  · rw [tour_values.1]; decide
  · rw [tour_values.2.1]; decide
  · rw [tour_values.2.2]; decide

end

end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns1.Edges
