import Mathlib
import Arche.Lessons.Linear.PolesOfRotationGroup
import Arche.Lessons.Linear.PoleCountingEquation
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.TetrahedronRotations
import Arche.Lessons.Zoo.CubeRotations
import Arche.Lessons.Zoo.IcosahedronRotations

namespace Arche.Lessons.Linear.RotationGroupsOfSolids

open Matrix PolesOfRotationGroup PoleCountingEquation MulAction
noncomputable section
open scoped Pointwise
local notation "J" => Fin 3
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ
local notation "φ" => Real.goldenRatio
local notation "ψ" => (Real.goldenRatio - 1)
attribute [local instance] action

/-- grp.linear.false-cube-rotations-faithful-on-face-pairs.witness. By linearity
fixing an unordered pair amounts to sending its positive member to either member. -/
def FixPairs (g : S) := ∀ i, g.val *ᵥ e i = e i ∨ g.val *ᵥ e i = -e i

/-- grp.linear.false-cube-rotations-faithful-on-face-pairs.witness. Half turn
and full kernel, without the additional quotient identification. -/
theorem facePairs :
    d₁ ∈ Rot cube ∧ d₁ ≠ 1 ∧ FixPairs d₁ ∧
    ∀ g : S, g ∈ Rot cube ∧ FixPairs g ↔ g = 1 ∨ g = d₁ ∨ g = d₂ ∨ g = d₃ := by
  have mem (g : S) (h : FixPairs g) : g ∈ Rot cube :=
    (cubeStep.2 g).mpr fun i => ⟨i,h i⟩
  have fixes : ∀ g : S, g = 1 ∨ g = d₁ ∨ g = d₂ ∨ g = d₃ → FixPairs g := by
    rintro g (rfl|rfl|rfl|rfl) i <;> fin_cases i <;>
      norm_num [d₁,d₂,d₃,e,mulVec_single_one,funext_iff,Fin.forall_fin_succ,Pi.single_apply,col,Matrix.one_apply]
  have h := fixes d₁ (by simp)
  refine ⟨mem _ h, ?_, h, fun g => ⟨fun ⟨_,hg⟩ => ?_,fun k => ⟨mem _ (fixes g k),fixes g k⟩⟩⟩
  · intro eq
    have := congrArg (fun g : S => g.val 1 1) eq
    norm_num [d₁] at this
  · have colSign (j : J) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ ∀ i, g.val i j = t * e j i := by
      have hh := hg j
      rw [e,mulVec_single_one] at hh
      rcases hh with hh|hh
      · exact ⟨1,Or.inl rfl,fun i => by rw [one_mul]; exact congrFun hh i⟩
      · exact ⟨-1,Or.inr rfl,fun i => by rw [neg_one_mul]; exact congrFun hh i⟩
    obtain ⟨a,ha,ea⟩ := colSign 0
    obtain ⟨b,hb,eb⟩ := colSign 1
    obtain ⟨c,hc,ec⟩ := colSign 2
    have mat : g.val = !![a,0,0; 0,b,0; 0,0,c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ea,eb,ec,e]
    have det := (mem_specialOrthogonalGroup_iff.mp g.property).2
    rw [mat,det_fin_three] at det
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      norm_num at det
    · left; apply Subtype.ext; rw [mat]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · exact Or.inr (Or.inl (Subtype.ext mat))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext mat)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext mat)))

/-- grp.linear.rotation-groups-of-the-solids. The diagonal subgroup. -/
def four : Subgroup S where
  carrier := {g | g ∈ Rot cube ∧ FixPairs g}
  one_mem' := (facePairs.2.2.2 _).mpr (Or.inl rfl)
  mul_mem' := by
    rintro g h ⟨gm,gf⟩ ⟨hm,hf⟩
    refine ⟨mul_mem gm hm, fun i => ?_⟩
    change (g.val * h.val) *ᵥ e i = _ ∨ (g.val * h.val) *ᵥ e i = _
    rw [← mulVec_mulVec]
    rcases hf i with a|a
    · rw [a]; exact gf i
    · rw [a,mulVec_neg]; rcases gf i with b|b <;> simp [b]
  inv_mem' := by
    rintro g ⟨gm,gf⟩
    refine ⟨inv_mem gm, fun i => ?_⟩
    have eq := inv_smul_smul g (e i)
    change (g⁻¹).val *ᵥ (g.val *ᵥ e i) = e i at eq
    rcases gf i with a|a
    · rw [a] at eq; exact Or.inl eq
    · rw [a,mulVec_neg] at eq; exact Or.inr (neg_eq_iff_eq_neg.mp eq)

/-- grp.linear.rotation-groups-of-the-solids. Count the four distinct diagonals. -/
theorem fourCard : Nat.card four = 4 := by
  let f : Fin 4 → S := ![1,d₁,d₂,d₃]
  have inj : Function.Injective f := by
    intro i j h
    have a := congrArg (fun g : S => g.val 0 0) h
    have b := congrArg (fun g : S => g.val 1 1) h
    fin_cases i <;> fin_cases j <;> first | rfl | solve | norm_num [f,d₁,d₂,d₃] at a | norm_num [f,d₁,d₂,d₃] at b
  have eq : (four : Set S) = Set.range f := by
    ext g
    change g ∈ Rot cube ∧ FixPairs g ↔ _
    rw [facePairs.2.2.2]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [f]
  change Nat.card ↥(four : Set S) = 4
  rw [eq, Nat.card_congr (Equiv.ofInjective f inj).symm, Nat.card_fin]

/-- grp.linear.rotation-groups-of-the-solids. Step generators. Lagrange gives
divisibility by 4, 3 and 5, forcing the whole group. -/
theorem generators (size : Nat.card (Rot ico) = 60) : Subgroup.closure gens = Rot ico := by
  let H := Subgroup.closure gens
  have le : H ≤ Rot ico := (Subgroup.closure_le _).mpr onI
  have fin : Finite (Rot ico) := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Rot ico))).2
  have sub : four ≤ H := by
    intro g hg
    rcases (facePairs.2.2.2 g).mp hg with rfl|rfl|rfl|rfl
    · exact H.one_mem
    all_goals exact Subgroup.subset_closure (by simp [gens])
  have dv := Subgroup.card_dvd_of_le sub
  rw [fourCard] at dv
  have div (g : S) (hg : g ∈ gens) : orderOf g ∣ Nat.card H := by
    let a : H := ⟨g,Subgroup.subset_closure hg⟩
    change orderOf a.val ∣ _
    rw [Subgroup.orderOf_coe]; exact orderOf_dvd_natCard a
  have c := div cyc (by simp [gens])
  have t := div turn (by simp [gens])
  rw [cycOrder] at c
  rw [turnOrder] at t
  have pos := Nat.pos_of_dvd_of_pos (Subgroup.card_dvd_of_le le) (by omega)
  apply Subgroup.eq_of_le_of_card_ge le
  have sixty : 60 ∣ Nat.card H := by omega
  exact size.le.trans (Nat.le_of_dvd pos sixty)

/-- grp.linear.rotation-groups-of-the-solids. Step dual, two cycles plus antipodes. -/
theorem turnD (i : Fin 10) : turn.val *ᵥ w i = w (![1,2,3,4,0,6,7,8,9,5] i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,w,mulVec,dotProduct,Fin.sum_univ_three] <;> linarith [Real.goldenRatio_sq]

/-- grp.linear.rotation-groups-of-the-solids. Step dual. Check all five generators. -/
theorem dual (gen : Subgroup.closure gens = Rot ico) : Rot ico ≤ Rot dod := by
  rw [← gen,Subgroup.closure_le]
  rintro g (rfl|rfl|rfl|rfl|rfl)
  · apply onBoth w d₁ ![2,1,0,4,3,9,8,7,6,5]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₁,w,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth w d₂ ![5,7,9,3,4,0,8,1,6,2]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₂,w,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth w d₃ ![9,7,5,4,3,2,6,1,8,0]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,d₃,w,mulVec,dotProduct,Fin.sum_univ_three]
  · apply onBoth w cyc ![0,4,5,8,6,9,1,3,7,2]
    intro i; fin_cases i <;> norm_num [funext_iff,Fin.forall_fin_succ,cyc,w,mulVec,dotProduct,Fin.sum_univ_three]
  · exact onBoth w turn ![1,2,3,4,0,6,7,8,9,5] fun i => Or.inl (turnD i)

/-- grp.linear.rotation-groups-of-the-solids. D spans by three corner differences. -/
theorem finiteD : Finite (Rot dod) := by
  apply finiteRot (X := both w) ((Set.finite_range w).union (Set.finite_range _))
  have sp := spans w ![0,0,0] ![2,5,9] ![-1,-1,1] (by
    intro i; funext j; fin_cases i <;> fin_cases j <;> norm_num [e,w,Pi.single_apply])
  exact top_unique (sp.ge.trans (Submodule.span_mono Set.subset_union_left))

/-- grp.linear.rotation-groups-of-the-solids. Extract a unit pole with the
stated stabilizer size from the sorted table. -/
theorem poleSize (K : Subgroup S) [Finite K] (n : ℕ) (hn : n ∈ sortedOrders K) :
    ∃ p : V, p ⬝ᵥ p = 1 ∧ Nat.card (stab K p) = n := by
  unfold sortedOrders at hn
  rw [Multiset.mem_sort,Multiset.mem_map] at hn
  obtain ⟨q,_,rfl⟩ := hn
  let _ := poleAction K
  obtain ⟨_,_,_,hp,_⟩ := q.out.property
  refine ⟨q.out.val,hp,?_⟩
  let f : stabilizer K q.out ≃ stab K q.out.val :=
    { toFun := fun a => ⟨a.val.val, a.val.property,
        congrArg Subtype.val (show a.val • q.out = q.out from a.property)⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, Subtype.ext a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr f.symm

/-- grp.linear.rotation-groups-of-the-solids. The first and fourth generators do not commute. -/
theorem noncommute : d₁ * cyc ≠ cyc * d₁ := by
  intro eq
  have hh := congrArg (fun g : S => g.val 1 0) eq
  change (d₁.val * cyc.val) 1 0 = (cyc.val * d₁.val) 1 0 at hh
  norm_num [d₁,cyc,Matrix.mul_apply,Fin.sum_univ_three] at hh


/-- grp.linear.rotation-groups-of-the-solids. Element order spectrum. -/
def orders (G : Type) [Group G] := Set.range (orderOf : G → ℕ)

/-- grp.linear.rotation-groups-of-the-solids. Step equal. The two small-orbit
rows contradict noncommutation and the catalogue spectrum respectively. -/
theorem equal (size : Nat.card (Rot ico) = 60) (spec : orders (Rot ico) = {1,2,3,5})
    (le : Rot ico ≤ Rot dod) : Rot ico = Rot dod := by
  let K := Rot dod
  let G := Rot ico
  have fin : Finite K := finiteD
  have lb : 60 ≤ Nat.card K := size.ge.trans (Subgroup.card_le_of_le le)
  have cyclic (p : V) (hp : p ⬝ᵥ p = 1) : IsCyclic (stab K p) := by
    rw [((polesOfRotationGroup K).2.2.2.1 p hp).2.1]
    infer_instance
  apply Subgroup.eq_of_le_of_card_ge le
  change Nat.card K ≤ Nat.card (Rot ico)
  rw [size]
  have table := (poleCountingEquation K (by omega)).2.2.2
  rcases table with ⟨row,_,_⟩|⟨n,hn,row,card,_,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩
  · obtain ⟨p,hp,hs⟩ := poleSize K (Nat.card K) (by simp [row])
    have eq : stab K p = K := Subgroup.eq_of_le_of_card_ge (fun _ hg => hg.1) hs.ge
    have ck := cyclic p hp
    rw [eq] at ck
    let _ : CommGroup K := IsCyclic.commGroup
    let a : K := ⟨d₁,le (onI (by simp [gens]))⟩
    let b : K := ⟨cyc,le (onI (by simp [gens]))⟩
    exact (noncommute (congrArg Subtype.val (mul_comm a b))).elim
  · obtain ⟨p,hp,hs⟩ := poleSize K n (by simp [row])
    have two := countOrbit K p
    rw [hs,card] at two
    have ok := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) two
    have sub : orbit G p ⊆ orbit K p := by
      rintro _ ⟨g,rfl⟩
      exact ⟨⟨g.val,le g.property⟩,rfl⟩
    have small := (Nat.card_mono (show (orbit K p).Finite from
      Set.finite_range (fun g : K => g • p)) sub).trans ok.le
    have prod := countOrbit G p
    rw [show Nat.card G = 60 from size] at prod
    have big : Nat.card (stab G p) = 60 ∨ Nat.card (stab G p) = 30 := by
      interval_cases h : Nat.card (orbit G p) <;> omega
    have ck := cyclic p hp
    have cg : IsCyclic (stab G p) := Subgroup.isCyclic_of_le
      (show stab G p ≤ stab K p from fun _ hg => ⟨le hg.1,hg.2⟩)
    obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := stab G p)
    let b : G := ⟨a.val,a.property.1⟩
    have h : orderOf b ∈ orders (Rot ico) := ⟨b,rfl⟩
    rw [spec, ← Subgroup.orderOf_coe b, show b.val = a.val from rfl,
      Subgroup.orderOf_coe, ha] at h
    rcases big with hbig|hbig <;> rw [hbig] at h <;> norm_num at h
  all_goals omega


/-- grp.linear.rotation-groups-of-the-solids. Auxiliary catalogue calculation.
Enumerate partitions into nontrivial cycle lengths with total at most five. -/
theorem types (s : Multiset ℕ) (bound : s.sum ≤ 5) (lo : ∀ a ∈ s, 2 ≤ a) :
    (s.sum ≤ 4 → s.lcm = 1 ∨ s.lcm = 2 ∨ s.lcm = 3 ∨ s.lcm = 4) ∧
    ((-1 : ℤˣ) ^ (s.sum + s.card) = 1 →
      s.lcm = 1 ∨ s.lcm = 2 ∨ s.lcm = 3 ∨ (s.lcm = 5 ∧ s.sum = 5)) := by
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  change (l : Multiset ℕ).sum ≤ 5 at bound
  change ∀ a ∈ (l : Multiset ℕ), 2 ≤ a at lo
  change ((l : Multiset ℕ).sum ≤ 4 → _ ) ∧ _
  match l with
  | [] => simp
  | [a] =>
    have ha := lo a (by simp)
    simp at bound
    interval_cases a <;> decide
  | [a,b] =>
    have ha := lo a (by simp)
    have hb := lo b (by simp)
    simp at bound
    have ub : a ≤ 3 := by omega
    have vb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> first | omega | decide
  | a::b::c::t =>
    have ha := lo a (by simp)
    have hb := lo b (by simp)
    have hc := lo c (by simp)
    simp at bound
    omega

/-- grp.linear.rotation-groups-of-the-solids. Apply cycle sign and lcm formulas. -/
theorem evenTypes {n : ℕ} (hn : n ≤ 5) (a : alternatingGroup (Fin n)) :
    orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ (orderOf a = 5 ∧ n = 5) := by
  have bound := a.val.sum_cycleType_le
  rw [Fintype.card_fin] at bound
  have sign := Equiv.Perm.mem_alternatingGroup.mp a.property
  rw [Equiv.Perm.sign_of_cycleType] at sign
  have ht := (types a.val.cycleType (bound.trans hn)
    (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)).2 sign
  rw [Equiv.Perm.lcm_cycleType, Subgroup.orderOf_coe] at ht
  omega

/-- grp.linear.rotation-groups-of-the-solids. Orders one, two and three occur by Cauchy. -/
theorem smallOrders (G : Type) [Group G] [Finite G] (h : 6 ∣ Nat.card G) :
    ({1,2,3} : Set ℕ) ⊆ orders G := by
  rintro n (rfl|rfl|rfl)
  · exact ⟨1,orderOf_one⟩
  · exact exists_prime_orderOf_dvd_card' 2 (dvd_trans (by decide : 2 ∣ 6) h)
  · exact exists_prime_orderOf_dvd_card' 3 (dvd_trans (by decide : 3 ∣ 6) h)

/-- grp.linear.rotation-groups-of-the-solids. Auxiliary results quoted in catalogue
from grp.zoo.a4-elements-and-classes, grp.zoo.s4-cycle-types and grp.zoo.a5-classes. -/
theorem spectra :
    orders (alternatingGroup (Fin 4)) = {1,2,3} ∧
    orders (Equiv.Perm (Fin 4)) = {1,2,3,4} ∧
    orders (alternatingGroup (Fin 5)) = {1,2,3,5} := by
  have a : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  have b : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm,Nat.card_fin]; rfl
  have c : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  refine ⟨Set.Subset.antisymm ?_ (smallOrders _ (by rw [a]; decide)),
    Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    simpa using evenTypes (by decide : 4 ≤ 5) x
  · rintro _ ⟨x,rfl⟩
    have bound := x.sum_cycleType_le
    rw [Fintype.card_fin] at bound
    have ht := (types x.cycleType (by omega)
      (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)).1 bound
    simpa [Equiv.Perm.lcm_cycleType] using ht
  · have sub := smallOrders (Equiv.Perm (Fin 4)) (by rw [b]; decide)
    rintro n (rfl|rfl|rfl|rfl)
    · exact sub (by simp)
    · exact sub (by simp)
    · exact sub (by simp)
    · refine ⟨finRotate 4, (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_,?_⟩⟩
      · ext i; fin_cases i <;> rfl
      · intro m hm hp
        interval_cases m <;> intro eq <;> have := Equiv.congr_fun eq 0 <;> revert this <;> decide
  · rintro _ ⟨x,rfl⟩
    simpa using evenTypes (by decide : 5 ≤ 5) x
  · have sub := smallOrders (alternatingGroup (Fin 5)) (by rw [c]; decide)
    rintro n (rfl|rfl|rfl|rfl)
    · exact sub (by simp)
    · exact sub (by simp)
    · exact sub (by simp)
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact exists_prime_orderOf_dvd_card' 5 (G := alternatingGroup (Fin 5)) (by rw [c]; decide)

/-- grp.linear.rotation-groups-of-the-solids. Scaled sum of a triangular face. -/
def face (z : V) : Prop := ∃ x ∈ ico, ∃ y ∈ ico, ∃ t ∈ ico,
  edge x y ∧ edge y t ∧ edge x t ∧ x + y + t = φ^2 • z

/-- grp.linear.rotation-groups-of-the-solids. Rotations preserve the face-sum relation. -/
theorem moveFace (g : S) (hg : g ∈ Rot ico) {z : V} (hz : face z) :
    face (g.val *ᵥ z) := by
  obtain ⟨x,hx,y,hy,t,ht,a,b,c,d⟩ := hz
  have maps := Set.mapsTo_iff_image_subset.mpr ((memRot _ _).mp hg).le
  have keep (v r : V) (h : edge v r) : edge (g.val *ᵥ v) (g.val *ᵥ r) := by
    unfold edge; rw [← mulVec_sub,dot]; exact h
  refine ⟨_,maps hx,_,maps hy,_,maps ht,keep _ _ a,keep _ _ b,keep _ _ c,?_⟩
  rw [← mulVec_add,← mulVec_add,d,mulVec_smul]

/-- grp.linear.rotation-groups-of-the-solids. Step face-sums. Move the initial
triple along the first cycle, then permute coordinates and change two signs. -/
theorem faceSums : ∀ z ∈ dod, face z := by
  have h0 : face (w 0) := by
    have mem (i : Fin 6) : u i ∈ ico := Or.inl ⟨i,rfl⟩
    refine ⟨_,mem 0,_,mem 1,_,mem 5,?_,?_,?_,?_⟩
    · norm_num [edge,u,dotProduct,Fin.sum_univ_three]; linarith [Real.goldenRatio_sq]
    · norm_num [edge,u,dotProduct,Fin.sum_univ_three]; linarith [Real.goldenRatio_sq]
    · norm_num [edge,u,dotProduct,Fin.sum_univ_three]; linarith [Real.goldenRatio_sq]
    · funext i; fin_cases i <;> norm_num [u,w,Real.goldenRatio_sq] <;> ring
  have via (g : S) (hg : g ∈ gens) {x z : V} (hx : face x) (eq : g.val *ᵥ x = z) : face z :=
    eq ▸ moveFace g (onI hg) hx
  have h1 : face (w 1) := via turn (by simp [gens]) h0 (turnD 0)
  have h2 : face (w 2) := via turn (by simp [gens]) h1 (turnD 1)
  have h4 : face (w 4) := via cyc (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,cyc,mulVec,dotProduct,Fin.sum_univ_three])
  have h6 : face (w 6) := via cyc (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,cyc,mulVec,dotProduct,Fin.sum_univ_three])
  rintro z (⟨i,rfl⟩|⟨i,rfl⟩) <;> fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change face (w 3)
    exact via d₃ (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · exact h4
  · change face (w 5)
    exact via d₃ (by simp [gens]) h2 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · exact h6
  · change face (w 7)
    exact via d₂ (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (w 8)
    exact via d₂ (by simp [gens]) h6 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (w 9)
    exact via d₃ (by simp [gens]) h0 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 0)
    exact via d₁ (by simp [gens]) h2 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 1)
    exact via d₁ (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 2)
    exact via d₁ (by simp [gens]) h0 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 3)
    exact via d₁ (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 4)
    exact via d₂ (by simp [gens]) h4 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 5)
    exact via d₂ (by simp [gens]) h0 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 6)
    exact via d₃ (by simp [gens]) h6 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 7)
    exact via d₃ (by simp [gens]) h1 (by
      funext j; fin_cases j <;> norm_num [w,d₃,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 8)
    exact via d₁ (by simp [gens]) h6 (by
      funext j; fin_cases j <;> norm_num [w,d₁,mulVec,dotProduct,Fin.sum_univ_three])
  · change face (-w 9)
    exact via d₂ (by simp [gens]) h2 (by
      funext j; fin_cases j <;> norm_num [w,d₂,mulVec,dotProduct,Fin.sum_univ_three])

/-- grp.linear.rotation-groups-of-the-solids. Isomorphisms transport spectra. -/
theorem transfer {G H : Type} [Group G] [Group H] (f : G ≃* H) :
    orders G = orders H := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩; exact ⟨f x,f.orderOf_eq x⟩
  · rintro _ ⟨x,rfl⟩; exact ⟨f.symm x,f.symm.orderOf_eq x⟩

/-- grp.linear.rotation-groups-of-the-solids. The tetrahedron and its negative
give the eight cube corners. -/
theorem corners : tetra ∪ (fun v => -v) '' tetra = cube := by
  apply Set.Subset.antisymm
  · have sub : tetra ⊆ cube := by
      rintro x (rfl|rfl|rfl|rfl) i <;> fin_cases i <;> norm_num
    rintro x (hx|⟨y,hy,rfl⟩)
    · exact sub hx
    · intro i
      rcases sub hy i with a|a <;> simp [a]
  · intro x hx
    have mem : x ∈ tetra ∪ (fun v => -v) '' tetra ↔ x ∈ tetra ∨ -x ∈ tetra := by
      simp only [Set.mem_union,Set.mem_image,neg_eq_iff_eq_neg,exists_eq_right]
    rw [mem]
    rcases hx 0 with a|a <;> rcases hx 1 with b|b <;> rcases hx 2 with c|c <;>
      norm_num [tetra,funext_iff,Fin.forall_fin_succ,a,b,c]

/-- grp.linear.rotation-groups-of-the-solids. The quoted grp.zoo.a4-tetrahedron, proved in its own certificate. -/
theorem tetraActs : tetraAction := Arche.Lessons.Zoo.TetrahedronRotations.tetraAction_proved
/-- grp.linear.rotation-groups-of-the-solids. The quoted grp.zoo.s4-cube, proved in its own certificate. -/
theorem cubeActs : cubeAction := Arche.Lessons.Zoo.CubeRotations.cubeAction_proved
/-- grp.linear.rotation-groups-of-the-solids. The quoted grp.zoo.a5-icosahedron, proved in its own certificate. -/
theorem icoActs : icoAction := Arche.Lessons.Zoo.IcosahedronRotations.icoAction_proved

/-- grp.linear.rotation-groups-of-the-solids. Catalogue step, including part 4.
The three actions are quoted from the certificates of the catalogue theorems. -/
theorem catalogue :
    Nat.card (Rot tetra) = 12 ∧ Nat.card (Rot cube) = 24 ∧ Nat.card (Rot ico) = 60 ∧
    orders (Rot tetra) = {1,2,3} ∧ orders (Rot cube) = {1,2,3,4} ∧
    orders (Rot ico) = {1,2,3,5} := by
  obtain ⟨ft,_⟩ := tetraActs
  obtain ⟨fc,_⟩ := cubeActs
  obtain ⟨fi,_⟩ := icoActs
  refine ⟨?_,?_,?_,(transfer ft).trans spectra.1,(transfer fc).trans spectra.2.1,
    (transfer fi).trans spectra.2.2⟩
  · rw [Nat.card_congr ft.toEquiv,nat_card_alternatingGroup,Nat.card_fin]; rfl
  · rw [Nat.card_congr fc.toEquiv,Nat.card_perm,Nat.card_fin]; rfl
  · rw [Nat.card_congr fi.toEquiv,nat_card_alternatingGroup,Nat.card_fin]; rfl

/-- grp.linear.rotation-groups-of-the-solids and
grp.linear.rotation-groups-of-the-solids.proof-reduce-to-three-groups-by-duality.
No hypothesis. The three quoted equivariant isomorphisms are tetraActs, cubeActs
and icoActs, proved in the certificates of the catalogue theorems.
The geometric terminology about faces and duality is represented by coordinates,
not a formal theory of polyhedra. -/
theorem rotationGroupsOfSolids :
    (∀ X : Set V, X.Finite → Submodule.span ℝ X = ⊤ → Finite (Rot X)) ∧
    (∀ (X : Set V) (A : M), A ∈ orthogonalGroup J ℝ → ∀ c : ℝ, c ≠ 0 → ∀ g : S,
      ∃ h : S, h.val = Aᵀ * g.val * A ∧
        (g ∈ Rot ((fun x => c • (A *ᵥ x)) '' X) ↔ h ∈ Rot X)) ∧
    (tetraAction ∧ Nat.card (Rot tetra) = 12) ∧
    (Rot cube = Rot oct ∧ (∀ g : S, g ∈ Rot cube ↔ Signed g) ∧
      cubeAction ∧ Nat.card (Rot cube) = 24) ∧
    (Rot ico = Rot dod ∧ icoAction ∧ Nat.card (Rot ico) = 60) ∧
    (orders (Rot tetra) = {1,2,3} ∧ orders (Rot cube) = {1,2,3,4} ∧
      orders (Rot ico) = {1,2,3,5}) ∧
    tetra ∪ (fun v => -v) '' tetra = cube ∧ ∀ z ∈ dod, face z := by
  -- preliminaries
  have fin := fun (X : Set V) => finiteRot (X := X)
  have conj := transport
  -- cube
  have pair := cubeStep
  -- catalogue
  obtain ⟨nt,nc,ni,ot,oc,oi⟩ := catalogue
  -- generators
  have gen := generators ni
  -- dual
  have incl := dual gen
  -- equal
  have eq := equal ni oi incl
  -- face-sums
  have sums := faceSums
  exact ⟨fin,conj,⟨tetraActs,nt⟩,⟨pair.1,pair.2,cubeActs,nc⟩,⟨eq,icoActs,ni⟩,⟨ot,oc,oi⟩,corners,sums⟩

end
end Arche.Lessons.Linear.RotationGroupsOfSolids
