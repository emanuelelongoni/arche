import Arche.Lessons.Astra.ClaimsWalks1.Fan
import Arche.Lessons.Astra.ClaimsWalks1.Capacity

noncomputable section
namespace Arche.Lessons.Astra.ClaimsWalks1.Space
open Fan Shared Hitting Finset
open scoped Classical

def axis (e : V × V) := ∃ i, e.2 = e.1 + unit i

lemma up {e : V × V} (h : axis e) : level e.2 = level e.1 + 1 := by
  obtain ⟨i,hi⟩ := h
  rw [hi]
  simpa [advance] using advance_level 1 (e.1,i)

def lattice (P : V × V → Prop) (hp : ∀ e, P e → axis e) : Net V where
  nb x := ((univ.image (fun i => x + unit i)) ∪
     (univ.image (fun i => x - unit i))).filter fun y => P (x,y) ∨ P (y,x)
  w x y := if P (x,y) ∨ P (y,x) then 1 else 0
  sym x y := by simp [or_comm]
  mem x y := by
    simp only [mem_filter, mem_union, mem_image, mem_univ, true_and]
    split
    · rename_i h
      refine iff_of_true ⟨?_,h⟩ (by decide)
      rcases h with h|h
      · obtain ⟨i,e⟩ := hp _ h
        exact Or.inl ⟨i,e.symm⟩
      · obtain ⟨i,e⟩ := hp _ h
        exact Or.inr ⟨i,sub_eq_iff_eq_add.mpr e⟩
    · simp_all

lemma subaxis (e : V × V) (h : street e) : axis e := (shape h).2

def space := lattice axis (fun _ h => h)
def fan := lattice street subaxis

lemma unit_inj : Function.Injective unit := by
  intro i j h
  by_contra ne
  simpa [unit, Pi.single_apply, ne] using congrFun h i

lemma sign (i j : Fin 3) : unit i ≠ -unit j := by
  intro h
  have e := congrFun h i
  by_cases h' : i = j <;> simp [unit,h'] at e

lemma degree (P : V × V → Prop) (hp : ∀ e, P e → axis e) :
    deg (lattice P hp) 0 = ((lattice P hp).nb 0).card := by
  unfold deg
  conv_rhs => rw [← nsmul_one ((lattice P hp).nb 0).card, ← sum_const]
  apply sum_congr rfl
  intro y hy
  simp [lattice,(mem_filter.mp hy).2]

lemma degree_space : deg space 0 = 6 := by
  rw [space, degree]
  have e : space.nb 0 = univ.image unit ∪ univ.image (fun i => -unit i) := by
    ext y
    rw [space, Net.mem]
    simp [lattice, axis, eq_neg_iff_add_eq_zero, eq_comm]
    split <;> simp_all
  have d : Disjoint (univ.image unit) (univ.image fun i => -unit i) := by
    refine disjoint_left.mpr ?_
    intro y hy hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,e⟩ := mem_image.mp hz
    exact sign i j e.symm
  rw [← show space = lattice axis (fun _ h => h) from rfl, e,card_union_of_disjoint d,
      card_image_of_injective _ unit_inj, card_image_of_injective _ (show Function.Injective (fun i => -unit i) from neg_injective.comp unit_inj)]
  norm_num

lemma degree_fan : deg fan 0 = 3 := by
  have e : fan.nb 0 = univ.image unit := by
    ext y
    rw [Net.mem]
    change 0 < (if street (0,y) ∨ street (y,0) then 1 else 0 : ℕ) ↔ _
    have no : ¬ street (y,0) := by
      intro h
      obtain ⟨hn,i,hi⟩ := shape h
      have e : (0:V) i = (y + unit i) i := congrFun hi i
      simp [unit] at e
      linarith [hn i]
    simp only [no, or_false, mem_image, mem_univ, true_and]
    split
    · rename_i h
      obtain ⟨i,hi⟩ := subaxis _ h
      exact iff_of_true (by decide) ⟨i,by simpa using hi.symm⟩
    · rename_i h
      exact iff_of_false (by decide) (by rintro ⟨i,rfl⟩; exact h (at_origin i))
  rw [show deg fan 0 = (fan.nb 0).card from degree _ _, e, card_image_of_injective _ unit_inj]
  simp

lemma partial_cost (P : V × V → Prop) (hp : ∀ e, P e → axis e)
    (f : V → ℝ) (hf : (Function.support f).Finite)
    (s : Finset (V × V)) (hs : ∀ e ∈ s, P e) :
    ∑ e ∈ s, (f e.1 - f e.2)^2 ≤ cost (lattice P hp) f := by
  let S := s.image Prod.fst ∪ s.image Prod.snd
  let d (e : V × V) := if P e then (f e.1 - f e.2)^2 else 0
  have sub : s ⊆ S ×ˢ S := fun e he => mem_product.mpr
    ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩
  have eq (x y : V) : ((lattice P hp).w x y : ℝ) * (f x - f y)^2 = d (x,y) + d (y,x) := by
    by_cases a : P (x,y)
    · have b : ¬ P (y,x) := by
        intro b
        have p : level y = level x + 1 := up (hp _ a)
        have q : level x = level y + 1 := up (hp _ b)
        omega
      simp [lattice,d,a,b]
    · by_cases b : P (y,x)
      · simp [lattice,d,a,b]; ring
      · simp [lattice,d,a,b]
  calc
    _ = ∑ e ∈ s, d e := sum_congr rfl (fun e he => (ite_eq_left (hs e he)).symm)
    _ ≤ ∑ e ∈ S ×ˢ S, d e := sum_le_sum_of_subset_of_nonneg sub
      (fun e _ _ => by unfold d; split <;> positivity)
    _ = Shared.energy (lattice P hp) S f := by
      rw [sum_product, Shared.energy]
      simp_rw [eq, sum_add_distrib]
      rw [sum_comm (s := S) (t := S) (f := fun x y => d (y,x))]
      ring
    _ ≤ _ := energy_le _ _ hf

lemma fan_bound (f : V → ℝ) (hf : (Function.support f).Finite) (h0 : f 0 = 1) :
    1 ≤ cost fan f := by
  obtain ⟨s,hs,h⟩ := Fan.energy f hf h0
  exact h.trans (partial_cost street subaxis _ hf s hs)

def flip (e : V × V) : V × V := (-e.2,-e.1)

lemma flip_axis {e : V × V} (h : street e) : axis (flip e) := by
  obtain ⟨i,hi⟩ := subaxis _ h
  refine ⟨i,?_⟩
  simp [flip,hi]

lemma separated {e : V × V} (h : street e) : ¬ street (flip e) := by
  intro hf
  obtain ⟨hn,i,hi⟩ := shape h
  have hp := (shape hf).1 i
  simp [flip,hi,unit] at hp
  linarith [hn i]

lemma both (f : V → ℝ) (hf : (Function.support f).Finite) (h0 : f 0 = 1) :
    2 ≤ cost space f := by
  obtain ⟨s,hs,h⟩ := Fan.energy f hf h0
  have negfin : (Function.support (fun x => f (-x))).Finite :=
    hf.preimage neg_injective.injOn
  obtain ⟨t,ht,k⟩ := Fan.energy (fun x => f (-x)) negfin (by simpa)
  have d : Disjoint s (t.image flip) := by
    refine disjoint_left.mpr ?_
    intro e he ht'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht'
    exact separated (ht u hu) (hs _ he)
  have good (e) (he : e ∈ s ∪ t.image flip) : axis e := by
    rcases mem_union.mp he with l|r
    · exact subaxis e (hs _ l)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp r
    exact flip_axis (ht u hu)
  apply le_trans _ (partial_cost axis (fun _ a => a) _ hf _ good)
  have inj : Function.Injective flip := Function.LeftInverse.injective
    (show Function.LeftInverse flip flip from fun e => by simp [flip])
  rw [sum_union d, sum_image inj.injOn]
  simp only [flip]
  have r : (∑ e ∈ t, (f (-e.2) - f (-e.1))^2) = ∑ e ∈ t, (f (-e.1) - f (-e.2))^2 :=
    sum_congr rfl fun e _ => by ring
  rw [r]
  linarith

lemma first : 1/6 ≤ escape space 0 := by
  have h := Capacity.lower space 0 1 (by
    intro f hf h0
    obtain ⟨s,hs,he⟩ := Fan.energy f hf h0
    exact he.trans (partial_cost axis (fun _ a => a) _ hf s fun e e' => subaxis _ (hs e e')))
  rw [degree_space] at h
  linarith

lemma second : 1/3 ≤ escape space 0 := by
  have h := Capacity.lower space 0 2 both
  rw [degree_space] at h
  linarith

theorem lost_on_fan :
    (∀ x y, fan.w x y = if street (x,y) ∨ street (y,x) then 1 else 0) ∧
    deg fan 0 = 3 ∧ 1/3 ≤ escape fan 0 ∧ 0 < escape fan 0 := by
  have h := Capacity.lower fan 0 1 fan_bound
  rw [degree_fan] at h
  exact ⟨fun _ _ => rfl, degree_fan, by linarith, by linarith⟩

theorem certificate :
    (∀ j, Set.InjOn edge (↑(rays j ×ˢ range (2^j)))) ∧
    Pairwise (fun i j => Disjoint (stageEdges i) (stageEdges j)) ∧
    (∀ j, (stageEdges j).card = 3^(j+1) * 2^j) ∧
    (∀ j e, e ∈ stageEdges j →
      ((rays j).filter (fun r => e ∈ (range (2^j)).image (fun k => edge (r,k)))).card /
        ((rays j).card : ℝ) = 1/3^(j+1)) ∧
    HasSum (fun j => ∑ _ ∈ stageEdges j, weight j ^ 2) 1 ∧
    (∀ f : V → ℝ, (Function.support f).Finite → f 0 = 1 → 1 ≤ cost fan f) ∧
    (∀ f : V → ℝ, (Function.support f).Finite → f 0 = 1 → 2 ≤ cost space f) ∧
    deg space 0 = 6 ∧ 1/6 ≤ escape space 0 ∧ 1/3 ≤ escape space 0 :=
  ⟨edge_inj, stages, card_stage, chance, squares, fan_bound, both, degree_space, first, second⟩

end Arche.Lessons.Astra.ClaimsWalks1.Space
