import Mathlib.GroupTheory.Complement

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check04
set_option maxHeartbeats 4000000
variable {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (H : Subgroup G)
def chart (d : H → π.ker) (x : H) : G := (d x : G) * x
def crossed (d : H → π.ker) := ∀ x y : H,
  (d (x*y) : G) = (d x : G) * ((x:G) * d y * (x:G)⁻¹)
def compKer (K : Subgroup G) := Function.Bijective (fun x : K => π x)
def mult {A : Type*} [Group A] (s : A → G) := ∀ x y, s (x*y) = s x * s y

lemma proj (d : H → π.ker) (x : H) : π (chart π H d x) = π x := by
  simp [chart, show π (d x) = 1 from (d x).property]

lemma coords (s : H → G) (hs : ∀ x, π (s x) = π x) :
    ∃! d, s = chart π H d := by
  refine ⟨fun x => ⟨s x * (x:G)⁻¹, by simp [MonoidHom.mem_ker, hs]⟩,
    by funext x; simp [chart], ?_⟩
  intro d e
  subst s
  funext x
  apply Subtype.ext
  simp [chart]

lemma rule (d : H → π.ker) : mult (chart π H d) ↔ crossed π H d := by
  unfold mult crossed chart
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  simp only [Subgroup.coe_mul]
  rw [← eq_mul_inv_iff_mul_eq]
  simp [mul_assoc]

lemma graph (h : compKer π H) (d : H → π.ker) :
    (∃ K : Subgroup G, Set.range (chart π H d) = (K : Set G)) ↔ crossed π H d := by
  rw [← rule]
  constructor
  · rintro ⟨K,e⟩ x y
    have mem (z) : chart π H d z ∈ (K : Set G) := by rw [← e]; exact Set.mem_range_self z
    have a := K.mul_mem (mem x) (mem y)
    change _ ∈ (K : Set G) at a
    rw [← e] at a
    obtain ⟨z,hz⟩ := a
    have b := congrArg π hz
    rw [proj, map_mul, proj, proj, ← map_mul] at b
    exact (h.1 (show π z = π ((x*y : H) : G) from b)) ▸ hz
  · intro hm
    let f : H →* G := {
                         toFun := chart π H d
                         map_one' := by
                           have a := hm 1 1
                           rw [one_mul] at a
                           exact (mul_left_cancel (a.symm.trans (mul_one _).symm))
                         map_mul' := hm }
    exact ⟨f.range,rfl⟩

lemma allGraphs (h : compKer π H) (K : Subgroup G) (k : compKer π K) :
    ∃! d, crossed π H d ∧ Set.range (chart π H d) = (K : Set G) := by
  let e := Equiv.ofBijective _ k
  let s := fun x : H => (e.symm (π x) : G)
  have hs : ∀ x, π (s x) = π x := fun x => e.apply_symm_apply _
  obtain ⟨d,hd,_⟩ := coords π H s hs
  have eq : Set.range (chart π H d) = (K : Set G) := by
    rw [← hd]
    ext g
    constructor
    · rintro ⟨x,rfl⟩
      exact (e.symm _).property
    · intro hg
      obtain ⟨x,hx⟩ := h.2 (π g)
      exact ⟨x, congrArg Subtype.val (show e.symm (π x) = ⟨g,hg⟩ from
        e.symm_apply_eq.mpr hx)⟩
  refine ⟨d,⟨(graph π H h d).mp ⟨K,eq⟩,eq⟩,?_⟩
  rintro d' ⟨_,eq'⟩
  funext x
  have mem : chart π H d' x ∈ (K : Set G) := by rw [← eq']; exact Set.mem_range_self x
  have mem' : chart π H d x ∈ (K : Set G) := by rw [← eq]; exact Set.mem_range_self x
  exact Subtype.ext (mul_right_cancel (congrArg Subtype.val
    (k.1 (a₁ := ⟨_,mem⟩) (a₂ := ⟨_,mem'⟩) ((proj π H d' x).trans (proj π H d x).symm))))

theorem certificate (h : compKer π H) :
    (∀ s : Q → G, (∀ q, π (s q) = q) ↔ ∀ x : H, π (s (π x)) = π x) ∧
    Function.Bijective (fun s : Q → G => fun x : H => s (π x)) ∧
    (∀ s : Q → G, (mult s ↔ mult (fun x : H => s (π x))) ∧
      Set.range s = Set.range (fun x : H => s (π x))) ∧
    (∀ s : H → G, (∀ x, π (s x) = π x) → ∃! d, s = chart π H d) ∧
    (∀ d, (∀ x y, chart π H d x * chart π H d y * (chart π H d (x*y))⁻¹ =
      (d x : G) * ((x:G)*d y*(x:G)⁻¹) * (d (x*y) : G)⁻¹) ∧
      (mult (chart π H d) ↔ crossed π H d)) ∧
    (∀ K : Subgroup G, compKer π K →
      ∃! d, crossed π H d ∧ Set.range (chart π H d) = (K : Set G)) ∧
    (∀ d, (∃ K : Subgroup G, Set.range (chart π H d) = (K : Set G)) ↔ crossed π H d) ∧
    (∀ d K, Set.range (chart π H d) = ((K : Subgroup G) : Set G) → compKer π K) := by
  let e := Equiv.ofBijective _ h
  refine ⟨fun s => ⟨fun a x => a _,fun a q => ?_⟩, ?_,fun s => ⟨⟨?_,?_⟩,?_⟩,
    coords π H,fun d => ⟨?_,rule π H d⟩,allGraphs π H h,graph π H h,?_⟩
  · obtain ⟨x,rfl⟩ := h.2 q
    exact a x
  · exact (Equiv.arrowCongr e.symm (Equiv.refl G)).bijective
  · intro a x y
    simp [Subgroup.coe_mul, a _ _]
  · intro a p q
    obtain ⟨x,rfl⟩ := h.2 p
    obtain ⟨y,rfl⟩ := h.2 q
    simpa using a x y
  · ext g
    constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨x,rfl⟩ := h.2 q
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨π x,rfl⟩
  · intro x y
    simp [chart,mul_assoc]
  · intro d K eq
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ he
      change π x = π y at he
      change x ∈ (K : Set G) at hx
      change y ∈ (K : Set G) at hy
      rw [← eq] at hx hy
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      rw [proj,proj] at he
      exact Subtype.ext (congrArg (chart π H d) (h.1 (a₁ := i) (a₂ := j) he))
    · intro q
      obtain ⟨x,hx⟩ := h.2 q
      exact ⟨⟨chart π H d x,by rw [← SetLike.mem_coe, ← eq]; exact Set.mem_range_self x⟩,
        (proj π H d x).trans hx⟩
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check04
