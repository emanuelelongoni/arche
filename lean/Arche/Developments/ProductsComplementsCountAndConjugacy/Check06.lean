import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check06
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


section Counting
variable {G : Type*} [Group G] (N H : Subgroup G)
def orbitPt (g : G) := MulAut.conj g '' (H : Set G)
def C := N ⊓ Subgroup.centralizer (H : Set G)
def coset (n : N) := {x : G | (n : G)⁻¹ * x ∈ C N H}

lemma translate (m n : G) :
    orbitPt H n = orbitPt H m ↔ m⁻¹ * n ∈ (Subgroup.normalizer (H : Set G)) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro eq x
    constructor
    · intro hx
      have a : MulAut.conj n x ∈ orbitPt H m := eq ▸ Set.mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := a
      rw [show m⁻¹*n*x*(m⁻¹*n)⁻¹ = y from by
        simpa [MulAut.conj_apply,mul_assoc] using congrArg (fun z => m⁻¹*z*m) e.symm]
      exact hy
    · intro hx
      have a : MulAut.conj n x ∈ orbitPt H m :=
        ⟨_,hx, by simp [MulAut.conj_apply,mul_assoc]⟩
      rw [← eq] at a
      obtain ⟨y,hy,e⟩ := a
      exact (MulAut.conj n).injective e ▸ hy
  · intro h
    ext x
    simp only [orbitPt, Set.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_, (h y).mp hy, by simp [MulAut.conj_apply, mul_assoc]⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨n⁻¹*m*y*(n⁻¹*m)⁻¹, (h _).mpr ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
      simpa [mul_assoc] using hy

lemma step1 [N.Normal] (meet : ∀ x ∈ N, x ∈ H → x = (1:G)) :
    N ⊓ (Subgroup.normalizer (H : Set G)) = C N H := by
  ext n
  simp only [C, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hn,h⟩ => ⟨hn, fun x hx => ?_⟩,
    fun ⟨hn,h⟩ => ⟨hn, Subgroup.mem_normalizer_iff.mpr fun x => ?_⟩⟩
  · have a := N.mul_mem hn (Subgroup.Normal.conj_mem _ (N.inv_mem hn) x)
    rw [← mul_assoc, ← mul_assoc] at a
    have b := meet _ a (H.mul_mem ((Subgroup.mem_normalizer_iff.mp h x).mp hx) (H.inv_mem hx))
    exact ((mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp b))).symm
  · constructor
    · intro hx
      rwa [← h x hx, mul_inv_cancel_right]
    · intro hx
      have e := h _ hx
      have : n*x*n⁻¹ = x := by
        calc
          _ = n⁻¹ * (n*x*n⁻¹*n) := by rw [e]; simp
          _ = x := by simp [mul_assoc]
      rwa [this] at hx

lemma step2 (n h : G) (hh : h ∈ H) : orbitPt H (n*h) = orbitPt H n :=
  (translate H _ _).mpr (by simpa using H.le_normalizer hh)

lemma countOrbit [N.Normal] (meet : ∀ x ∈ N, x ∈ H → x = (1:G))
    (cover : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n*h = g) :
    N ⊓ (Subgroup.normalizer (H : Set G)) = C N H ∧
    (∀ g : G, g ∈ (Subgroup.normalizer (H : Set G)) ↔ ∃ n ∈ C N H, ∃ h ∈ H, n*h = g) ∧
    (∀ n m : N, orbitPt H n = orbitPt H m ↔ coset N H n = coset N H m) ∧
    ∃ F : Set.range (coset N H) ≃ Set.range (orbitPt H),
      ∀ n : N, (F ⟨coset N H n,n,rfl⟩).val = orbitPt H n := by
  have s1 := step1 N H meet
  have s3 : ∀ g : G, g ∈ (Subgroup.normalizer (H : Set G)) ↔ ∃ n ∈ C N H, ∃ h ∈ H, n*h = g := by
    rw [← s1]
    intro g
    constructor
    · obtain ⟨n,hn,h,hh,rfl⟩ := cover g
      intro hg
      exact ⟨n,⟨hn,by simpa using (Subgroup.normalizer (H : Set G)).mul_mem hg ((Subgroup.normalizer (H : Set G)).inv_mem (H.le_normalizer hh))⟩,h,hh,rfl⟩
    · rintro ⟨n,hn,h,hh,rfl⟩
      exact (Subgroup.normalizer (H : Set G)).mul_mem hn.2 (H.le_normalizer hh)
  have s4 : ∀ n m : N, orbitPt H n = orbitPt H m ↔ coset N H n = coset N H m := by
    intro n m
    rw [translate]
    have hn := N.mul_mem (N.inv_mem m.property) n.property
    constructor
    · intro h
      have a : (m:G)⁻¹ * n ∈ C N H := s1 ▸ (show _ ∈ N ⊓ (Subgroup.normalizer (H : Set G)) from ⟨hn,h⟩)
      ext x
      exact ⟨fun b => by simpa [coset,mul_assoc] using (C N H).mul_mem a b,
        fun b => by simpa [coset,mul_assoc] using (C N H).mul_mem ((C N H).inv_mem a) b⟩
    · intro e
      have a : (n:G) ∈ coset N H m := e ▸ (show (n:G) ∈ coset N H n by simp [coset])
      change (m:G)⁻¹ * n ∈ C N H at a
      rw [← s1] at a
      exact a.2
  let f : Set.range (coset N H) → Set.range (orbitPt H) :=
    fun x => ⟨orbitPt H x.property.choose,_,rfl⟩

  have he (n : N) : (f ⟨coset N H n,n,rfl⟩).val = orbitPt H n :=
    (s4 _ _).mpr (Exists.choose_spec (show coset N H n ∈ Set.range (coset N H) from ⟨n,rfl⟩))
  refine ⟨s1,s3,s4,Equiv.ofBijective f ⟨?_,?_⟩,he⟩
  · intro x y e
    exact Subtype.ext (x.property.choose_spec.symm.trans
      (((s4 _ _).mp (congrArg Subtype.val e)).trans y.property.choose_spec))
  · rintro ⟨_,g,rfl⟩
    obtain ⟨n,hn,h,hh,rfl⟩ := cover g
    exact ⟨_,Subtype.ext ((he ⟨n,hn⟩).trans (step2 H n h hh).symm)⟩
end Counting

-- In S₃ × C₂ graphs are pairs {(1,0),(u,1)} for u² = 1.
-- Conjugation acts on the first coordinate alone.
abbrev P := Equiv.Perm (Fin 3)
def a : P := Equiv.swap 0 1
def b : P := Equiv.swap 0 2
def liftC (u : P) (x : Bool) : P := if x then u else 1
def homC (u : P) : Prop := ∀ x y, liftC u (xor x y) = liftC u x * liftC u y
def pairMul (x y : P × Bool) := (x.1*y.1,xor x.2 y.2)
def pairInv (x : P × Bool) := (x.1⁻¹,x.2)
def conjugate (g x : P × Bool) := pairMul (pairMul g x) (pairInv g)
def pairGraph (u : P) := Set.range fun x : Bool => (liftC u x,x)
def orbitC (u : P) := Set.range fun g : P => g*u*g⁻¹

def twist (n : π.ker) (d : H → π.ker) (x : H) : π.ker :=
  ⟨(n:G)*d x*((x:G)*n*(x:G)⁻¹)⁻¹, by
    simp [MonoidHom.mem_ker, show π n = 1 from n.property,
      show π (d x) = 1 from (d x).property]⟩

theorem certificate (h : compKer π H) :
    (∀ d, (∃ K : Subgroup G, Set.range (chart π H d) = (K : Set G)) ↔ crossed π H d) ∧
    (∀ K : Subgroup G, compKer π K →
      ∃! d, crossed π H d ∧ Set.range (chart π H d) = (K : Set G)) ∧
    (homC a ∧ homC b ∧ ¬ homC (a*b)) ∧
    Nonempty (Set.range (coset π.ker H) ≃ Set.range (orbitPt H)) ∧
    (∀ g : P × Bool, ∀ u, conjugate g '' pairGraph u = pairGraph (g.1*u*g.1⁻¹)) ∧
    Function.Injective pairGraph ∧
    (homC 1 ∧ ¬ Nonempty (orbitC 1 ≃ orbitC a)) ∧
    (∀ (n : π.ker) d, crossed π H d →
      (fun z : G => (n:G)*z*(n:G)⁻¹) '' Set.range (chart π H d) =
        Set.range (chart π H (twist π H n d))) := by
  refine ⟨graph π H h,allGraphs π H h,by unfold homC; decide,?_,?_,?_,⟨by unfold homC; decide,?_⟩,?_⟩
  · have meet : ∀ x ∈ π.ker, x ∈ H → x = (1:G) := by
      intro x hx hh
      exact congrArg Subtype.val (h.1 (a₁ := ⟨x,hh⟩) (a₂ := 1)
        ((show π x = 1 from hx).trans (map_one π).symm))
    have cover : ∀ g : G, ∃ n ∈ π.ker, ∃ x ∈ H, n*x = g := by
      intro g
      obtain ⟨x,hx⟩ := h.2 (π g)
      change π (x:G) = π g at hx
      exact ⟨g*(x:G)⁻¹,by simp [MonoidHom.mem_ker,hx],x,x.property,by simp⟩
    obtain ⟨F,_⟩ := (countOrbit π.ker H meet cover).2.2.2
    exact ⟨F⟩
  · rintro ⟨g,i⟩ u
    unfold pairGraph
    rw [← Set.range_comp]
    congr 1
    funext j
    cases i <;> cases j <;> simp [conjugate,pairMul,pairInv,liftC]
  · intro u v e
    have mem : (u,true) ∈ pairGraph v := by rw [← e]; exact ⟨true,rfl⟩
    obtain ⟨j,hj⟩ := mem
    cases j <;> simp [liftC] at hj
    exact hj.symm
  · rintro ⟨e⟩
    have same (u : orbitC 1) : u.val = 1 := by
      obtain ⟨_,g,rfl⟩ := u
      simp
    let x : orbitC a := ⟨1*a*1⁻¹,1,rfl⟩
    let y : orbitC a := ⟨b*a*b⁻¹,b,rfl⟩
    have ne : (1:P)*a*1⁻¹ ≠ b*a*b⁻¹ := by decide
    exact ne (congrArg Subtype.val (e.symm.injective
      (Subtype.ext ((same (e.symm x)).trans (same (e.symm y)).symm))))
  · intro n d _
    rw [← Set.range_comp]
    congr 1
    funext x
    simp [Function.comp,chart,twist,mul_assoc]
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check06
