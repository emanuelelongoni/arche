import Mathlib
import Arche.Lessons.Simplicial.Chains

import Arche.Lessons.Simplicial.Boundary
noncomputable section
namespace Arche.Lessons.Simplicial.MayerVietoris
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} [Finite V] [LinearOrder V] {R : Type} [CommRing R]
open Arche.Lessons.Simplicial.Boundary

variable (A D : Complex V)

def meet : Complex V :=
  ⟨A.faces ∩ D.faces,⟨A.empty,D.empty⟩,fun h g => ⟨A.down h.1 g,D.down h.2 g⟩⟩
def union : Complex V :=
  ⟨A.faces ∪ D.faces,.inl A.empty,fun h g => h.imp (A.down · g) (D.down · g)⟩

section
omit [LinearOrder V]
lemma ma : (meet A D).faces ⊆ A.faces := fun _ h => h.1
lemma md : (meet A D).faces ⊆ D.faces := fun _ h => h.2
lemma au : A.faces ⊆ (union A D).faces := fun _ => Or.inl
lemma du : D.faces ⊆ (union A D).faces := fun _ => Or.inr
end

variable {A D} {r : Bool} {k : ℕ} {a b : E R V}

lemma both (ha : a ∈ C R A k) (hd : a ∈ C R D k) : a ∈ C R (meet A D) k :=
  supports.mpr fun s h => ⟨⟨(supports.mp ha s h).1,(supports.mp hd s h).1⟩,
    (supports.mp ha s h).2⟩

lemma decompose (ha : a ∈ C R (union A D) k) :
    ∃ x ∈ C R A k, ∃ y ∈ C R D k, x+y = a := by
  apply Submodule.mem_sup.mp
  refine (show C R (union A D) k ≤ C R A k ⊔ C R D k from ?_) ha
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl,h,rfl⟩
  rcases h with h|h
  · exact Submodule.mem_sup_left (gen R h)
  · exact Submodule.mem_sup_right (gen R h)

def connectingCycle (z : Z R (union A D) r (k+1))
    (ha : a ∈ C R A (k+1)) (hb : b ∈ C R D (k+1)) (e : a+b = z.val) :
    Z R (meet A D) r k := by
  have eq : diff R r (k+1) a = -diff R r (k+1) b :=
    eq_neg_of_add_eq_zero_left (by rw [← map_add,e]; exact z.property.2)
  exact ⟨_,both (dz r ha).1 (by rw [eq]; exact Submodule.neg_mem _ (dz r hb).1),(dz r ha).2⟩

lemma rule (z : Z R (union A D) r (k+1))
    (ha : a ∈ C R A (k+1)) (hb : b ∈ C R D (k+1)) (e : a+b = z.val)
    {c d : E R V} (hc : c ∈ C R A (k+1)) (hd : d ∈ C R D (k+1)) (g : c+d = z.val) :
    cls (connectingCycle z ha hb e) = cls (connectingCycle z hc hd g) := by
  apply (same _ _).mpr
  have eq : a-c = d-b := by rw [sub_eq_sub_iff_add_eq_add,e,add_comm d,g]
  exact ⟨a-c,both (Submodule.sub_mem _ ha hc) (by rw [eq]; exact Submodule.sub_mem _ hd hb),
    map_sub _ _ _⟩

variable (R A D r k)
def leftMap := (incl R (ma A D) r k).prod (-(incl R (md A D) r k))
def sumMap := (incl R (au A D) r k).coprod (incl R (du A D) r k)

lemma connection : ∃ δ : H R (union A D) r (k+1) →ₗ[R] H R (meet A D) r k,
    ∀ (z : Z R (union A D) r (k+1)) {a b : E R V}
      (ha : a ∈ C R A (k+1)) (hb : b ∈ C R D (k+1)) (e : a+b = z.val),
      δ (cls z) = cls (connectingCycle z ha hb e) := by
  choose x hx y hy he using fun z : Z R (union A D) r (k+1) => decompose z.property.1
  let g : Z R (union A D) r (k+1) →ₗ[R] H R (meet A D) r k := {
    toFun z := cls (connectingCycle z (hx z) (hy z) (he z))
    map_add' := by
      intro z w
      exact rule _ _ _ _ (Submodule.add_mem _ (hx z) (hx w))
        (Submodule.add_mem _ (hy z) (hy w)) (by rw [add_add_add_comm,he,he]; rfl)
        |>.trans (congrArg (fun t => cls t) (Subtype.ext (map_add _ _ _)))
    map_smul' := by
      intro t z
      exact rule _ _ _ _ (Submodule.smul_mem _ t (hx z))
        (Submodule.smul_mem _ t (hy z)) (by rw [← smul_add,he]; rfl)
        |>.trans (congrArg (fun u => cls u) (Subtype.ext (map_smul _ _ _))) }
  have kill : (B R (union A D) r (k+1)).comap (Z R (union A D) r (k+1)).subtype ≤
      LinearMap.ker g := by
    intro z hz
    obtain ⟨t,ht,et⟩ := (show z.val ∈ B R (union A D) r (k+1) from hz)
    obtain ⟨a,ha,b,hb,rfl⟩ := decompose ht
    apply LinearMap.mem_ker.mpr
    refine (rule z (hx z) (hy z) (he z) (dz r ha).1 (dz r hb).1
      (by rw [← map_add,et])).trans ?_
    apply (zeroClass _).mpr
    change diff R r (k+1) (diff R r (k+2) a) ∈ _
    rw [show diff R r (k+1) (diff R r (k+2) a) = 0 from (dz r ha).2]
    exact Submodule.zero_mem _
  exact ⟨Submodule.liftQ _ g kill,fun z _ _ ha hb e => rule z (hx z) (hy z) (he z) ha hb e⟩


lemma middle : Function.Exact (leftMap R A D r k) (sumMap R A D r k) := by
  rintro ⟨x,y⟩
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
  induction y using Submodule.Quotient.induction_on with
  | _ y =>
  constructor
  · intro h
    let z := liftZ (au A D) x + liftZ (du A D) y
    obtain ⟨t,ht,et⟩ := (zeroClass z).mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := decompose ht
    change diff R r (k+1) (a+b) = x.val+y.val at et
    rw [map_add] at et
    let u : Z R A r k := ⟨_,dz r ha⟩
    let v : Z R D r k := ⟨_,dz r hb⟩
    have e : x.val-u.val = v.val-y.val := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm v.val]
      exact et.symm
    let w : Z R (meet A D) r k := ⟨_,both (x-u).property.1 (by
      change x.val-u.val ∈ _
      rw [e]; exact (v-y).property.1),(x-u).property.2⟩
    refine ⟨cls w,Prod.ext ?_ ?_⟩
    · change cls (liftZ (ma A D) w) = cls x
      symm
      apply (same _ _).mpr
      exact ⟨a,ha,by change u.val = x.val - (x.val-u.val); abel⟩
    · change cls (-liftZ (md A D) w) = cls y
      symm
      apply (same _ _).mpr
      exact ⟨b,hb,by change v.val = y.val - -(x.val-u.val); rw [e]; abel⟩
  · rintro ⟨t,ht⟩
    rw [← ht]
    induction t using Submodule.Quotient.induction_on with
    | _ t =>
      change cls (liftZ (au A D) (liftZ (ma A D) t)) +
        -cls (liftZ (du A D) (liftZ (md A D) t)) = 0
      exact add_neg_cancel _

/-- top.simplicial.mayer-vietoris.proof, the three exact positions for each adjacent pair. -/
theorem longExact :
    ∃ δ : H R (union A D) r (k+1) →ₗ[R] H R (meet A D) r k,
      Function.Exact (leftMap R A D r k) (sumMap R A D r k) ∧
      Function.Exact (sumMap R A D r (k+1)) δ ∧
      Function.Exact δ (leftMap R A D r k) := by
  obtain ⟨δ,ruleδ⟩ := connection R A D r k
  refine ⟨δ,middle R A D r k,?_,?_⟩
  · intro x
    constructor
    · induction x using Submodule.Quotient.induction_on with
      | _ z =>
      intro h
      obtain ⟨a,ha,b,hb,e⟩ := decompose z.property.1
      change δ (cls z) = 0 at h
      rw [ruleδ z ha hb e,zeroClass] at h
      obtain ⟨t,ht,et⟩ := h
      change diff R r (k+1) t = diff R r (k+1) a at et
      let u : Z R A r (k+1) := ⟨a-t,Submodule.sub_mem _ ha (monoC (ma A D) ht),
        LinearMap.mem_ker.mpr (by rw [map_sub,et,sub_self])⟩
      let v : Z R D r (k+1) := ⟨t+b,Submodule.add_mem _ (monoC (md A D) ht) hb,
        LinearMap.mem_ker.mpr (by rw [map_add,et,← map_add,e]; exact z.property.2)⟩
      refine ⟨(cls u,cls v),?_⟩
      change cls (liftZ (au A D) u + liftZ (du A D) v) = cls z
      apply congrArg cls
      apply Subtype.ext
      change a-t+(t+b) = z.val
      rw [← e]; abel
    · rintro ⟨⟨a,b⟩,rfl⟩
      induction a using Submodule.Quotient.induction_on with
      | _ a =>
      induction b using Submodule.Quotient.induction_on with
      | _ b =>
      let z := liftZ (au A D) a + liftZ (du A D) b
      change δ (cls z) = 0
      rw [ruleδ z a.property.1 b.property.1 rfl,zeroClass]
      change diff R r (k+1) a.val ∈ _
      rw [LinearMap.mem_ker.mp a.property.2]
      exact Submodule.zero_mem _
  · intro x
    constructor
    · induction x using Submodule.Quotient.induction_on with
      | _ x =>
      intro h
      have ha : cls (liftZ (ma A D) x) = 0 := congrArg Prod.fst h
      have hb : cls (liftZ (md A D) x) = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
      obtain ⟨a,ha,ea⟩ := (zeroClass _).mp ha
      obtain ⟨b,hb,eb⟩ := (zeroClass _).mp hb
      let z : Z R (union A D) r (k+1) :=
        ⟨a + -b,Submodule.add_mem _ (monoC (au A D) ha)
          (Submodule.neg_mem _ (monoC (du A D) hb)),LinearMap.mem_ker.mpr (by
            rw [map_add,map_neg,ea,eb]; exact add_neg_cancel _)⟩
      refine ⟨cls z,?_⟩
      rw [ruleδ z ha (Submodule.neg_mem _ hb) rfl]
      exact congrArg cls (Subtype.ext ea)
    · rintro ⟨z,rfl⟩
      induction z using Submodule.Quotient.induction_on with
      | _ z =>
      obtain ⟨a,ha,b,hb,e⟩ := decompose z.property.1
      change leftMap R A D r k (δ (cls z)) = 0
      rw [ruleδ z ha hb e]
      let w := connectingCycle z ha hb e
      apply Prod.ext
      · exact (zeroClass (liftZ (ma A D) w)).mpr ⟨a,ha,rfl⟩
      · change -cls (liftZ (md A D) w) = 0
        rw [neg_eq_zero,zeroClass]
        refine ⟨-b,Submodule.neg_mem _ hb,?_⟩
        rw [map_neg]
        symm
        exact eq_neg_of_add_eq_zero_left (by
          change diff R r (k+1) a + _ = _
          rw [← map_add,e]; exact z.property.2)

/-- top.simplicial.mayer-vietoris.proof, surjectivity at the bottom. -/
theorem endpoint (h : k = 0 ∨ (r = false ∧ k = 1)) :
    Function.Surjective (sumMap R A D r k) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
  have z {L : Complex V} {y : E R V} (hy : y ∈ C R L k) :
      diff R r k y = 0 := by
    rcases h with rfl|⟨rfl,rfl⟩
    · induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l,hl,_,rfl⟩ := hy
        rw [List.length_eq_zero_iff.mp hl,word]
        unfold diff
        split <;> simp
      | zero => simp
      | add _ _ _ _ u v => rw [map_add,u,v,add_zero]
      | smul _ _ _ u => rw [map_smul,u,smul_zero]
    · simp [diff]
  obtain ⟨a,ha,b,hb,e⟩ := decompose x.property.1
  let u : Z R A r k := ⟨a,ha,z ha⟩
  let v : Z R D r k := ⟨b,hb,z hb⟩
  refine ⟨(cls u,cls v),?_⟩
  change cls (liftZ (au A D) u + liftZ (du A D) v) = cls x
  exact congrArg cls (Subtype.ext e)

end Arche.Lessons.Simplicial.MayerVietoris
