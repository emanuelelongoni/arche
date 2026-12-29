import Arche.Lessons.SurfaceWords.VanKampen
import Mathlib
set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Glue

open Set
open Arche.Lessons.SurfaceWords.VanKampen hiding incl

def incl {U X : Set ℂ} (h : U ⊆ X) : C(U,X) := ⟨Set.inclusion h, continuous_inclusion h⟩

abbrev pull (X U : Set ℂ) := (Subtype.val : X → ℂ) ⁻¹' U
def down (X U : Set ℂ) : C(pull X U, U) :=
  ⟨fun x => ⟨x.1.1,x.2⟩,by fun_prop⟩

def up {X U : Set ℂ} (h : U ⊆ X) : C(U, pull X U) :=
  ⟨fun x => ⟨⟨x.1,h x.2⟩,x.2⟩,by fun_prop⟩

lemma glue {X U V : Set ℂ} (hU : U ⊆ X) (hV : V ⊆ X)
    (oU : IsOpen U) (oV : IsOpen V) (cover : U ∪ V = X)
    (pU : IsPathConnected U) (pV : IsPathConnected V) (cv : Convex ℝ (U ∩ V))
    {b : ℂ} (bu : b ∈ U) (bv : b ∈ V) {G : Type} [Group G]
    (f : FundamentalGroup U ⟨b,bu⟩ →* G) (g : FundamentalGroup V ⟨b,bv⟩ →* G) :
    ∃! h : FundamentalGroup X ⟨b,hU bu⟩ →* G,
      (∀ a, h (FundamentalGroup.map (incl hU) ⟨b,bu⟩ a) = f a) ∧
      ∀ a, h (FundamentalGroup.map (incl hV) ⟨b,bv⟩ a) = g a := by
  let x : X := ⟨b,hU bu⟩
  let A := pull X U
  let B := pull X V
  have hx : x ∈ A ∩ B := ⟨bu,bv⟩
  have oA : IsOpen A := oU.preimage continuous_subtypeVal
  have oB : IsOpen B := oV.preimage continuous_subtypeVal
  have all : A ∪ B = univ := eq_univ_of_forall fun y =>
    show (y:ℂ) ∈ U ∪ V from cover.symm ▸ y.property
  have ab : U ∩ V ⊆ X := inter_subset_left.trans hU
  have nc : (U ∩ V).Nonempty := ⟨b,bu,bv⟩
  let equiv : ↥(A ∩ B) ≃ₜ ↥(U ∩ V) := {
    toFun := down X (U ∩ V)
    invFun := up ab
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (down _ _).continuous
    continuous_invFun := (up ab).continuous }
  have := cv.contractibleSpace nc
  have : ContractibleSpace ↥(A ∩ B) := equiv.contractibleSpace
  let F : FundamentalGroup A ⟨x,hx.1⟩ →* G := f.comp (FundamentalGroup.map (down X U) _)
  let H : FundamentalGroup B ⟨x,hx.2⟩ →* G := g.comp (FundamentalGroup.map (down X V) _)
  obtain ⟨k,⟨kf,kg⟩,uniq⟩ := van_kampen oA oB all (pU.preimage_coe hU) (pV.preimage_coe hV)
    ((cv.isPathConnected nc).preimage_coe ab) hx F H (by
      intro a
      rw [Subsingleton.elim a 1,map_one,map_one,map_one,map_one])
  refine ⟨k,⟨?_,?_⟩,?_⟩
  · intro a
    obtain ⟨p,rfl⟩ := cls_surj a
    exact kf (FundamentalGroup.map (up hU) _ (cls p))
  · intro a
    obtain ⟨p,rfl⟩ := cls_surj a
    exact kg (FundamentalGroup.map (up hV) _ (cls p))
  · rintro l ⟨lf,lg⟩
    refine uniq l ⟨?_,?_⟩
    · intro a
      obtain ⟨p,rfl⟩ := cls_surj a
      exact lf (FundamentalGroup.map (down X U) _ (cls p))
    · intro a
      obtain ⟨p,rfl⟩ := cls_surj a
      exact lg (FundamentalGroup.map (down X V) _ (cls p))

open Complex Filter Topology

/-- Exclude the whole real line through the endpoint and a puncture. -/
def avoid (a p : ℂ) : Set ℂ := {z | ((z-a)/(p-a)).im ≠ 0}

lemma avoid_open (a p : ℂ) : IsOpen (avoid a p) :=
  isOpen_ne_fun (by fun_prop) continuous_const

lemma avoid_dense {a p : ℂ} (ha : p ≠ a) : Dense (avoid a p) := by
  refine dense_iff_inter_open.mpr ?_
  rintro U o ⟨z,hz⟩
  by_cases h : ((z-a)/(p-a)).im = 0
  · have c : Continuous (fun t : ℝ => z + t*I*(p-a)) := by fun_prop
    have e : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t*I*(p-a) ∈ U :=
      (c.continuousWithinAt (x := 0)).eventually (o.eventually_mem (by simpa using hz))
    obtain ⟨t,ht,hu⟩ := (e.and self_mem_nhdsWithin).exists
    refine ⟨_,ht,?_⟩
    change ((z + t*I*(p-a)-a)/(p-a)).im ≠ 0
    rw [add_sub_right_comm,add_div,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ha)]
    simpa [h] using (show 0 < t from hu).ne'
  · exact ⟨_,hz,h⟩

lemma free_segment {E S : Set ℂ} {a z : ℂ} (cv : Convex ℝ E) (ha : a ∈ E \ S)
    (hz : z ∈ E) (h : ∀ p ∈ S, z ∈ avoid a p) : JoinedIn (E \ S) a z := by
  apply JoinedIn.of_segment_subset
  intro p hp
  refine ⟨cv.segment_subset ha.1 hz hp,fun hps => h p hps ?_⟩
  rw [segment_eq_image'] at hp
  obtain ⟨t,_,e⟩ := hp
  have he : p-a = (t:ℂ)*(z-a) := by rw [← Complex.real_smul,← e]; ring
  have hn : p-a ≠ 0 := sub_ne_zero.mpr fun eq => ha.2 (eq ▸ hps)
  have f : (t:ℂ)*((z-a)/(p-a)) = 1 := by rw [← mul_div_assoc,← he,div_self hn]
  have ht : t ≠ 0 := by intro et; simp [et] at f
  simpa [ht] using congrArg Complex.im f

/-- The two segments from a generic intermediate point avoid every puncture. -/
theorem connected {E S : Set ℂ} (o : IsOpen E) (cv : Convex ℝ E)
    (ne : E.Nonempty) (sf : S.Finite) : IsPathConnected (E \ S) := by
  obtain ⟨a,ha⟩ := (sf.countable.dense_compl ℝ).inter_open_nonempty E o ne
  refine ⟨a,ha,?_⟩
  intro b hb
  have hd : Dense (⋂ p ∈ S, avoid a p ∩ avoid b p) := by
    refine dense_biInter_of_isOpen (fun _ _ => (avoid_open _ _).inter (avoid_open _ _))
      sf.countable ?_
    intro p hp
    have pa := avoid_dense (a := a) (p := p) (fun e => ha.2 (e ▸ hp))
    have pb := avoid_dense (a := b) (p := p) (fun e => hb.2 (e ▸ hp))
    refine dense_iff_inter_open.mpr fun U hU hne => ?_
    rw [← inter_assoc]
    exact pb.inter_open_nonempty _ (hU.inter (avoid_open _ _)) (pa.inter_open_nonempty U hU hne)
  obtain ⟨z,hz,hw⟩ := hd.inter_open_nonempty E o ne
  simp only [mem_iInter,mem_inter_iff] at hw
  exact (free_segment cv ha hz (fun p hp => (hw p hp).1)).trans
    (free_segment cv hb hz (fun p hp => (hw p hp).2)).symm

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Glue

