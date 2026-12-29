import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Parametrize

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Gluing
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Borders Round Equation Rays Parametrize

lemma flat_edge (i j : Rim n) (d e : D) (t u : unitInterval) (w v : S) :
    ringFlat i d t w = ringFlat j e u v ↔
      i = j ∧ d = e ∧ t = u ∧ (t.val = 0 ∨ w = v) := by
  constructor
  · intro h
    obtain ⟨rfl,rfl,a⟩ := same_ray false i d (along_mem t) (along_mem u) (congrArg Prod.fst h)
    have b : scaled (size t) w = scaled (size u) v := congrArg Prod.snd h
    have eq := congrArg norm b
    rw [scale_norm (size_mem t).1,scale_norm (size_mem u).1] at eq
    have hu : t = u := Subtype.ext (by linarith [sum_time t,sum_time u])
    subst u
    refine ⟨rfl,rfl,rfl,?_⟩
    rcases (size_mem t).1.eq_or_lt with z|p
    · exact .inl ((size_zero _).mp z.symm)
    · exact .inr (recover_dir p p (d := w) (e := v) b).2
  · rintro ⟨rfl,rfl,rfl,z|rfl⟩
    · simp [ringFlat,scaled,(size_zero t).mpr z]
    · rfl

lemma round_edge (i j : Rim n) (d e : D) (t u : unitInterval) (w v : S) :
    ringRound i d t w = ringRound j e u v ↔
      i = j ∧ d = e ∧ t = u ∧ (t.val = 0 ∨ w = v) := by
  constructor
  · intro h
    obtain ⟨rfl,rfl,a⟩ := same_ray true i d t.property u.property (congrArg Prod.fst h)
    have hu : t = u := Subtype.ext a
    subst u
    refine ⟨rfl,rfl,rfl,?_⟩
    rcases ((height_nn _).mpr (ray_mem true i d t.property)).eq_or_lt with z|p
    · exact .inl ((ray_zero _ _ t.property).mp z.symm)
    · exact .inr (image_inj p (congrArg Prod.snd h))
  · rintro ⟨rfl,rfl,rfl,z|rfl⟩
    · rw [ringRound,ringRound,(ray_zero i d t.property).mpr z,image_zero,image_zero]
    · rfl

lemma join (q : core n) (w : S) (i : Rim n) (d : D) (t : unitInterval) (v : S) :
    (q.val,w.val) = ringFlat i d t v ↔ (q.val,ballImage 1 w) = ringRound i d t v := by
  have one : along 1 = 1 := (along_one 1).mpr rfl
  have sz : size 1 = 1 := by norm_num [size]
  have eq : ray false i d (along 1) = ray true i d 1 := by rw [one,at_core,at_core]
  have lev : height n (ray true i d 1) = 1 := on_core _
    ((ray_core true i d (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).mpr rfl)
  constructor
  · intro h
    have p : q.val = ray false i d (along t) := congrArg Prod.fst h
    have a := (ray_core false i d (along_mem t)).mp (p ▸ q.property)
    have e : t = 1 := Subtype.ext ((along_one t).mp a)
    subst t
    have b : w.val = scaled (size 1) v := congrArg Prod.snd h
    rw [sz,scaled,one_smul] at b
    have wv : w = v := Subtype.ext b
    change (q.val,ballImage 1 w) = ringRound i d 1 v
    rw [ringRound]
    change _ = (ray true i d 1,ballImage (height n (ray true i d 1)) v)
    rw [lev,p,eq,wv]
  · intro h
    have p : q.val = ray true i d t := congrArg Prod.fst h
    have e : t = 1 := Subtype.ext ((ray_core true i d t.property).mp (p ▸ q.property))
    subst t
    have b : ballImage 1 w = ballImage (height n (ray true i d 1)) v := congrArg Prod.snd h
    rw [lev] at b
    change q.val = ray true i d 1 at p
    have wv := image_inj zero_lt_one b
    rw [ringFlat,p,eq,sz,scaled,one_smul,wv]

theorem same (x y : Data n) : lay x = lay y ↔ bend x = bend y := by
  rcases x with ⟨q,w⟩|⟨i,d,t,w⟩ <;> rcases y with ⟨r,v⟩|⟨j,e,u,v⟩
  · change (q.val,w.val) = (r.val,v.val) ↔ (q.val,ballImage 1 w) = (r.val,ballImage 1 v)
    constructor
    · intro h
      have hq : q.val = r.val := congrArg Prod.fst h
      exact Prod.ext hq
        (congrArg (ballImage 1) (Subtype.ext (congrArg Prod.snd h)))
    · intro h
      have hq : q.val = r.val := congrArg Prod.fst h
      exact Prod.ext hq
        (congrArg Subtype.val (image_inj zero_lt_one (congrArg Prod.snd h)))
  · exact join q w j e u v
  · exact ⟨fun h => ((join r v i d t w).mp h.symm).symm,
      fun h => ((join r v i d t w).mpr h.symm).symm⟩
  · exact (flat_edge i j d e t u w v).trans (round_edge i j d e t u w v).symm

/-- Two continuous parametrizations of compact Hausdorff spaces with
the same fibres induce a homeomorphism. -/
theorem descend {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [CompactSpace A] [CompactSpace B] [T2Space B] [T2Space C]
    (f : A → B) (g : A → C) (cf : Continuous f) (cg : Continuous g)
    (sf : Surjective f) (sg : Surjective g) (eq : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ h : B ≃ₜ C, ∀ a, h (f a) = g a := by
  obtain ⟨r,rr⟩ := sf.hasRightInverse
  let k := g ∘ r
  have he (a) : k (f a) = g a := (eq _ _).mp (rr _)
  have ck : Continuous k :=
    (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr ((funext he : k ∘ f = g).symm ▸ cg)
  have bk : Bijective k := by
    constructor
    · intro a b h
      exact (rr a).symm.trans (((eq _ _).mpr h).trans (rr b))
    · intro y
      obtain ⟨x,rfl⟩ := sg y
      exact ⟨f x,he x⟩
  let h := Equiv.ofBijective k bk
  exact ⟨(show Continuous h from ck).homeoOfEquivCompactToT2,he⟩

/-- Step 3. Carry the entire border of the product to the rounded
hypersurface. In particular over the core this is just normalization. -/
theorem homeo (n : ℕ) :
    ∃ θ : body n ≃ₜ level n,
      (∀ z : body n, z.val.1 ∈ core n →
        (θ z).val = (z.val.1,(Shared.length z.val.2)⁻¹ • z.val.2)) ∧
      ∀ c : Data n, θ ⟨lay c,lay_mem c⟩ = ⟨bend c,bend_mem c⟩ := by
  have : CompactSpace (core n) := isCompact_iff_compactSpace.mp (compact_core n)
  have : CompactSpace (body n) := isCompact_iff_compactSpace.mp (compact_body n)
  let f := fun c : Data n => (⟨lay c,lay_mem c⟩ : body n)
  let g := fun c : Data n => (⟨bend c,bend_mem c⟩ : level n)
  have cf : Continuous f := lay_cont.subtype_mk _
  have cg : Continuous g := round_cont.subtype_mk _
  have sf : Surjective f := by
    intro z
    obtain ⟨c,e⟩ := lay_full z.val z.property
    exact ⟨c,Subtype.ext e⟩
  have sg : Surjective g := by
    intro z
    obtain ⟨c,e⟩ := bend_full z.val z.property
    exact ⟨c,Subtype.ext e⟩
  have eq (a b) : f a = f b ↔ g a = g b :=
    ⟨fun h => Subtype.ext ((same a b).mp (congrArg Subtype.val h)),
      fun h => Subtype.ext ((same a b).mpr (congrArg Subtype.val h))⟩
  obtain ⟨θ,e⟩ := descend f g cf cg sf sg eq
  refine ⟨θ,?_,e⟩
  intro z hz
  obtain ⟨p,_,r⟩ := (body_iff _).mp z.property
  have hw : ‖z.val.2‖ = 1 := r.resolve_right fun h => by
    obtain ⟨i,a⟩ := (rim_iff _ p).mp h
    exact (flat_pos i _ (hz i)).ne' a
  let w : S := ⟨z.val.2,by simpa [mem_sphere] using hw⟩
  let c : Data n := .inl (⟨z.val.1,hz⟩,w)
  exact (congrArg Subtype.val (show θ z = g c from e c)).trans
    (congrArg (Prod.mk z.val.1) (image_unit w))

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Gluing
