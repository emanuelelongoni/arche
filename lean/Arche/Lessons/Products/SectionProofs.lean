import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Products.SectionProofs
open Subgroup
variable {G : Type*} [Group G] (N H : Subgroup G)

def Comp : Prop :=
  (∀ g : G, ∃ n : N, ∃ h : H, (n : G) * h = g) ∧ N ⊓ H = ⊥

section Normal
variable [N.Normal]
local notation "q" => QuotientGroup.mk' N

def Sec (s : G ⧸ N →* G) := ∀ c, q (s c) = c

private theorem transversal :
    Comp N H ↔ Function.Bijective ((q).comp H.subtype) := by
  constructor
  · intro h
    constructor
    · intro a b hab
      change q a = q b at hab
      have m : (a : G) * (b : G)⁻¹ ∈ N ⊓ H :=
        ⟨(QuotientGroup.eq_one_iff _).mp (show q ((a : G) * (b : G)⁻¹) = 1 by
          rw [map_mul,map_inv,hab,mul_inv_cancel]), H.mul_mem a.property (H.inv_mem b.property)⟩
      rw [h.2] at m
      exact Subtype.ext (mul_inv_eq_one.mp (mem_bot.mp m))
    · intro c
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N c
      obtain ⟨n,k,rfl⟩ := h.1 g
      have hn : q n = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      rw [map_mul,hn,one_mul]
      exact ⟨k,rfl⟩
  · intro h
    constructor
    · intro g
      obtain ⟨k,hk⟩ := h.2 (q g)
      change q k = q g at hk
      have m : q (g * (k : G)⁻¹) = 1 := by rw [map_mul,map_inv,hk,mul_inv_cancel]
      exact ⟨⟨_,(QuotientGroup.eq_one_iff _).mp m⟩,k,inv_mul_cancel_right _ _⟩
    · apply bot_unique
      intro g hg
      have m : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg.1
      have e : (⟨g,hg.2⟩ : H) = 1 := h.1 (m.trans (map_one ((q).comp H.subtype)).symm)
      exact mem_bot.mpr (congrArg Subtype.val e)

noncomputable def restriction (h : Comp N H) : H ≃* G ⧸ N :=
  MulEquiv.ofBijective _ ((transversal N H).mp h)

noncomputable def inverseSection (h : Comp N H) : G ⧸ N →* G :=
  H.subtype.comp (restriction N H h).symm.toMonoidHom

theorem inversion :
    (∀ K (h : Comp N K), Sec N (inverseSection N K h) ∧
      (inverseSection N K h).range = K ∧ ∀ k : K, inverseSection N K h (q k) = k) ∧
    (∀ s, Sec N s → Function.Injective s ∧ Comp N s.range ∧
      ∀ h : Comp N s.range, inverseSection N s.range h = s) ∧
    ((∃ K, Comp N K) ↔ ∃ s, Sec N s) := by
  have s1 (K) (h : Comp N K) : Sec N (inverseSection N K h) ∧
      (inverseSection N K h).range = K ∧ ∀ k : K, inverseSection N K h (q k) = k := by
    let e := restriction N K h
    have left (k : K) : inverseSection N K h (q k) = k :=
      congrArg Subtype.val (e.symm_apply_apply k)
    refine ⟨fun c => e.apply_symm_apply c, le_antisymm ?_ ?_, left⟩
    · rintro _ ⟨c,rfl⟩
      exact (e.symm c).property
    · exact fun g hg => ⟨q g,left ⟨g,hg⟩⟩
  have s2 (s) (hs : Sec N s) : Function.Injective s ∧ Comp N s.range := by
    refine ⟨Function.LeftInverse.injective (show Function.LeftInverse q s from hs),
      (transversal N s.range).mpr ⟨?_,fun c => ⟨⟨s c,c,rfl⟩,hs c⟩⟩⟩
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ hab
    exact Subtype.ext (congrArg s (((hs a).symm.trans hab).trans (hs b)))
  -- s3. Recover the original section by applying the left inverse on its range.
  refine ⟨s1, fun s hs => ⟨(s2 s hs).1,(s2 s hs).2,?_⟩,
    ⟨fun ⟨K,h⟩ => ⟨_,(s1 K h).1⟩,fun ⟨s,h⟩ => ⟨_,(s2 s h).2⟩⟩⟩
  intro h
  apply MonoidHom.ext
  intro c
  have eq := (s1 s.range h).2.2 (⟨s c,c,rfl⟩ : s.range)
  change inverseSection N s.range h (q (s c)) = s c at eq
  rwa [hs c] at eq
end Normal
#print axioms inversion

def Retr (r : G →* G) := r.comp r = r ∧ r.ker = N ∧ r.range = H

theorem retraction :
    ((N.Normal ∧ Comp N H) ↔ ∃ r, Retr N H r) ∧
    (∀ r, Retr N H r → (∀ n : N, ∀ h : H, r (n * (h : G)) = h) ∧
      ∀ t, Retr N H t → t = r) ∧
    Retr (⊥ : Subgroup G) ⊤ (MonoidHom.id G) ∧ Retr (⊤ : Subgroup G) ⊥ 1 := by
  -- s1. Project to H by recovering the H factor from the coset, then include.
  have s1 (a : N.Normal ∧ Comp N H) : ∃ r, Retr N H r := by
    let _ := a.1
    let p := QuotientGroup.mk' N
    let r := (inverseSection N H a.2).comp p
    have factors (n : N) (h : H) : r (n * (h : G)) = h := by
      have m : p n = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      change inverseSection N H a.2 (p _) = _
      rw [map_mul,m,one_mul]
      exact (inversion N).1 H a.2 |>.2.2 h
    have fixes (h : H) : r h = h := by simpa using factors 1 h
    refine ⟨r, ?_, ?_, ?_⟩
    · ext g
      obtain ⟨n,h,rfl⟩ := a.2.1 g
      rw [MonoidHom.comp_apply,factors,fixes]
    · ext g
      change r g = 1 ↔ g ∈ N
      constructor
      · obtain ⟨n,h,rfl⟩ := a.2.1 g
        rw [factors]
        intro e
        rw [e,mul_one]
        exact n.property
      · intro hg
        simpa using factors ⟨g,hg⟩ 1
    · apply le_antisymm
      · rintro _ ⟨g,rfl⟩
        obtain ⟨n,h,rfl⟩ := a.2.1 g
        rw [factors]
        exact h.property
      · exact fun g hg => ⟨g,fixes ⟨g,hg⟩⟩
  have s2 (r) (a : Retr N H r) (g : G) (hg : g ∈ H) : r g = g := by
    rw [← a.2.2] at hg
    obtain ⟨y,rfl⟩ := hg
    exact DFunLike.congr_fun a.1 y
  have s3 (r) (a : Retr N H r) : N.Normal ∧ Comp N H := by
    refine ⟨by rw [← a.2.1]; infer_instance, ?_, bot_unique ?_⟩
    · intro g
      have hr : r g ∈ H := a.2.2 ▸ (show r g ∈ r.range from ⟨g,rfl⟩)
      have m : g * (r g)⁻¹ ∈ N := by
        rw [← a.2.1,MonoidHom.mem_ker,map_mul,map_inv,s2 r a _ hr,mul_inv_cancel]
      exact ⟨⟨_,m⟩,⟨_,hr⟩,inv_mul_cancel_right _ _⟩
    · intro g hg
      have m : g ∈ r.ker := a.2.1.symm ▸ hg.1
      exact mem_bot.mpr ((s2 r a g hg.2).symm.trans m)
  -- s4. All values are forced by the pair, recovered as kernel and range.
  have factors (r) (a : Retr N H r) (n : N) (h : H) : r (n * (h : G)) = h := by
    have m : r n = 1 := show (n : G) ∈ r.ker by rw [a.2.1]; exact n.property
    rw [map_mul,m,one_mul,s2 r a _ h.property]
  refine ⟨⟨s1,fun ⟨r,a⟩ => s3 r a⟩,fun r a => ⟨factors r a,?_⟩,?_,?_⟩
  · intro t b
    ext g
    obtain ⟨n,h,rfl⟩ := (s3 r a).2.1 g
    rw [factors t b,factors r a]
  · simp [Retr]
    exact top_unique fun g _ => ⟨g,rfl⟩
  · simp [Retr]

#print axioms retraction

variable [N.Normal]
local notation "q" => QuotientGroup.mk' N

theorem idempotents :
    (∀ s, Sec N s → Comp N s.range) ∧
    (∀ K, Comp N K → ∃ s, Sec N s ∧ s.range = K) ∧
    ((∃ K, Comp N K) ↔ ∃ s, Sec N s) := by
  have s1 (s) (hs : Sec N s) : Comp N s.range := by
    let r := s.comp q
    suffices Retr N s.range r from ((retraction N s.range).1.mpr ⟨r,this⟩).2
    refine ⟨?_,?_,?_⟩
    · ext g
      exact congrArg s (hs (q g))
    · ext g
      change s (q g) = 1 ↔ g ∈ N
      constructor
      · intro e
        exact (QuotientGroup.eq_one_iff _).mp
          ((hs (q g)).symm.trans ((congrArg q e).trans (map_one q)))
      · intro hg
        have m : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
        rw [m,map_one]
    · apply le_antisymm
      · rintro _ ⟨g,rfl⟩
        exact ⟨q g,rfl⟩
      · rintro _ ⟨c,rfl⟩
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N c
        exact ⟨g,rfl⟩
  have s2 (K) (h : Comp N K) : ∃ s, Sec N s ∧ s.range = K := by
    obtain ⟨r,a⟩ := (retraction N K).1.mp ⟨inferInstance,h⟩
    let s := QuotientGroup.lift N r (le_of_eq a.2.1.symm)
    refine ⟨s,?_,?_⟩
    · intro c
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N c
      change q (r g) = q g
      obtain ⟨n,k,rfl⟩ := h.1 g
      have m : q n = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      rw [(retraction N K).2.1 r a |>.1 n k,map_mul,m,one_mul]
    · rw [← a.2.2]
      apply le_antisymm
      · rintro _ ⟨c,rfl⟩
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N c
        exact ⟨g,rfl⟩
      · rintro _ ⟨g,rfl⟩
        exact ⟨q g,rfl⟩
  exact ⟨s1,s2,fun ⟨K,h⟩ => (s2 K h).imp fun _ a => a.1,fun ⟨s,h⟩ => ⟨_,s1 s h⟩⟩

#print axioms idempotents

variable [Infinite (G ⧸ N)] (x : G)

theorem exponents (gen : zpowers (q x) = ⊤) : Comp N (zpowers x) ∧ Infinite (zpowers x) ∧ IsCyclic (zpowers x) := by
  -- s1. Move the quotient power to the right of a kernel element.
  have cover (g : G) : ∃ n : N, ∃ h : zpowers x, (n : G) * h = g := by
    obtain ⟨k,e⟩ := mem_zpowers_iff.mp (show q g ∈ zpowers (q x) by rw [gen]; exact mem_top _)
    have m : q (g * (x^k)⁻¹) = 1 := by rw [map_mul,map_inv,map_zpow,e,mul_inv_cancel]
    exact ⟨⟨_,(QuotientGroup.eq_one_iff _).mp m⟩,⟨_,zpow_mem_zpowers x k⟩,inv_mul_cancel_right _ _⟩
  -- s2. Only exponent zero can vanish in the quotient.
  have inf : orderOf (q x) = 0 := by
    exact Infinite.orderOf_eq_zero_of_forall_mem_zpowers fun a => gen.ge (mem_top a)
  have meet : N ⊓ zpowers x = ⊥ := by
    apply bot_unique
    intro g hg
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hg.2
    have e : q (x^k) = 1 := (QuotientGroup.eq_one_iff _).mpr hg.1
    rw [map_zpow,← orderOf_dvd_iff_zpow_eq_one,inf,Nat.cast_zero,zero_dvd_iff] at e
    exact mem_bot.mpr (by rw [e,zpow_zero])
  -- s3. A finite order would also annihilate the quotient generator.
  refine ⟨⟨cover,meet⟩,infinite_zpowers.mpr ?_,inferInstance⟩
  intro fin
  have d := orderOf_map_dvd q x
  rw [inf,zero_dvd_iff] at d
  exact (orderOf_eq_zero_iff.mp d) fin

#print axioms exponents

theorem generatorSection (gen : zpowers (q x) = ⊤) :
    Comp N (zpowers x) ∧ Infinite (zpowers x) ∧ IsCyclic (zpowers x) ∧
    ∀ K, Comp N K → ∃ y : G, q y = q x ∧ K = zpowers y := by
  -- s1. Prescribe the generator image and check agreement on its powers.
  let s := (zpowersHom G x).comp (intEquivOfZPowersEqTop (q x) gen).symm.toMonoidHom
  have powers (k : ℤ) : s ((q x)^k) = x^k := by
    change zpowersHom G x ((intEquivOfZPowersEqTop (q x) gen).symm _) = _
    rw [mulintEquivOfZPowersEqTop_symm_apply_zpow]
    rfl
  have lift : s (q x) = x := by simpa using powers 1
  have determined {Y : Type _} [Group Y] (f t : G ⧸ N →* Y) (a : f (q x) = t (q x)) :
      f = t := by
    apply MonoidHom.ext
    intro c
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (gen.ge (mem_top c))
    rw [map_zpow,map_zpow,a]
  have _unique (t : G ⧸ N →* G) (a : t (q x) = x) : t = s :=
    determined t s (a.trans lift.symm)
  have sec : Sec N s := by
    have e := determined ((q).comp s) (MonoidHom.id _) (congrArg q lift)
    exact fun c => DFunLike.congr_fun e c
  have image : s.range = zpowers x := by
    apply le_antisymm
    · rintro _ ⟨c,rfl⟩
      obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (gen.ge (mem_top c))
      exact ⟨k,(powers k).symm⟩
    · intro g hg
      obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hg
      exact ⟨_,powers k⟩
  -- s2. The section identifies the infinite quotient with its complementary image.
  have h := (inversion N).2.1 s sec
  have inf : Infinite s.range := Infinite.of_injective s.rangeRestrict
    (fun _ _ e => h.1 (congrArg Subtype.val e))
  refine ⟨image ▸ h.2.1,image ▸ inf,inferInstance,?_⟩
  -- s3. Pull the chosen generator back through any complementary restriction.
  intro K hk
  let e := restriction N K hk
  let y := e.symm (q x)
  refine ⟨y,e.apply_symm_apply _,le_antisymm ?_ (zpowers_le.mpr y.property)⟩
  intro g hg
  let a : K := ⟨g,hg⟩
  obtain ⟨i,eq⟩ := mem_zpowers_iff.mp (gen.ge (mem_top (e a)))
  have he : e (y^i) = e a := by rw [map_zpow,e.apply_symm_apply,eq]
  exact ⟨i, by simpa only [Subgroup.coe_zpow] using congrArg Subtype.val (e.injective he)⟩

#print axioms generatorSection
end Arche.Lessons.Products.SectionProofs
