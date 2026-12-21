import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Homomorphisms.RestrictedProjectionRoutes
open QuotientGroup
open scoped Pointwise
variable {G : Type*} [Group G]

theorem composite {A B : Type*} [Group A] [Group B] (f : G →* A) (g : A →* B) :
    (∀ x y, (g ∘ f) (x*y) = (g ∘ f) x * (g ∘ f) y) ∧
    (Function.Injective f → Function.Injective g → Function.Injective (g ∘ f)) ∧
    (Function.Surjective f → Function.Surjective g → Function.Surjective (g ∘ f)) ∧
    (Function.Bijective f → Function.Bijective g → Function.Bijective (g ∘ f)) := by
  -- s1 and s2
  exact ⟨fun x y => (congrArg g (map_mul f x y)).trans (map_mul g _ _),
    fun a b => b.comp a, fun a b => b.comp a, fun a b => b.comp a⟩

variable (H N : Subgroup G) [N.Normal]
def ρ := (mk' N).comp H.subtype

theorem restriction :
    (∀ a b, ρ H N (a*b) = ρ H N a * ρ H N b) ∧
    (ρ H N).ker = N.subgroupOf H ∧
    (ρ H N).range.comap (mk' N) = H ⊔ N ∧
    (↑(H ⊔ N) : Set G) = (H : Set G) * (N : Set G) ∧
    (H : Set G) * (N : Set G) = (N : Set G) * (H : Set G) ∧
    N ≤ H ⊔ N ∧ (N.subgroupOf (H ⊔ N)).Normal ∧
    (ρ H N).range = (H ⊔ N).map (mk' N) := by
  -- s1, s2
  refine ⟨fun _ _ => rfl, Subgroup.ext (fun a => eq_one_iff (a : G)), ?_⟩
  -- s3: take the preimage on both sides.
  have im : (ρ H N).range = H.map (mk' N) := by
    ext q
    exact ⟨fun ⟨x,e⟩ => ⟨x,x.property,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  have pre : ((ρ H N).range.comap (mk' N) : Set G) = (H : Set G) * (N : Set G) := by
    rw [im]
    exact preimage_image_mk_eq_mul N H
  have other : ((ρ H N).range.comap (mk' N) : Set G) = (N : Set G) * (H : Set G) := by
    rw [im]
    ext x
    constructor
    · rintro ⟨a,ha,e⟩
      have d : x*a⁻¹ ∈ N := (eq_one_iff _).mp (by
        change mk' N (x*a⁻¹) = 1
        rw [map_mul,map_inv,e,mul_inv_cancel])
      exact ⟨_,d,a,ha,inv_mul_cancel_right _ _⟩
    · rintro ⟨n,hn,a,ha,rfl⟩
      have z : mk' N n = 1 := (eq_one_iff _).mpr hn
      exact ⟨a,ha,by rw [map_mul,z,one_mul]⟩
  -- s4, s5
  have join : (ρ H N).range.comap (mk' N) = H ⊔ N := by
    rw [im, Subgroup.comap_map_eq,ker_mk']
  have prod := pre
  rw [join] at prod
  refine ⟨join,prod,pre.symm.trans other,le_sup_right,
    ⟨fun x hx g => (inferInstance : N.Normal).conj_mem x.val hx g.val⟩,?_⟩
  -- s6
  rw [im]
  apply le_antisymm (Subgroup.map_mono le_sup_left)
  rintro q ⟨x,hx,rfl⟩
  change x ∈ (↑(H ⊔ N) : Set G) at hx
  rw [prod] at hx
  obtain ⟨a,ha,n,hn,rfl⟩ := hx
  have z : mk' N n = 1 := (eq_one_iff _).mpr hn
  exact ⟨a,ha,by rw [map_mul,z,mul_one]⟩

-- Use the image model HK/K inside G/K.
def Complement : Prop :=
  (∀ x ∈ (H : Set G) * (N : Set G), ∃! p : H × N, (p.1 : G)*p.2 = x) ∧
  (∀ q : (ρ H N).range, ∃! a : H, ρ H N a = q.val) ∧
  (∃ e : (ρ H N).range ≃* H, ∀ q, ρ H N (e q) = q.val) ∧
  ((H : Set G) * (N : Set G) = Set.univ → Nonempty (G ⧸ N ≃* H))

private lemma whole (e : (ρ H N).range ≃* H)
    (all : (H : Set G) * (N : Set G) = Set.univ) : Nonempty (G ⧸ N ≃* H) := by
  have r : (ρ H N).range = ⊤ := by
    apply MonoidHom.range_eq_top.mpr
    intro q
    obtain ⟨x,rfl⟩ := mk'_surjective N q
    change x ∈ ((ρ H N).range.comap (mk' N) : Set G)
    rw [(restriction H N).2.2.1,(restriction H N).2.2.2.1,all]
    trivial
  exact ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr r.symm)).trans e⟩

theorem fromDiamond (meet : H ⊓ N = ⊥) : Complement H N := by
  -- s1
  have inj : Function.Injective (ρ H N) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [(restriction H N).2.1, Subgroup.eq_bot_iff_forall]
    intro x hx
    have d : x.val ∈ H ⊓ N := ⟨x.property,hx⟩
    rw [meet] at d
    exact Subtype.ext d
  let f := MulEquiv.ofBijective (ρ H N).rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), (ρ H N).rangeRestrict_surjective⟩
  -- s2, s3, s5
  have spec (q : (ρ H N).range) : ρ H N (f.symm q) = q.val :=
    congrArg Subtype.val (f.apply_symm_apply q)
  refine ⟨?_,fun q => ⟨f.symm q,spec q,fun _ e => inj (e.trans (spec q).symm)⟩,
    ⟨f.symm,spec⟩,whole H N f.symm⟩
  -- s4: matching cosets with trivial overlap
  rintro _ ⟨a,ha,n,hn,rfl⟩
  refine ⟨(⟨a,ha⟩,⟨n,hn⟩),rfl,?_⟩
  rintro ⟨b,k⟩ eq
  change b.val*k.val = a*n at eq
  have same : b.val⁻¹*a ∈ H ⊓ N := by
    refine ⟨H.mul_mem (H.inv_mem b.property) ha,?_⟩
    have t : b.val⁻¹*a = k.val*n⁻¹ := by
      calc
        _ = b.val⁻¹*(a*n)*n⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [← eq]; simp
    rw [t]
    exact N.mul_mem k.property (N.inv_mem hn)
  rw [meet] at same
  have ba : b.val = a := inv_mul_eq_one.mp same
  rw [ba] at eq
  exact Prod.ext (Subtype.ext ba) (Subtype.ext (mul_left_cancel eq))

theorem movingFactor (meet : H ⊓ N = ⊥) : Complement H N := by
  -- s1: two factorizations differ by an element of the overlap.
  constructor
  · rintro _ ⟨a,ha,n,hn,rfl⟩
    refine ⟨(⟨a,ha⟩,⟨n,hn⟩),rfl,?_⟩
    rintro ⟨b,k⟩ eq
    change b.val*k.val = a*n at eq
    have d : b.val⁻¹*a = k.val*n⁻¹ := by
      calc
        _ = b.val⁻¹*(a*n)*n⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [← eq]; simp
    have mem : b.val⁻¹*a ∈ H ⊓ N :=
      ⟨H.mul_mem (H.inv_mem b.property) ha,d.symm ▸ N.mul_mem k.property (N.inv_mem hn)⟩
    rw [meet] at mem
    have ba : b.val = a := inv_mul_eq_one.mp mem
    rw [ba] at eq
    exact Prod.ext (Subtype.ext ba) (Subtype.ext (mul_left_cancel eq))
  -- s2: choose the unique H representative of each coset.
  have unique (q : (ρ H N).range) : ∃! a : H, ρ H N a = q.val := by
    obtain ⟨a,ha⟩ := q.property
    refine ⟨a,ha,fun b hb => ?_⟩
    have d : b.val⁻¹*a.val ∈ H ⊓ N :=
      ⟨H.mul_mem (H.inv_mem b.property) a.property,QuotientGroup.eq.mp (hb.trans ha.symm)⟩
    rw [meet] at d
    exact Subtype.ext (inv_mul_eq_one.mp d)
  let pick (q : (ρ H N).range) := (unique q).choose
  have spec (q : (ρ H N).range) : ρ H N (pick q) = q.val := (unique q).choose_spec.1
  have select (q : (ρ H N).range) (a : H) (k : N) (e : mk' N (a.val*k.val) = q.val) :
      pick q = a := by
    have z : mk' N k.val = 1 := (eq_one_iff _).mpr k.property
    rw [map_mul,z,mul_one] at e
    exact (unique q).unique (spec q) e
  -- s3: multiply arbitrary representatives by moving the middle factor.
  have move (q p : (ρ H N).range) (a b : H) (k l : N)
      (u : mk' N (a.val*k.val) = q.val) (v : mk' N (b.val*l.val) = p.val) :
      pick (q*p) = pick q * pick p := by
    rw [select q a k u, select p b l v]
    have hk : b.val⁻¹*k.val*b.val ∈ N := by
      simpa using (inferInstance : N.Normal).conj_mem _ k.property b.val⁻¹
    apply select _ _ ⟨_,N.mul_mem hk l.property⟩
    change mk' N (a.val*b.val*(b.val⁻¹*k.val*b.val*l.val)) = q.val*p.val
    rw [← u,← v,← map_mul]
    simp [mul_assoc]
  have rep (q : (ρ H N).range) : ∃ a : H, ∃ k : N, mk' N (a.val*k.val) = q.val := by
    have mem : q.val ∈ (H ⊔ N).map (mk' N) := (restriction H N).2.2.2.2.2.2.2 ▸ q.property
    obtain ⟨x,hx,e⟩ := mem
    change x ∈ (↑(H ⊔ N) : Set G) at hx
    rw [Subgroup.mul_normal] at hx
    obtain ⟨a,ha,k,hk,rfl⟩ := hx
    exact ⟨⟨a,ha⟩,⟨k,hk⟩,e⟩
  let ψ : (ρ H N).range →* H :=
    { toFun := pick
      map_one' := select 1 1 1 (by simp)
      map_mul' := fun q p => by
        obtain ⟨a,k,u⟩ := rep q
        obtain ⟨b,l,v⟩ := rep p
        exact move q p a b k l u v }
  -- s4
  have inj : Function.Injective ψ := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [Subgroup.eq_bot_iff_forall]
    intro q hq
    change pick q = 1 at hq
    have e := spec q
    rw [hq,map_one] at e
    exact Subtype.ext e.symm
  have onto : Function.Surjective ψ := by
    intro a
    refine ⟨(ρ H N).rangeRestrict a,select _ a 1 ?_⟩
    change mk' N (a.val*1) = mk' N a.val
    rw [mul_one]
  let e := MulEquiv.ofBijective ψ ⟨inj,onto⟩
  -- s5
  exact ⟨unique,⟨e,spec⟩,whole H N e⟩

section Second
omit [N.Normal]
open Subgroup

-- The two equalities include the least-subgroup clause via the lattice join.
def Second : Prop :=
  (↑(H ⊔ N) : Set G) = (H : Set G)*N ∧ (H : Set G)*N = (N : Set G)*H ∧
  ∃ _ : (N.subgroupOf (H ⊔ N)).Normal, ∃ _ : (N.subgroupOf H).Normal,
  ∃ e : H ⧸ N.subgroupOf H ≃* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N),
    ∀ a : H, e (mk a) = mk (⟨a.val,mem_sup_left a.property⟩ : ↥(H ⊔ N : Subgroup G))

-- Work in any ambient L containing both factors in which N is normal.
private theorem inside (L : Subgroup G) (hl : H ≤ L) (nl : N ≤ L)
    [n : (N.subgroupOf L).Normal] : Second H N := by
  let P := H ⊔ N
  have pl : P ≤ L := sup_le hl nl
  let A := H.subgroupOf L
  let B := N.subgroupOf L
  -- s1: pull back the restricted image in L, then forget the subtype.
  have facts := restriction A B
  have prod : (↑P : Set G) = (H : Set G)*N := by
    ext x
    constructor
    · intro hx
      have hx' : (⟨x,pl hx⟩ : L) ∈ (↑(A ⊔ B) : Set L) := by
        change _ ∈ A ⊔ B
        rw [show A ⊔ B = P.subgroupOf L from (subgroupOf_sup hl nl).symm]
        exact hx
      rw [facts.2.2.2.1] at hx'
      obtain ⟨a,ha,b,hb,e⟩ := hx'
      exact ⟨a.val,ha,b.val,hb,congrArg Subtype.val e⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact P.mul_mem (mem_sup_left ha) (mem_sup_right hb)
  have commute : (H : Set G)*N = (N : Set G)*H := by
    have d := congrArg (fun s : Set L => L.subtype '' s) facts.2.2.2.2.1
    simpa only [Set.image_mul, ← Subgroup.coe_map, A, B,
      map_subgroupOf_eq_of_le hl, map_subgroupOf_eq_of_le nl] using d
  -- s2
  have normalP : (N.subgroupOf P).Normal :=
    ⟨fun x hx g => n.conj_mem ⟨x,pl x.property⟩ hx ⟨g,pl g.property⟩⟩
  -- s3: restrict the projection of L to H and take its kernel.
  let f := (mk' B).comp (Subgroup.inclusion hl)
  let g := (mk' B).comp (Subgroup.inclusion pl)
  have kf : f.ker = N.subgroupOf H := Subgroup.ext fun x => eq_one_iff (Subgroup.inclusion hl x)
  have kg : g.ker = N.subgroupOf P := Subgroup.ext fun x => eq_one_iff (Subgroup.inclusion pl x)
  have normalH : (N.subgroupOf H).Normal := kf ▸ f.normal_ker
  -- s4: H and P have the same image, and the first theorem gives both identifications.
  have same : f.range = g.range := by
    ext q
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a,mem_sup_left a.property⟩,rfl⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩
      change x ∈ (↑P : Set G) at hx
      rw [prod] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := hx
      refine ⟨⟨a,ha⟩,QuotientGroup.eq.mpr ?_⟩
      change a⁻¹*(a*b) ∈ N
      simpa using hb
  let u := (quotientMulEquivOfEq kf.symm).trans (quotientKerEquivRange f)
  let v := (quotientMulEquivOfEq kg.symm).trans (quotientKerEquivRange g)
  refine ⟨prod,commute,normalP,normalH,u.trans ((MulEquiv.subgroupCongr same).trans v.symm),?_⟩
  intro a
  apply v.injective
  simp only [MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  exact Subtype.ext rfl

theorem byRestriction :
    (N.Normal → Second H N) ∧ (H ≤ normalizer N → Second H N) := by
  constructor
  · intro hn
    exact inside H N ⊤ le_top le_top
  -- s5
  · intro h
    exact inside H N (normalizer N) h N.le_normalizer

-- The old secondIsoByHand constructs the equivalence. Here the join,
-- both products, normalities and representative rule are in the same statement.
theorem byHand (h : H ≤ normalizer N) : Second H N := by
  -- s1: closure by moving n through b, including b = a⁻¹ for inverses.
  have move (b : G) (hb : b ∈ H) (n : G) (hn : n ∈ N) : b⁻¹*n*b ∈ N :=
    (mem_normalizer_iff''.mp (h hb) n).mp hn
  let P : Subgroup G :=
    { carrier := (H : Set G)*N
      one_mem' := ⟨1,H.one_mem,1,N.one_mem,one_mul _⟩
      mul_mem' := by
        rintro _ _ ⟨a,ha,n,hn,rfl⟩ ⟨b,hb,m,hm,rfl⟩
        exact ⟨_,H.mul_mem ha hb,_,N.mul_mem (move b hb n hn) hm,by simp [mul_assoc]⟩
      inv_mem' := by
        rintro _ ⟨a,ha,n,hn,rfl⟩
        exact ⟨_,H.inv_mem ha,_,move _ (H.inv_mem ha) _ (N.inv_mem hn),by
          simp [mul_assoc]⟩ }
  -- s2
  have join : P = H ⊔ N := by
    apply le_antisymm
    · rintro _ ⟨a,ha,n,hn,rfl⟩
      exact (H ⊔ N).mul_mem (mem_sup_left ha) (mem_sup_right hn)
    · exact sup_le (fun a ha => ⟨a,ha,1,N.one_mem,mul_one _⟩)
        (fun n hn => ⟨1,H.one_mem,n,hn,one_mul _⟩)
  have prod : (↑(H ⊔ N) : Set G) = (H : Set G)*N := by rw [← join]; rfl
  refine ⟨prod,set_mul_normalizer_comm _ _ h,?_⟩
  -- s3
  have np : (N.subgroupOf (H ⊔ N)).Normal := by
    constructor
    intro x hx g
    have d : g.val ∈ (H : Set G)*N := prod ▸ g.property
    obtain ⟨a,ha,n,hn,e⟩ := d
    change g.val*x.val*g.val⁻¹ ∈ N
    rw [← e]
    simpa [mul_assoc] using (mem_normalizer_iff.mp (h ha) _).mp
      (N.mul_mem (N.mul_mem hn (show x.val ∈ N from hx)) (N.inv_mem hn))
  -- s4
  have nh : (N.subgroupOf H).Normal :=
    ⟨fun x hx a => (mem_normalizer_iff.mp (h a.property) x.val).mp hx⟩
  let i : H →* ↥(H ⊔ N : Subgroup G) := inclusion le_sup_left
  let Q := (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)
  -- s5
  have same (a b : H) : (a : H ⧸ N.subgroupOf H) = b ↔ (i a : Q) = i b := by
    rw [QuotientGroup.eq,QuotientGroup.eq]
    rfl
  -- s6 and s7
  let f : H ⧸ N.subgroupOf H →* Q :=
    { toFun := Quotient.lift (fun a => (i a : Q))
        (fun a b e => (same a b).mp (Quotient.sound e))
      map_one' := rfl
      map_mul' := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl) }
  have inj : Function.Injective f :=
    fun a b => Quotient.inductionOn₂ a b (fun x y => (same x y).mpr)
  -- s8
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := mk'_surjective (N.subgroupOf (H ⊔ N)) q
    have d : x.val ∈ (H : Set G)*N := prod ▸ x.property
    obtain ⟨a,ha,n,hn,e⟩ := d
    refine ⟨mk (⟨a,ha⟩ : H),QuotientGroup.eq.mpr ?_⟩
    change a⁻¹*x.val ∈ N
    rw [← e]; simpa using hn
  exact ⟨np,nh,MulEquiv.ofBijective f ⟨inj,onto⟩,fun _ => rfl⟩

end Second

end Arche.Lessons.Homomorphisms.RestrictedProjectionRoutes
