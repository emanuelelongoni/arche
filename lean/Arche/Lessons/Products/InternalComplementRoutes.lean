import Mathlib

namespace Arche.InternalComplementRoutes
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] {N H K : Subgroup G} [N.Normal]

def conj (H : Subgroup G) (g : G) := H.map (MulAut.conj g).toMonoidHom

omit [N.Normal] in
lemma factor (c : H.IsComplement' N) (g : G) : ∃ n : N, ∃ h : H, (n : G) * h = g := by
  obtain ⟨⟨n,h⟩,e⟩ := c.symm.2 g
  exact ⟨n,h,e⟩

theorem normalPart (c : H.IsComplement' N) :
    (∃ i : H ≃* G ⧸ N, ∀ h, i h = QuotientGroup.mk' N h) ∧
    (∀ K : Subgroup G, K.IsComplement' N → Nonempty (H ≃* K)) ∧
    (∀ g, (conj H g).IsComplement' N) ∧
    (∀ (n : N) (h : H), conj H (n * (h : G)) = conj H n) ∧
    (∀ K : Subgroup G, (∃ g, conj H g = K) ↔ ∃ n : N, conj H n = K) := by
  -- s1
  refine ⟨⟨c.QuotientMulEquiv.symm, fun _ => rfl⟩,
    fun K k => ⟨c.QuotientMulEquiv.symm.trans k.QuotientMulEquiv⟩, ?_⟩
  -- s2
  have transport (g : G) : (conj H g).IsComplement' N := by
    let a := (MulAut.conj g).toMonoidHom
    have fixed : N.map a = N := normal_iff_map_conj_eq.mp ‹N.Normal› g
    apply IsComplement'.symm
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff]
      change N ⊓ H.map a = ⊥
      nth_rw 1 [← fixed]
      rw [← Subgroup.map_inf _ _ _ (MulAut.conj g).injective,
        c.symm.disjoint.eq_bot, Subgroup.map_bot]
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      obtain ⟨y,rfl⟩ := (MulAut.conj g).surjective x
      obtain ⟨n,h,rfl⟩ := factor c y
      have hn : a n ∈ N.map a := ⟨n,n.property,rfl⟩
      rw [fixed] at hn
      exact ⟨a n,hn,a h,⟨h,h.property,rfl⟩,(a.map_mul _ _).symm⟩
  -- s3
  have reduce (n : N) (h : H) : conj H (n * (h : G)) = conj H n := by
    have self : conj H h = H := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact H.mul_mem (H.mul_mem h.property hy) (H.inv_mem h.property)
      · intro hx
        refine ⟨(h : G)⁻¹*x*h,H.mul_mem (H.mul_mem (H.inv_mem h.property) hx) h.property,?_⟩
        change (h : G)*((h : G)⁻¹*x*h)*(h : G)⁻¹ = x
        group
    calc
      _ = conj (conj H h) n := by
        unfold conj
        rw [Subgroup.map_map]
        apply congrArg H.map
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      _ = _ := by rw [self]
  -- s4
  refine ⟨transport,reduce,fun K => ⟨?_,fun ⟨n,e⟩ => ⟨n,e⟩⟩⟩
  rintro ⟨g,rfl⟩
  obtain ⟨n,h,rfl⟩ := factor c g
  exact ⟨n,(reduce n h).symm⟩

def point (d : H → N) (h : H) : G := d h * (h : G)
def graph (d : H → N) := Set.range (point d)
def Cross (d : H → N) := ∀ h k, d (h*k) = d h * MulAut.conjNormal (h : G) (d k)
def Sub (S : Set G) := ∃ K : Subgroup G, (K : Set G) = S

def Dictionary (N H : Subgroup G) [N.Normal] :=
  (∀ d : H → N, Sub (graph d) ↔ Cross d) ∧
  (∀ (d : H → N) (K : Subgroup G), (K : Set G) = graph d → K.IsComplement' N) ∧
  (∀ K : Subgroup G, K.IsComplement' N → ∃! d : H → N, Cross d ∧ graph d = K)

lemma proj (d : H → N) (h : H) :
    QuotientGroup.mk' N (point d h) = QuotientGroup.mk' N h := by
  rw [point,map_mul, show QuotientGroup.mk' N (d h) = 1 from (QuotientGroup.eq_one_iff _).mpr (d h).property,one_mul]

lemma transversal (c : H.IsComplement' N) (d : H → N) :
    IsComplement (graph d) (N : Set G) := by
  let i := c.QuotientMulEquiv.symm
  have e : graph d = Set.range (point d ∘ i.symm) :=
    (i.symm.surjective.range_comp (point d)).symm
  rw [e]
  apply isComplement_range_left
  intro q
  exact (proj d _).trans (i.apply_symm_apply q)

lemma uniqueGraph (c : H.IsComplement' N) :
    Function.Injective (graph (N := N) (H := H)) := by
  intro d e eq
  funext h
  have mem : point d h ∈ graph e := eq ▸ (show point d h ∈ graph d from ⟨h,rfl⟩)
  obtain ⟨k,hk⟩ := mem
  have : k = h := c.QuotientMulEquiv.symm.injective
    ((proj e k).symm.trans ((congrArg (QuotientGroup.mk' N) hk).trans (proj d h)))
  subst k
  exact Subtype.ext (mul_right_cancel hk.symm)

lemma ofGraph (c : H.IsComplement' N) (d : H → N) (K : Subgroup G)
    (e : (K : Set G) = graph d) : K.IsComplement' N := by
  change IsComplement (K : Set G) (N : Set G)
  rw [e]
  exact transversal c d

def Mult (f : H → G) := ∀ h k, f (h*k) = f h * f k

lemma subgroupOfMult {A : Type*} [Group A] (s : A → G)
    (m : ∀ x y, s (x*y) = s x * s y) : Sub (Set.range s) := by
  have one : s 1 = 1 := by
    have e := m 1 1
    rw [one_mul] at e
    exact mul_left_cancel ((mul_one _).trans e).symm
  exact ⟨(show A →* G from {toFun := s, map_one' := one, map_mul' := m}).range,rfl⟩

theorem measure (c : H.IsComplement' N) : Dictionary N H := by
  let π := QuotientGroup.mk' N
  let i := c.QuotientMulEquiv.symm
  -- s1: take the inverse section of K and precompose with i.
  have reindex (σ : H → G) : (∀ h, π (σ h) = i h) ↔
      ∃! s : G ⧸ N → G, (∀ q, π (s q) = q) ∧ s ∘ i = σ ∧
        Set.range s = Set.range σ ∧
        ((∀ x y, s (x*y) = s x * s y) ↔ Mult σ) := by
    constructor
    · intro hs
      refine ⟨σ ∘ i.symm,⟨fun q => (hs _).trans (i.apply_symm_apply q),
        funext (fun h => congrArg σ (i.symm_apply_apply h)),
        i.symm.surjective.range_comp σ,?_⟩,?_⟩
      · constructor
        · intro m h k
          simpa only [Function.comp_apply,← map_mul,i.symm_apply_apply] using m (i h) (i k)
        · intro m x y
          simp only [Function.comp_apply,map_mul]
          exact m _ _
      · rintro s ⟨_,e,_,_⟩
        funext q
        simpa using congrFun e (i.symm q)
    · rintro ⟨s,⟨hs,rfl,_,_⟩,_⟩
      exact fun h => hs _
  have sections (K : Subgroup G) (k : K.IsComplement' N) :
      ∃ σ : H →* G, (∀ h, π (σ h) = i h) ∧ Set.range σ = K := by
    let j := i.trans k.QuotientMulEquiv
    refine ⟨K.subtype.comp j.toMonoidHom, fun h =>
      k.QuotientMulEquiv.symm_apply_apply (i h), ?_⟩
    ext x
    constructor
    · rintro ⟨h,rfl⟩
      exact (j h).property
    · intro hx
      obtain ⟨h,e⟩ := j.surjective ⟨x,hx⟩
      exact ⟨h,congrArg Subtype.val e⟩
  -- s2
  have coord (σ : H → G) (s : ∀ h, π (σ h) = i h) :
      ∃! d : H → N, point d = σ := by
    have mem (h : H) : σ h * (h : G)⁻¹ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π _ = 1
      rw [map_mul,map_inv,s]
      exact mul_inv_cancel _
    refine ⟨fun h => ⟨_,mem h⟩,funext (fun h => inv_mul_cancel_right _ _),?_⟩
    intro e he
    funext h
    apply Subtype.ext
    exact (eq_mul_inv_iff_mul_eq.mpr (congrFun he h))
  -- s3
  have defect (d : H → N) : Mult (point d) ↔ Cross d := by
    unfold Mult Cross
    apply forall_congr'
    intro h
    apply forall_congr'
    intro k
    have calcF : point d h * point d k * (point d (h*k))⁻¹ =
        ((d h * MulAut.conjNormal (h : G) (d k) * (d (h*k))⁻¹ : N) : G) := by
      simp only [point,Subgroup.coe_mul,Subgroup.coe_inv,MulAut.conjNormal_apply]
      group
    rw [eq_comm, ← mul_inv_eq_one,calcF,
      show ∀ x : N, (x : G) = 1 ↔ x = 1 from
        fun _ => ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩,
      mul_inv_eq_one,eq_comm]
  -- s4
  have allK (K : Subgroup G) (k : K.IsComplement' N) :
      ∃! d : H → N, Cross d ∧ graph d = K := by
    obtain ⟨σ,s,r⟩ := sections K k
    obtain ⟨d,e,_⟩ := coord σ s
    have g : graph d = K := by rw [graph,e,r]
    refine ⟨d,⟨(defect d).mp ?_,g⟩,fun f hf => uniqueGraph c (hf.2.trans g.symm)⟩
    rw [e]
    exact σ.map_mul
  -- s5
  have fromCross (d : H → N) (hd : Cross d) : Sub (graph d) := by
    obtain ⟨s,⟨_,_,r,m⟩,_⟩ := (reindex (point d)).mp (proj d)
    rw [graph,← r]
    exact subgroupOfMult s (m.mpr ((defect d).mpr hd))
  refine ⟨fun d => ⟨?_,fromCross d⟩,ofGraph c,allK⟩
  rintro ⟨K,e⟩
  obtain ⟨f,⟨hf,g⟩,_⟩ := allK K (ofGraph c d K e)
  exact uniqueGraph c (g.trans e) ▸ hf

-- s1: uniqueness of both factors
omit [N.Normal] in
lemma coordinates (c : H.IsComplement' N) (d : H → N) (n : N) (h : H) :
    (n : G) * h ∈ graph d ↔ d h = n := by
  constructor
  · rintro ⟨k,e⟩
    have pair : (d k,k) = (n,h) := c.symm.1 e
    obtain ⟨a,b⟩ := Prod.mk.inj pair
    exact b ▸ a
  · rintro rfl
    exact ⟨h,rfl⟩

lemma byPoints (c : H.IsComplement' N) : Dictionary N H := by
  -- s2
  have closed (d : H → N) : (∀ x ∈ graph d, ∀ y ∈ graph d, x*y ∈ graph d) ↔ Cross d := by
    have prod (h k : H) : point d h * point d k ∈ graph d ↔
        d (h*k) = d h * MulAut.conjNormal (h : G) (d k) := by
      rw [← coordinates c]
      simp only [point,Subgroup.coe_mul,MulAut.conjNormal_apply,mul_assoc,inv_mul_cancel_left]
    constructor
    · exact fun m h k => (prod h k).mp (m _ ⟨h,rfl⟩ _ ⟨k,rfl⟩)
    · rintro hd _ ⟨h,rfl⟩ _ ⟨k,rfl⟩
      exact (prod h k).mpr (hd h k)
  -- s3
  have test (d : H → N) : Sub (graph d) ↔ Cross d := by
    constructor
    · rintro ⟨K,e⟩
      apply (closed d).mp
      rw [← e]
      exact fun _ hx _ hy => K.mul_mem hx hy
    · intro hd
      have one : d 1 = 1 := by
        have a := hd 1 1
        simp at a
        exact a
      refine ⟨{ carrier := graph d
                one_mem' := ⟨1,by simp [point,one]⟩
                mul_mem' := fun {x y} => fun hx hy => (closed d).mpr hd x hx y hy
                inv_mem' := ?_ },rfl⟩
      rintro _ ⟨h,rfl⟩
      have a := hd h⁻¹ h
      rw [inv_mul_cancel,one,eq_comm,mul_eq_one_iff_eq_inv] at a
      exact ⟨h⁻¹,by simp [point,a,mul_assoc]⟩
  -- s4 and s5
  refine ⟨test,ofGraph c,?_⟩
  intro K k
  choose n t ht using factor k
  let d : H → N := fun h => (n h)⁻¹
  have picks (h : H) : point d h ∈ K := by
    have e : point d h = t h := by
      change (n h : G)⁻¹ * h = _
      exact inv_mul_eq_iff_eq_mul.mpr (ht h).symm
    rw [e]
    exact (t h).property
  have eq : graph d = K := by
    ext x
    constructor
    · rintro ⟨h,rfl⟩
      exact picks h
    · intro hx
      obtain ⟨m,h,rfl⟩ := factor c x
      have e : ((m * (d h)⁻¹,⟨point d h,picks h⟩) : N × K) = (1,⟨(m : G)*h,hx⟩) := by
        apply k.symm.1
        change ((m : G) * (d h : G)⁻¹) * point d h = 1 * ((m : G)*h)
        simp [point,mul_assoc]
      exact (coordinates c d m h).mpr (mul_inv_eq_one.mp (congrArg Prod.fst e)).symm
  exact ⟨d,⟨(test d).mp ⟨K,eq.symm⟩,eq⟩,fun f hf => uniqueGraph c (hf.2.trans eq.symm)⟩

def twist (n : N) (d : H → N) (h : H) := n * d h * (MulAut.conjNormal (h : G) n)⁻¹
def delta (H : Subgroup G) (n : N) (h : H) := n * (MulAut.conjNormal (h : G) n)⁻¹

def Related (d e : H → N) := ∃ g : G, MulAut.conj g '' graph d = graph e

-- s6
lemma twisting (c : H.IsComplement' N) (n : N) (d : H → N) (hd : Cross d) :
    MulAut.conj (n : G) '' graph d = graph (twist n d) ∧ Cross (twist n d) := by
  have eq : MulAut.conj (n : G) '' graph d = graph (twist n d) := by
    rw [graph,graph,← Set.range_comp]
    apply congrArg Set.range
    funext h
    simp [point,twist,MulAut.conjNormal_apply,MulAut.conj_apply,mul_assoc]
  obtain ⟨K,e⟩ := ((byPoints c).1 d).mpr hd
  refine ⟨eq,((byPoints c).1 _).mp ⟨conj K n,?_⟩⟩
  change MulAut.conj (n : G) '' (K : Set G) = _
  rw [e,eq]

lemma trivialGraph (H N : Subgroup G) : graph (1 : H → N) = H := by
  ext x
  simp [graph,point]

def Classes (N H : Subgroup G) [N.Normal] :=
  ∃ (Z : Subgroup (H → N)) (p : N →* Z),
    (∀ a b : Z, a*b = b*a) ∧
    (∀ d, d ∈ Z ↔ Cross d) ∧ (∀ n, (p n).val = delta H n) ∧
    (∀ n, n ∈ p.ker ↔ ∀ h : H, (n : G) * h = h * (n : G)) ∧
    (∀ d e : Z, Related d.val e.val ↔ e * d⁻¹ ∈ p.range) ∧
    (∀ d : Z, Nonempty ((N ⧸ p.ker) ≃ {e : Z // Related d.val e.val}))

lemma classes (c : H.IsComplement' N) [IsMulCommutative N] : Classes N H := by
  -- s7
  let Z : Subgroup (H → N) := {
    carrier := {d | Cross d}
    one_mem' := by change Cross (1 : H → N); simp [Cross]
    mul_mem' := by
      intro d e hd he
      change Cross d at hd
      change Cross e at he
      intro h k
      simp only [Pi.mul_apply,hd h k,he h k,map_mul]
      ac_rfl
    inv_mem' := by
      intro d hd
      change Cross d at hd
      intro h k
      simp only [Pi.inv_apply,hd h k,mul_inv_rev,map_inv]
      exact mul_comm' _ _ }
  -- s8
  have principal (n : N) : delta H n ∈ Z := by
    have e : twist n (1 : H → N) = delta H n := by ext; simp [twist,delta]
    rw [← e]
    exact (twisting c n 1 Z.one_mem).2
  let p : N →* Z := {
    toFun := fun n => ⟨delta H n,principal n⟩
    map_one' := by ext; simp [delta]
    map_mul' := by
      intro n m
      apply Subtype.ext
      funext h
      change delta H (n*m) h = delta H n h * delta H m h
      simp only [delta,map_mul,mul_inv_rev]
      ac_rfl }
  have ker (n : N) : n ∈ p.ker ↔ ∀ h : H, (n : G)*h = h*(n : G) := by
    rw [MonoidHom.mem_ker,Subtype.ext_iff,funext_iff]
    apply forall_congr'
    intro h
    change n * (MulAut.conjNormal (h : G) n)⁻¹ = 1 ↔ _
    rw [mul_inv_eq_one,Subtype.ext_iff,MulAut.conjNormal_apply,eq_mul_inv_iff_mul_eq]

  -- s9: reduce to N, identify the translate, then use the first isomorphism.
  have rel (d e : Z) : Related d.val e.val ↔ e * d⁻¹ ∈ p.range := by
    obtain ⟨K,r⟩ := ((byPoints c).1 d.val).mpr d.property
    obtain ⟨L,s⟩ := ((byPoints c).1 e.val).mpr e.property
    have byN := (normalPart (ofGraph c d.val K r)).2.2.2.2 L
    have changeSet (g : G) : conj K g = L ↔ MulAut.conj g '' graph d.val = graph e.val := by
      rw [← r,← s]
      exact SetLike.coe_set_eq.symm
    simp_rw [changeSet] at byN
    unfold Related
    rw [byN]
    constructor
    · rintro ⟨n,hn⟩
      have u := uniqueGraph c ((twisting c n d.val d.property).1.symm.trans hn)
      refine ⟨n,eq_mul_inv_iff_mul_eq.mpr ?_⟩
      apply Subtype.ext
      funext h
      change delta H n h * d.val h = e.val h
      rw [← u]
      simp only [twist,delta]
      ac_rfl
    · rintro ⟨n,hn⟩
      refine ⟨n,(twisting c n d.val d.property).1.trans (congrArg graph ?_)⟩
      funext h
      have a := congrArg (fun z : Z => z.val h) (eq_mul_inv_iff_mul_eq.mp hn)
      change delta H n h * d.val h = e.val h at a
      rw [← a]
      simp only [twist,delta]
      ac_rfl
  refine ⟨Z,p,fun a b => Subtype.ext (funext fun h => mul_comm' (a.val h) (b.val h)),
    fun _ => Iff.rfl,fun _ => rfl,ker,rel,?_⟩
  intro d
  let translate : p.range ≃ {e : Z // Related d.val e.val} := {
    toFun := fun b => ⟨b.val*d,(rel _ _).mpr (by rw [mul_inv_cancel_right]; exact b.property)⟩
    invFun := fun e => ⟨e.val*d⁻¹,(rel _ _).mp e.property⟩
    left_inv := fun b => Subtype.ext (mul_inv_cancel_right b.val d)
    right_inv := fun e => Subtype.ext (inv_mul_cancel_right e.val d) }
  exact ⟨(QuotientGroup.quotientKerEquivRange p).toEquiv.trans translate⟩

theorem onePoint (c : H.IsComplement' N) :
    Dictionary N H ∧ graph (1 : H → N) = H ∧
    (∀ (n : N) (d : H → N), Cross d →
      MulAut.conj (n : G) '' graph d = graph (twist n d) ∧ Cross (twist n d)) ∧
    (∀ n : N, twist n (1 : H → N) = delta H n) ∧
    (IsMulCommutative N → Classes N H) := by
  refine ⟨byPoints c,trivialGraph H N,twisting c,?_,fun _ => classes c⟩
  intro n
  funext h
  simp [twist,delta]

#print axioms normalPart
#print axioms measure
#print axioms onePoint
end Arche.InternalComplementRoutes


