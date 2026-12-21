import Arche.Lessons.Actions.DoubleCosetCount
import Arche.Lessons.Actions.Torsors
import Arche.Lessons.Actions.OrbitCounting
import Arche.Lessons.Cosets.ProductFormulaOrbit

namespace Arche.Lessons.Actions.Projection
open MulAction DoubleCosetCount Torsors
open scoped Classical
variable {G : Type*} [Group G] (H K : Subgroup G)
local notation "Ω" => orbitRel.Quotient H (G ⧸ K)
local notation "Δ" => DoubleCoset.Quotient (H : Set G) (K : Set G)

def block (g : G) := {x : G | ∃ h : H, ∃ k : K, h.val * g * k.val = x}

attribute [local instance] Arche.Lessons.Cosets.ProductFormulaOrbit.productAction

theorem twoSided (g : G) : orbit (H × K) g = block H K g := by
  ext x
  constructor
  · rintro ⟨⟨h,k⟩,e⟩
    exact ⟨h,k⁻¹,e⟩
  · rintro ⟨h,k,rfl⟩
    refine ⟨(h,k⁻¹),?_⟩
    change h.val * g * (k.val⁻¹)⁻¹ = _
    rw [inv_inv]

theorem preimage (g x : G) :
    (x : G ⧸ K) ∈ orbit H (g : G ⧸ K) ↔ x ∈ block H K g := by
  constructor
  · rintro ⟨h,e⟩
    change ((h.val * g : G) : G ⧸ K) = (x : G ⧸ K) at e
    exact ⟨h,⟨_,QuotientGroup.eq.mp e⟩,mul_inv_cancel_left _ _⟩
  · rintro ⟨h,k,rfl⟩
    refine ⟨h,QuotientGroup.eq.mpr ?_⟩
    change (h.val * g)⁻¹ * (h.val * g * k.val) ∈ K
    rw [inv_mul_cancel_left]
    exact k.property

theorem recover (g : G) :
    (QuotientGroup.mk : G → G ⧸ K) '' block H K g = orbit H (g : G ⧸ K) := by
  ext q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  constructor
  · rintro ⟨y,hy,e⟩
    rw [← e]
    exact (preimage H K g y).mpr hy
  · exact fun h => ⟨x,(preimage H K g x).mp h,rfl⟩

theorem partition (g x : G) : g ∈ block H K g ∧
    (block H K g = block H K x ∨ Disjoint (block H K g) (block H K x)) := by
  rw [← twoSided, ← twoSided]
  refine ⟨mem_orbit_self _, or_iff_not_imp_left.mpr ?_⟩
  intro ne
  exact Set.disjoint_left.mpr fun _ a b => ne ((orbit_eq_iff.mpr a).symm.trans (orbit_eq_iff.mpr b))

def meet (g : G) : Subgroup H :=
  K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp H.subtype)

theorem stabilizerMeet (g : G) : stabilizer H (g : G ⧸ K) = meet H K g := by
  ext h
  rw [mem_stabilizer_iff, fixed_iff]
  simp [meet]

noncomputable def orbitIndex (g : G) :
    ↥(orbit H (g : G ⧸ K)) ≃ H ⧸ meet H K g := by
  rw [← stabilizerMeet]
  exact orbitEquivQuotientStabilizer _ _

noncomputable def splitBlock (g : G) :
    ↥(block H K g) ≃ ↥(orbit H (g : G ⧸ K)) × K := by
  let f (x : ↥(block H K g)) : ↥(orbit H (g : G ⧸ K)) :=
    ⟨x.val,(preimage H K g x.val).mpr x.property⟩
  let s (q : ↥(orbit H (g : G ⧸ K))) := Quotient.out q.val
  have hs (q : ↥(orbit H (g : G ⧸ K))) : (s q : G ⧸ K) = q.val := Quotient.out_eq _
  let a (x : ↥(block H K g)) : K := ⟨(s (f x))⁻¹ * x.val, QuotientGroup.eq.mp (hs (f x))⟩
  have hk (q : ↥(orbit H (g : G ⧸ K))) (k : K) :
      ((s q * k.val : G) : G ⧸ K) = q.val := by
    refine Eq.trans (QuotientGroup.eq.mpr ?_) (hs q)
    simp [mul_assoc]
  refine Equiv.ofBijective (fun x => (f x,a x)) ⟨?_,?_⟩
  · intro x y he
    have e := congrArg Subtype.val (congrArg Prod.snd he)
    change (s (f x))⁻¹ * x.val = (s (f y))⁻¹ * y.val at e
    rw [show f x = f y from congrArg Prod.fst he] at e
    exact Subtype.ext (mul_left_cancel e)
  · rintro ⟨q,k⟩
    let x : ↥(block H K g) :=
      ⟨s q * k.val,(preimage H K g _).mp (by rw [hk]; exact q.property)⟩
    have hx : f x = q := Subtype.ext (hk q k)
    refine ⟨x,Prod.ext hx (Subtype.ext ?_)⟩
    change (s (f x))⁻¹ * (s q * k.val) = k.val
    rw [hx, inv_mul_cancel_left]

theorem blockSize [Finite H] [Finite K] (g : G) :
    Nat.card ↥(block H K g) = Nat.card H * Nat.card K / Nat.card (meet H K g) := by
  rw [Nat.card_congr (splitBlock H K g), Nat.card_prod, Nat.card_congr (orbitIndex H K g)]
  let L := meet H K g
  change L.index * _ = _
  rw [← L.index_mul_card, mul_right_comm L.index (Nat.card L), Nat.mul_div_cancel _ Nat.card_pos]

theorem indexSum [Finite (G ⧸ K)] [Fintype Δ] (r : Δ → G)
    (hr : ∀ d, DoubleCoset.mk H K (r d) = d) :
    K.index = ∑ d, (meet H K (r d)).index := by
  let : Fintype Ω := Fintype.ofFinite Ω
  let q : (G ⧸ K) → Ω := fun x => ⟦x⟧
  change Nat.card (G ⧸ K) = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_sigma]
  symm
  apply Fintype.sum_equiv (doubleCosetEquiv H K)
  intro d
  have lab : doubleCosetEquiv H K d = q (r d : G ⧸ K) :=
    (congrArg (doubleCosetEquiv H K) (hr d)).symm
  rw [lab]
  have fibres : {x : G ⧸ K // q x = q (r d : G ⧸ K)} ≃ ↥(orbit H (r d : G ⧸ K)) :=
    Equiv.subtypeEquivRight fun _ => Quotient.eq.trans orbitRel_apply
  exact Nat.card_congr (fibres.trans (orbitIndex H K (r d))).symm

theorem cosetTorsor (g : G) :
    Nonempty {x : G // g⁻¹ * x ∈ H} ∧
    (∀ x y : {x : G // g⁻¹ * x ∈ H}, ∃! h : H, x.val * h.val = y.val) ∧
    ∀ a h : H, (g * a.val) * h.val = g * (a * h).val := by
  refine ⟨⟨⟨g,by simp⟩⟩,?_,fun a h => mul_assoc _ _ _⟩
  intro x y
  have mem := H.mul_mem (H.inv_mem x.property) y.property
  refine ⟨⟨x.val⁻¹ * y.val, by simpa [mul_assoc] using mem⟩,mul_inv_cancel_left _ _,?_⟩
  intro h he
  exact Subtype.ext (by change h.val = x.val⁻¹ * y.val; rw [← he, inv_mul_cancel_left])

theorem commute {X : Type*} [MulAction G X] (x y : X)
    (a : stabilizer G y) (b : (stabilizer G x)ᵐᵒᵖ) (t : {g : G // g • x = y}) :
    let _ := transporterLeft (G := G) x y
    let _ := transporterRight (G := G) x y
    a • (b • t) = b • (a • t) :=
  Subtype.ext (mul_assoc a.val t.val b.unop.val).symm


theorem burnsideCommuting (G : Type*) [Group G] [Finite G] :
    let C := Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1}
    let k := Nat.card (ConjClasses G)
    C = k * Nat.card G ∧
    (C : ℚ) / Nat.card G = k ∧
    (C : ℚ) / (Nat.card G : ℚ)^2 = (k : ℚ) / Nat.card G := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (ConjAct G) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient (ConjAct G) G) := Fintype.ofFinite _
  let _ (g : ConjAct G) : Fintype (fixedBy G g) := Fintype.ofFinite _
  let e : {p : G × G // p.1 * p.2 = p.2 * p.1} ≃ Arche.OrbitCounting.Pairs (ConjAct G) G :=
    (Equiv.prodCongr ConjAct.toConjAct.toEquiv (Equiv.refl G)).subtypeEquiv (by
      intro p
      change p.1 * p.2 = p.2 * p.1 ↔ p.1 * p.2 * p.1⁻¹ = p.2
      rw [mul_inv_eq_iff_eq_mul])
  let classes : orbitRel.Quotient (ConjAct G) G ≃ ConjClasses G :=
    Quotient.congr (Equiv.refl G) (by
      intro a b
      rw [orbitRel_apply, ConjAct.mem_orbit_conjAct]
      rfl)
  dsimp only
  have count : Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} =
      Nat.card (ConjClasses G) * Nat.card G := by
    rw [Nat.card_congr e, Arche.OrbitCounting.rows, ← Nat.card_congr classes,
      Nat.card_congr (ConjAct.toConjAct : G ≃* ConjAct G).toEquiv]
    simp only [Nat.card_eq_fintype_card]
    exact sum_card_fixedBy_eq_card_orbits_mul_card_group (ConjAct G) G
  have hg : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨count, ?_, ?_⟩ <;> rw [count, Nat.cast_mul] <;> field_simp

theorem orbitStabiliserCountByFibres {M X : Type*} [Group M] [Finite M] [MulAction M X] (a : X) :
    Nat.card M = Nat.card (MulAction.orbit M a) * Nat.card (MulAction.stabilizer M a) := by
  classical
  let f (m : M) : MulAction.orbit M a := ⟨m • a, MulAction.mem_orbit _ m⟩
  have : Finite (MulAction.orbit M a) := Finite.finite_mulAction_orbit a
  let : Fintype (MulAction.orbit M a) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  suffices same : ∀ x, Nat.card {u : M // f u = x} = Nat.card (MulAction.stabilizer M a) by
    simp [same, Nat.card_eq_fintype_card]
  intro x
  obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp x.property
  let identify : {u : M // f u = x} ≃ MulAction.stabilizer M a :=
    { toFun := fun u => ⟨m⁻¹ * u.val, by
        rw [MulAction.mem_stabilizer_iff, mul_smul]
        have e : u.val • a = x.val := congrArg Subtype.val u.property
        rw [e, ← hm, inv_smul_smul]⟩
      invFun := fun u => ⟨m * u.val, Subtype.ext (by
        change (m * u.val) • a = x.val
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp u.property, hm])⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }
  exact Nat.card_congr identify

end Arche.Lessons.Actions.Projection
