import Arche.Lessons.Astra.AbelianDivisible2.Shared
import Arche.Lessons.Astra.AbelianDivisible2.Killed

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Invariants
open Function Shared Killed
open Arche.Lessons.Astra.AbelianDivisible1.Prufer
open scoped Cardinal DirectSum
universe u
variable {D D' J J' : Type u} [AddCommGroup D] [AddCommGroup D']
    {I I' : Nat.Primes → Type u} (p : Nat.Primes)

def v : L p.val p.property 1 := ⟨gen p.val p.property 1, AddSubgroup.mem_zmultiples _⟩

lemma spans (x : L p.val p.property 1) : x ∈ AddSubgroup.zmultiples (v p) := by
  obtain ⟨k,hk⟩ := x.property
  exact ⟨k,Subtype.ext hk⟩

def first : ZMod p.val ≃+ L p.val p.property 1 :=
  zmodAddEquivOfGenerator (spans p) (by rw [card,pow_one])

def genMap : ZMod p.val →+ P p.val :=
  (L p.val p.property 1).subtype.comp (first p).toAddMonoidHom

lemma genMap_one : genMap p 1 = gen p.val p.property 1 := by
  change (zmodAddEquivOfGenerator (spans p) (by rw [card,pow_one]) 1).val = _
  rw [zmodAddEquivOfGenerator_apply_one]
  rfl

lemma genMap_inj : Injective (genMap p) :=
  Subtype.val_injective.comp (first p).injective

lemma genMap_range (x : P p.val) : (∃ z, genMap p z = x) ↔ p.val • x = 0 := by
  rw [← (show x ∈ L p.val p.property 1 ↔ p.val • x = 0 by simpa using layer p.val p.property 1 x)]
  constructor
  · rintro ⟨a,rfl⟩
    exact (first p a).property
  intro h
  exact ⟨(first p).symm ⟨x,h⟩,congrArg Subtype.val ((first p).apply_symm_apply ⟨x,h⟩)⟩

lemma away {q : Nat.Primes} (h : q ≠ p) {x : P q.val} (hx : p.val • x = 0) : x = 0 := by
  have ht (y : P q.val) : ∃ k : ℕ, q.val^k • y = 0 := by
    obtain ⟨k,hk⟩ := y.property
    exact ⟨k,Subtype.ext hk⟩
  exact ((Arche.Lessons.Astra.AbelianDivisible1.Closure.primary q.property ht).1 p.val p.property
    (fun e => h (Subtype.ext e.symm))).1 (hx.trans (smul_zero _).symm)

def blockMap (I : Nat.Primes → Type u) : (I p →₀ ZMod p.val) →+ Block I p :=
  Finsupp.mapRange.addMonoidHom (genMap p)

lemma blockMap_apply (x : I p →₀ ZMod p.val) (i : I p) : blockMap p I x i = genMap p (x i) := rfl

lemma blockMap_range (x : Block I p) :
    (∃ z, blockMap p I z = x) ↔ p.val • x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    apply Finsupp.ext; intro i
    rw [smul_apply,zero_apply]
    exact (genMap_range p _).mp ⟨z i,rfl⟩
  intro h
  have hh (i : I p) : ∃ z, genMap p z = x i := (genMap_range p _).mpr (by
    rw [← smul_apply,h,zero_apply])
  choose f hf using hh
  have hs (i) (hi : f i ≠ 0) : i ∈ x.support := by
    rw [Finsupp.mem_support_iff,← hf]
    exact (map_ne_zero_iff _ (genMap_inj p)).mpr hi
  exact ⟨Finsupp.onFinset x.support f hs,Finsupp.ext hf⟩

def into (J : Type u) (I : Nat.Primes → Type u) : (I p →₀ ZMod p.val) →+ Model J I :=
  (0 : (I p →₀ ZMod p.val) →+ (J →₀ ℚ)).prod
    ((DirectSum.of (Block I) p).comp (blockMap p I))

lemma into_inj : Injective (into p J I) := by
  intro x y e
  have h : blockMap p I x = blockMap p I y :=
    DirectSum.of_injective p (congrArg Prod.snd e)
  exact Finsupp.mapRange_injective _ (map_zero (genMap p)) (genMap_inj p) h

lemma into_range (x : Model J I) : (∃ z, into p J I z = x) ↔ p.val • x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    apply Prod.ext
    · exact smul_zero _
    change p.val • DirectSum.of (Block I) p (blockMap p I z) = 0
    rw [← map_nsmul,(blockMap_range p _).mp ⟨z,rfl⟩,map_zero]
  intro h
  have h₀ : x.1 = 0 := by
    apply Finsupp.ext
    intro j
    have e : p.val • x.1 j = 0 := congrArg (fun t : Model J I => t.1 j) h
    rw [nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have he (q : Nat.Primes) : p.val • x.2 q = 0 := congrArg (fun t : Model J I => t.2 q) h
  obtain ⟨z,hz⟩ := (blockMap_range p _).mpr (he p)
  refine ⟨z,Prod.ext h₀.symm ?_⟩
  change DirectSum.of (Block I) p (blockMap p I z) = x.2
  apply DirectSum.ext
  intro q
  by_cases eq : q = p
  · subst q
    rw [DirectSum.of_eq_same,hz]
  rw [DirectSum.of_eq_of_ne _ _ _ eq]
  apply Finsupp.ext
  intro j
  exact (away p eq (x := x.2 q j) (congrArg (fun t : Block I q => t j) (he q))).symm

variable (e : D ≃+ Model J I)

def lift : (I p →₀ ZMod p.val) →+ S p.val D :=
  (e.symm.toAddMonoidHom.comp (into p J I)).codRestrict (S p.val D) fun z => by
    change p.val • e.symm (into p J I z) = 0
    rw [← map_nsmul,(into_range p _).mp ⟨z,rfl⟩,map_zero]

lemma lift_bij : Bijective (lift p e) := by
  constructor
  · intro x y h
    exact into_inj p (e.symm.injective (congrArg Subtype.val h))
  intro y
  have hz : p.val • e y.val = 0 := by
    rw [← map_nsmul,show p.val • y.val = 0 from y.property,map_zero]
  obtain ⟨z,hz⟩ := (into_range p _).mpr hz
  exact ⟨z,Subtype.ext (show e.symm (into p J I z) = y.val by rw [hz,e.symm_apply_apply])⟩

def coord : S p.val D ≃ₗ[ZMod p.val] (I p →₀ ZMod p.val) :=
  (LinearEquiv.ofBijective ((lift p e).toZModLinearMap p.val) (lift_bij p e)).symm

def basis : Module.Basis (I p) (ZMod p.val) (S p.val D) := Module.Basis.ofRepr (coord p e)

lemma basis_generator (j : I p) : e (basis p e j).val =
    (0,DirectSum.of (Block I) p (Finsupp.single j (gen p.val p.property 1))) := by
  rw [basis,Module.Basis.coe_ofRepr]
  change e (e.symm (into p J I (Finsupp.single j 1))) = _
  rw [e.apply_symm_apply]
  change (0,DirectSum.of (Block I) p (blockMap p I (Finsupp.single j 1))) = _
  rw [blockMap,Finsupp.mapRange.addMonoidHom_apply,Finsupp.mapRange_single,genMap_one]

local instance factP (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

include e
lemma dimension : #(I p) = Module.rank (ZMod p.val) (S p.val D) :=
  (basis p e).mk_eq_rank''

lemma finite_card [Finite (I p)] :
    Module.finrank (ZMod p.val) (S p.val D) = Nat.card (I p) ∧
    #(S p.val D) = (p.val : Cardinal.{u}) ^ Nat.card (I p) := by
  let := Fintype.ofFinite (I p)
  rw [Module.finrank_eq_card_basis (basis p e),Nat.card_eq_fintype_card]
  refine ⟨rfl,?_⟩
  rw [Cardinal.mk_congr (coord p e).toEquiv,Cardinal.mk_finsupp_lift_of_fintype]
  simp [Cardinal.mk_fintype,ZMod.card]

lemma infinite_card [Infinite (I p)] : #(S p.val D) = #(I p) := by
  rw [Cardinal.mk_congr (coord p e).toEquiv,Cardinal.mk_finsupp_lift_of_infinite]
  simp only [Cardinal.lift_uzero,Cardinal.mk_fintype,ZMod.card,Cardinal.lift_natCast]
  exact max_eq_left ((Cardinal.natCast_lt_aleph0 (n := p.val)).le.trans (Cardinal.aleph0_le_mk (I p)))

theorem invariant (e' : D ≃+ Model J' I') : #(I p) = #(I' p) :=
  (dimension p e).trans (dimension p e').symm

omit e in
def transport (g : D ≃+ D') : S p.val D ≃ₗ[ZMod p.val] S p.val D' := by
  let f := g.toAddMonoidHom.comp (S p.val D).subtype
  let F : S p.val D →+ S p.val D' := f.codRestrict (S p.val D') fun x => by
    change p.val • g x.val = 0
    rw [← map_nsmul,show p.val • x.val = 0 from x.property,map_zero]
  refine LinearEquiv.ofBijective (F.toZModLinearMap p.val) ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (g.injective (congrArg Subtype.val h))
  intro y
  have hy : p.val • g.symm y.val = 0 := by
    rw [← map_nsmul,show p.val • y.val = 0 from y.property,map_zero]
  exact ⟨⟨g.symm y.val,hy⟩,Subtype.ext (g.apply_symm_apply y.val)⟩

theorem invariant_iso (e' : D' ≃+ Model J' I') (g : D ≃+ D') : #(I p) = #(I' p) :=
  (dimension p e).trans ((transport p g).rank_eq.trans (dimension p e').symm)

theorem certificate :
    (∃ b : Module.Basis (I p) (ZMod p.val) (S p.val D), ∀ j, e (b j).val =
      (0,DirectSum.of (Block I) p (Finsupp.single j (gen p.val p.property 1)))) ∧
    #(I p) = Module.rank (ZMod p.val) (S p.val D) ∧
    (Finite (I p) → Module.finrank (ZMod p.val) (S p.val D) = Nat.card (I p) ∧
      #(S p.val D) = (p.val : Cardinal.{u}) ^ Nat.card (I p)) ∧
    (Infinite (I p) → #(S p.val D) = #(I p)) :=
  ⟨⟨basis p e,basis_generator p e⟩,dimension p e,fun _ => finite_card p e,fun _ => infinite_card p e⟩

end Arche.Lessons.Astra.AbelianDivisible2.Invariants
