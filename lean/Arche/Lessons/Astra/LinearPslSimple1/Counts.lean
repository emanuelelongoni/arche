import Arche.Lessons.Astra.LinearPslSimple1.InfiniteFields
import Arche.Lessons.CertFour.LinBasics.Centre
import Arche.Lessons.GroupProofs.Foundations.SubgroupsOfCyclicGroups
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
namespace Arche.Lessons.Astra.LinearPslSimple1.Counts
open Arche.Lessons.CertFour.LinBasics.Centre
open Arche.Lessons.GroupProofs.Foundations.SubgroupsOfCyclicGroups
variable {F : Type*} [Field F] {n : ℕ}
private lemma cyclicCount (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  exact ((subgroups_by_least_exponent g hg).2 _ Nat.card_pos
    (orderOf_eq_card_of_forall_mem_zpowers hg)).2.2.2

private lemma below {G : Type*} [Group G] (Z : Subgroup G) [Finite Z] [IsCyclic Z] :
    {N : Subgroup G | N ≤ Z}.ncard = (Nat.card Z).divisors.card :=
  (Nat.card_congr (Subgroup.MapSubtype.orderIso Z).symm.toEquiv).trans (cyclicCount Z)

private lemma above {G H : Type*} [Group G] [Group H] [Finite H] [IsCyclic H]
    (f : G →* H) (hf : Function.Surjective f) :
    {N : Subgroup G | f.ker ≤ N}.ncard = (Nat.card H).divisors.card := by
  have he : {N : Subgroup G | f.ker ≤ N} = Set.range (Subgroup.comap f) := by
    ext N
    constructor
    · intro h
      exact ⟨N.map f,Subgroup.comap_map_eq_self h⟩
    · rintro ⟨K,rfl⟩
      intro x hx
      change f x ∈ K
      rw [MonoidHom.mem_ker.mp hx]
      exact K.one_mem
  rw [he,Set.ncard_range_of_injective (Subgroup.comap_injective hf),cyclicCount]

private abbrev P (F : Type*) [Field F] (n : ℕ) := (powMonoidHom n : Fˣ →* Fˣ).range

private lemma modCard [Finite F] :
    Nat.card (Fˣ ⧸ P F n) = n.gcd (Nat.card F - 1) := by
  let p := (powMonoidHom n : Fˣ →* Fˣ)
  have he := p.ker.card_mul_index
  rw [Subgroup.index_ker] at he
  have hd : Nat.card p.ker = n.gcd (Nat.card F - 1) := by
    simpa only [Nat.card_units] using (roots (G := Fˣ) n).2
  rw [← hd]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := p.range))
  exact ((P F n).card_eq_card_quotient_mul_card_subgroup.symm).trans he.symm

private lemma pmap (F : Type*) [Field F] (hn : 2 ≤ n) :
    ∃ f : PGL(n,F) →* (Fˣ ⧸ P F n), Function.Surjective f ∧
      f.ker = (toPGL : SL(n,F) →* PGL(n,F)).range := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let d : GL (Fin n) F →* Fˣ := GeneralLinearGroup.det
  let f := (QuotientGroup.mk' (P F n)).comp d
  have hz : ∀ g ∈ Subgroup.center (GL (Fin n) F), f g = 1 := by
    intro g hg
    rw [GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨u,rfl⟩ := hg
    apply (QuotientGroup.eq_one_iff (N := P F n) _).mpr
    exact ⟨u, by simp [d,GeneralLinearGroup.det_scalar]⟩
  let j : PGL(n,F) →* (Fˣ ⧸ P F n) := QuotientGroup.lift _ f hz
  refine ⟨j, ?_, ?_⟩
  · intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (P F n) y
    obtain ⟨g,hg⟩ := GeneralLinearGroup.det_surjective (n := Fin n) u
    exact ⟨ProjGenLinGroup.mk g, congrArg (QuotientGroup.mk' (P F n)) hg⟩
  · ext x
    obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
    change (d g : Fˣ ⧸ P F n) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨u,hu⟩
      change u^n = d g at hu
      let a := g * GeneralLinearGroup.scalar (Fin n) u⁻¹
      have ha : a ∈ (toGL : SL(n,F) →* GL (Fin n) F).range := by
        rw [range_toGL_eq_ker_det, MonoidHom.mem_ker]
        change d a = 1
        simp [a, map_mul, ← hu,d, GeneralLinearGroup.det_scalar]
      obtain ⟨s,hs⟩ := ha
      refine ⟨s,?_⟩
      apply ProjGenLinGroup.mk_eq_mk_iff.mpr
      exact ⟨u, by rw [hs]; simp [a,mul_assoc]⟩
    · rintro ⟨s,hs⟩
      obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hs
      exact ⟨u, by rw [← hu]; simp [d,GeneralLinearGroup.det_scalar]⟩

private lemma split {G : Type*} [Group G] [Finite G] (p q : Subgroup G → Prop)
    (h : ∀ N : Subgroup G, N.Normal ↔ p N ∨ q N)
    (hd : ∀ N : Subgroup G, p N → q N → False) :
    Nat.card {N : Subgroup G // N.Normal} = {N | p N}.ncard + {N | q N}.ncard := by
  change {N : Subgroup G | N.Normal}.ncard = _
  have he : {N : Subgroup G | N.Normal} = {N | p N} ∪ {N | q N} := Set.ext h
  rw [he,Set.ncard_union_eq (Set.disjoint_left.mpr (fun {N} => hd N))]

theorem counts [Finite F] (hn : 2 ≤ n) (hf : Shared.Good n F)
    (hs : ∀ N : Subgroup SL(n,F), N.Normal ↔ N ≤ Subgroup.center SL(n,F) ∨ N = ⊤)
    (hg : ∀ N : Subgroup (GL (Fin n) F), N.Normal ↔
      N ≤ Subgroup.center (GL (Fin n) F) ∨ (toGL : SL(n,F) →* GL (Fin n) F).range ≤ N)
    (hp : ∀ N : Subgroup PGL(n,F), N.Normal ↔ N = ⊥ ∨ (toPGL : SL(n,F) →* PGL(n,F)).range ≤ N)
    (hdis : ¬ (toGL : SL(n,F) →* GL (Fin n) F).range ≤ Subgroup.center (GL (Fin n) F))
    (hne : (toPGL : SL(n,F) →* PGL(n,F)).range ≠ ⊥) :
    Nat.card {N : Subgroup SL(n,F) // N.Normal} = (n.gcd (Nat.card F - 1)).divisors.card + 1 ∧
    Nat.card {N : Subgroup (GL (Fin n) F) // N.Normal} = 2 * (Nat.card F - 1).divisors.card ∧
    Nat.card {N : Subgroup PGL(n,F) // N.Normal} = (n.gcd (Nat.card F - 1)).divisors.card + 1 ∧
    (IsSimpleGroup SL(n,F) ↔ n.gcd (Nat.card F - 1) = 1) ∧
    (IsSimpleGroup PGL(n,F) ↔ n.gcd (Nat.card F - 1) = 1) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have : Finite PGL(n,F) := Finite.of_surjective
    (ProjGenLinGroup.mk : GL (Fin n) F → PGL(n,F)) ProjGenLinGroup.mk_surjective
  have z := byTransvections F n (by omega)
  obtain ⟨hcyc,hcard⟩ := z.2.2 inferInstance
  obtain ⟨e,_⟩ := z.1.2
  have he := isCyclic_of_surjective e.symm e.symm.surjective
  obtain ⟨f,hsur,hker⟩ := pmap F hn
  have hi : (toPGL : SL(n,F) →* PGL(n,F)).range.index = n.gcd (Nat.card F - 1) := by
    rw [← hker,Subgroup.index_ker,MonoidHom.range_eq_top.mpr hsur,Subgroup.card_top,modCard]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hnt : ¬ (⊤ : Subgroup SL(n,F)) ≤ Subgroup.center SL(n,F) := by
      intro h
      apply hdis
      rintro _ ⟨x,rfl⟩
      exact (z.2.1.2 x).mp (h (Subgroup.mem_top x))
    rw [split (fun N => N ≤ Subgroup.center SL(n,F)) (fun N => N = ⊤) hs
      (fun N hz hh => hnt (hh ▸ hz)),below,hcard]
    simp
  · rw [split (fun N => N ≤ Subgroup.center (GL (Fin n) F))
      (fun N => (toGL : SL(n,F) →* GL (Fin n) F).range ≤ N) hg
      (fun _ hz ht => hdis (ht.trans hz)),below,Nat.card_congr e.toEquiv,
      range_toGL_eq_ker_det,above _ GeneralLinearGroup.det_surjective,Nat.card_units,two_mul]
  · rw [split (fun N => N = ⊥) (fun N => (toPGL : SL(n,F) →* PGL(n,F)).range ≤ N) hp
      (fun _ hb ht => hne (bot_unique (hb ▸ ht))), ← hker, above f hsur, modCard]
    simp [add_comm]
  · rw [InfiniteFields.sl_iff hn hf,← Subgroup.card_eq_one,hcard]
  · rw [← hi,Subgroup.index_eq_one]
    constructor
    · intro h
      have hr := (hp _).mpr (Or.inr (le_refl _))
      exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left hne
    · intro hall
      have : Nontrivial PGL(n,F) := by
        by_contra! h
        exact hne (Subsingleton.elim _ _)
      constructor
      intro N hN
      rcases (hp N).mp hN with hb|ht
      · exact Or.inl hb
      exact Or.inr (top_unique (hall ▸ ht))

end Arche.Lessons.Astra.LinearPslSimple1.Counts
