import Mathlib

namespace Arche.Lessons.Actions.PClasses
open MulAction Subgroup
variable {G : Type*} [Group G]

-- s1. The action laws, with no finiteness assumption.
@[instance_reducible]
def act (G : Type*) [Group G] : MulAction G G where
  smul g x := g * x * g⁻¹
  one_smul x := by change (1 : G) * x * 1⁻¹ = x; simp
  mul_smul g h x := by
    change g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹
    simp only [mul_inv_rev, mul_assoc]

def cl (x : G) := Set.range fun g : G => g * x * g⁻¹

theorem actionProperties (G : Type*) [Group G] :
    let _ : MulAction G G := act G
    let _ : SMul G G := (act G).toSMul
    (∀ g x : G, g • x = g * x * g⁻¹) ∧
    (∀ x : G, orbit G x = cl x) ∧
    (∀ x : G, stabilizer G x = centralizer {x}) ∧
    fixedPoints G G = (center G : Set G) ∧
    (toPermHom G G).ker = center G ∧
    (Function.Injective (toPermHom G G) ↔ center G = ⊥) := by
  let _ : MulAction G G := act G
  let _ : SMul G G := (act G).toSMul
  -- s2
  have orbits (x : G) : orbit G x = cl x := rfl
  -- s3
  have fixes (g x : G) : g • x = x ↔ g * x = x * g :=
    mul_inv_eq_iff_eq_mul
  have stab (x : G) : stabilizer G x = centralizer {x} := by
    ext g
    rw [mem_stabilizer_iff, fixes, mem_centralizer_singleton_iff, commute_iff_eq]
  -- s4
  have fixed : fixedPoints G G = (center G : Set G) := by
    ext x
    change (∀ g : G, g ∈ stabilizer G x) ↔ x ∈ center G
    simp only [stab, mem_centralizer_singleton_iff, commute_iff_eq, mem_center_iff]
  -- s5
  have kernel : (toPermHom G G).ker = center G := by
    ext g
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff, mem_center_iff]
    change (∀ x : G, g • x = x) ↔ _
    exact forall_congr' fun x => (fixes g x).trans eq_comm
  exact ⟨fun _ _ => rfl, orbits, stab, fixed, kernel, by
    rw [← MonoidHom.ker_eq_bot_iff, kernel]⟩

theorem classProperties (G : Type*) [Group G] :
    let _ : MulAction G G := act G
    let _ : SMul G G := (act G).toSMul
    Equivalence (fun x y : G => y ∈ cl x) ∧
    (∀ x : G, cl x = orbit G x) ∧
    (∀ x : G, cl x = {x} ↔ x ∈ center G) ∧
    ∀ x y : G, y ∈ cl x → orderOf y = orderOf x := by
  let _ : MulAction G G := act G
  let _ : SMul G G := (act G).toSMul
  obtain ⟨_, orb, _, fixed, _⟩ := actionProperties G
  -- s1. orbitRel takes the member first.
  have rel := (orbitRel G G).iseqv
  refine ⟨⟨rel.refl, fun h => rel.symm h, fun h k => rel.trans k h⟩,
    fun x => (orb x).symm, ?_, ?_⟩
  · -- s2
    intro x
    change cl x = {x} ↔ x ∈ (center G : Set G)
    rw [← fixed, ← orb]
    constructor
    · intro h g
      exact Set.mem_singleton_iff.mp (h ▸ (show g • x ∈ orbit G x from ⟨g, rfl⟩) :
        g • x ∈ ({x} : Set G))
    · intro h
      apply Set.eq_singleton_iff_unique_mem.mpr
      exact ⟨mem_orbit_self x, by rintro _ ⟨g, rfl⟩; exact h g⟩
  · -- s3. Zero orderOf denotes infinite order.
    rintro x _ ⟨g, rfl⟩
    exact (MulAut.conj g).orderOf_eq x

#print axioms actionProperties
#print axioms classProperties

variable {k : ℕ}

/-- The listed sets cover precisely the complement of F, without overlaps. -/
def Lists {X : Type*} (F : Set X) (O : Fin k → Set X) : Prop :=
  (∀ x, x ∉ F ↔ ∃ i, x ∈ O i) ∧
  ∀ x i j, x ∈ O i → x ∈ O j → i = j

-- Class equation s1–s2 and normal subgroup s4. Partition into the singleton
-- orbits (one point each) and the disjoint sum of the remaining orbits.
private theorem partition {X : Type*} [Finite X] (F : Set X) (O : Fin k → Set X)
    (h : Lists F O) :
    Nat.card X = Nat.card F + ∑ i, Nat.card (O i) := by
  classical
  let f : (Σ i, ↥(O i)) → ↥(Fᶜ : Set X) :=
    fun p => ⟨p.2.val, (h.1 _).mpr ⟨p.1, p.2.property⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ e
      have ex : x = y := congrArg Subtype.val e
      subst y
      have ij := h.2 x i j hx hy
      subst j
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := (h.1 x).mp hx
      exact ⟨⟨i, x, hi⟩, rfl⟩
  have split := Nat.card_congr (Equiv.Set.sumCompl F).symm
  rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma] at split
  exact split

private theorem orbitFacts {X : Type*} [Finite X] [MulAction G X] (x : X)
    (h : x ∉ fixedPoints G X) :
    Nat.card (orbit G x) = (stabilizer G x).index ∧
    1 < (stabilizer G x).index ∧ (stabilizer G x).index ∣ Nat.card G := by
  have size : Nat.card (orbit G x) = (stabilizer G x).index := by
    rw [index_stabilizer, Set.ncard_def]
    rfl
  have large : 1 < Nat.card (orbit G x) := by
    change ¬ ∀ g : G, g • x = x at h
    obtain ⟨g, hg⟩ := not_forall.mp h
    exact Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨g • x, g, rfl⟩, ⟨x, mem_orbit_self x⟩, fun e => hg (congrArg Subtype.val e)⟩⟩
  exact ⟨size, size ▸ large, ⟨_, (stabilizer G x).index_mul_card.symm⟩⟩

abbrev cent (x : G) := centralizer ({x} : Set G)

theorem classEquation [Finite G] (a : Fin k → G)
    (reps : Lists (center G : Set G) (fun i => cl (a i))) :
    (∀ x : G, cl x = {x} ↔ x ∈ center G) ∧
    Nat.card G = Nat.card (center G) + ∑ i, Nat.card (cl (a i)) ∧
    Nat.card G = Nat.card (center G) + ∑ i, (cent (a i)).index ∧
    (k = 0 ↔ ∀ x y : G, x * y = y * x) ∧
    ∀ i, 1 < (cent (a i)).index ∧ (cent (a i)).index ∣ Nat.card G ∧
      (cent (a i)).index ∣ (center G).index := by
  let _ : MulAction G G := act G
  let _ : SMul G G := (act G).toSMul
  obtain ⟨_, orb, stab, fixed, _⟩ := actionProperties G
  -- s1–s2
  have single := (classProperties G).2.2.1
  have total := partition _ _ reps
  -- s3
  have outside (i : Fin k) : a i ∉ (center G : Set G) :=
    (reps.1 _).mpr ⟨i, 1, by simp⟩
  have facts (i : Fin k) := orbitFacts (G := G) (a i) (by rw [fixed]; exact outside i)
  simp only [orb, stab] at facts
  have equation := total.trans (congrArg (Nat.card (center G) + ·)
    (Finset.sum_congr rfl fun i _ => (facts i).1))
  -- s4
  have empty : k = 0 ↔ ∀ x y : G, x * y = y * x := by
    constructor
    · intro hk x y
      apply mem_center_iff.mp (show y ∈ center G from ?_) x
      by_contra hy
      obtain ⟨i, _⟩ := (reps.1 y).mp hy
      have := i.isLt
      omega
    · intro comm
      by_contra hk
      exact outside ⟨0, Nat.pos_of_ne_zero hk⟩ (mem_center_iff.mpr fun x => comm x _)
  refine ⟨single, total, equation, empty, fun i => ?_⟩
  -- s5
  refine ⟨(facts i).2.1, (facts i).2.2, ?_⟩
  -- s6. Multiplicativity of index along the inclusion.
  apply index_dvd_of_le
  intro z hz
  exact mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hz (a i)).symm

#print axioms classEquation

-- s3. Restrict the action, inheriting both laws on underlying elements.
@[instance_reducible]
def restricted (N : Subgroup G) (hn : N.Normal) : MulAction G N where
  smul g x := ⟨g * x.val * g⁻¹, hn.conj_mem _ x.property g⟩
  one_smul x := Subtype.ext ((act G).one_smul x.val)
  mul_smul g h x := Subtype.ext ((act G).mul_smul g h x.val)

def inside (N : Subgroup G) (x : N) : Set N := Subtype.val ⁻¹' cl x.val

theorem normalClasses (N : Subgroup G) :
    (N.Normal ↔ ∃ S : Set G, (N : Set G) = ⋃ x ∈ S, cl x) ∧
    ∀ hn : N.Normal,
    let _ := restricted N hn
    (∀ g : G, ∀ x : N, (g • x : N).val = g * x.val * g⁻¹) ∧
    (∀ x : N, Subtype.val '' orbit G x = cl x.val) ∧
    fixedPoints G N = {x : N | x.val ∈ center G} ∧
    ∀ [Finite G] {m : ℕ} (b : Fin m → N),
      Lists {x : N | x.val ∈ center G} (fun i => inside N (b i)) →
      Nat.card N = Nat.card {x : N // x.val ∈ center G} +
        ∑ i, (cent (b i).val).index ∧
      ∀ i, (cent (b i).val).index ∣ Nat.card G ∧ 1 < (cent (b i).val).index ∧
        (1 < Nat.card G → (Nat.card G).minFac ≤ (cent (b i).val).index) := by
  constructor
  · constructor
    · -- s1
      intro hn
      refine ⟨N, ?_⟩
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · exact fun hx => ⟨x, hx, 1, by simp⟩
      · rintro ⟨y, hy, g, rfl⟩
        exact hn.conj_mem _ hy g
    · -- s2. Meeting classes are equal.
      rintro ⟨S, hS⟩
      let _ : MulAction G G := act G
      let _ : SMul G G := (act G).toSMul
      constructor
      intro x hx g
      change x ∈ (N : Set G) at hx
      change _ ∈ (N : Set G)
      rw [hS] at hx ⊢
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have eq : orbit G x = orbit G y := orbit_eq_iff.mpr hxy
      refine ⟨y, hy, ?_⟩
      change _ ∈ orbit G y
      rw [← eq]
      exact ⟨g, rfl⟩
  intro hn
  let _ := restricted N hn
  -- s3
  have orbits (x : N) : orbit G x = inside N x := by
    ext y
    exact ⟨by rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩,
      by rintro ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩⟩
  have image (x : N) : Subtype.val '' orbit G x = cl x.val := by
    ext y
    constructor
    · rintro ⟨z, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • x, ⟨g, rfl⟩, rfl⟩
  have fixed : fixedPoints G N = {x : N | x.val ∈ center G} := by
    ext x
    change (∀ g : G, g • x = x) ↔ x.val ∈ center G
    rw [mem_center_iff]
    exact forall_congr' fun g => Subtype.ext_iff.trans mul_inv_eq_iff_eq_mul
  refine ⟨fun _ _ => rfl, image, fixed, ?_⟩
  intro fin m b reps
  -- s4
  have stab (x : N) : stabilizer G x = cent x.val := by
    ext g
    rw [mem_stabilizer_iff, cent, mem_centralizer_singleton_iff, commute_iff_eq]
    exact Subtype.ext_iff.trans mul_inv_eq_iff_eq_mul
  have facts (i : Fin m) := orbitFacts (G := G) (b i) (by
    rw [fixed]
    exact (reps.1 _).mpr ⟨i, 1, by simp⟩)
  simp only [orbits, stab] at facts
  refine ⟨(partition _ _ reps).trans (congrArg (_ + ·)
    (Finset.sum_congr rfl fun i _ => (facts i).1)), ?_⟩
  -- s5
  intro i
  obtain ⟨_, large, divides⟩ := facts i
  refine ⟨divides, large, fun _ => ?_⟩
  obtain ⟨q, prime, dq⟩ := Nat.exists_prime_and_dvd large.ne'
  exact (Nat.minFac_le_of_dvd prime.two_le (dq.trans divides)).trans
    (Nat.le_of_dvd (by omega) dq)

#print axioms normalClasses
end Arche.Lessons.Actions.PClasses

