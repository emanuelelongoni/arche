import Arche.Lessons.Buildings.Exchange
import Arche.Lessons.Buildings.Geometric
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! grp.buildings.bn-pairs.proof: buildings, and steps 4 to 6. -/
namespace Arche.Lessons.Buildings.BNPairs
open DoubleCosets MulAction
open scoped Pointwise

variable {G W I Δ : Type*} [Group G] [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

/-! ### Buildings -/
/-- A building of type `(W, S)` with the distance `δ` (grp.buildings.building). -/
structure IsBuilding (δ : Δ → Δ → W) : Prop where
  nonempty : Nonempty Δ
  b1 : ∀ C D, δ C D = 1 ↔ C = D
  b2 : ∀ C D C' i, δ C' C = cs.simple i → (δ C' D = cs.simple i * δ C D ∨ δ C' D = δ C D) ∧
    (cs.length (cs.simple i * δ C D) = cs.length (δ C D) + 1 → δ C' D = cs.simple i * δ C D)
  b3 : ∀ C D i, ∃ C', δ C' C = cs.simple i ∧ δ C' D = cs.simple i * δ C D

/-- For every `C` and `s` at least two chambers are `s`-adjacent to `C`. -/
def Thick (δ : Δ → Δ → W) : Prop :=
  ∀ C i, ∃ C' C'', C' ≠ C'' ∧ δ C' C = cs.simple i ∧ δ C'' C = cs.simple i

/-- An apartment is a copy of the thin building. -/
def IsApartment (δ : Δ → Δ → W) (A : Set Δ) : Prop :=
  ∃ α : W → Δ, (∀ u v, δ (α u) (α v) = u⁻¹ * v) ∧ A = Set.range α

/-- The action is strongly transitive with respect to the set `𝒜`. -/
structure StronglyTransitive (G : Type*) [Group G] [MulAction G Δ] (𝒜 : Set (Set Δ)) : Prop where
  permutes : ∀ (g : G), ∀ A ∈ 𝒜, g • A ∈ 𝒜
  common : ∀ C D, ∃ A ∈ 𝒜, C ∈ A ∧ D ∈ A
  transitive : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, ∀ C ∈ A, ∀ C' ∈ A', ∃ g : G, g • A = A' ∧ g • C = C'

variable {cs}
/-- Being `s`-adjacent is symmetric. -/
lemma IsBuilding.symm {δ : Δ → Δ → W} (h : IsBuilding cs δ) {C C' i}
    (hc : δ C' C = cs.simple i) : δ C C' = cs.simple i := by
  have h1 := (h.b2 C C' C' i hc).1
  rw [(h.b1 C' C').mpr rfl] at h1
  rcases h1 with h1 | h1
  · rw [← cs.inv_simple]; exact eq_inv_of_mul_eq_one_right h1.symm
  · have := (h.b1 C C').mp h1.symm
    subst this
    rw [(h.b1 C C).mpr rfl] at hc ⊢
    exact hc

/-! ### Step 4: the building of a BN-pair -/
section a
variable {B N : Subgroup G} {q : N →* W} {s : I → W} (P : IsBNPair B N q s)

/-- `δ(gB, hB) = w` if `g⁻¹h ∈ BwB`. -/
noncomputable def dist (C D : G ⧸ B) : W := Classical.choose (P.cover (C.out⁻¹ * D.out))

lemma dist_eq (g h : G) (w : W) :
    dist P (g : G ⧸ B) (h : G ⧸ B) = w ↔ g⁻¹ * h ∈ Cell B N q w := by
  have key : g⁻¹ * h ∈ Cell B N q (dist P (g : G ⧸ B) (h : G ⧸ B)) := by
    have h0 := Classical.choose_spec (P.cover ((g : G ⧸ B).out⁻¹ * (h : G ⧸ B).out))
    have h1 : ((g : G ⧸ B).out)⁻¹ * g ∈ B := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    have h2 : ((h : G ⧸ B).out)⁻¹ * h ∈ B := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    have := IsBNPair.cell_right h2 (IsBNPair.cell_left (inv_mem h1) h0)
    have e : ((g : G ⧸ B).out⁻¹ * g)⁻¹ * ((g : G ⧸ B).out⁻¹ * (h : G ⧸ B).out) *
      ((h : G ⧸ B).out⁻¹ * h) = g⁻¹ * h := by group
    rwa [e] at this
  exact ⟨fun h => h ▸ key, fun h => P.disjoint key h⟩

lemma dist_mem (g h : G) : g⁻¹ * h ∈ Cell B N q (dist P (g : G ⧸ B) (h : G ⧸ B)) :=
  (dist_eq P g h _).mp rfl

lemma dist_smul (g : G) (C D : G ⧸ B) : dist P (g • C) (g • D) = dist P C D := by
  induction C using QuotientGroup.induction_on with | _ x => ?_
  induction D using QuotientGroup.induction_on with | _ y => ?_
  refine (dist_eq P (g * x) (g * y) _).mpr ?_
  have := dist_mem P x y
  have e : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group
  rwa [e]

/-- Step 4. The set `G/B` is a building. -/
theorem building (hs : ∀ i, cs.simple i = s i) : IsBuilding cs (dist P) where
  nonempty := ⟨((1 : G) : G ⧸ B)⟩
  b1 C D := by
    induction C using QuotientGroup.induction_on with | _ x => ?_
    induction D using QuotientGroup.induction_on with | _ y => ?_
    rw [dist_eq, P.cell_one, QuotientGroup.eq]
  b2 C D C' i h := by
    induction C using QuotientGroup.induction_on with | _ g => ?_
    induction D using QuotientGroup.induction_on with | _ h' => ?_
    induction C' using QuotientGroup.induction_on with | _ g' => ?_
    rw [hs] at h ⊢
    rw [Exchange.len_eq P hs, Exchange.len_eq P hs, dist_eq, dist_eq]
    have h1 := (dist_eq P _ _ _).mp h
    have h2 := dist_mem P g h'
    have e : g'⁻¹ * h' = g'⁻¹ * g * (g⁻¹ * h') := by group
    rw [e]
    refine ⟨(P.mul_left h1 h2).symm, fun hl => ?_⟩
    rw [← (P.products i _).1 (by omega)]
    exact ⟨_, h1, _, h2, rfl⟩
  b3 C D i := by
    induction C using QuotientGroup.induction_on with | _ g => ?_
    induction D using QuotientGroup.induction_on with | _ h => ?_
    obtain ⟨b, hb, n, hn, b', hb', e⟩ := dist_mem P g h
    obtain ⟨m, hm⟩ := P.surj (s i)
    refine ⟨((g * b * (m : G)⁻¹ : G) : G ⧸ B), ?_, ?_⟩
    · rw [hs, dist_eq]
      have e' : (g * b * (m : G)⁻¹)⁻¹ * g = m * b⁻¹ := by group
      rw [e']
      exact IsBNPair.cell_right (inv_mem hb) (hm ▸ IsBNPair.mem_cell m)
    · rw [hs, dist_eq]
      have e' : (g * b * (m : G)⁻¹)⁻¹ * h = (m * n : N) * b' := by
        have : h = g * (g⁻¹ * h) := by group
        rw [this, e]; push_cast; group
      rw [e']
      refine IsBNPair.cell_right hb' ?_
      have := IsBNPair.mem_cell (B := B) (q := q) (m * n)
      rwa [map_mul, hm, hn] at this

/-- Step 4. The building is thick. -/
theorem thick (hs : ∀ i, cs.simple i = s i) : Thick cs (dist P) := by
  intro C i
  induction C using QuotientGroup.induction_on with | _ g => ?_
  obtain ⟨m, hm⟩ := P.surj (s i)
  obtain ⟨b, hb, hn⟩ := P.not_sub i m⁻¹ (by rw [map_inv, hm, P.s_inv])
  have hm' : (m : G) ∈ Cell B N q (s i) := hm ▸ IsBNPair.mem_cell m
  have key {x : G} (hx : x ∈ Cell B N q (s i)) :
      dist P ((g * x : G) : G ⧸ B) (g : G ⧸ B) = cs.simple i := by
    rw [hs, dist_eq]
    have e : (g * x)⁻¹ * g = x⁻¹ := by group
    rw [e, ← P.s_inv]; exact IsBNPair.cell_inv hx
  refine ⟨((g * m : G) : G ⧸ B), ((g * (b * m) : G) : G ⧸ B), fun h => hn ?_, key hm',
    key (IsBNPair.cell_left hb hm')⟩
  have := QuotientGroup.eq.mp h
  have e : (g * m)⁻¹ * (g * (b * m)) = ((m⁻¹ : N) : G) * b * ((m⁻¹ : N) : G)⁻¹ := by
    push_cast; group
  rwa [e] at this

/-- The set `gA₀ = {gnB : n ∈ N}`. -/
def apt (B N : Subgroup G) (g : G) : Set (G ⧸ B) := {x | ∃ n ∈ N, x = ((g * n : G) : G ⧸ B)}

/-- Step 4. The sets `gA₀` are apartments. -/
theorem apartment (g : G) : IsApartment (dist P) (apt B N g) := by
  choose r hr using P.surj
  refine ⟨fun w => ((g * r w : G) : G ⧸ B), fun u v => ?_, ?_⟩
  · rw [dist_eq]
    have e : (g * r u)⁻¹ * (g * r v) = ((r u)⁻¹ * r v : N) := by push_cast; group
    have := IsBNPair.mem_cell (B := B) (q := q) ((r u)⁻¹ * r v)
    rw [map_mul, map_inv, hr, hr] at this
    rwa [e]
  · ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨q ⟨n, hn⟩, QuotientGroup.eq.mpr ?_⟩
      have := (P.ker ((r (q ⟨n, hn⟩))⁻¹ * ⟨n, hn⟩)).mp (by rw [map_mul, map_inv, hr]; group)
      have e : (g * r (q ⟨n, hn⟩))⁻¹ * (g * n) = ((r (q ⟨n, hn⟩))⁻¹ * ⟨n, hn⟩ : N) := by
        push_cast; group
      rwa [e]
    · rintro ⟨w, rfl⟩; exact ⟨r w, (r w).2, rfl⟩

lemma smul_apt (B N : Subgroup G) (g h : G) : g • apt B N h = apt B N (g * h) := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, by rw [mul_assoc]; rfl⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨_, ⟨n, hn, rfl⟩, by rw [mul_assoc]; rfl⟩

lemma apt_mul (B N : Subgroup G) (g : G) {n : G} (hn : n ∈ N) : apt B N (g * n) = apt B N g := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨n * m, mul_mem hn hm, by rw [mul_assoc]⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨n⁻¹ * m, mul_mem (inv_mem hn) hm, by congr 1; group⟩

include P in
/-- Step 5. The action is strongly transitive. -/
theorem strongly : StronglyTransitive G (Set.range (apt B N)) where
  permutes := by rintro g _ ⟨h, rfl⟩; exact ⟨g * h, (smul_apt B N g h).symm⟩
  common C D := by
    induction C using QuotientGroup.induction_on with | _ g => ?_
    induction D using QuotientGroup.induction_on with | _ h => ?_
    obtain ⟨w, b, hb, n, -, b', hb', e⟩ := P.cover (g⁻¹ * h)
    refine ⟨_, ⟨g * b, rfl⟩, ⟨1, one_mem _, QuotientGroup.eq.mpr ?_⟩,
      ⟨n, n.2, QuotientGroup.eq.mpr ?_⟩⟩
    · rwa [mul_one, inv_mul_cancel_left]
    · have : h⁻¹ * (g * b * n) = b'⁻¹ := by
        rw [show h = g * (g⁻¹ * h) by group, e]; group
      rw [this]; exact inv_mem hb'
  transitive := by
    -- both pairs are images of `(A₀, B)`
    rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
    refine ⟨g' * n' * (g * n)⁻¹, ?_, ?_⟩
    · have e : g' * n' * (g * n)⁻¹ * g = g' * (n' * n⁻¹) := by group
      rw [smul_apt, e, apt_mul B N g' (mul_mem hn' (inv_mem hn))]
    · change ((g' * n' * (g * n)⁻¹ * (g * n) : G) : G ⧸ B) = _
      congr 1; group
end a

/-! ### Step 6: the BN-pair of a strongly transitive action -/
section c
variable [MulAction G Δ] {δ : Δ → Δ → W} {𝒜 : Set (Set Δ)} {A : Set Δ} {C : Δ}

/-- Step 6. The stabilisers of a chamber and of an apartment are a BN-pair, and `BwB` is the set of
all `g` with `δ(C, gC) = w`. -/
theorem converse [Finite I] (hΔ : IsBuilding cs δ) (ht : Thick cs δ)
    (hδ : ∀ (g : G) C D, δ (g • C) (g • D) = δ C D) (hA : ∀ A ∈ 𝒜, IsApartment δ A)
    (hs : StronglyTransitive G 𝒜) (h𝒜 : A ∈ 𝒜) (hC : C ∈ A) :
    ∃ q : stabilizer G A →* W, IsBNPair (stabilizer G C) (stabilizer G A) q cs.simple := by
  let B := stabilizer G C
  let N := stabilizer G A
  obtain ⟨α, hα, hAα, hα1⟩ : ∃ α : W → Δ, (∀ u v, δ (α u) (α v) = u⁻¹ * v) ∧ A = Set.range α ∧
      α 1 = C := by
    obtain ⟨α, h1, h2⟩ := hA A h𝒜
    rw [h2] at hC
    obtain ⟨u, hu⟩ := hC
    refine ⟨fun w => α (u * w), fun x y => by rw [h1]; group, ?_, by simpa using hu⟩
    rw [h2]
    exact ((Equiv.mulLeft u).surjective.range_comp α).symm
  have hinj : Function.Injective α := fun u v h => by
    have h1 := hα u v
    rw [h, (hΔ.b1 _ _).mpr rfl] at h1
    exact (inv_mul_eq_one.mp h1.symm)
  have hn (n : N) (w : W) : ∃ v, α v = (n : G) • α w := by
    have h1 : (n : G) • α w ∈ (n : G) • A := Set.smul_mem_smul_set (hAα ▸ ⟨w, rfl⟩)
    rw [show (n : G) • A = A from n.2, hAα] at h1
    exact h1
  choose f hf using hn
  -- `n α(w) = α(φ(n) w)`
  have hf1 (n : N) (w : W) : f n w = f n 1 * w := by
    have : (f n 1)⁻¹ * f n w = 1⁻¹ * w := by rw [← hα, hf, hf, hδ, hα]
    rw [inv_one, one_mul, inv_mul_eq_iff_eq_mul] at this
    exact this
  let φ : N →* W := MonoidHom.mk' (fun n => f n 1) fun n m => by
    apply hinj
    rw [hf, ← hf1, hf, hf, Subgroup.coe_mul, mul_smul]
  have hφ (n : N) (w : W) : (n : G) • α w = α (φ n * w) := by
    rw [← hf]; exact congrArg α (hf1 n w)
  have hφC (n : N) : (n : G) • C = α (φ n) := by rw [← hα1, hφ, mul_one]
  have hdC (n : N) : δ C ((n : G) • C) = φ n := by
    rw [hφC, ← hα1, hα]; group
  have hsurj : Function.Surjective φ := by
    intro w
    obtain ⟨g, h1, h2⟩ := hs.transitive A h𝒜 A h𝒜 C hC (α w) (hAα ▸ ⟨w, rfl⟩)
    refine ⟨⟨g, h1⟩, hinj ?_⟩
    rw [← hφC]; exact h2
  have hker (n : N) : φ n = 1 ↔ (n : G) ∈ B := by
    rw [← hinj.eq_iff, ← hφC, hα1]; rfl
  -- `G = BNB`
  have bnb (g : G) : ∃ b ∈ B, ∃ n : N, ∃ b' ∈ B, g = b * n * b' := by
    obtain ⟨A', hA', h1, h2⟩ := hs.common C (g • C)
    obtain ⟨b, hb, hbC⟩ := hs.transitive A h𝒜 A' hA' C hC C h1
    have h3 : b⁻¹ • g • C ∈ A := by rw [← hb] at h2; exact Set.mem_smul_set_iff_inv_smul_mem.mp h2
    rw [hAα] at h3
    obtain ⟨w, hw⟩ := h3
    obtain ⟨n, rfl⟩ := hsurj w
    refine ⟨b, hbC, n, (n : G)⁻¹ * b⁻¹ * g, ?_, by group⟩
    change ((n : G)⁻¹ * b⁻¹ * g) • C = C
    rw [mul_smul, mul_smul, ← hw, ← hφC, inv_smul_smul]
  -- `BwB = {g : δ(C, gC) = w}`
  have fix {b : G} (hb : b ∈ B) : b • C = C := hb
  have dval (b : G) (hb : b ∈ B) (n : N) (b' : G) (hb' : b' ∈ B) :
      δ C ((b * n * b') • C) = φ n := by
    rw [mul_smul, mul_smul, fix hb', ← hdC n]
    nth_rw 1 [← fix hb]
    exact hδ _ _ _
  have cell (g : G) (w : W) : g ∈ Cell B N φ w ↔ δ C (g • C) = w := by
    constructor
    · rintro ⟨b, hb, n, rfl, b', hb', rfl⟩; exact dval b hb n b' hb'
    · intro h
      obtain ⟨b, hb, n, b', hb', rfl⟩ := bnb g
      exact ⟨b, hb, n, (dval b hb n b' hb').symm.trans h, b', hb', rfl⟩
  refine ⟨φ, ?_, hsurj, hker, inferInstance, Geometric.simple_injective cs, cs.subgroupClosure_range_simple,
    fun i => ?_, ?_, ?_⟩
  · refine top_le_iff.mp fun g _ => ?_
    obtain ⟨b, hb, n, b', hb', rfl⟩ := bnb g
    exact mul_mem (mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right n.2))
      (Subgroup.mem_sup_left hb')
  · refine orderOf_eq_prime (cs.simple_sq i) fun h => ?_
    have := cs.length_simple i
    rw [h, cs.length_one] at this; omega
  · -- the third axiom
    intro i w n m b hn hm hb
    have h1 : δ C ((n : G) • C) = cs.simple i := (hdC n).trans hn
    have h2 : δ ((n : G) • C) ((n * b * m : G) • C) = w := by
      rw [mul_smul, mul_smul, hδ, ← hm, ← hdC m]
      nth_rw 1 [← fix hb]
      exact hδ _ _ _
    have h3 := (hΔ.b2 _ ((n * b * m : G) • C) _ i h1).1
    rw [h2] at h3
    exact h3.symm.imp (cell _ _).mpr (cell _ _).mpr
  · -- the fourth axiom
    intro i n hn he
    -- the chambers `D` with `δ(C, D) = s` are `nC`
    have only (D) (hD : δ D C = cs.simple i) : D = (n : G) • C := by
      obtain ⟨A', hA', h1, h2⟩ := hs.common C D
      obtain ⟨g, -, rfl⟩ := hs.transitive A' hA' A' hA' C h1 D h2
      obtain ⟨b, hb, m, hm, b', hb', rfl⟩ := (cell g _).mpr (hΔ.symm hD)
      have h3 : (b : G) ∈ {g : G | ∃ b ∈ B, g = n * b * (n : G)⁻¹} := by rw [he]; exact hb
      obtain ⟨c, hc, rfl⟩ := h3
      have h4 : ((n⁻¹ * m : N) : G) ∈ B := (hker _).mp (by rw [map_mul, map_inv, hn, hm]; group)
      have e : (n * c * (n : G)⁻¹ * m * b' : G) = n * (c * (n⁻¹ * m : N) * b') := by
        push_cast; group
      rw [e, mul_smul]
      exact congrArg _ (fix (mul_mem (mul_mem hc h4) hb'))
    obtain ⟨C', C'', hne, h1, h2⟩ := ht C i
    exact hne ((only _ h1).trans (only _ h2).symm)
end c

/-- grp.buildings.bn-pairs.proof.
(a) Let `(B, N, S)` be a BN-pair in `G` with the Weyl group `W`. Then `(W, S)` is a Coxeter system,
and `G` is the disjoint union of the double cosets `BwB`. The set `G/B` with `δ(gB, hB) = w` for
`g⁻¹h ∈ BwB` is a thick building of type `(W, S)`, `G` preserves `δ`, and the sets `{gnB : n ∈ N}`
are apartments.
(b) The action is strongly transitive with respect to the set of these apartments.
(c) Let `G` act on a thick building of type `(W, S)` and preserve `δ`, and let the action be strongly
transitive with respect to a set `𝒜` of apartments. If `C ∈ A ∈ 𝒜`, the stabilisers of `C` and of
`A` form a BN-pair with the Weyl group `W` and the set `S`. -/
theorem bnPairs :
    (∀ (B N : Subgroup G) (q : N →* W) (s : I → W), IsBNPair B N q s →
      (∀ g, ∃! w, g ∈ Cell B N q w) ∧
      ∃ (M : CoxeterMatrix I) (cs : CoxeterSystem M W), (∀ i, cs.simple i = s i) ∧
        ∃ δ : G ⧸ B → G ⧸ B → W,
          (∀ (g h : G) w, δ g h = w ↔ g⁻¹ * h ∈ Cell B N q w) ∧
          IsBuilding cs δ ∧ Thick cs δ ∧ (∀ (g : G) C D, δ (g • C) (g • D) = δ C D) ∧
          (∀ g, IsApartment δ (apt B N g)) ∧
          StronglyTransitive G (Set.range (apt B N))) ∧
    ∀ (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (Δ : Type*) [MulAction G Δ] (δ : Δ → Δ → W)
      (𝒜 : Set (Set Δ)) (A : Set Δ) (C : Δ), Finite I → IsBuilding cs δ → Thick cs δ →
      (∀ (g : G) C D, δ (g • C) (g • D) = δ C D) → (∀ A ∈ 𝒜, IsApartment δ A) →
      StronglyTransitive G 𝒜 → A ∈ 𝒜 → C ∈ A →
      ∃ q : stabilizer G A →* W, IsBNPair (stabilizer G C) (stabilizer G A) q cs.simple := by
  refine ⟨fun B N q s P => ⟨fun g => ?_, ?_⟩, fun M cs Δ _ δ 𝒜 A C _ h1 h2 h3 h4 h5 h6 h7 =>
    converse h1 h2 h3 h4 h5 h6 h7⟩
  · obtain ⟨w, hw⟩ := P.cover g
    exact ⟨w, hw, fun u hu => P.disjoint hu hw⟩
  · obtain ⟨M, cs, hs⟩ := Exchange.coxeter P
    exact ⟨M, cs, hs, dist P, dist_eq P, building P hs, thick P hs, dist_smul P, apartment P,
      strongly P⟩

end Arche.Lessons.Buildings.BNPairs
