import Arche.Lessons.PGroups.PCentre
import Arche.Lessons.Presentations.Relations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Shears `g ↦ g z^{λ(g)}` of a finite `p`-group by a central element `z` with `z^p = 1`. The additive
group `ℤ/p` is written `Multiplicative (ZMod p)`, so that `λ = 1` is the zero homomorphism, the product
of two homomorphisms is their pointwise sum, and `λ(z) = 1` says that `λ(z)` is zero. -/

namespace Arche.Lessons.PGroups.CentralShears
open Subgroup
open Arche.Lessons.Presentations.Relations (Ψ V θ θ_mul θ_one Ψ_le burnside)
universe u
variable {G : Type u} [Group G] {p : ℕ} [hp : Fact p.Prime]

/-- The exponent in `{0, …, p - 1}` of a value of a homomorphism to `ℤ/p`. -/
abbrev expo (l : G →* Multiplicative (ZMod p)) (g : G) : ℕ := (l g).toAdd.val

/-- The shear `σ_λ(g) = g z^{λ(g)}`. -/
def shear (z : G) (l : G →* Multiplicative (ZMod p)) (g : G) : G := g * z ^ expo l g

lemma pow_expo_mul {z : G} (hz : z ^ p = 1) (a b : Multiplicative (ZMod p)) :
    z ^ (a * b).toAdd.val = z ^ a.toAdd.val * z ^ b.toAdd.val := by
  rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hz]

lemma shear_mul {z : G} (hc : z ∈ center G) (hz : z ^ p = 1) (l : G →* Multiplicative (ZMod p))
    (g h : G) : shear z l (g * h) = shear z l g * shear z l h := by
  have c : h * z ^ expo l g = z ^ expo l g * h := mem_center_iff.mp (pow_mem hc _) h
  simp only [shear, expo, map_mul, pow_expo_mul hz] at c ⊢
  rw [mul_assoc g (z ^ _), ← mul_assoc _ h, ← c]
  simp only [mul_assoc]

/-- A shear does not change `λ`. -/
lemma map_shear {z : G} {l m : G →* Multiplicative (ZMod p)} (hm : m z = 1) (g : G) :
    m (shear z l g) = m g := by
  rw [shear, map_mul, map_pow, hm, one_pow, mul_one]

lemma iterate_shear {z : G} {l : G →* Multiplicative (ZMod p)} (hl : l z = 1) (k : ℕ) (g : G) :
    (shear z l)^[k] g = g * z ^ (k * expo l g) := by
  have keep (k : ℕ) : l ((shear z l)^[k] g) = l g := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', map_shear hl, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shear, expo, keep, ih, mul_assoc, ← pow_add, Nat.succ_mul]

lemma iterate_prime {z : G} (hz : z ^ p = 1) {l : G →* Multiplicative (ZMod p)} (hl : l z = 1)
    (g : G) : (shear z l)^[p] g = g := by
  rw [iterate_shear hl, pow_mul, hz, one_pow, mul_one]

/-- The shear as an automorphism, with inverse `σ^{p-1}`. -/
def shearAut {z : G} (hc : z ∈ center G) (hz : z ^ p = 1) {l : G →* Multiplicative (ZMod p)}
    (hl : l z = 1) : MulAut G where
  toFun := shear z l
  invFun := (shear z l)^[p - 1]
  left_inv g := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_lt.le,
      iterate_prime hz hl]
  right_inv g := by
    rw [← Function.iterate_succ_apply' (shear z l), Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_lt.le,
      iterate_prime hz hl]
  map_mul' := shear_mul hc hz l

lemma shearAut_pow {z : G} (hc : z ∈ center G) (hz : z ^ p = 1) {l : G →* Multiplicative (ZMod p)}
    (hl : l z = 1) (k : ℕ) (g : G) : (shearAut hc hz hl ^ k) g = g * z ^ (k * expo l g) := by
  rw [← iterate_shear hl]
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']; rfl

/-- For `z ≠ 1` the shear determines `λ`. -/
lemma shear_injective {z : G} (hz : z ^ p = 1) (h1 : z ≠ 1) {l m : G →* Multiplicative (ZMod p)}
    (e : shear z l = shear z m) : l = m := by
  have ord : orderOf z = p := orderOf_eq_prime hz h1
  ext g
  have := pow_inj_mod.mp (mul_left_cancel (congrFun e g))
  rw [ord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
  exact congrArg Multiplicative.ofAdd (ZMod.val_injective p this)

lemma shear_one (z : G) : shear z (1 : G →* Multiplicative (ZMod p)) = id := by
  funext g; simp [shear, expo]

/-- The homomorphisms `λ : G → ℤ/p` with `λ(z) = 0`, under pointwise addition. -/
def killing (p : ℕ) (z : G) : Subgroup (G →* Multiplicative (ZMod p)) where
  carrier := {l | l z = 1}
  one_mem' := rfl
  mul_mem' {l m} hl hm := by
    change l z * m z = 1
    rw [show l z = 1 from hl, show m z = 1 from hm, one_mul]
  inv_mem' {l} hl := by
    change (l z)⁻¹ = 1
    rw [show l z = 1 from hl, inv_one]

/-- `λ ↦ σ_λ` is a homomorphism. -/
def shearHom {z : G} (hc : z ∈ center G) (hz : z ^ p = 1) : killing p z →* MulAut G :=
  MonoidHom.mk' (fun l => shearAut hc hz l.2) fun l m => by
    ext g
    change g * z ^ ((l.1 g * m.1 g).toAdd.val) = shear z l.1 (shear z m.1 g)
    rw [shear, expo, map_shear l.2, shear, pow_expo_mul hz, mul_assoc,
      ((Commute.refl z).pow_pow _ _).eq]

variable (G) in
/-- The kernel `K` of the action of `Aut(G)` on `G / Φ(G)`: the automorphisms `α` with
`α(x) ∈ x Φ(G)` for every `x`. -/
def K : Subgroup (MulAut G) where
  carrier := {α | ∀ x, x⁻¹ * α x ∈ frattini G}
  one_mem' x := by simp
  mul_mem' {α β} hα hβ x := by
    have := mul_mem (hβ x) (hα (β x))
    simpa [mul_assoc] using this
  inv_mem' {α} hα x := by
    have := inv_mem (hα (α⁻¹ x))
    simpa using this

/-- `K` is the set of automorphisms that act trivially on the cosets of `Φ(G)`. -/
lemma mem_K_iff (α : MulAut G) : α ∈ K G ↔ ∀ x : G, ((α x : G) : G ⧸ frattini G) = x := by
  refine forall_congr' fun x => ?_
  rw [eq_comm]
  exact QuotientGroup.eq.symm

/-- Every homomorphism to `ℤ/p` kills the Frattini subgroup. -/
lemma kills_frattini (l : G →* Multiplicative (ZMod p)) {z : G} (hz : z ∈ frattini G) : l z = 1 := by
  have card : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rcases (Nat.dvd_prime hp.out).mp (card ▸ l.range.card_subgroup_dvd_card) with h | h
  · have : l z ∈ l.range := ⟨z, rfl⟩
    rwa [card_eq_one.mp h, mem_bot] at this
  · rw [← index_ker] at h
    exact frattini_le_coatom (isCoatom_of_index_prime (h ▸ hp.out)) hz

/-- `Φ(G)` is the subgroup generated by the commutators and the `p`-th powers. -/
lemma frattini_eq [Finite G] (hG : IsPGroup p G) : frattini G = Ψ p G := by
  refine le_antisymm (fun g hg => ?_) (Ψ_le hG)
  refine (QuotientGroup.eq_one_iff g).mp ?_
  have : (θ g : V p G) = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).mp fun f => by
    let l : G →* Multiplicative (ZMod p) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd (f (θ g))) fun a b => by
        rw [θ_mul, map_add, ofAdd_add]
    exact congrArg Multiplicative.toAdd (kills_frattini l hg)
  exact this

lemma exists_generators [Finite G] :
    ∃ s : Fin (Group.rank G) → G, closure (Set.range s) = ⊤ := by
  obtain ⟨S, hS, h⟩ := Group.rank_spec G
  refine ⟨fun i => ((S.equivFinOfCardEq hS).symm i : G), ?_⟩
  rw [← h]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact Subtype.property _
  · exact fun hx => ⟨S.equivFinOfCardEq hS ⟨x, hx⟩, by simp⟩

/-- A least generating set of `G` gives a basis of `G / Φ(G)` over `𝔽_p`. -/
lemma exists_basis [Finite G] (hG : IsPGroup p G) {s : Fin (Group.rank G) → G}
    (hs : closure (Set.range s) = ⊤) :
    ∃ b : Module.Basis (Fin (Group.rank G)) (ZMod p) (V p G), ∀ i, b i = θ (s i) := by
  have span : ⊤ ≤ Submodule.span (ZMod p) (Set.range fun i => (θ (s i) : V p G)) := by
    have all (g : G) :
        (θ g : V p G) ∈ Submodule.span (ZMod p) (Set.range fun i => (θ (s i) : V p G)) := by
      have hg : g ∈ closure (Set.range s) := hs ▸ mem_top g
      induction hg using closure_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, rfl⟩
      | one => rw [θ_one]; exact zero_mem _
      | mul a b _ _ ha hb => rw [θ_mul]; exact add_mem ha hb
      | inv a _ ha => exact neg_mem ha
    intro x _
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.toMul
    exact (show θ g = x from hg) ▸ all g
  exact ⟨.mk (burnside s hG hs rfl) span, fun i => by simp⟩

/-- `|G / Φ(G)| = p ^ d`. -/
lemma index_frattini [Finite G] (hG : IsPGroup p G) : (frattini G).index = p ^ Group.rank G := by
  obtain ⟨s, hs⟩ := exists_generators (G := G)
  obtain ⟨b, _⟩ := exists_basis hG hs
  rw [frattini_eq hG]
  calc (Ψ p G).index = Nat.card (V p G) := rfl
    _ = Nat.card (Fin (Group.rank G) → ZMod p) := Nat.card_congr b.equivFun.toEquiv
    _ = _ := by simp

/-- There are `p ^ d` homomorphisms `G → ℤ/p`, one for each choice of the values on a basis. -/
lemma card_homs [Finite G] (hG : IsPGroup p G) :
    Nat.card (G →* Multiplicative (ZMod p)) = p ^ Group.rank G := by
  obtain ⟨s, hs⟩ := exists_generators (G := G)
  obtain ⟨b, hb⟩ := exists_basis hG hs
  have bij : Function.Bijective
      fun (l : G →* Multiplicative (ZMod p)) (i : Fin (Group.rank G)) => (l (s i)).toAdd := by
    constructor
    · intro l m e
      refine MonoidHom.eq_of_eqOn_dense hs ?_
      rintro _ ⟨i, rfl⟩
      exact congrArg Multiplicative.ofAdd (congrFun e i)
    · intro a
      let f : V p G →ₗ[ZMod p] ZMod p := b.constr (ZMod p) a
      refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (f (θ g))) fun a b => by
        rw [θ_mul, map_add, ofAdd_add], funext fun i => ?_⟩
      change f (θ (s i)) = a i
      rw [← hb, Module.Basis.constr_basis]
  rw [Nat.card_congr (Equiv.ofBijective _ bij)]
  simp

/-- An automorphism in `K` is determined by the elements `s⁻¹ α(s)` of `Φ(G)`, for `s` in a set of
`d` generators. -/
lemma card_K_le [Finite G] : Nat.card (K G) ≤ Nat.card (frattini G) ^ Group.rank G := by
  obtain ⟨s, hs⟩ := exists_generators (G := G)
  have inj : Function.Injective fun (α : K G) (i : Fin (Group.rank G)) =>
      (⟨(s i)⁻¹ * α.1 (s i), α.2 (s i)⟩ : frattini G) := by
    intro α β e
    apply Subtype.ext
    apply MulEquiv.toMonoidHom_injective
    refine MonoidHom.eq_of_eqOn_dense hs ?_
    rintro _ ⟨i, rfl⟩
    exact mul_left_cancel (congrArg Subtype.val (congrFun e i))
  refine (Nat.card_le_card_of_injective _ inj).trans_eq ?_
  simp [Nat.card_fun]

/-- grp.pgroups.central-shear-automorphisms.proof-powers-add-the-displacement: the four parts, with
`d = d(G)` the least number of generators, for a group of order `p ^ n`. -/
theorem powersAddTheDisplacement (G : Type u) [Group G] {p n : ℕ} [hp : Fact p.Prime]
    (hn : Nat.card G = p ^ n) [Finite G] :
    -- Part 1
    (∀ z ∈ center G, z ^ p = 1 → ∀ l : G →* Multiplicative (ZMod p), l z = 1 →
      ∃ α : MulAut G, (∀ g, α g = g * z ^ (l g).toAdd.val) ∧
        (∀ (k : ℕ) (g : G), (α ^ k) g = g * z ^ (k * (l g).toAdd.val)) ∧ α ^ p = 1 ∧
        (z = 1 ∨ l = 1 → α = 1) ∧ (¬ (z = 1 ∨ l = 1) → orderOf α = p)) ∧
    -- Part 2
    (∀ z ∈ center G, z ^ p = 1 → z ≠ 1 → ∃ S : killing p z →* MulAut G, Function.Injective S ∧
      ∀ (l : killing p z) (g : G), S l g = g * z ^ (l.1 g).toAdd.val) ∧
    -- Part 3
    ((∀ z ∈ center G, z ^ p = 1 → z ∈ frattini G → ∀ l : G →* Multiplicative (ZMod p), l z = 1 ∧
        ∃ α ∈ K G, ∀ g, α g = g * z ^ (l g).toAdd.val) ∧
      Nat.card (G →* Multiplicative (ZMod p)) = p ^ Group.rank G) ∧
    -- Part 4
    (frattini G ≠ ⊥ → (∃ z ∈ center G ⊓ frattini G, z ≠ 1 ∧ z ^ p = 1) ∧ Group.rank G ≤ n ∧
      p ^ Group.rank G ≤ Nat.card (K G) ∧
      Nat.card (K G) ≤ p ^ (Group.rank G * (n - Group.rank G))) ∧
    (K G = ⊥ ↔ frattini G = ⊥) ∧
    (frattini G = ⊥ ↔ (∀ a b : G, a * b = b * a) ∧ ∀ g : G, g ^ p = 1) := by
  have hG : IsPGroup p G := .of_card hn
  have inK {z : G} (hc : z ∈ center G) (hz : z ^ p = 1) (hf : z ∈ frattini G)
      (l : G →* Multiplicative (ZMod p)) : shearAut hc hz (kills_frattini l hf) ∈ K G := by
    intro x
    change x⁻¹ * (x * z ^ _) ∈ _
    rw [inv_mul_cancel_left]
    exact pow_mem hf _
  have part4 (hf : frattini G ≠ ⊥) : (∃ z ∈ center G ⊓ frattini G, z ≠ 1 ∧ z ^ p = 1) ∧
      p ^ Group.rank G ≤ Nat.card (K G) := by
    have d := (PCentre.normalClasses hn (frattini G) hf).1
    obtain ⟨⟨z, hz⟩, ho⟩ := exists_prime_orderOf_dvd_card' p d
    rw [Subgroup.orderOf_mk] at ho
    have z1 : z ≠ 1 := by
      rintro rfl
      exact hp.out.one_lt.ne (by simpa using ho)
    have zp : z ^ p = 1 := ho ▸ pow_orderOf_eq_one z
    refine ⟨⟨z, ⟨hz.2, hz.1⟩, z1, zp⟩, ?_⟩
    rw [← card_homs hG]
    refine Nat.card_le_card_of_injective
      (fun l => (⟨shearAut hz.2 zp (kills_frattini l hz.1), inK hz.2 zp hz.1 l⟩ : K G)) ?_
    intro l m e
    exact shear_injective zp z1 (congrArg (fun α : K G => (α.1 : G → G)) e)
  refine ⟨?_, ?_, ⟨?_, card_homs hG⟩, ?_, ?_, ?_⟩
  · intro z hc hz l hl
    have hpow : shearAut hc hz hl ^ p = 1 := by
      ext g
      rw [shearAut_pow, pow_mul, hz, one_pow, mul_one]; rfl
    refine ⟨shearAut hc hz hl, fun _ => rfl, shearAut_pow hc hz hl, hpow, ?_, ?_⟩
    · rintro (rfl | rfl)
      · ext g
        change g * 1 ^ _ = g
        rw [one_pow, mul_one]
      · ext g
        exact congrFun (shear_one z) g
    · intro h
      push Not at h
      refine orderOf_eq_prime hpow fun e => h.2 ?_
      refine shear_injective hz h.1 (.trans ?_ (shear_one z).symm)
      exact congrArg (fun α : MulAut G => (α : G → G)) e
  · intro z hc hz h1
    refine ⟨shearHom hc hz, fun l m e => Subtype.ext ?_, fun _ _ => rfl⟩
    exact shear_injective hz h1 (congrArg (fun α : MulAut G => (α : G → G)) e)
  · exact fun z hc hz hf l => ⟨kills_frattini l hf, _, inK hc hz hf l, fun _ => rfl⟩
  · intro hf
    have size := (frattini G).index_mul_card
    rw [index_frattini hG, hn] at size
    have le : Group.rank G ≤ n :=
      (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp ⟨_, size.symm⟩
    refine ⟨(part4 hf).1, le, (part4 hf).2, card_K_le.trans_eq ?_⟩
    have : Nat.card (frattini G) = p ^ (n - Group.rank G) := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (Group.rank G)) ?_
      rw [size, ← pow_add, Nat.add_sub_cancel' le]
    rw [this, ← pow_mul, mul_comm]
  · constructor
    · intro hK
      by_contra hf
      have low := (part4 hf).2
      rw [hK, card_bot] at low
      -- `d ≥ 1`, because `G` is not trivial
      have hd : Group.rank G ≠ 0 := by
        intro h0
        have := index_frattini hG
        rw [h0, pow_zero, index_eq_one] at this
        have triv : (⊥ : Subgroup G) = ⊤ := frattini_nongenerating (by rw [this, bot_sup_eq])
        exact hf (by rw [this, triv])
      exact absurd low (not_le.mpr (Nat.one_lt_pow hd hp.out.one_lt))
    · intro hf
      refine (eq_bot_iff_forall _).mpr fun α hα => MulEquiv.ext fun x => ?_
      have := hα x
      rw [hf, mem_bot, inv_mul_eq_one] at this
      exact this.symm
  · rw [frattini_eq hG]
    constructor
    · intro h
      have mem {g : G} (hg : g ∈ Ψ p G) : g = 1 := by rwa [h, mem_bot] at hg
      refine ⟨fun a b => ?_, fun g => mem (subset_normalClosure (Or.inr ⟨g, rfl⟩))⟩
      exact commutatorElement_eq_one_iff_mul_comm.mp
        (mem (subset_normalClosure (Or.inl ⟨a, b, rfl⟩)))
    · rintro ⟨ab, pw⟩
      refine (normalClosure_le_normal ?_).antisymm bot_le
      rintro _ (⟨a, b, rfl⟩ | ⟨g, rfl⟩)
      · exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (ab a b))
      · exact mem_bot.mpr (pw g)

end Arche.Lessons.PGroups.CentralShears
