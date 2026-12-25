import Mathlib
import Arche.Lessons.Linear.FiniteSubgroupsOfSO3

/-!
grp.linear.orbit-of-corners.proof

The three exceptional rows of the pole table at once. Two averages over an orbit of poles with
stabilisers of order m = 3, 4, 5 give the heights over one of its points, the heights give the
orbit up to a rotation, and the orbit gives the group.
-/

namespace Arche.Lessons.Linear.OrbitOfCorners

open Matrix MulAction PolesOfRotationGroup PoleCountingEquation
open RotationGroupsOfSolids (Rot memRot onto countOrbit)
open FiniteSubgroupsOfSO3 (dot ends pick atPole offAxis antipodes complete tools)

noncomputable section

set_option synthInstance.maxHeartbeats 200000

local notation "S" => specialOrthogonalGroup (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] RotationGroupsOfSolids.action PoleCountingEquation.poleAction
  PoleCountingEquation.finitePoles PoleCountingEquation.orbitEnum

/-- `G` belongs to the row (2, 3, m) of the pole table, with m = 3, 4 or 5. -/
def InRow (m : ℕ) (G : Subgroup S) [Finite G] : Prop :=
  (m = 3 ∨ m = 4 ∨ m = 5) ∧ sortedOrders G = [2, 3, m]

/-- `O` is the orbit under `G` of a pole whose stabiliser has order `m`. -/
def CornerOrbit (m : ℕ) (G : Subgroup S) (O : Set V) : Prop :=
  ∃ p ∈ poles G, Nat.card (stab G p) = m ∧ O = {x | ∃ g ∈ G, act g p = x}

theorem act_mul (g h : S) (x : V) : act (g * h) x = act g (act h x) :=
  (mulVec_mulVec _ _ _).symm

theorem inv_act (g : S) (x : V) : act g⁻¹ (act g x) = x := inv_smul_smul g x

theorem act_inv (g : S) (x : V) : act g (act g⁻¹ x) = x := smul_inv_smul g x

/-- The height of the nearest points over a point of the orbit. -/
def height (m : ℕ) : ℝ := if m = 3 then -1/3 else if m = 4 then 0 else 1 / √5

variable {m : ℕ} {G : Subgroup S} [Finite G] {O : Set V}

/-- grp.linear.pole-counting-equation. The order of `G` in each row. -/
theorem order (h : InRow m G) :
    (m = 3 ∧ Nat.card G = 12) ∨ (m = 4 ∧ Nat.card G = 24) ∨ (m = 5 ∧ Nat.card G = 60) := by
  obtain ⟨p, ⟨g, hg, ne, _⟩, _⟩ := pick G (n := m) (by simp [h.2])
  have two : 2 ≤ Nat.card G := by
    have : Nontrivial G := ⟨⟨⟨g, hg⟩, 1, fun e => ne (congrArg Subtype.val e)⟩⟩
    exact Finite.one_lt_card
  have t := (poleCountingEquation G two).2.2.2
  rw [h.2] at t
  rcases t with ⟨e, _⟩ | ⟨n, _, e, _⟩ | ⟨e, c, _⟩ | ⟨e, c, _⟩ | ⟨e, c, _⟩ <;> simp at e <;> simp [e, c]

/-- Every point of the orbit can take the place of the first one. -/
theorem rebase (h : CornerOrbit m G O) {p : V} (hp : p ∈ O) :
    p ⬝ᵥ p = 1 ∧ p ∈ poles G ∧ Nat.card (stab G p) = m ∧ orbit G p = O ∧
      O.ncard * m = Nat.card G := by
  obtain ⟨q, pole, card, eq⟩ := h
  have eq' : O = orbit G q := by
    rw [eq]
    ext x
    exact ⟨fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩, fun ⟨g, e⟩ => ⟨g.val, g.property, e⟩⟩
  have same : orbit G p = O := by rw [eq'] at hp ⊢; exact orbit_eq_iff.mpr hp
  have count := countOrbit G q
  have count' := countOrbit G p
  rw [Nat.card_coe_set_eq, ← eq', card] at count
  rw [Nat.card_coe_set_eq, same, ← count] at count'
  obtain ⟨g, rfl⟩ := eq' ▸ hp
  have pole' : g • q ∈ poles G := (polesOfRotationGroup G).2.2.1.1 g g.property q pole
  obtain ⟨_, _, _, unit, _⟩ := id pole'
  have pos : 0 < O.ncard := by
    have : 0 < Nat.card G := Nat.card_pos
    by_contra! z
    rw [Nat.le_zero.mp z, zero_mul] at count
    omega
  exact ⟨unit, pole', Nat.eq_of_mul_eq_mul_left pos count', same, count⟩

theorem finite (h : CornerOrbit m G O) : O.Finite := by
  obtain ⟨q, _, _, rfl⟩ := h
  refine (Set.finite_range (fun g : G => act g.val q)).subset ?_
  rintro x ⟨g, hg, e⟩
  exact ⟨⟨g, hg⟩, e⟩

theorem size (r : InRow m G) (h : CornerOrbit m G O) :
    (m = 3 ∧ O.ncard = 4) ∨ (m = 4 ∧ O.ncard = 6) ∨ (m = 5 ∧ O.ncard = 12) := by
  obtain ⟨p, pole, card, eq⟩ := id h
  have hp : p ∈ O := by rw [eq]; exact ⟨1, G.one_mem, one_mulVec p⟩
  have c := (rebase h hp).2.2.2.2
  rcases order r with ⟨rfl, n⟩ | ⟨rfl, n⟩ | ⟨rfl, n⟩ <;> rw [n] at c <;> simp <;> omega

/-- Step 1. `G` carries no line through 0 to itself. A unit vector on the line would be a pole
whose orbit has at most two points. -/
theorem noLine (r : InRow m G) {u : V} (hu : u ≠ 0)
    (line : ∀ g ∈ G, act g u = u ∨ act g u = -u) : False := by
  have pos : 0 < u ⬝ᵥ u := by simpa using dotProduct_self_star_pos_iff.mpr hu
  let v := (√(u ⬝ᵥ u))⁻¹ • u
  have hv : v ⬝ᵥ v = 1 := by
    unfold v
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  have two : (orbit G v).ncard ≤ 2 := by
    refine (Set.ncard_le_ncard (t := {v, -v}) ?_).trans (Set.ncard_pair (antipodes hv)).le
    rintro _ ⟨g, rfl⟩
    have e : g • v = (√(u ⬝ᵥ u))⁻¹ • act g.val u := mulVec_smul _ _ _
    change g • v = v ∨ g • v = -v
    rw [e]
    rcases line g g.property with a | a <;> rw [a]
    · exact Or.inl rfl
    · exact Or.inr (smul_neg _ _)
  have count := countOrbit G v
  rw [Nat.card_coe_set_eq] at count
  have big : Nat.card G ≤ 2 * Nat.card (stab G v) := count ▸ Nat.mul_le_mul_right _ two
  have ord := order r
  have pole : v ∈ poles G := ((polesOfRotationGroup G).2.2.2.1 v hv).2.2.1.mpr (by omega)
  have mem : Nat.card (stab G v) ∈ sortedOrders G := by
    rw [atPole G (by omega) ⟨v, pole⟩, sortedOrders, Multiset.mem_sort, Multiset.mem_map]
    exact ⟨_, by simp, rfl⟩
  rw [r.2] at mem
  simp at mem
  omega

/-- Step 2. A symmetric matrix that commutes with `G` is a multiple of the identity. Of three
eigenvalues that are not all equal one differs from both others, and `G` carries its line to
itself. -/
theorem scalar (r : InRow m G) (B : M) (sym : Bᵀ = B)
    (comm : ∀ g ∈ G, ∀ x, B *ᵥ act g x = act g (B *ᵥ x)) : ∃ c : ℝ, B = c • (1 : M) := by
  have herm : B.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let v (i : Fin 3) : V := herm.eigenvectorBasis i
  let c := herm.eigenvalues
  have eig (i : Fin 3) : B *ᵥ v i = c i • v i := herm.mulVec_eigenvectorBasis i
  have orth (i j : Fin 3) : v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have e := (orthonormal_iff_ite.mp herm.eigenvectorBasis.orthonormal) j i
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, eq_comm] using e
  have expand (x : V) : x = ∑ i, (v i ⬝ᵥ x) • v i := by
    have e := herm.eigenvectorBasis.sum_repr (WithLp.toLp 2 x)
    have e' := congrArg (WithLp.ofLp) e
    simpa [v, OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using e'.symm
  have selfadj (x y : V) : x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sym]
  -- an eigenvalue different from the others gives an invariant line
  have single (i : Fin 3) (ne : ∀ j, j ≠ i → c j ≠ c i) : False := by
    have nz : v i ≠ 0 := by
      intro z
      have e := orth i i
      rw [z] at e
      simp at e
    refine noLine r nz fun g hg => ?_
    have perp (j : Fin 3) (hj : j ≠ i) : v j ⬝ᵥ act g (v i) = 0 := by
      have e := selfadj (v j) (act g (v i))
      rw [comm g hg, eig, eig, show act g (c i • v i) = c i • act g (v i) from mulVec_smul _ _ _,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at e
      exact (mul_eq_zero.mp (show (c j - c i) * (v j ⬝ᵥ act g (v i)) = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr (ne j hj))
    have on : act g (v i) = (v i ⬝ᵥ act g (v i)) • v i := by
      conv_lhs => rw [expand (act g (v i))]
      exact Finset.sum_eq_single i (fun j _ hj => by rw [perp j hj, zero_smul]) (by simp)
    have len := dot g (v i) (v i)
    rw [on, smul_dotProduct, dotProduct_smul, orth, ite_eq_left rfl, smul_eq_mul, smul_eq_mul,
      mul_one] at len
    rw [on]
    rcases mul_self_eq_one_iff.mp len with e | e <;> rw [e] <;> simp
  have all : c 1 = c 0 ∧ c 2 = c 0 := by
    by_contra no
    by_cases a : c 1 = c 0
    · refine single 2 fun j hj h => ?_
      fin_cases j
      · exact no ⟨a, h.symm⟩
      · exact no ⟨a, h.symm.trans a⟩
      · exact hj rfl
    by_cases b : c 2 = c 0
    · refine single 1 fun j hj h => ?_
      fin_cases j
      · exact a h.symm
      · exact hj rfl
      · exact a (h.symm.trans b)
    · refine single 0 fun j hj h => ?_
      fin_cases j
      · exact hj rfl
      · exact a h
      · exact b h
  have const (i : Fin 3) : c i = c 0 := by fin_cases i <;> simp [all]
  refine ⟨c 0, mulVec_injective (funext fun x => ?_)⟩
  rw [smul_mulVec, one_mulVec]
  conv_lhs => rw [expand x]
  conv_rhs => rw [expand x]
  rw [mulVec_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, eig, const, smul_comm]

omit [Finite G] in
/-- A sum over an invariant finite set does not change when `G` moves the summand. -/
theorem shift {A : Type} [AddCommMonoid A] {F : Finset V} (inv : ∀ g ∈ G, ∀ x ∈ F, act g x ∈ F)
    {g : S} (hg : g ∈ G) (f : V → A) : ∑ x ∈ F, f (act g x) = ∑ x ∈ F, f x :=
  Finset.sum_nbij' (act g) (act g⁻¹) (inv g hg) (inv _ (G.inv_mem hg))
    (fun x _ => inv_smul_smul g x) (fun x _ => smul_inv_smul g x) (fun _ _ => rfl)

/-- Step 2, part (a). The two averages. -/
theorem averages (r : InRow m G) {F : Finset V} (unit : ∀ x ∈ F, x ⬝ᵥ x = 1)
    (inv : ∀ g ∈ G, ∀ x ∈ F, act g x ∈ F) :
    ∑ x ∈ F, x = 0 ∧ ∀ y : V, ∑ x ∈ F, (x ⬝ᵥ y) ^ 2 = F.card / 3 * (y ⬝ᵥ y) := by
  constructor
  · by_contra ne
    refine noLine r ne fun g hg => Or.inl ?_
    exact (mulVec_sum _ _ _).trans (shift inv hg id)
  let B := ∑ x ∈ F, vecMulVec x x
  have action (y : V) : B *ᵥ y = ∑ x ∈ F, (x ⬝ᵥ y) • x := by
    rw [sum_mulVec]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [vecMulVec_mulVec]
    exact op_smul_eq_smul _ _
  obtain ⟨c, hc⟩ := scalar r B
    (by simp only [B, transpose_sum, transpose_vecMulVec])
    (fun g hg y => by
      rw [action, action, ← shift inv hg]
      refine Eq.trans ?_ (mulVec_sum _ _ _).symm
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dot]
      exact (mulVec_smul _ _ _).symm)
  have tr : B.trace = F.card := by
    rw [trace_sum, Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      fun x hx => (trace_vecMulVec x x).trans (unit x hx)]
    simp
  rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at tr
  intro y
  have e := congrArg (y ⬝ᵥ ·) (action y)
  simp only [hc, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sum] at e
  rw [← tr]
  push_cast
  rw [mul_div_cancel_right₀ _ (by norm_num : (3 : ℝ) ≠ 0), e]
  exact Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm y x, sq]

/-- Step 3. The stabiliser of `p` cuts the points off the axis into orbits of `m` points, and
all points of one orbit have the same height. `T` has one point in each orbit. -/
theorem cut {p : V} (hp : p ⬝ᵥ p = 1) (Z : Finset V) (off : ↑Z ⊆ orbit G p \ {p, -p})
    (inv : ∀ c ∈ stab G p, ∀ x ∈ Z, act c x ∈ Z) :
    ∃ T : Finset V, T ⊆ Z ∧ Z.card = T.card * Nat.card (stab G p) ∧
      (∀ x ∈ Z, ∃ t ∈ T, x ∈ orbit (stab G p) t) ∧
      ∀ f : ℝ → ℝ, ∑ x ∈ Z, f (x ⬝ᵥ p) = Nat.card (stab G p) * ∑ t ∈ T, f (t ⬝ᵥ p) := by
  classical
  induction Z using Finset.strongInduction with
  | H Z ih =>
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp⟩
    obtain ⟨_, num, high⟩ := offAxis G hp (off hx)
    let D := Z.filter (· ∈ orbit (stab G p) x)
    let W := Z.filter (· ∉ orbit (stab G p) x)
    have hD : (D : Set V) = orbit (stab G p) x := by
      ext y
      simp only [D, Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      rintro ⟨c, rfl⟩
      exact inv c.val c.property x hx
    have cD : D.card = Nat.card (stab G p) := by rw [← num, ← hD, Set.ncard_coe_finset]
    have xx : x ∈ orbit (stab G p) x := mem_orbit_self x
    have sub : W ⊂ Z := Finset.filter_ssubset.mpr ⟨x, hx, not_not.mpr xx⟩
    obtain ⟨T, le, card, cover, sum⟩ := ih W sub
      ((Finset.coe_subset.mpr sub.1).trans off) (by
        intro c hc y hy
        obtain ⟨hz, out⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨inv c hc y hz, fun h => out ?_⟩
        exact orbit_eq_iff.mp ((orbit_smul (⟨c, hc⟩ : stab G p) y).symm.trans (orbit_eq_iff.mpr h)))
    have new : x ∉ T := fun h => (Finset.mem_filter.mp (le h)).2 xx
    refine ⟨insert x T, Finset.insert_subset hx (le.trans sub.1), ?_, ?_, fun f => ?_⟩
    · rw [Finset.card_insert_of_notMem new, add_mul, ← card, one_mul, ← cD, add_comm]
      exact (Finset.card_filter_add_card_filter_not _).symm
    · intro y hy
      by_cases h : y ∈ orbit (stab G p) x
      · exact ⟨x, Finset.mem_insert_self _ _, h⟩
      · obtain ⟨t, ht, h⟩ := cover y (Finset.mem_filter.mpr ⟨hy, h⟩)
        exact ⟨t, Finset.mem_insert_of_mem ht, h⟩
    · rw [Finset.sum_insert new, mul_add, ← sum, ← Finset.sum_filter_add_sum_filter_not Z
        (· ∈ orbit (stab G p) x)]
      congr 1
      change ∑ y ∈ D, _ = _
      rw [Finset.sum_congr rfl (g := fun _ => f (x ⬝ᵥ p)) fun y hy => by
        rw [high y (by rw [← hD]; exact hy)], Finset.sum_const, cD, nsmul_eq_mul]

/-- What Step 3 finds from a point `p`: whether the opposite point belongs to the orbit, one orbit
`Cq` of the stabiliser at the height `height m`, and for m = 5 the other points at the opposite
height. -/
def Over (m : ℕ) (G : Subgroup S) (O : Set V) (p q : V) : Prop :=
  q ∈ O ∧ q ⬝ᵥ p = height m ∧ (-p ∈ O ↔ m ≠ 3) ∧
    ∀ x ∈ O, x = p ∨ x = -p ∨ x ∈ orbit (stab G p) q ∨ (m = 5 ∧ x ⬝ᵥ p = -height m)

/-- Step 3. The heights. -/
theorem heights (r : InRow m G) (h : CornerOrbit m G O) {p : V} (hp : p ∈ O) :
    ∃ q, Over m G O p q := by
  classical
  obtain ⟨unit, pole, card, same, _⟩ := rebase h hp
  have fin := finite h
  let F := fin.toFinset
  have mem (x : V) : x ∈ F ↔ x ∈ O := fin.mem_toFinset
  have cF : F.card = O.ncard := (Set.ncard_eq_toFinset_card _ fin).symm
  have inv : ∀ g ∈ G, ∀ x ∈ F, act g x ∈ F := by
    intro g hg x hx
    rw [mem, ← same] at hx ⊢
    exact mem_orbit_of_mem_orbit (⟨g, hg⟩ : G) hx
  obtain ⟨one, two⟩ := averages r (fun x hx => (rebase h ((mem x).mp hx)).1) inv
  have one' : ∑ x ∈ F, x ⬝ᵥ p = 0 := by rw [← sum_dotProduct, one, zero_dotProduct]
  have two' := two p
  rw [unit, mul_one] at two'
  let Z := (F.erase p).erase (-p)
  have hZ (x : V) : x ∈ Z ↔ x ∈ O ∧ x ≠ p ∧ x ≠ -p := by simp [Z, mem]; tauto
  have np : -p ≠ p := (antipodes unit).symm
  have pF : p ∈ F := (mem p).mpr hp
  obtain ⟨T, le, num, cover, sum⟩ := cut (G := G) unit Z
    (by
      intro x hx
      obtain ⟨a, b, c⟩ := (hZ x).mp hx
      exact ⟨same ▸ a, by simp [b, c]⟩)
    (by
      intro c hc x hx
      obtain ⟨a, b, d⟩ := (hZ x).mp hx
      have inj : Function.Injective (act c) := MulAction.injective c
      refine (hZ _).mpr ⟨(mem _).mp (inv c hc.1 x ((mem x).mpr a)), fun e => b ?_, fun e => d ?_⟩
      · exact inj (e.trans hc.2.symm)
      · refine inj (e.trans ?_)
        exact ((mulVec_neg _ _).trans (congrArg Neg.neg hc.2)).symm)
  rw [card] at num sum
  have s1 := sum id
  have s2 := sum (· ^ 2)
  simp only [id] at s1
  have e1 := Finset.add_sum_erase F (fun x => x ⬝ᵥ p) pF
  have e2 := Finset.add_sum_erase F (fun x => (x ⬝ᵥ p) ^ 2) pF
  simp only [unit, one', two'] at e1 e2
  have cE := Finset.card_erase_of_mem pF
  have inO {t : V} (ht : t ∈ T) : t ∈ O := ((hZ t).mp (le ht)).1
  have sz := size r h
  rw [← cF] at sz
  by_cases neg : -p ∈ O
  · have nE : -p ∈ F.erase p := Finset.mem_erase.mpr ⟨np, (mem _).mpr neg⟩
    have cZ : Z.card = (F.erase p).card - 1 := Finset.card_erase_of_mem nE
    rw [← Finset.add_sum_erase _ _ nE] at e1 e2
    simp only [neg_dotProduct, unit] at e1 e2
    change 1 + (-1 + ∑ x ∈ Z, x ⬝ᵥ p) = 0 at e1
    change 1 ^ 2 + ((-1) ^ 2 + ∑ x ∈ Z, (x ⬝ᵥ p) ^ 2) = _ at e2
    rw [s1] at e1
    rw [s2] at e2
    rcases sz with ⟨rfl, n⟩ | ⟨rfl, n⟩ | ⟨rfl, n⟩
    · omega
    · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
      rw [Finset.sum_singleton] at e1
      push_cast at e1
      refine ⟨t, inO (by simp), by simp only [height]; norm_num; linarith, by simp [neg], ?_⟩
      intro x hx
      by_cases a : x = p
      · exact Or.inl a
      by_cases b : x = -p
      · exact Or.inr (Or.inl b)
      obtain ⟨t', ht', on⟩ := cover x ((hZ x).mpr ⟨hx, a, b⟩)
      rw [Finset.mem_singleton.mp ht'] at on
      exact Or.inr (Or.inr (Or.inl on))
    · obtain ⟨s, t, _, rfl⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
      rw [Finset.sum_pair ‹_›] at e1 e2
      rw [n] at e2
      push_cast at e1 e2
      have opp : t ⬝ᵥ p = -(s ⬝ᵥ p) := by linarith
      have hh : height 5 = 1 / √5 := by simp [height]
      have sq5 : (1 / √5) ^ 2 = (1 / 5 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
      have val : s ⬝ᵥ p = 1 / √5 ∨ s ⬝ᵥ p = -(1 / √5) := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        rw [opp] at e2
        rw [sq5]
        linarith
      have main (a b : V) (ha : a ∈ O) (hb : b ∈ O) (ea : a ⬝ᵥ p = 1 / √5)
          (eb : b ⬝ᵥ p = -(1 / √5)) (all : ∀ x ∈ Z, x ∈ orbit (stab G p) a ∨
            x ∈ orbit (stab G p) b) : ∃ q, Over 5 G O p q := by
        refine ⟨a, ha, ea.trans hh.symm, by simp [neg], fun x hx => ?_⟩
        by_cases c : x = p
        · exact Or.inl c
        by_cases d : x = -p
        · exact Or.inr (Or.inl d)
        rcases all x ((hZ x).mpr ⟨hx, c, d⟩) with on | ⟨g, rfl⟩
        · exact Or.inr (Or.inr (Or.inl on))
        · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
          rw [hh, ← eb]
          exact (congrArg (act g.val b ⬝ᵥ ·) g.property.2.symm).trans (dot _ _ _)
      have cover' (x : V) (hx : x ∈ Z) :
          x ∈ orbit (stab G p) s ∨ x ∈ orbit (stab G p) t := by
        obtain ⟨u, hu, on⟩ := cover x hx
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Or.inl on
        · exact Or.inr (Finset.mem_singleton.mp hu ▸ on)
      rcases val with v | v
      · exact main s t (inO (by simp)) (inO (by simp)) v (by rw [opp, v]) cover'
      · exact main t s (inO (by simp)) (inO (by simp)) (by rw [opp, v, neg_neg]) v
          fun x hx => (cover' x hx).symm
  · have cZ : Z = F.erase p := Finset.erase_eq_of_notMem
      fun hx => neg ((mem _).mp (Finset.mem_of_mem_erase hx))
    rw [← cZ, s1] at e1
    rcases sz with ⟨rfl, n⟩ | ⟨rfl, n⟩ | ⟨rfl, n⟩ <;> rw [← cZ] at cE
    · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
      rw [Finset.sum_singleton] at e1
      push_cast at e1
      refine ⟨t, inO (by simp), by simp only [height]; norm_num; linarith, by simp [neg], ?_⟩
      intro x hx
      by_cases a : x = p
      · exact Or.inl a
      obtain ⟨t', ht', on⟩ := cover x ((hZ x).mpr ⟨hx, a, fun b => neg (b ▸ hx)⟩)
      rw [Finset.mem_singleton.mp ht'] at on
      exact Or.inr (Or.inr (Or.inl on))
    · omega
    · omega

theorem height_lt (hm : m = 3 ∨ m = 4 ∨ m = 5) : height m ^ 2 < 1 := by
  rcases hm with rfl | rfl | rfl
  · norm_num [height]
  · norm_num [height]
  · have : height 5 = 1 / √5 := by simp [height]
    rw [this, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Step 3. The points of the orbit at the height of `q` are the `m` points of `Cq`. -/
theorem ring (r : InRow m G) (h : CornerOrbit m G O) {p q : V} (hp : p ∈ O)
    (hq : Over m G O p q) :
    {x ∈ O | x ⬝ᵥ p = height m} = orbit (stab G p) q ∧ (orbit (stab G p) q).ncard = m := by
  obtain ⟨unit, _, card, same, _⟩ := rebase h hp
  have lt := height_lt r.1
  have off (x : V) (e : (x ⬝ᵥ p) ^ 2 < 1) : x ≠ p ∧ x ≠ -p := by
    constructor <;> rintro rfl
    · rw [unit] at e; norm_num at e
    · rw [neg_dotProduct, unit] at e; norm_num at e
  have oq := off q (hq.2.1 ▸ lt)
  obtain ⟨le, num, high⟩ := offAxis G unit (x := q)
    ⟨same ▸ hq.1, by simp [oq.1, oq.2]⟩
  refine ⟨Set.Subset.antisymm ?_ fun x hx => ⟨same ▸ (le hx).1, (high x hx).trans hq.2.1⟩,
    num.trans card⟩
  rintro x ⟨hx, e⟩
  have ox := off x (e ▸ lt)
  rcases hq.2.2.2 x hx with a | a | a | ⟨rfl, a⟩
  · exact (ox.1 a).elim
  · exact (ox.2 a).elim
  · exact a
  · have : 0 < height 5 := by simp [height]
    linarith

/-- By part (b), used at each point, the orbit contains the opposite points for m = 4 and 5. -/
theorem opposite (r : InRow m G) (h : CornerOrbit m G O) (ne : m ≠ 3) {x : V} (hx : x ∈ O) :
    -x ∈ O :=
  let ⟨_, hq⟩ := heights r h hx
  hq.2.2.1.mpr ne

/-- Step 4. `p` and `q` determine the orbit. -/
theorem shape (r : InRow m G) (h : CornerOrbit m G O) {p q : V} (hp : p ∈ O)
    (hq : Over m G O p q) (x : V) :
    x ∈ O ↔ x = p ∨ (m ≠ 3 ∧ x = -p) ∨ x ∈ orbit (stab G p) q ∨
      (m = 5 ∧ -x ∈ orbit (stab G p) q) := by
  have eq := (ring r h hp hq).1
  constructor
  · intro hx
    rcases hq.2.2.2 x hx with a | a | a | ⟨five, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨hq.2.2.1.mp (a ▸ hx), a⟩)
    · exact Or.inr (Or.inr (Or.inl a))
    · refine Or.inr (Or.inr (Or.inr ⟨five, ?_⟩))
      rw [← eq]
      exact ⟨opposite r h (by omega) hx, by rw [neg_dotProduct, a, neg_neg]⟩
  · rintro (rfl | ⟨ne, rfl⟩ | a | ⟨five, a⟩)
    · exact hp
    · exact hq.2.2.1.mpr ne
    · rw [← eq] at a; exact a.1
    · rw [← eq] at a
      simpa using opposite r h (by omega) a.1

/-- A positive frame with first vector `p` in which `q` has the coordinates d, √(1 - d²), 0. -/
theorem place {p q : V} {d : ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (pq : q ⬝ᵥ p = d)
    (lt : d ^ 2 < 1) : ∃ P : S, P.val.col 0 = p ∧ act P ![d, √(1 - d ^ 2), 0] = q := by
  let s := √(1 - d ^ 2)
  have hs : s ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by linarith)
  have ps : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  let v := s⁻¹ • (q - d • p)
  have hv : v ⬝ᵥ v = 1 := by
    have e : (q - d • p) ⬝ᵥ (q - d • p) = s ^ 2 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm p q, hp, hq, pq, hs]
      ring_nf
    rw [smul_dotProduct, dotProduct_smul, e, smul_eq_mul, smul_eq_mul]
    field_simp
  have perp : p ⬝ᵥ v = 0 := by
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, hp, dotProduct_comm, pq]
    simp
  obtain ⟨P, a, b⟩ := complete hp hv perp
  refine ⟨P, a, ?_⟩
  have e : act P ![d, s, 0] = d • p + s • v := by
    rw [← a, ← b]
    funext i
    simp [act, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.col, mul_comm]
  change act P ![d, s, 0] = q
  rw [e, smul_inv_smul₀ ps, add_sub_cancel]

/-- Step 4. A rotation that carries `p` to `p'` and `q` to `q'`. -/
theorem carry {p q p' q' : V} {d : ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hp' : p' ⬝ᵥ p' = 1)
    (hq' : q' ⬝ᵥ q' = 1) (pq : q ⬝ᵥ p = d) (pq' : q' ⬝ᵥ p' = d) (lt : d ^ 2 < 1) :
    ∃ A : S, act A p = p' ∧ act A q = q' := by
  obtain ⟨P, a, b⟩ := place hp hq pq lt
  obtain ⟨Q, c, d⟩ := place hp' hq' pq' lt
  have e (R : S) : act R (Pi.single 0 1) = R.val.col 0 := mulVec_single_one _ _
  refine ⟨Q * P⁻¹, ?_, ?_⟩
  · rw [← a, ← e P, act_mul, inv_act, e, c]
  · rw [← b, act_mul, inv_act, d]

/-- Step 4. A rotation that carries `p` to `p'` carries the rotations about `p` in `G` to those
about `p'` in `G'`, when there are equally many. -/
theorem ringMove {G' : Subgroup S} [Finite G'] {p p' : V} {A : S} (hp : p ⬝ᵥ p = 1)
    (hp' : p' ⬝ᵥ p' = 1) (hA : act A p = p')
    (card : Nat.card (stab G' p') = Nat.card (stab G p)) (q : V) :
    act A '' orbit (stab G p) q = orbit (stab G' p') (act A q) := by
  obtain ⟨P, hP, col⟩ := EulerRotation.frame p hp
  have e := (tools G p hp).1 ⟨P, hP⟩ col
  have e' := (tools G' p' hp').1 (A * ⟨P, hP⟩) (by
    rw [← hA, ← col]
    exact col_mul_eq_mulVec_col)
  rw [card, map_mul] at e'
  have conj : stab G' p' = (stab G p).map (MulAut.conj A).toMonoidHom := by
    rw [e, e', Subgroup.map_map]
    rfl
  have mov (g : S) : act (A * g * A⁻¹) (act A q) = act A (act g q) := by
    rw [act_mul, inv_act, act_mul]
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨⟨A * g.val * A⁻¹, by rw [conj]; exact ⟨g.val, g.property, rfl⟩⟩, mov g.val⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [conj] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, (mov a).symm⟩

/-- Step 4, part (c). -/
theorem oneOrbit {G' : Subgroup S} [Finite G'] {O' : Set V} (r : InRow m G)
    (h : CornerOrbit m G O) (r' : InRow m G') (h' : CornerOrbit m G' O') :
    ∃ A : S, act A '' O = O' := by
  have point {K : Subgroup S} {X : Set V} (k : CornerOrbit m K X) : ∃ p, p ∈ X := by
    obtain ⟨p, _, _, rfl⟩ := k
    exact ⟨p, 1, K.one_mem, one_mulVec p⟩
  obtain ⟨p, hp⟩ := point h
  obtain ⟨p', hp'⟩ := point h'
  obtain ⟨q, hq⟩ := heights r h hp
  obtain ⟨q', hq'⟩ := heights r' h' hp'
  obtain ⟨u, _, c, _⟩ := rebase h hp
  obtain ⟨u', _, c', _⟩ := rebase h' hp'
  obtain ⟨A, a, b⟩ := carry u (rebase h hq.1).1 u' (rebase h' hq'.1).1 hq.2.1 hq'.2.1
    (height_lt r.1)
  have move := ringMove u u' a (c'.trans c.symm) q
  rw [b] at move
  have inj : Function.Injective (act A) := MulAction.injective A
  have neg (x : V) : act A (-x) = -act A x := mulVec_neg _ _
  refine ⟨A, Set.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, act A x = y := ⟨A⁻¹ • y, smul_inv_smul A y⟩
  rw [inj.mem_set_image, shape r h hp hq, shape r' h' hp' hq', ← move, ← a, ← neg, ← neg,
    inj.mem_set_image, inj.mem_set_image, inj.eq_iff, inj.eq_iff]

/-- Step 5. A rotation that fixes `p` and `q` is the identity. -/
theorem rigid {p q : V} {d : ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (pq : q ⬝ᵥ p = d)
    (lt : d ^ 2 < 1) {g : S} (gp : act g p = p) (gq : act g q = q) : g = 1 := by
  by_contra ne
  obtain ⟨_, _, _, _, _, _, line, _⟩ := EulerRotation.rotation g.val g.property p hp gp
  rcases (line fun e => ne (Subtype.ext e)).2.2 q hq gq with rfl | rfl
  · rw [hp] at pq; subst d; norm_num at lt
  · rw [neg_dotProduct, hp] at pq; subst d; norm_num at lt

/-- Step 5, part (d). At most `m` rotations of the orbit fix `p`, so there are at most
|O| · m = |G| of them. -/
theorem wholeGroup (r : InRow m G) (h : CornerOrbit m G O) : G = Rot O := by
  obtain ⟨p, pole, _, eq⟩ := id h
  have hp : p ∈ O := by rw [eq]; exact ⟨1, G.one_mem, one_mulVec p⟩
  obtain ⟨unit, _, _, same, total⟩ := rebase h hp
  obtain ⟨q, hq⟩ := heights r h hp
  obtain ⟨level, num⟩ := ring r h hp hq
  let R := Rot O
  have keeps {g : S} (hg : g ∈ R) {x : V} (hx : x ∈ O) : act g x ∈ O :=
    ((memRot g O).mp hg).le ⟨x, hx, rfl⟩
  let H := {x ∈ O | x ⬝ᵥ p = height m}
  have fH : Finite H := ((finite h).subset (Set.sep_subset _ _)).to_subtype
  let f (g : stab R p) : H := ⟨act g.val q, keeps g.property.1 hq.1,
    ((congrArg (act g.val q ⬝ᵥ ·) g.property.2.symm).trans (dot _ _ _)).trans hq.2.1⟩
  have inj : Function.Injective f := by
    intro a b e
    have e' : act a.val q = act b.val q := congrArg Subtype.val e
    have one : b.val⁻¹ * a.val = 1 := by
      refine rigid unit (rebase h hq.1).1 hq.2.1 (height_lt r.1) ?_ ?_
      · rw [act_mul, a.property.2]
        exact ((stab R p).inv_mem b.property).2
      · rw [act_mul, e', inv_act]
    exact Subtype.ext (inv_mul_eq_one.mp one).symm
  have few : Nat.card (stab R p) ≤ m := by
    refine (Nat.card_le_card_of_injective f inj).trans ?_
    rw [Nat.card_coe_set_eq, show H = _ from level, num]
  have : Finite (stab R p) := Finite.of_injective f inj
  have sub : orbit R p ⊆ O := by
    rintro _ ⟨g, rfl⟩
    exact keeps g.property hp
  have few' : Nat.card (orbit R p) ≤ O.ncard := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard sub (finite h)
  have count := countOrbit R p
  have : Finite (orbit R p) := ((finite h).subset sub).to_subtype
  have : Nonempty (orbit R p) := ⟨⟨p, mem_orbit_self p⟩⟩
  have : Finite R := Nat.finite_of_card_ne_zero (by
    rw [← count]
    exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne')
  refine Subgroup.eq_of_le_of_card_ge (fun g hg => ?_) ?_
  · refine onto (finite h) g fun x hx => ?_
    rw [← same] at hx ⊢
    exact mem_orbit_of_mem_orbit (⟨g, hg⟩ : G) hx
  · change Nat.card R ≤ _
    rw [← count, ← total]
    exact Nat.mul_le_mul few' few

/-- The end of Step 5. The group is conjugated by the rotation that carries the orbit. -/
theorem conjugate {G' : Subgroup S} [Finite G'] {O' : Set V} (r : InRow m G)
    (h : CornerOrbit m G O) (r' : InRow m G') (h' : CornerOrbit m G' O') {A : S}
    (hA : act A '' O = O') : G' = G.map (MulAut.conj A).toMonoidHom := by
  ext g
  have inj : Function.Injective (act A) := MulAction.injective A
  have mov (x : V) : act g (act A x) = act A (act (A⁻¹ * g * A) x) := by
    rw [act_mul, act_mul, act_inv]
  have key : g ∈ G' ↔ A⁻¹ * g * A ∈ G := by
    rw [wholeGroup r h, wholeGroup r' h', memRot, memRot, ← hA]
    change act g '' (act A '' O) = _ ↔ act (A⁻¹ * g * A) '' O = O
    rw [show act g '' (act A '' O) = act A '' (act (A⁻¹ * g * A) '' O) by
      simp only [Set.image_image, mov], inj.image_injective.eq_iff]
  rw [key]
  constructor
  · intro hg
    refine ⟨_, hg, ?_⟩
    change A * (A⁻¹ * g * A) * A⁻¹ = g
    group
  · rintro ⟨a, ha, rfl⟩
    change A⁻¹ * (A * a * A⁻¹) * A ∈ G
    rwa [show A⁻¹ * (A * a * A⁻¹) * A = a by group]

/-- Part (b) at a point `p` of the orbit, in the three rows. -/
def Heights (m : ℕ) (O : Set V) (p : V) : Prop :=
  (m = 3 → (O \ {p}).ncard = 3 ∧ ∀ x ∈ O \ {p}, x ⬝ᵥ p = -1/3) ∧
  (m = 4 → -p ∈ O ∧ (O \ {p, -p}).ncard = 4 ∧ ∀ x ∈ O \ {p, -p}, x ⬝ᵥ p = 0) ∧
  (m = 5 → -p ∈ O ∧ {x ∈ O | x ⬝ᵥ p = 1 / √5}.ncard = 5 ∧
    {x ∈ O | x ⬝ᵥ p = -(1 / √5)}.ncard = 5 ∧
    ∀ x ∈ O \ {p, -p}, x ⬝ᵥ p = 1 / √5 ∨ x ⬝ᵥ p = -(1 / √5))

theorem partB (r : InRow m G) (h : CornerOrbit m G O) {p : V} (hp : p ∈ O) : Heights m O p := by
  obtain ⟨q, hq⟩ := heights r h hp
  obtain ⟨level, num⟩ := ring r h hp hq
  have on {x : V} (hx : x ∈ orbit (stab G p) q) : x ⬝ᵥ p = height m := by
    rw [← level] at hx; exact hx.2
  have sz := size r h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · refine ⟨by rw [Set.ncard_sdiff_singleton_of_mem hp]; omega, fun x hx => ?_⟩
    rcases hq.2.2.2 x hx.1 with a | a | a | ⟨a, _⟩
    · exact (hx.2 a).elim
    · exact (hq.2.2.1.mp (a ▸ hx.1) rfl).elim
    · simpa [height] using on a
    · omega
  · have neg := hq.2.2.1.mpr (by decide)
    refine ⟨neg, ?_, fun x hx => ?_⟩
    · rw [Set.ncard_sdiff (Set.insert_subset hp (Set.singleton_subset_iff.mpr neg)),
        Set.ncard_pair (antipodes (rebase h hp).1)]
      omega
    rcases hq.2.2.2 x hx.1 with a | a | a | ⟨a, _⟩
    · exact (hx.2 (Or.inl a)).elim
    · exact (hx.2 (Or.inr a)).elim
    · simpa [height] using on a
    · omega
  · have hh : height 5 = 1 / √5 := by simp [height]
    rw [hh] at level on
    have five : {x ∈ O | x ⬝ᵥ p = 1 / √5}.ncard = 5 := by rw [level, num]
    refine ⟨hq.2.2.1.mpr (by decide), five, ?_, fun x hx => ?_⟩
    · suffices e : {x ∈ O | x ⬝ᵥ p = -(1 / √5)} = Neg.neg '' {x ∈ O | x ⬝ᵥ p = 1 / √5} by
        rw [e, Set.ncard_image_of_injective _ neg_injective, five]
      ext x
      constructor
      · rintro ⟨hx, e⟩
        exact ⟨-x, ⟨opposite r h (by decide) hx, by rw [neg_dotProduct, e, neg_neg]⟩, neg_neg x⟩
      · rintro ⟨y, ⟨hy, e⟩, rfl⟩
        exact ⟨opposite r h (by decide) hy, by rw [neg_dotProduct, e]⟩
    rcases hq.2.2.2 x hx.1 with a | a | a | ⟨_, a⟩
    · exact (hx.2 (Or.inl a)).elim
    · exact (hx.2 (Or.inr a)).elim
    · exact Or.inl (on a)
    · exact Or.inr (hh ▸ a)

/-- grp.linear.orbit-of-corners. For a finite group `G` of rotations in the row (2, 3, m) of the
pole table, m = 3, 4, 5, and an orbit `O` of poles with stabilisers of order m: the sizes, parts
(a), (b), (c) and (d), and that every other finite group in the same row is conjugate to `G`. -/
theorem orbitOfCorners (m : ℕ) (G : Subgroup S) [Finite G] (r : InRow m G) (O : Set V)
    (h : CornerOrbit m G O) :
    ((m = 3 ∧ Nat.card G = 12 ∧ O.ncard = 4) ∨ (m = 4 ∧ Nat.card G = 24 ∧ O.ncard = 6) ∨
      (m = 5 ∧ Nat.card G = 60 ∧ O.ncard = 12)) ∧
    (∀ x ∈ O, x ⬝ᵥ x = 1) ∧
    (∃ F : Finset V, ↑F = O ∧ ∑ x ∈ F, x = 0 ∧
      ∀ y : V, ∑ x ∈ F, (x ⬝ᵥ y) ^ 2 = O.ncard / 3 * (y ⬝ᵥ y)) ∧
    (∀ p ∈ O, Heights m O p) ∧
    (∀ (G' : Subgroup S) [Finite G'] (O' : Set V), InRow m G' → CornerOrbit m G' O' →
      ∃ A : S, act A '' O = O' ∧ G' = G.map (MulAut.conj A).toMonoidHom) ∧
    (∀ g : S, g ∈ G ↔ act g '' O = O) ∧
    ∀ (G' : Subgroup S) [Finite G'], InRow m G' →
      ∃ A : S, G' = G.map (MulAut.conj A).toMonoidHom := by
  have c (G' : Subgroup S) [Finite G'] (O' : Set V) (r' : InRow m G')
      (h' : CornerOrbit m G' O') :
      ∃ A : S, act A '' O = O' ∧ G' = G.map (MulAut.conj A).toMonoidHom := by
    obtain ⟨A, hA⟩ := oneOrbit r h r' h'
    exact ⟨A, hA, conjugate r h r' h' hA⟩
  refine ⟨?_, fun x hx => (rebase h hx).1, ⟨(finite h).toFinset, (finite h).coe_toFinset, ?_⟩,
    fun p hp => partB r h hp, c, fun g => ?_, fun G' _ r' => ?_⟩
  · have a := order r
    have b := size r h
    omega
  · have av := averages r (F := (finite h).toFinset)
      (fun x hx => (rebase h ((finite h).mem_toFinset.mp hx)).1) (fun g hg x hx => by
        rw [Set.Finite.mem_toFinset] at hx ⊢
        rw [← (rebase h hx).2.2.2.1]
        exact ⟨⟨g, hg⟩, rfl⟩)
    rwa [← Set.ncard_eq_toFinset_card _ (finite h)] at av
  · conv_lhs => rw [wholeGroup r h]
    exact memRot g O
  · obtain ⟨p, pole, card⟩ := pick G' (n := m) (by simp [r'.2])
    obtain ⟨A, _, e⟩ := c G' _ r' ⟨p, pole, card, rfl⟩
    exact ⟨A, e⟩

end
end Arche.Lessons.Linear.OrbitOfCorners
