import Mathlib
import Arche.Lessons.Linear.PolesOfRotationGroup

namespace Arche.Lessons.Linear.PoleCountingEquation

open Matrix MulAction PolesOfRotationGroup

noncomputable section

/-- grp.linear.pole-counting-equation. One summand per orbit. -/
def term (n : ℕ) : ℚ := 1 - 1 / (n : ℚ)

/-- grp.linear.pole-counting-equation. Disjoint possibilities for the ordered
list, whose length is k. Orbit sizes and totals follow by division and summation. -/
def Row (N : ℕ) (L : List ℕ) : Prop :=
  L = [N,N] ∨ (∃ n ≥ 2, L = [2,2,n] ∧ N = 2*n) ∨
    (L = [2,3,3] ∧ N = 12) ∨ (L = [2,3,4] ∧ N = 24) ∨ (L = [2,3,5] ∧ N = 60)

/-- grp.linear.pole-counting-equation.proof-count-pairs-of-rotation-and-pole.
Step solve, using only the arithmetic hypotheses. -/
theorem solve (N : ℕ) (hN : 2 ≤ N) (L : List ℕ) (hne : L ≠ [])
    (hs : L.Pairwise (· ≤ ·)) (hb : ∀ a ∈ L, 2 ≤ a ∧ a ≤ N)
    (he : (L.map term).sum = 2 - 2 / (N : ℚ)) : Row N L := by
  have hn : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have pos : 0 < (N : ℚ) := by linarith
  have lo : 2 / (N : ℚ) ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have hi : 0 < 2 / (N : ℚ) := by positivity
  have bound (a : ℕ) (ha : 2 ≤ a) : 1/2 ≤ term a ∧ term a < 1 := by
    have h : (2 : ℚ) ≤ a := by exact_mod_cast ha
    unfold term
    constructor
    · linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h]
    · have : (0 : ℚ) < a := by linarith
      linarith [one_div_pos.mpr this]
  obtain _ | ⟨a, L⟩ := L
  · contradiction
  obtain _ | ⟨b, L⟩ := L
  · -- k = 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
    linarith [(bound a (hb a (by simp)).1).2]
  have ha := hb a (by simp)
  have hb' := hb b (by simp)
  by_cases large : 2 ≤ L.length
  · -- k ≥ 4
    have lower (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) :
        (l.length : ℚ) / 2 ≤ (l.map term).sum := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        linarith [(bound x (h x (by simp))).1, ih (fun y hy => h y (by simp [hy]))]
    have h : (4 : ℚ) ≤ (a :: b :: L).length := by exact_mod_cast (show 4 ≤ (a :: b :: L).length by simp; omega)
    linarith [lower (a :: b :: L) (fun x hx => (hb x hx).1)]
  have mono (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
      1 / (y : ℚ) ≤ 1 / (x : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)
  obtain _ | ⟨c, L⟩ := L
  · -- k = 2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, term] at he
    have twice : 2 / (N : ℚ) = 1 / N + 1 / N := by ring
    have eq (x : ℕ) (e : 1 / (x : ℚ) = 1 / (N : ℚ)) : x = N := by
      simpa using e
    have h1 := mono a N (by omega) ha.2
    have h2 := mono b N (by omega) hb'.2
    exact Or.inl (by rw [eq a (by linarith), eq b (by linarith)])
  -- k = 3
  have : L = [] := by apply List.eq_nil_of_length_eq_zero; simp only [List.length_cons] at large; omega
  subst L
  have hc := hb c (by simp)
  simp [List.pairwise_cons] at hs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, term] at he
  have ea : a = 2 := by
    by_contra! h
    linarith [mono 3 a (by decide) (by omega), mono 3 b (by decide) (by omega),
      mono 3 c (by decide) (by omega)]
  subst a
  norm_num only [Nat.cast_ofNat] at he
  have eb : b = 2 ∨ b = 3 := by
    by_contra! h
    linarith [mono 4 b (by decide) (by omega), mono 4 c (by decide) (by omega)]
  rcases eb with rfl | rfl
  · norm_num only [Nat.cast_ofNat] at he
    have cp : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
    have e : 1 / (c : ℚ) = 2 / (N : ℚ) := by linarith
    have key := (div_eq_div_iff cp.ne' pos.ne').mp e
    exact Or.inr (Or.inl ⟨c, hc.1, rfl, by exact_mod_cast (show (N : ℚ) = 2*c by linarith)⟩)
  · norm_num only [Nat.cast_ofNat] at he
    have ec : c = 3 ∨ c = 4 ∨ c = 5 := by
      by_contra! h
      linarith [mono 6 c (by decide) (by omega)]
    have e := (div_eq_iff pos.ne').mp (show 2 / (N : ℚ) = 1 / c - 1/6 by linarith)
    right; right
    rcases ec with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, by exact_mod_cast (show (N : ℚ) = 12 by norm_num at e; linarith)⟩
    · exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast (show (N : ℚ) = 24 by norm_num at e; linarith)⟩)
    · exact Or.inr (Or.inr ⟨rfl, by exact_mod_cast (show (N : ℚ) = 60 by norm_num at e; linarith)⟩)


local notation "SO" => specialOrthogonalGroup (Fin 3) ℝ
variable (G : Subgroup SO) [Finite G]

/-- grp.linear.pole-counting-equation. Restrict the imported matrix action to poles. -/
local instance poleAction : MulAction G (poles G) where
  smul g p := ⟨act g.val p.val, (polesOfRotationGroup G).2.2.1.1 g g.property p p.property⟩
  one_smul p := Subtype.ext ((polesOfRotationGroup G).2.2.1.2 p p.property).1
  mul_smul g h p := Subtype.ext (((polesOfRotationGroup G).2.2.1.2 p p.property).2
    g g.property h h.property)

/-- grp.linear.pole-counting-equation. Finiteness from the axis theorem. -/
local instance finitePoles : Finite (poles G) :=
  (polesOfRotationGroup G).2.1.2.1.to_subtype

local notation "P" => (poles G : Type)
local notation "Ω" => orbitRel.Quotient G P

/-- grp.linear.pole-counting-equation. Stabiliser order for a representative. -/
def orderAt (q : Ω) : ℕ := Nat.card (stabilizer G q.out)

/-- grp.linear.pole-counting-equation.proof-count-pairs-of-rotation-and-pole.
Step orders. Conjugation identifies stabilisers, then orbit-stabiliser gives the product. -/
private theorem orders (hN : 2 ≤ Nat.card G) :
    Nonempty Ω ∧ ∀ q : Ω,
      (∀ p ∈ orbit G q.out, Nat.card (stabilizer G p) = orderAt G q) ∧
      2 ≤ orderAt G q ∧ orderAt G q ∣ Nat.card G ∧ orderAt G q ≤ Nat.card G ∧
      Nat.card (orbit G q.out) * orderAt G q = Nat.card G ∧
      Nat.card (orbit G q.out) = Nat.card G / orderAt G q := by
  classical
  have axes := (polesOfRotationGroup G).2.1
  constructor
  · let _ := Fintype.ofFinite G
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [← Nat.card_eq_fintype_card]; exact hN)
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have ne : g.val ≠ 1 := fun e => hg (Subtype.ext e)
    obtain ⟨u, _, hu⟩ := axes.1 g g.property ne
    exact ⟨Quotient.mk _ (⟨u, g, g.property, ne, by rw [hu]; simp⟩ : P)⟩
  intro q
  have lb : 2 ≤ orderAt G q := by
    obtain ⟨_, _, _, unit, _⟩ := q.out.property
    let e : stabilizer G q.out ≃ stab G q.out.val :=
      { toFun := fun a => ⟨a.val.val, a.val.property,
          congrArg Subtype.val (show a.val • q.out = q.out from a.property)⟩
        invFun := fun a => ⟨⟨a.val, a.property.1⟩, Subtype.ext a.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [orderAt, Nat.card_congr e]
    exact ((polesOfRotationGroup G).2.2.2.1 _ unit).2.2.1.mp q.out.property
  have prod : Nat.card (orbit G q.out) * orderAt G q = Nat.card G := by
    rw [orderAt, ← Nat.card_prod]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup G q.out)
  have dv : orderAt G q ∣ Nat.card G := ⟨_, by rw [mul_comm]; exact prod.symm⟩
  refine ⟨?_, lb, dv, Nat.le_of_dvd (by omega) dv, prod,
    (Nat.div_eq_of_eq_mul_left (by omega) prod.symm).symm⟩
  rintro p ⟨g, hg⟩
  exact Nat.card_congr (stabilizerEquivStabilizer hg.symm).toEquiv.symm


/-- grp.linear.pole-counting-equation.proof-count-pairs-of-rotation-and-pole.
Step fixed. The two fixed unit vectors both belong to the pole subtype. -/
private theorem fixedStep :
    Nat.card (fixedBy P (1 : G)) = Nat.card P ∧
    ∀ g : G, g ≠ 1 → Nat.card (fixedBy P g) = 2 := by
  constructor
  · have e : fixedBy P (1 : G) = Set.univ := by ext; simp
    rw [e, Nat.card_congr (Equiv.Set.univ P)]
  intro g hg
  have ne : g.val ≠ 1 := fun e => hg (Subtype.ext e)
  obtain ⟨u, hne, h⟩ := (polesOfRotationGroup G).2.1.1 g g.property ne
  have hu : u ∈ fixed g.val := by rw [h]; simp
  have hv : -u ∈ fixed g.val := by rw [h]; simp
  let a : P := ⟨u, g, g.property, ne, hu⟩
  let b : P := ⟨-u, g, g.property, ne, hv⟩
  have pair : fixedBy P g = {a,b} := by
    ext p
    constructor
    · intro hp
      obtain ⟨_, _, _, unit, _⟩ := p.property
      have m : p.val ∈ fixed g.val :=
        ⟨unit, congrArg Subtype.val (show g • p = p from hp)⟩
      rw [h] at m
      exact (Set.mem_insert_iff.mp m).imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
    · rintro (rfl | rfl)
      · exact Subtype.ext hu.2
      · exact Subtype.ext hv.2
  rw [pair, Nat.card_coe_set_eq, Set.ncard_pair (show a ≠ b from
    fun e => hne (congrArg Subtype.val e))]


/-- grp.linear.pole-counting-equation. Enumerate the finite orbit quotient. -/
local instance orbitEnum : Fintype Ω := Fintype.ofFinite _

/-- grp.linear.pole-counting-equation. The count, written over rationals
for the rearranged formula, so subtraction has its ordinary meaning. -/
def Equation : Prop :=
  (∑ q : Ω, term (orderAt G q)) = 2 - 2 / (Nat.card G : ℚ) ∧
  Nat.card P = ∑ q : Ω, Nat.card G / orderAt G q ∧
  (Nat.card P : ℚ) = (Nat.card Ω - (2 : ℚ)) * Nat.card G + 2

/-- grp.linear.pole-counting-equation.proof-count-pairs-of-rotation-and-pole.
Step average. Apply Burnside to the actual pole action, then partition into orbits. -/
private theorem average (hN : 2 ≤ Nat.card G)
    (sizes : ∀ q : Ω, 2 ≤ orderAt G q ∧
      Nat.card (orbit G q.out) * orderAt G q = Nat.card G ∧
      Nat.card (orbit G q.out) = Nat.card G / orderAt G q)
    (fixedOne : Nat.card (fixedBy P (1 : G)) = Nat.card P)
    (fixedOther : ∀ g : G, g ≠ 1 → Nat.card (fixedBy P g) = 2) :
    Equation G := by
  classical
  let _ := Fintype.ofFinite G
  have burn : (∑ g : G, Nat.card (fixedBy P g)) = Nat.card Ω * Nat.card G := by
    let _ : ∀ g : G, Fintype (fixedBy P g) := fun _ => Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card]
    exact sum_card_fixedBy_eq_card_orbits_mul_card_group G P
  have count : (Nat.card G - 1) * 2 + Nat.card P = Nat.card Ω * Nat.card G := by
    rw [← burn, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : G)), fixedOne]
    have h := Finset.sum_congr (s₁ := Finset.univ.erase (1 : G)) rfl
      (fun g hg => fixedOther g (Finset.mem_erase.mp hg).1)
    rw [h, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.card_eq_fintype_card (α := G)]
  have total : Nat.card P = ∑ q : Ω, Nat.card (orbit G q.out) := by
    rw [Nat.card_congr (selfEquivSigmaOrbits G P), Nat.card_sigma]
  have avg := congrArg (Nat.cast : ℕ → ℚ) count
  push_cast [Nat.cast_sub (show 1 ≤ Nat.card G by omega)] at avg
  refine ⟨?_, total.trans (Finset.sum_congr rfl fun q _ => (sizes q).2.2), by linarith⟩
  have rat (q : Ω) : (1 / (orderAt G q : ℚ)) * Nat.card G =
      (Nat.card (orbit G q.out) : ℚ) := by
    have pos : 0 < (orderAt G q : ℚ) := by
      exact_mod_cast (show 0 < orderAt G q by have := (sizes q).1; omega)
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff pos.ne']
    exact_mod_cast (sizes q).2.1.symm
  have sub : (∑ q : Ω, 1 / (orderAt G q : ℚ)) * Nat.card G = (Nat.card P : ℚ) := by
    rw [Finset.sum_mul, total, Nat.cast_sum]
    exact Finset.sum_congr rfl fun q _ => rat q
  have pos : (0 : ℚ) < Nat.card G := by exact_mod_cast (show 0 < Nat.card G by omega)
  unfold term
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  apply mul_right_cancel₀ pos.ne'
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ pos.ne']
  linarith


/-- grp.linear.pole-counting-equation. Sort the multiset, retaining repetitions. -/
def sortedOrders : List ℕ :=
  (Finset.univ.val.map (orderAt G)).sort (· ≤ ·)

/-- grp.linear.pole-counting-equation. Summing after sorting still counts every orbit once. -/
private theorem sortedSum {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    ((sortedOrders G).map f).sum = ∑ q : Ω, f (orderAt G q) := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, sortedOrders, Multiset.sort_eq,
    Multiset.map_map, Finset.sum_map_val]
  rfl

/-- grp.linear.pole-counting-equation. The last two columns, in the same order as Row. -/
def Table (N : ℕ) (L sizes : List ℕ) (total : ℕ) : Prop :=
  (L = [N,N] ∧ sizes = [1,1] ∧ total = 2) ∨
  (∃ n ≥ 2, L = [2,2,n] ∧ N = 2*n ∧ sizes = [n,n,2] ∧ total = 2*n + 2) ∨
  (L = [2,3,3] ∧ N = 12 ∧ sizes = [6,4,4] ∧ total = 14) ∨
  (L = [2,3,4] ∧ N = 24 ∧ sizes = [12,8,6] ∧ total = 26) ∨
  (L = [2,3,5] ∧ N = 60 ∧ sizes = [30,20,12] ∧ total = 62)

/-- grp.linear.pole-counting-equation.proof-count-pairs-of-rotation-and-pole.
End of solve. Divide N by each order and add the orbit sizes. -/
private theorem columns {N : ℕ} (hN : 2 ≤ N) {L : List ℕ} (r : Row N L) :
    Table N L (L.map (N / ·)) (L.map (N / ·)).sum := by
  rcases r with rfl | ⟨n, hn, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    simp [Nat.div_self (show 0 < N by omega)]
  · right; left
    refine ⟨n, hn, rfl, rfl, ?_⟩
    have d : 2 * n / n = 2 := Nat.div_eq_of_eq_mul_left (by omega) rfl
    have e : 2 * n / 2 = n := Nat.div_eq_of_eq_mul_left (by decide) (Nat.mul_comm _ _)
    simp only [List.map_cons, List.map_nil, d, e, List.sum_cons, List.sum_nil]
    exact ⟨trivial, by omega⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)))

/-- grp.linear.pole-counting-equation and
grp.linear.pole-counting-equation.proof-count-pairs-of-rotation-and-pole.
Both parts for finite rotation groups of order at least two. The imported
polesOfRotationGroup provides the axis, action and stabiliser facts.
The optional second count without Burnside is outside the four named steps. -/
theorem poleCountingEquation (hN : 2 ≤ Nat.card G) :
    (∀ q : Ω, (∀ p ∈ orbit G q.out, Nat.card (stabilizer G p) = orderAt G q) ∧
      2 ≤ orderAt G q ∧ orderAt G q ∣ Nat.card G ∧ orderAt G q ≤ Nat.card G ∧
      Nat.card (orbit G q.out) = Nat.card G / orderAt G q) ∧
    Equation G ∧
    (sortedOrders G).length = Nat.card Ω ∧
    Table (Nat.card G) (sortedOrders G) ((sortedOrders G).map (Nat.card G / ·))
      (Nat.card P) := by
  -- orders
  obtain ⟨hne, ho⟩ := orders G hN
  -- fixed
  obtain ⟨hi, hf⟩ := fixedStep G
  -- average
  have eq := average G hN (fun q => ⟨(ho q).2.1, (ho q).2.2.2.2⟩) hi hf
  -- solve
  have len : (sortedOrders G).length = Nat.card Ω := by
    rw [sortedOrders, Multiset.length_sort, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Nat.card_eq_fintype_card]
  have row : Row (Nat.card G) (sortedOrders G) := by
    apply solve _ hN (sortedOrders G) _ (Multiset.pairwise_sort _ _)
    · intro a ha
      rw [sortedOrders, Multiset.mem_sort, Multiset.mem_map] at ha
      obtain ⟨q, _, rfl⟩ := ha
      exact ⟨(ho q).2.1, (ho q).2.2.2.1⟩
    · rw [sortedSum]; exact eq.1
    · intro h
      rw [h, List.length_nil] at len
      exact (Nat.card_pos (α := Ω)).ne len
  refine ⟨fun q => ⟨(ho q).1, (ho q).2.1, (ho q).2.2.1, (ho q).2.2.2.1,
    (ho q).2.2.2.2.2⟩, eq, len, ?_⟩
  have t := columns hN row
  rw [sortedSum, ← eq.2.1] at t
  exact t

end
end Arche.Lessons.Linear.PoleCountingEquation
