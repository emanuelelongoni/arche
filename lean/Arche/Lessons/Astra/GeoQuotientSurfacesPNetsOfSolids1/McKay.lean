import Arche.Lessons.RootSystems.McKay

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.McKay

open Arche.Lessons.RootSystems.Dynkin
open Arche.Lessons.RootSystems.Extended
open Arche.Lessons.RootSystems.McKay
open Arche.Lessons.Induction.Support
open scoped Classical
noncomputable section

/-- Location of the additional knot. The stars use distance from the centre minus one.
On the fork the two leaves at the left of the central path are the added knot and
the free end of the long arm. -/
def root : (g : Ext) → g.V
  | .A _ => 0
  | .D _ => .inr (.inl 0)
  | .E6 => some ⟨0, ⟨1, by decide⟩⟩
  | .E7 => some ⟨1, ⟨2, by decide⟩⟩
  | .E8 => some ⟨2, ⟨4, by decide⟩⟩

lemma one (g : Ext) : g.δ (root g) = 1 := by cases g <;> rfl

/-- Step 4. Counting the shared centre just once. -/
def number : Ext → ℕ
  | .A k => k+2 | .D k => k+5 | .E6 => 7 | .E7 => 8 | .E8 => 9

lemma knots : ∀ g : Ext, Fintype.card g.V = number g
  | .A k => by change Fintype.card (Fin (k+2)) = k+2; simp
  | .D k => by change Fintype.card (Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2)) = k+5; simp
  | .E6 => by decide +kernel
  | .E7 => by decide +kernel
  | .E8 => by decide +kernel

lemma distinguish {g h : Ext} (size : Fintype.card g.V = Fintype.card h.V)
    (squares : ∑ i, g.δ i ^ 2 = ∑ i, h.δ i ^ 2) : g = h := by
  rw [knots, knots] at size
  rw [order_eq, order_eq] at squares
  cases g <;> cases h <;> simp only [number, order] at size squares <;>
    first | rfl | omega | (congr 1; omega)

private lemma next (k : ℕ) (i j : Fin (k+2)) : Next (k+1) i j ↔ j = i + 1 := by
  rw [Fin.ext_iff, Fin.val_add_one]
  unfold Next
  simp only [Fin.last, Fin.ext_iff]
  split <;> omega

private def flipE6 (a : Fin 3) : Equiv.Perm Ext.E6.V :=
  Equiv.optionCongr (Equiv.sigmaCongr (Equiv.swap 0 a)
    (fun i => finCongr (show ![2,2,2] i = ![2,2,2] (Equiv.swap 0 a i) by
      fin_cases i <;> fin_cases a <;> decide)))

private def flipE7 : Equiv.Perm Ext.E7.V :=
  Equiv.optionCongr (Equiv.sigmaCongr (Equiv.swap (1 : Fin 3) 2)
    (fun i => finCongr (show ![1,3,3] i = ![1,3,3] (Equiv.swap 1 2 i) by
      fin_cases i <;> decide)))

private def flipD (k : ℕ) : Equiv.Perm (Ext.D k).V :=
  ⟨flip k, flip k, flip_flip k, flip_flip k⟩

private def swapD (k : ℕ) (a : Fin 2) : Equiv.Perm (Ext.D k).V :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.swap 0 a) (Equiv.refl _))

private lemma swapD_edges (k : ℕ) (a : Fin 2) (i j : (Ext.D k).V) :
    (Ext.D k).m (swapD k a i) (swapD k a j) = (Ext.D k).m i j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> rfl

/-- Step 5. Rotate, exchange leaves and reverse the fork, or exchange equal arms. -/
lemma move : ∀ (g : Ext) (v : g.V), g.δ v = 1 →
    ∃ e : Equiv.Perm g.V, e (root g) = v ∧ ∀ i j, g.m (e i) (e j) = g.m i j
  | .A k, v, _ => by
    change Fin (k+2) at v
    refine ⟨Equiv.addRight v, zero_add _, fun i j => ?_⟩
    change cyc (k+1) (i + v) (j + v) = cyc (k+1) i j
    simp only [cyc, next, add_right_comm _ v 1, add_left_inj]
  | .D k, .inl _, h => by simp [Ext.δ] at h
  | .D k, .inr (.inl a), _ => by
    refine ⟨swapD k a, ?_, swapD_edges k a⟩
    change Sum.inr (Sum.inl (Equiv.swap 0 a 0)) = _
    rw [Equiv.swap_apply_left]
  | .D k, .inr (.inr a), _ => by
    refine ⟨(swapD k a).trans (flipD k), ?_, fun i j =>
      (flip_dt k _ _).trans (swapD_edges k a i j)⟩
    change Sum.inr (Sum.inr (Equiv.swap 0 a 0)) = _
    rw [Equiv.swap_apply_left]
  | .E6, v, h => by
    have choices : ∀ v : Ext.E6.V, Ext.E6.δ v = 1 →
        ∃ a : Fin 3, flipE6 a (root .E6) = v := by decide +kernel
    obtain ⟨a, ha⟩ := choices v h
    have sym : ∀ a i j, Ext.E6.m (flipE6 a i) (flipE6 a j) = Ext.E6.m i j := by decide +kernel
    exact ⟨flipE6 a, ha, sym a⟩
  | .E7, v, h => by
    have choices : ∀ v : Ext.E7.V, Ext.E7.δ v = 1 →
        root .E7 = v ∨ flipE7 (root .E7) = v := by decide +kernel
    rcases choices v h with hv | hv
    · exact ⟨Equiv.refl _, hv, fun _ _ => rfl⟩
    · exact ⟨flipE7, hv, by decide +kernel⟩
  | .E8, v, h => by
    have unique : ∀ v : Ext.E8.V, Ext.E8.δ v = 1 → root .E8 = v := by decide +kernel
    exact ⟨Equiv.refl _, unique v h, fun _ _ => rfl⟩

/-- The factor between the old and transported positive weights is one. -/
private lemma weight (g : Ext) (σ : Equiv.Perm g.V)
    (edges : ∀ i j, g.m (σ i) (σ j) = g.m i j) (unit : g.δ (σ (root g)) = 1) :
    ∀ i, g.δ (σ i) = g.δ i := by
  let w := fun i => (g.δ (σ i) : ℝ)
  have hw (i) : 0 < w i := by unfold w; exact_mod_cast g.δ_pos (σ i)
  have bal (i) : 2 * w i = ∑ j, (g.m i j : ℝ) * w j := by
    have e := g.balance (σ i)
    rw [← Equiv.sum_comp σ] at e
    simp only [edges] at e
    unfold w
    exact_mod_cast e
  obtain ⟨c, hc⟩ := (form g.symm g.conn hw bal _).2 (Q_ext g)
  have u := hc (root g)
  simp only [w, unit, one, Nat.cast_one, mul_one] at u
  intro i
  have h := hc i
  rw [← u, one_mul] at h
  unfold w at h
  exact_mod_cast h.symm

lemma matchGraph (G : Subgroup SU2) [Finite G] [Nontrivial G] (g : Ext)
    (size : Nat.card (Irr ℂ G) = Fintype.card g.V)
    (mass : Nat.card G = order g) :
    ∃ e : g.V ≃ Irr ℂ G, e (root g) = triv ∧
      (∀ i j, mult G (e i) (e j) = g.m i j) ∧ (∀ i, deg (e i) = g.δ i) := by
  obtain ⟨_, _, _, h, e, he, hd, sq, _, _⟩ := mckay G
  have same : h = g := distinguish
    (by rw [← size, ← Nat.card_congr e, Nat.card_eq_fintype_card])
    (by rw [← sq, mass, order_eq])
  subst h
  have hu : g.δ (e.symm triv) = 1 := by rw [← hd, e.apply_symm_apply, deg_triv]
  obtain ⟨σ, hσ, edges⟩ := move g _ hu
  refine ⟨σ.trans e, by simp [hσ], fun i j => (he _ _).trans (edges i j), fun i => ?_⟩
  exact (hd _).trans (weight g σ edges (by rw [hσ]; exact hu) i)

/-! Inputs from the cited geometric results. The index g labels the five rows,
with A k of order k+2 and D k having pole numbers (2,2,k+2). The chart coordinates
are the coordinates furnished by the choice of eigenvectors in the statement. -/

abbrev Plane := Fin 2 → ℂ
abbrev Frame := Plane ≃ₗ[ℂ] ℂ × ℂ

def action {G : Subgroup SU2} (B : Frame) (M : G) (z : ℂ × ℂ) : ℂ × ℂ :=
  B (M.val.val.mulVec (B.symm z))

def Invariant (G : Subgroup SU2) (B : Frame) (F : ℂ × ℂ → ℂ) : Prop :=
  ∀ M : G, ∀ z, F (action B M z) = F z

def diag (u : ℂ) (z : ℂ × ℂ) := (u * z.1, u⁻¹ * z.2)
def turn (z : ℂ × ℂ) := (z.2, -z.1)
def polygon (n : ℕ) (z : ℂ × ℂ) := z.1^2 * z.2^2 + z.1^(2*n) + z.2^(2*n)

/-- In the exceptional cases F is the orbit form for the indicated orbit.
Its invariance is precisely the cited conclusion of three-invariants.
In the polygon case the description of the group is from Step 2 there. -/
def row (G : Subgroup SU2) (B : Frame) (F : ℂ × ℂ → ℂ) : Ext → Prop
  | .A _ => F = (fun z => z.1 * z.2) ∧ ∀ M : G, ∃ u : ℂ, u ≠ 0 ∧ action B M = diag u
  | .D k => F = polygon (k+2) ∧ ∀ M : G, ∃ u : ℂ, u^(2*(k+2)) = 1 ∧
      (action B M = diag u ∨ action B M = turn ∘ diag u)
  | .E6 | .E7 | .E8 => Invariant G B F

private lemma invariant_of_row (G : Subgroup SU2) (B : Frame) (F : ℂ × ℂ → ℂ)
    (g : Ext) (h : row G B F g) : Invariant G B F := by
  cases g with
  | A k =>
    obtain ⟨rfl, e⟩ := h
    intro M z
    obtain ⟨u, hu, eq⟩ := e M
    rw [eq]
    simp only [diag]
    field_simp
  | D k =>
    obtain ⟨rfl, e⟩ := h
    intro M z
    obtain ⟨u, hu, eq⟩ := e M
    have ne : u ≠ 0 := by rintro rfl; simp at hu
    have rot : polygon (k+2) (diag u z) = polygon (k+2) z := by
      simp only [polygon, diag, mul_pow, inv_pow, hu, inv_one, one_mul]
      field_simp
    rcases eq with eq | eq
    · rwa [eq]
    · rw [eq, Function.comp_apply, ← rot]
      generalize diag u z = w
      simp only [polygon, turn, neg_sq, pow_mul]
      ring
  | E6 | E7 | E8 => exact h

/-- The non-axis poles of the binary polygon. When n=2 the two eigenline
pairs have slopes with square ±1. The first nonzero homogeneous part is
evaluated on the representative (1,z). -/
def leading (n : ℕ) (z : ℂ) := if n = 2 then 1 + z^2 + z^4 else z^2

/-- Three-chains (c) in the pole's own coordinates. S indexes the monomials
in those coordinates. Their degrees are at least four, and the coefficient
of the pure fourth power is nonzero when the degree-four part is nonzero. -/
def ShortChart (n v : ℕ) : Prop :=
  ∃ (z : ℂ) (S : Set (ℕ × ℕ)), z ≠ 0 ∧ (n = 2 → z^2 = 1 ∨ z^2 = -1) ∧
    (∀ p ∈ S, 4 ≤ p.1 + p.2) ∧ (leading n z ≠ 0 → (4,0) ∈ S) ∧
    IsLeast ((fun p : ℕ × ℕ => p.1 + 3*p.2) '' S) (4*v)

/-- The pole (1,z) is fixed by turn ∘ diag u. Use the actual support
in a basis beginning there and the order formula from three-chains (c). -/
def PolePatch (F : ℂ × ℂ → ℂ) (n v : ℕ) : Prop :=
  ∃ (u z a b : ℂ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ),
    u^(2*n) = 1 ∧ z * (u⁻¹*z) = -u ∧ b ≠ z*a ∧
    (∀ p ∈ S, c p ≠ 0) ∧
    (∀ x y, F (x+a*y,z*x+b*y) = ∑ p ∈ S, c p * x^p.1 * y^p.2) ∧
    IsLeast ((fun p : ℕ × ℕ => p.1 + 3*p.2) '' (S : Set (ℕ × ℕ))) (4*v)

open Polynomial in
lemma support_short {n v : ℕ} (hn : 2 ≤ n) (h : PolePatch (polygon n) n v) :
    ShortChart n v := by
  obtain ⟨u,z,a,b,S,c,hu,hz,_,nz,eq,lo⟩ := h
  have nu : u ≠ 0 := by intro t; simp [t,show 2*n ≠ 0 by omega] at hu
  have sq : z^2 = -(u^2) := by field_simp at hz; linear_combination hz
  have slope : n = 2 → z^2 = 1 ∨ z^2 = -1 := by
    intro e
    subst n
    have : (z^2)^2 = 1 := by rw [sq,neg_sq,← pow_mul];exact hu
    exact sq_eq_one_iff.mp this
  have part (t : ℂ) (r : ℕ) :
      (∑ p ∈ S, if r = p.1 + p.2 then c p * t^p.2 else 0) =
        (if r = 4 then (1+a*t)^2 * (z+b*t)^2 else 0) +
        (if r = 2*n then ((1+a*t)^(2*n) + (z+b*t)^(2*n)) else 0) := by
    have poly : (∑ p ∈ S, C (c p * t^p.2) * X^(p.1+p.2)) =
        C ((1+a*t)^2 * (z+b*t)^2) * X^4 +
        C ((1+a*t)^(2*n) + (z+b*t)^(2*n)) * X^(2*n) := by
      apply Polynomial.funext
      intro x
      simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_add]
      calc
        _ = ∑ p ∈ S, c p * x^p.1 * (t*x)^p.2 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [pow_add,mul_pow]; ring
        _ = _ := by
          rw [← eq]
          simp only [polygon,show x+a*(t*x) = (1+a*t)*x by ring,
            show z*x+b*(t*x) = (z+b*t)*x by ring,mul_pow]
          ring
    simpa only [finsetSum_coeff, coeff_add,coeff_C_mul_X_pow,eq_comm] using
      congrArg (fun P : ℂ[X] => P.coeff r) poly
  refine ⟨z,S,fun e => nu (by simp [e] at hz;exact hz),slope,?_,?_,lo⟩
  · intro p hp
    by_contra! small
    have ident : (∑ j ∈ S, C (if p.1+p.2 = j.1+j.2 then c j else 0) * X^j.2) = 0 := by
      apply Polynomial.funext
      intro x
      simpa [eval_finsetSum,ite_mul,show p.1+p.2 ≠ 4 by omega,
        show p.1+p.2 ≠ 2*n by omega] using part x (p.1+p.2)
    have e := congrArg (fun P : ℂ[X] => P.coeff p.2) ident
    simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at e
    rw [Finset.sum_eq_single_of_mem p hp] at e
    · exact nz _ hp (by simpa using e)
    intro j _ ne
    split_ifs <;> try rfl
    exact (ne (Prod.ext (by omega) (by omega))).elim
  · intro hne
    by_contra ha
    have t := part 0 4
    have zer : (∑ p ∈ S, if 4 = p.1+p.2 then c p * (0:ℂ)^p.2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      split
      · have : p.2 ≠ 0 := by
          intro e
          apply ha
          have he : p = (4,0) := Prod.ext (by dsimp;omega) e
          rwa [← he]
        rw [zero_pow this,mul_zero]
      rfl
    rw [zer] at t
    apply hne
    by_cases he : n = 2
    · subst n
      norm_num [leading] at t ⊢
      linear_combination -t
    simpa [leading,he,show 4 ≠ 2*n by omega] using t.symm

lemma short {n v : ℕ} (h : ShortChart n v) : v = 1 := by
  obtain ⟨z, S, nz, slope, deg, pure, ⟨⟨p,hp,e⟩,lo⟩⟩ := h
  have ne : leading n z ≠ 0 := by
    unfold leading
    split
    · rename_i hn
      rw [show z^4 = (z^2)^2 by ring]
      rcases slope hn with h | h <;> rw [h] <;> norm_num
    · exact pow_ne_zero _ nz
  have hi : 4*v ≤ 4 := lo ⟨(4,0), pure ne, rfl⟩
  have := deg p hp
  dsimp at e
  omega

/-- The homogeneous order formula e + m(d-2e)/(2n) in the three exceptional rows.
The entries of ns include the middle, while the vertex indices start at zero
at the neighbour of the centre. -/
def starOrder {l : Fin 3 → ℕ} (ns : Fin 3 → ℕ) (d : ℕ) (arm : Fin 3) : S l → ℕ
  | none => d/2
  | some p =>
    let e := if p.1 = arm then 1 else 0
    let m := ns p.1 - (p.2.val + 1)
    e + m * (d - 2*e) / (2 * ns p.1)

def chart : (g : Ext) → g.V → ℕ → Prop
  | .A k, i, v => v = ((k+2 - i.val)*1 + i.val*1)/(k+2)
  | .D k, .inl i, v =>
    let n := k+2
    let m := i.val+2
    if m = n then v = 4/2 else v = min 2 (min m (2*n-m))
  | .D k, .inr (.inl _), v => v = min 2 (min 1 (2*(k+2)-1))
  | .D k, .inr (.inr _), v => ShortChart (k+2) v
  | .E6, i, v => v = starOrder ![2,3,3] 6 0 i
  | .E7, i, v => v = starOrder ![2,3,4] 8 1 i
  | .E8, i, v => v = starOrder ![2,3,5] 12 2 i

/-- Steps 1 to 3. Evaluate the chart formulas from the free end to the centre. -/
lemma chartWeights : ∀ (g : Ext) (i : g.V) (v : ℕ), i ≠ root g → chart g i v → v = g.δ i
  | .A k, i, v, _, h => by
    change v = ((k+2 - i.val)*1 + i.val*1)/(k+2) at h
    change v = 1
    rw [h, mul_one, mul_one, Nat.sub_add_cancel (by omega), Nat.div_self (by omega)]
  | .D k, .inl i, _, _, h => by
    simp only [chart] at h
    change _ = 2
    split at h <;> omega
  | .D k, .inr (.inl _), _, _, h => by
    simp only [chart] at h
    change _ = 1
    omega
  | .D _, .inr (.inr _), _, _, h => short h
  | .E6, i, v, hi, h => by
    have vals : ∀ i : Ext.E6.V, i ≠ root .E6 →
        starOrder ![2,3,3] 6 0 i = Ext.E6.δ i := by decide +kernel
    exact Eq.trans h (vals i hi)
  | .E7, i, v, hi, h => by
    have vals : ∀ i : Ext.E7.V, i ≠ root .E7 →
        starOrder ![2,3,4] 8 1 i = Ext.E7.δ i := by decide +kernel
    exact Eq.trans h (vals i hi)
  | .E8, i, v, hi, h => by
    have vals : ∀ i : Ext.E8.V, i ≠ root .E8 →
        starOrder ![2,3,5] 12 2 i = Ext.E8.δ i := by decide +kernel
    exact Eq.trans h (vals i hi)

/-- The indices other than the marked vertex label the old lines. The curves'
contacts, and only those, determine the edges incident to the new vertex. -/
def net (g : Ext) (s : g.V → ℕ) (i j : g.V) : ℕ :=
  if i = root g then (if j = root g then 0 else s j)
  else if j = root g then s i else g.m i j

def weights (g : Ext) (v : g.V → ℕ) (i : g.V) := if i = root g then 1 else v i

/-- Input of the contact formula of geo.quotient-surfaces.balance on the
unextended graph. Values assigned to v and s at the new knot are ignored. -/
def contactLaw (g : Ext) (v s : g.V → ℕ) : Prop :=
  ∀ i, i ≠ root g → 2 * v i =
    (∑ j ∈ Finset.univ.erase (root g), g.m i j * v j) + s i

lemma extension (g : Ext) (v s : g.V → ℕ)
    (hv : ∀ i, i ≠ root g → chart g i (v i)) (hs : contactLaw g v s) :
    weights g v = g.δ ∧ net g s = g.m := by
  have eq (i) (hi : i ≠ root g) : v i = g.δ i := chartWeights g i _ hi (hv i hi)
  have contacts (i) (hi : i ≠ root g) : s i = g.m i (root g) := by
    have sum : (∑ j ∈ Finset.univ.erase (root g), g.m i j * v j) =
        ∑ j ∈ Finset.univ.erase (root g), g.m i j * g.δ j :=
      Finset.sum_congr rfl fun j hj => by rw [eq j (Finset.mem_erase.mp hj).1]
    have h := hs i hi
    rw [eq i hi, g.balance, ← Finset.sum_erase_add _ _ (Finset.mem_univ (root g)),
      one, mul_one, sum] at h
    exact Nat.add_left_cancel h.symm
  constructor
  · funext i
    by_cases hi : i = root g
    · simp [weights, hi, one]
    · simp [weights, hi, eq i hi]
  · funext i j
    by_cases hi : i = root g
    · subst i
      by_cases hj : j = root g
      · simp [net, hj, g.diag]
      · simp [net, hj, contacts j hj, g.symm j]
    · by_cases hj : j = root g
      · simp [net, hi, hj, contacts i hi]
      · simp [net, hi, hj]

/-- The order table of the three-invariants atom, indexed by the polygon parameter
n=k+2 or the order k+2 of the cyclic group. -/
def groupOrder : Ext → ℕ
  | .A k => k+2
  | .D k => 4*(k+2)
  | .E6 => 24
  | .E7 => 48
  | .E8 => 120

/-- The distinguished orbit product has a single factor through a
representative of that orbit and none through the other representatives.
Use these multiplicities in the homogeneous formula of three-chains. -/
def orbitData {l : Fin 3 → ℕ} (F : ℂ × ℂ → ℂ) (ns : Fin 3 → ℕ)
    (d : ℕ) (arm : Fin 3) (i : S l) (v : ℕ) : Prop :=
  ∃ (L : Fin d → (ℂ × ℂ) →ₗ[ℂ] ℂ) (p : Fin 3 → ℂ × ℂ),
    (∀ x, F x = ∏ t, L t x) ∧ (∀ t, L t ≠ 0) ∧ (∀ j, p j ≠ 0) ∧
    (∀ x, x ≠ 0 → ∀ r s, L r x = 0 → L s x = 0 → r = s) ∧
    (∀ j, (∃ t, L t (p j) = 0) ↔ j = arm) ∧
    v = (match i with
      | none => d/2
      | some q =>
        let e := (Finset.univ.filter fun t => L t (p q.1) = 0).card
        let m := ns q.1 - (q.2.val+1)
        e + m * (d - 2*e) / (2*ns q.1))

lemma orbitWeight {l : Fin 3 → ℕ} {F : ℂ × ℂ → ℂ} {ns : Fin 3 → ℕ}
    {d : ℕ} {arm : Fin 3} {i : S l} {v : ℕ} (h : orbitData F ns d arm i v) :
    v = starOrder ns d arm i := by
  obtain ⟨L,p,_,_,nz,simple,hit,hv⟩ := h
  cases i with
  | none => exact hv
  | some q =>
    have e : (Finset.univ.filter fun t => L t (p q.1) = 0).card =
        if q.1 = arm then 1 else 0 := by
      split
      · rename_i he
        obtain ⟨t,ht⟩ := (hit q.1).mpr he
        apply Finset.card_eq_one.mpr
        refine ⟨t,?_⟩
        ext r
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun hr => simple _ (nz _) _ _ hr ht,by rintro rfl;exact ht⟩
      · rename_i he
        have miss : ¬ ∃ t, L t (p q.1) = 0 := mt (hit q.1).mp he
        push Not at miss
        simp [miss]
    simpa only [starOrder,e] using hv

def data (F : ℂ × ℂ → ℂ) : (g : Ext) → g.V → ℕ → Prop
  | .A k, i, v => chart (.A k) i v
  | .D k, .inl i, v => chart (.D k) (.inl i) v
  | .D k, .inr (.inl i), v => chart (.D k) (.inr (.inl i)) v
  | .D k, .inr (.inr _), v => PolePatch F (k+2) v
  | .E6, i, v => orbitData F ![2,3,3] 6 0 i v
  | .E7, i, v => orbitData F ![2,3,4] 8 1 i v
  | .E8, i, v => orbitData F ![2,3,5] 12 2 i v

lemma derive {G : Subgroup SU2} {B : Frame} {F : ℂ × ℂ → ℂ} :
    ∀ {g : Ext} {i : g.V} {v}, row G B F g → data F g i v → chart g i v
  | .A _, _, _, _, h => h
  | .D _, .inl _, _, _, h => h
  | .D _, .inr (.inl _), _, _, h => h
  | .D k, .inr (.inr _), _, forms, h => by
    rw [forms.1] at h
    exact support_short (by omega : 2 ≤ k+2) h
  | .E6, _, _, _, h => orbitWeight h
  | .E7, _, _, _, h => orbitWeight h
  | .E8, _, _, _, h => orbitWeight h

/-- geo.quotient-surfaces.mckay-net.proof, from the cited geometric and character
inputs. The old lines have the indices of the indicated chain or three arms,
omitting the marked vertex. Only the old adjacencies are used in contactLaw.
The new adjacencies in net are supplied by the actual contact numbers s.
The input for the orders is required only once invariance has been established. -/
theorem certificate (G : Subgroup SU2) [Finite G] [Nontrivial G] (g : Ext)
    (B : Frame) (F : ℂ × ℂ → ℂ) (v s : g.V → ℕ)
    (groupSize : Nat.card G = groupOrder g)
    (forms : row G B F g)
    (charts : Invariant G B F → ∀ i, i ≠ root g → data F g i (v i))
    (crossings : Invariant G B F → contactLaw g v s)
    (lines : Nat.card (ConjClasses G) = Nat.card {i : g.V // i ≠ root g} + 1)
    (characters : Nat.card (Irr ℂ G) = Nat.card (ConjClasses G)) :
    Invariant G B F ∧
    IsIso (small g).m (remove g.m (root g)) ∧
    weights g v = g.δ ∧ net g s = g.m ∧
    (∀ i, 2 * weights g v i = ∑ j, net g s i j * weights g v j) ∧
    (∃ e : g.V ≃ Irr ℂ G, e (root g) = triv ∧
      (∀ i j, mult G (e i) (e j) = net g s i j) ∧ (∀ i, deg (e i) = weights g v i)) ∧
    IsIso (remove g.m (root g)) (remove (mult G) triv) := by
  have inv := invariant_of_row G B F g forms
  obtain ⟨wv, ns⟩ := extension g v s (fun i hi => derive forms (charts inv i hi)) (crossings inv)
  have size : Nat.card (Irr ℂ G) = Fintype.card g.V := by
    rw [characters, lines, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun i => i = root g), Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨root g⟩)
  have mass : Nat.card G = order g := by rw [groupSize]; cases g <;> rfl
  obtain ⟨e, he, edges, degrees⟩ := matchGraph G g size mass
  refine ⟨inv, remove_one g _ (one g), wv, ns, ?_, ?_, ?_⟩
  · rw [wv, ns]
    exact g.balance
  · rw [wv, ns]
    exact ⟨e, he, edges, degrees⟩
  · have h (i) : i ≠ root g ↔ e i ≠ triv := by rw [← he, e.injective.ne_iff]
    exact ⟨e.subtypeEquiv h, fun i j => edges i.val j.val⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.McKay

