import Mathlib

namespace Arche.Lessons.Astra.ClaimsRotations1.Folded
noncomputable section
open Real Finset MulAction
open scoped EuclideanGeometry ComplexConjugate

/-- A polygon, cut into triangles from the chosen interior point.  Each corner
is also the label of the outgoing side.  Straight subdivision points are allowed. -/
structure Fan (D : Type) [Fintype D] where
  x : ℂ
  point : D → ℂ
  next : Equiv.Perm D
  edge : ∀ i, point (next i) ≠ point i
  around : ∑ i, ∠ (point (next i)) x (point i) = 2*π

variable {D : Type} [Fintype D]

def Fan.angle (P : Fan D) (i : D) : ℝ :=
  ∠ P.x (P.point i) (P.point (P.next i)) + ∠ (P.point (P.next.symm i)) (P.point i) P.x

lemma polygon (P : Fan D) : ∑ i, P.angle i = ((Fintype.card D : ℝ) - 2)*π := by
  have h := sum_congr (s₁ := univ) rfl fun i _ =>
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi P.x (P.edge i)
  have e := Equiv.sum_comp P.next
    (fun i => ∠ (P.point (P.next.symm i)) (P.point i) P.x)
  simp only [Equiv.symm_apply_apply] at e
  rw [sum_add_distrib,sum_add_distrib,P.around,sum_const,card_univ,nsmul_eq_mul] at h
  simp only [Fan.angle,sum_add_distrib,← e]
  linarith

variable {G : Type} [Group G] [MulAction G ℂ]
variable {A B E J : Type} [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- The incidence data after folding a fundamental cell. A and B label the
interior and border vertices. Each paired edge E occurs twice, each mirror
side J once. Endpoint incidences use both ends even at loops. The last field
says the incident translates tile a full angle at each representative. -/
structure Cell (G : Type) [Group G] [MulAction G ℂ] (D A B E J : Type)
    [Fintype D] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] extends Fan D where
  sign : G →* ℤˣ
  motion : ∀ g : G, ∃ u v : ℂ, ‖u‖ = 1 ∧
    ∀ z : ℂ, g • z = u*(if sign g = 1 then z else conj z) + v
  base : ∀ g : G, g • x = x → g = 1
  tidy : ∀ z : ℂ, ∀ R : ℝ, {g : G | dist (g • z) z < R}.Finite
  vertex : D → A ⊕ B
  rep : A ⊕ B → ℂ
  represent : ∀ i v, vertex i = v ↔ ∃ g : G, g • point i = rep v
  side : ((E × Bool) ⊕ J) ≃ D
  glued : ∀ e : E, ∃ g : G, ∀ b : Bool, ∃ c : Bool,
    g • point (if b then next (side (.inl (e,true))) else side (.inl (e,true))) =
      point (if c then next (side (.inl (e,false))) else side (.inl (e,false)))
  boundary : (J × Bool) ≃ (B × Bool)
  ends : ∀ j b, vertex (if b then next (side (.inr j)) else side (.inr j)) =
    .inr (boundary (j,b)).1
  mirror : ∀ j, ∃ g : G, sign g ≠ 1 ∧
    ∀ b : Bool, let i := if b then next (side (.inr j)) else side (.inr j)
                g • point i = point i
  inside : ∀ a : A, ∀ g : G, g • rep (.inl a) = rep (.inl a) → sign g = 1
  lifts : (A ⊕ B) → D → Finset G
  lift_iff : ∀ v i g, g ∈ lifts v i ↔ g • point i = rep v
  fill : ∀ v, ∑ i ∈ univ.filter (fun i => vertex i = v),
    ∑ _g ∈ lifts v i, toFan.angle i = 2*π

variable (P : Cell G D A B E J)

abbrev Stab (v : A ⊕ B) := stabilizer G (P.rep v)

lemma finite (v : A ⊕ B) : Finite (Stab P v) := by
  apply Set.finite_coe_iff.mpr
  apply (P.tidy (P.rep v) 1).subset
  intro g h
  change dist (g • P.rep v) (P.rep v) < 1
  rw [show g • P.rep v = P.rep v from h, dist_self]
  norm_num

def turns (v : A ⊕ B) := Nat.card {g : Stab P v // P.sign g.val = 1}
def mirrors (v : A ⊕ B) := Nat.card {g : Stab P v // P.sign g.val ≠ 1}

lemma split_stab (v : A ⊕ B) :
    Nat.card (Stab P v) = turns P v + mirrors P v := by
  let := finite P v
  rw [turns,mirrors,← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun g : Stab P v => P.sign g.val = 1)).symm

lemma inner (a : A) : Nat.card (Stab P (.inl a)) = turns P (.inl a) := by
  rw [split_stab,mirrors]
  let : IsEmpty {g : Stab P (.inl a) // P.sign g.val ≠ 1} :=
    ⟨fun g => g.property (P.inside a _ g.val.property)⟩
  simp

lemma boundary_mirror (b : B) : ∃ g : Stab P (.inr b), P.sign g.val ≠ 1 := by
  obtain ⟨⟨j,t⟩,e⟩ := P.boundary.surjective (b,true)
  obtain ⟨r,hr,hfix⟩ := P.mirror j
  have link := P.ends j t
  rw [e] at link
  obtain ⟨g,hg⟩ := (P.represent _ _).mp link
  refine ⟨⟨g*r*g⁻¹,?_⟩,?_⟩
  · rw [mem_stabilizer_iff,← hg,mul_smul,inv_smul_smul,mul_smul,hfix t]
  · change P.sign (g*r*g⁻¹) ≠ 1
    rwa [map_mul,map_mul,map_inv,mul_comm (P.sign g),mul_inv_cancel_right]

lemma outer (b : B) : Nat.card (Stab P (.inr b)) = 2 * mirrors P (.inr b) := by
  obtain ⟨r,hr⟩ := boundary_mirror P b
  let v : A ⊕ B := .inr b
  have e : turns P v = mirrors P v := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun a : {g : Stab P v // P.sign g.val = 1} =>
        (⟨r*a.val,?_⟩ : {g : Stab P v // P.sign g.val ≠ 1})) ⟨?_,?_⟩)
    · change P.sign (r.val*a.val.val) ≠ 1
      rwa [map_mul,a.property,mul_one]
    · intro a c h
      exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    · intro a
      have ea := (Int.units_eq_one_or _).resolve_left a.property
      have er := (Int.units_eq_one_or _).resolve_left hr
      refine ⟨⟨r⁻¹*a.val,?_⟩,Subtype.ext (mul_inv_cancel_left _ _)⟩
      change P.sign (r.val⁻¹*a.val.val) = 1
      rw [map_mul,map_inv,ea,er,inv_mul_cancel]
  rw [split_stab,e,two_mul]

/-- Translates meeting the vertex at a prescribed corner form a stabilizer coset. -/
lemma copies (v : A ⊕ B) (i : D) (hi : P.vertex i = v) :
    (P.lifts v i).card = Nat.card (Stab P v) := by
  obtain ⟨g,hg⟩ := (P.represent i v).mp hi
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun h : Stab P v =>
    (⟨h.val*g, (P.lift_iff v i _).mpr ?_⟩ : ↥(P.lifts v i))) ⟨?_,?_⟩)
  · rw [mul_smul,hg]; exact h.property
  · intro a b h
    exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  · intro a
    refine ⟨⟨a.val*g⁻¹,?_⟩,Subtype.ext (inv_mul_cancel_right _ _)⟩
    rw [mem_stabilizer_iff, mul_smul, ← hg, inv_smul_smul, hg]
    exact (P.lift_iff v i _).mp a.property

lemma corner (v : A ⊕ B) :
    ∑ i ∈ univ.filter (fun i => P.vertex i = v), P.toFan.angle i =
      2*π / Nat.card (Stab P v) := by
  let := finite P v
  have pos : (0 : ℝ) < Nat.card (Stab P v) := by exact_mod_cast Nat.card_pos
  rw [eq_div_iff pos.ne',sum_mul,← P.fill v]
  apply sum_congr rfl
  intro i hi
  rw [sum_const,nsmul_eq_mul,copies P v i (mem_filter.mp hi).2,mul_comm]

variable [Fintype E] [Fintype J]

include P in
lemma sides : Fintype.card D = 2 * Fintype.card E + Fintype.card B := by
  have e := Fintype.card_congr P.boundary
  have s := Fintype.card_congr P.side
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum] at e s
  omega

/-- The folded cell has one face.  Ordinary vertices cost zero. -/
theorem certificate :
    (∑ a : A, (1 - 1/(turns P (.inl a) : ℝ))) +
    (∑ b : B, (1 - 1/(mirrors P (.inr b) : ℝ))/2) =
      (Fintype.card (A ⊕ B) : ℝ) - Fintype.card (E ⊕ J) + 1 := by
  have e := Fintype.card_congr P.boundary
  simp only [Fintype.card_prod,Fintype.card_bool] at e
  have ej : Fintype.card J = Fintype.card B := by omega
  have angles := (sum_fiberwise univ P.vertex P.toFan.angle).trans (polygon P.toFan)
  simp_rw [corner P] at angles
  rw [Fintype.sum_sum_type,sides P] at angles
  simp_rw [inner P,outer P] at angles
  have norm (t : ℕ) : 2*π / (t:ℝ) = 2*π * (1/t) := by ring
  have half (t : ℕ) : 2*π / ((↑(2*t) : ℝ)) = π * (1/t) := by
    push_cast; rw [div_mul_eq_div_div]; ring
  simp_rw [half,norm,← mul_sum] at angles
  push_cast at angles
  rw [← sum_div,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,Fintype.card_sum,Fintype.card_sum,ej]
  push_cast
  apply mul_left_cancel₀ Real.pi_pos.ne'
  linear_combination -1/2 * angles

end
end Arche.Lessons.Astra.ClaimsRotations1.Folded
