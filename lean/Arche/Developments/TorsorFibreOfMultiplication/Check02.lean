import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check02

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-02`.

The fibre `F_g` is the set of expressions `(h, k)` of `g` with `h ∈ H`, `k ∈ K`, `h k = g`.
Four candidate rules for `x ∈ H ∩ K`:
(a) `(h x, x⁻¹ k)`, (b) `(h x⁻¹, x k)`, (c) `(x h, k x⁻¹)`, (d) `(h x, x k)`.
Claimed: (b) is a left action on `F_g` in every group. (a) stays in `F_g` and fixes with `x = 1`,
but `x · (y · p) = (y x) · p`, and the composition law fails in `S₃` (with `H = K = ⊤`).
(c) and (d) leave `F_g` in `S₃` (with `H = K = ⊤`).

Conventions: `S₃ = Equiv.Perm (Fin 3)`, points `0 1 2` stand for `1 2 3`, `(1 2) = swap 0 1`,
`(1 3) = swap 0 2`, `(1 2 3) = finRotate 3`; `⊤` is the whole group.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The fibre `F_g`. -/
def fibre {G : Type} [Group G] (H K : Subgroup G) (g : G) : Set (G × G) :=
  {p | p.1 ∈ H ∧ p.2 ∈ K ∧ p.1 * p.2 = g}

/-- Rule (a). -/
def ra {G : Type} [Group G] (x : G) (p : G × G) : G × G := (p.1 * x, x⁻¹ * p.2)
/-- Rule (b), the correct one. -/
def rb {G : Type} [Group G] (x : G) (p : G × G) : G × G := (p.1 * x⁻¹, x * p.2)
/-- Rule (c). -/
def rc {G : Type} [Group G] (x : G) (p : G × G) : G × G := (x * p.1, p.2 * x⁻¹)
/-- Rule (d). -/
def rd {G : Type} [Group G] (x : G) (p : G × G) : G × G := (p.1 * x, x * p.2)

theorem rb_mem {G : Type} [Group G] (H K : Subgroup G) (g : G) (x : G) (hx : x ∈ H ⊓ K)
    (p : G × G) (hp : p ∈ fibre H K g) : rb x p ∈ fibre H K g := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨H.mul_mem h1 (H.inv_mem hx.1), K.mul_mem hx.2 h2, ?_⟩
  simp only [rb]
  rw [← h3]; group

theorem rb_one {G : Type} [Group G] (p : G × G) : rb (1 : G) p = p := by
  simp [rb]

theorem rb_mul {G : Type} [Group G] (x y : G) (p : G × G) : rb x (rb y p) = rb (x * y) p := by
  simp only [rb, mul_inv_rev, Prod.mk.injEq]
  constructor <;> group

theorem ra_mem {G : Type} [Group G] (H K : Subgroup G) (g : G) (x : G) (hx : x ∈ H ⊓ K)
    (p : G × G) (hp : p ∈ fibre H K g) : ra x p ∈ fibre H K g := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨H.mul_mem h1 hx.1, K.mul_mem (K.inv_mem hx.2) h2, ?_⟩
  simp only [ra]
  rw [← h3]; group

theorem ra_one {G : Type} [Group G] (p : G × G) : ra (1 : G) p = p := by
  simp [ra]

theorem ra_mul {G : Type} [Group G] (x y : G) (p : G × G) : ra x (ra y p) = ra (y * x) p := by
  simp only [ra, mul_inv_rev, Prod.mk.injEq]
  constructor <;> group

/-- (a) fails the composition law in `S₃`: `H = K = ⊤`, `x = (1 2)`, `y = (1 3)`, `p = (1, 1)`. -/
theorem ra_not_action :
    ∃ (H K : Subgroup S3) (g : S3) (x y : S3), x ∈ H ⊓ K ∧ y ∈ H ⊓ K ∧ ∃ p ∈ fibre H K g,
      ra x (ra y p) ≠ ra (x * y) p := by
  refine ⟨⊤, ⊤, 1, Equiv.swap 0 1, Equiv.swap 0 2, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
    (1, 1), ⟨trivial, trivial, by simp⟩, ?_⟩
  simp only [ra]
  decide

/-- (c) leaves the fibre in `S₃`: `H = K = ⊤`, `g = (1 2)`, `p = (1, (1 2))`, `x = (1 3)`. -/
theorem rc_not_mem :
    ∃ (H K : Subgroup S3) (g : S3) (x : S3), x ∈ H ⊓ K ∧ ∃ p ∈ fibre H K g,
      rc x p ∉ fibre H K g := by
  refine ⟨⊤, ⊤, Equiv.swap 0 1, Equiv.swap 0 2, ⟨trivial, trivial⟩,
    (1, Equiv.swap 0 1), ⟨trivial, trivial, by simp⟩, ?_⟩
  rintro ⟨-, -, h⟩
  revert h
  simp only [rc]
  decide

/-- (d) leaves the fibre in `S₃`: `H = K = ⊤`, `g = 1`, `p = (1, 1)`, `x = (1 2 3)`. -/
theorem rd_not_mem :
    ∃ (H K : Subgroup S3) (g : S3) (x : S3), x ∈ H ⊓ K ∧ ∃ p ∈ fibre H K g,
      rd x p ∉ fibre H K g := by
  refine ⟨⊤, ⊤, 1, finRotate 3, ⟨trivial, trivial⟩,
    (1, 1), ⟨trivial, trivial, by simp⟩, ?_⟩
  rintro ⟨-, -, h⟩
  revert h
  simp only [rd]
  decide

/-- The certificate for check 02. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) (g : G),
      (∀ x ∈ H ⊓ K, ∀ p ∈ fibre H K g, rb x p ∈ fibre H K g) ∧
      (∀ p : G × G, rb (1 : G) p = p) ∧
      (∀ (x y : G) (p : G × G), rb x (rb y p) = rb (x * y) p)) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G) (g : G),
      (∀ x ∈ H ⊓ K, ∀ p ∈ fibre H K g, ra x p ∈ fibre H K g) ∧
      (∀ p : G × G, ra (1 : G) p = p) ∧
      (∀ (x y : G) (p : G × G), ra x (ra y p) = ra (y * x) p)) ∧
    (∃ (H K : Subgroup S3) (g : S3) (x y : S3), x ∈ H ⊓ K ∧ y ∈ H ⊓ K ∧ ∃ p ∈ fibre H K g,
      ra x (ra y p) ≠ ra (x * y) p) ∧
    (∃ (H K : Subgroup S3) (g : S3) (x : S3), x ∈ H ⊓ K ∧ ∃ p ∈ fibre H K g,
      rc x p ∉ fibre H K g) ∧
    (∃ (H K : Subgroup S3) (g : S3) (x : S3), x ∈ H ⊓ K ∧ ∃ p ∈ fibre H K g,
      rd x p ∉ fibre H K g) :=
  ⟨fun _ _ H K g => ⟨rb_mem H K g, rb_one, rb_mul⟩,
    fun _ _ H K g => ⟨ra_mem H K g, ra_one, ra_mul⟩,
    ra_not_action, rc_not_mem, rd_not_mem⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check02
