import Arche.Lessons.Graphs.Genus

/-! In genus zero every circulation is a difference of heights of the faces. This is step 1 of the
proof about flows in the plane.
A map is a pair of permutations `σ, α` of the darts; its vertices, edges and faces are the cycles of
`σ`, `α` and `σ * α`, counted by `Graphs.Genus.z`. -/

namespace Arche.Lessons.NetworkFlows.Heights
open Finset Equiv Equiv.Perm Module Arche.Lessons.Graphs.Genus

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The set of the cycles of a permutation. -/
abbrev Cyc (p : Perm D) := Quotient (SameCycle.setoid p)

/-- The cycle that contains `d`. -/
def cyc (p : Perm D) (d : D) : Cyc p := Quotient.mk _ d

noncomputable instance (p : Perm D) : Fintype (Cyc p) := Fintype.ofFinite _
noncomputable instance (p : Perm D) : DecidableEq (Cyc p) := Classical.decEq _

omit [Fintype D] [DecidableEq D] in
lemma cyc_eq {p : Perm D} {x y : D} : cyc p x = cyc p y ↔ p.SameCycle x y := Quotient.eq

omit [Fintype D] [DecidableEq D] in
lemma cyc_apply (p : Perm D) (d : D) : cyc p (p d) = cyc p d :=
  cyc_eq.mpr (SameCycle.refl p d).apply_left

/-- The number of cycles in the sense of `Graphs.Genus`. -/
lemma card_cyc (p : Perm D) : Fintype.card (Cyc p) = z p := by
  have : univ.image (rep p) = univ.image (Quotient.out : Cyc p → D) := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨a, h⟩ => ⟨cyc p a, h⟩, fun ⟨a, h⟩ => ⟨a.out, by rw [← h, rep, Quotient.out_eq]⟩⟩
  rw [z, num, this, card_image_of_injective _ Quotient.out_injective, card_univ]

/-- A map of genus zero: `V - E + F = 2`. -/
structure PlaneMap (σ α : Perm D) : Prop where
  square : α ^ 2 = 1
  free : ∀ d, α d ≠ d
  connected : TransitivePair σ α
  genus : (z σ : ℤ) - z α + z (σ * α) = 2

variable {σ α : Perm D}

/-- The sum of `h` over the darts at the vertex `x`. -/
noncomputable def at' (h : D → ℝ) (x : Cyc σ) : ℝ := ∑ d with cyc σ d = x, h d

/-- Functions with `h(αd) = -h(d)`. -/
def Odd' (α : Perm D) : Submodule ℝ (D → ℝ) where
  carrier := {h | ∀ d, h (α d) = -h d}
  add_mem' ha hb d := by simp only [Pi.add_apply, ha d, hb d]; ring
  zero_mem' d := by simp
  smul_mem' r h hh d := by simp only [Pi.smul_apply, hh d, smul_neg]

/-- The sums at the vertices, as a linear map. -/
noncomputable def sums (σ : Perm D) : (D → ℝ) →ₗ[ℝ] (Cyc σ → ℝ) where
  toFun h x := at' h x
  map_add' a b := by ext x; simp [at', sum_add_distrib]
  map_smul' r a := by ext x; simp [at', mul_sum]

/-- Circulations. -/
def Circulation (σ α : Perm D) (h : D → ℝ) : Prop :=
  (∀ d, h (α d) = -h d) ∧ ∀ x : Cyc σ, at' h x = 0

/-- The face of a dart. -/
abbrev face (σ α : Perm D) (d : D) : Cyc (σ * α) := cyc (σ * α) d

/-- The differences of the heights `p` of the faces. -/
def delta (σ α : Perm D) : (Cyc (σ * α) → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun p d := p (face σ α d) - p (face σ α (α d))
  map_add' a b := by ext d; simp only [Pi.add_apply]; ring
  map_smul' r a := by ext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype D] [DecidableEq D] in
lemma invol (sq : α ^ 2 = 1) (d : D) : α (α d) = d := by
  rw [← Perm.mul_apply, ← pow_two, sq, Perm.one_apply]

omit [Fintype D] [DecidableEq D] in
/-- `F(αd) = F(σd)`, because `φ(αd) = σ(d)`. -/
lemma face_turn (sq : α ^ 2 = 1) (d : D) : face σ α (α d) = face σ α (σ d) := by
  have h := cyc_apply (σ * α) (α d)
  rw [Perm.mul_apply, invol sq] at h
  exact h.symm

omit [DecidableEq D] in
/-- The functions `δp` are circulations. -/
lemma delta_circulation (sq : α ^ 2 = 1) (p : Cyc (σ * α) → ℝ) :
    Circulation σ α (delta σ α p) := by
  constructor
  · intro d
    change p _ - p (face σ α (α (α d))) = -(p _ - p _)
    rw [invol sq]; ring
  · intro x
    change ∑ d with cyc σ d = x, (p (face σ α d) - p (face σ α (α d))) = 0
    rw [sum_sub_distrib, sub_eq_zero]
    symm
    refine sum_bij (fun d _ => σ d) (fun d hd => ?_) (fun _ _ _ _ e => σ.injective e)
      (fun d hd => ⟨σ.symm d, ?_, by simp⟩) (fun d _ => by rw [face_turn sq])
    · simpa [cyc_apply] using hd
    · have := cyc_apply σ (σ.symm d)
      rw [Equiv.apply_symm_apply] at this
      simpa [← this] using hd

omit [Fintype D] [DecidableEq D] in
/-- What does not change under `σ` and `α` is constant. -/
lemma constant (conn : TransitivePair σ α) {β : Type*} {q : D → β} (h1 : ∀ d, q (σ d) = q d)
    (h2 : ∀ d, q (α d) = q d) (x y : D) : q x = q y := by
  induction conn x y with
  | refl => rfl
  | tail _ step ih => rcases step with rfl | rfl <;> simp [h1, h2, ih]

omit [Fintype D] [DecidableEq D] in
/-- If `δp = 0`, then `p` is constant. -/
lemma delta_zero (sq : α ^ 2 = 1) (conn : TransitivePair σ α) {p : Cyc (σ * α) → ℝ}
    (h : delta σ α p = 0) (u w : Cyc (σ * α)) : p u = p w := by
  have flip (d : D) : p (face σ α (α d)) = p (face σ α d) :=
    (sub_eq_zero.mp (congrFun h d)).symm
  induction u using Quotient.inductionOn with | _ x =>
  induction w using Quotient.inductionOn with | _ y =>
  exact constant conn (q := fun d => p (face σ α d))
    (fun d => by rw [← face_turn sq, flip]) flip x y

/-- The functions `δp` form a space of dimension at least `F - 1`. -/
lemma rank_delta (sq : α ^ 2 = 1) (conn : TransitivePair σ α) :
    z (σ * α) ≤ finrank ℝ (LinearMap.range (delta σ α)) + 1 := by
  have total := (delta σ α).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, card_cyc] at total
  have : finrank ℝ (LinearMap.ker (delta σ α)) ≤ 1 := by
    apply finrank_le_one (⟨fun _ => 1, by ext d; simp [delta]⟩ : LinearMap.ker (delta σ α))
    intro p
    by_cases ne : Nonempty (Cyc (σ * α))
    · obtain ⟨w⟩ := ne
      refine ⟨p.1 w, Subtype.ext (funext fun u => ?_)⟩
      simpa using delta_zero sq conn (LinearMap.mem_ker.mp p.2) w u
    · exact ⟨0, Subtype.ext (funext fun u => (ne ⟨u⟩).elim)⟩
  omega

/-- The function with `1` at `d`, `-1` at `αd` and `0` elsewhere. -/
def unit (α : Perm D) (d : D) : D → ℝ := Pi.single d 1 - Pi.single (α d) 1

omit [Fintype D] in
lemma unit_odd (sq : α ^ 2 = 1) (d : D) : unit α d ∈ Odd' α := by
  intro x
  have e : α x = d ↔ x = α d := ⟨fun h => by rw [← h, invol sq], fun h => by rw [h, invol sq]⟩
  simp only [unit, Pi.sub_apply, Pi.single_apply, e, α.injective.eq_iff]
  ring

/-- Functions with `h(αd) = -h(d)` are given by one value on each edge. -/
lemma dim_odd : finrank ℝ (Odd' α) ≤ z α := by
  let R : Odd' α →ₗ[ℝ] (Cyc α → ℝ) :=
    { toFun := fun h x => h.1 x.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    ext d
    have abs : |h.1 (cyc α d).out| = |h.1 d| := by
      obtain ⟨i, hi⟩ := (cyc_eq.mp (Quotient.out_eq (cyc α d))).symm.exists_nat_pow_eq
      rw [← hi]
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Perm.mul_apply, h.2, abs_neg, ih]
    rw [show h.1 (cyc α d).out = 0 from congrFun hh _, abs_zero] at abs
    exact abs_eq_zero.mp abs.symm
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [finrank_fintype_fun_eq_card, card_cyc] at this

lemma sums_unit (d : D) (x : Cyc σ) : sums σ (unit α d) x =
    (if cyc σ d = x then 1 else 0) - if cyc σ (α d) = x then 1 else 0 := by
  change (∑ e with cyc σ e = x, unit α d e) = _
  simp [unit, sum_sub_distrib, Pi.single_apply, sum_ite_eq']

/-- The image of `L` has dimension at least `V - 1`: only constant functions `q` on the vertices
satisfy `∑ q(x) L(h)(x) = 0` for all `h`. -/
lemma rank_sums (sq : α ^ 2 = 1) (conn : TransitivePair σ α) :
    z σ ≤ finrank ℝ (LinearMap.range ((sums σ).domRestrict (Odd' α))) + 1 := by
  let L := (sums σ).domRestrict (Odd' α)
  have total := L.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    finrank_fintype_fun_eq_card, card_cyc] at total
  have : finrank ℝ (LinearMap.ker L.dualMap) ≤ 1 := by
    let one : Dual ℝ (Cyc σ → ℝ) := ∑ x, LinearMap.proj x
    have edge (Λ : Dual ℝ (Cyc σ → ℝ)) (h : Λ ∈ LinearMap.ker L.dualMap) (d : D) :
        Λ (Pi.single (cyc σ (α d)) 1) = Λ (Pi.single (cyc σ d) 1) := by
      have k := LinearMap.congr_fun (LinearMap.mem_ker.mp h) ⟨unit α d, unit_odd sq d⟩
      have e : L ⟨unit α d, unit_odd sq d⟩ =
          Pi.single (cyc σ d) 1 - Pi.single (cyc σ (α d)) 1 := by
        ext x
        change sums σ (unit α d) x = _
        rw [sums_unit]
        simp [Pi.single_apply, eq_comm]
      change Λ (L _) = 0 at k
      rw [e, map_sub, sub_eq_zero] at k
      exact k.symm
    have same (Λ : Dual ℝ (Cyc σ → ℝ)) (h : Λ ∈ LinearMap.ker L.dualMap) (x y : Cyc σ) :
        Λ (Pi.single x 1) = Λ (Pi.single y 1) := by
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      exact constant conn (q := fun d => Λ (Pi.single (cyc σ d) 1))
        (fun d => by rw [cyc_apply]) (edge Λ h) x y
    have oneKer : one ∈ LinearMap.ker L.dualMap := by
      rw [LinearMap.mem_ker]
      ext h
      change one (sums σ h.1) = 0
      have : one (sums σ h.1) = ∑ d, h.1 d := by
        simp only [one, LinearMap.sum_apply, LinearMap.proj_apply]
        exact sum_fiberwise univ (cyc σ) h.1
      rw [this]
      have flip : ∑ d, h.1 (α d) = ∑ d, h.1 d := Equiv.sum_comp α h.1
      simp only [h.2 _, sum_neg_distrib] at flip
      linarith
    apply finrank_le_one (⟨one, oneKer⟩ : LinearMap.ker L.dualMap)
    rintro ⟨Λ, h⟩
    by_cases ne : Nonempty (Cyc σ)
    · obtain ⟨w⟩ := ne
      refine ⟨Λ (Pi.single w 1), Subtype.ext (LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_)⟩
      change Λ (Pi.single w 1) * one (Pi.single x 1) = Λ (Pi.single x 1)
      rw [same Λ h x w]
      simp [one, LinearMap.sum_apply, Pi.single_apply]
    · exact ⟨0, Subtype.ext (LinearMap.pi_ext' fun x => (ne ⟨x⟩).elim)⟩
  change z σ ≤ finrank ℝ (LinearMap.range L) + 1
  omega

/-- Step 1. The circulations are exactly the functions `δp`, by comparing dimensions. -/
theorem heights (M : PlaneMap σ α) (h : D → ℝ) :
    Circulation σ α h ↔ ∃ p, delta σ α p = h := by
  refine ⟨fun hh => ?_, fun ⟨p, e⟩ => e ▸ delta_circulation M.square p⟩
  let L := (sums σ).domRestrict (Odd' α)
  let C : Submodule ℝ (D → ℝ) := (LinearMap.ker L).map (Odd' α).subtype
  have memC (h : D → ℝ) : h ∈ C ↔ Circulation σ α h := by
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, fun x => congrFun (LinearMap.mem_ker.mp hg) x⟩
    · exact fun k => ⟨⟨h, k.1⟩, LinearMap.mem_ker.mpr (funext k.2), rfl⟩
  have sub : LinearMap.range (delta σ α) ≤ C := by
    rintro _ ⟨p, rfl⟩
    exact (memC _).mpr (delta_circulation M.square p)
  have dimC : finrank ℝ C = finrank ℝ (LinearMap.ker L) :=
    Submodule.finrank_map_subtype_eq _ _
  have total := L.finrank_range_add_finrank_ker
  have : z σ ≤ finrank ℝ (LinearMap.range L) + 1 := rank_sums M.square M.connected
  have := rank_delta M.square M.connected
  have := dim_odd (α := α)
  have := M.genus
  have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [dimC]; omega)
  have k := (memC h).mpr hh
  rw [← eq] at k
  exact k

end Arche.Lessons.NetworkFlows.Heights
