import Arche.Lessons.Next.N11Rows.SurfaceCounts
import Arche.Lessons.SurfaceWords.SurfaceList

/-!
`grp.rows.surfaces`: Step 3 of the proof, the homomorphisms from the fundamental groups of the surfaces, and
the whole statement. The surface `Surface W` is the polygon whose border is glued along the word `W`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.Surfaces
open MulOpposite
open Arche.Lessons.SurfaceWords.VanKampen Arche.Lessons.SurfaceWords.Discs
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open Arche.Lessons.SurfaceWords.WordGroup Arche.Lessons.SurfaceWords.Classification
open Arche.Lessons.SurfaceWords.CornerCount
open Arche.Lessons.SurfaceWords.NormalForm Arche.Lessons.SurfaceWords.SurfaceList
open Coefficient SurfaceCounts

variable {G : Type*} [Group G]

/-- After the gluing all corners are one point. -/
lemma one_corner {W : Word ℕ} (h : V W = 1) : (poly W).OneCorner := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp h
  refine (oneCorner_poly W).mpr ⟨p, fun i hi => ?_⟩
  have : (poly W).pt (circ W.length i) ∈ corners W := ⟨⟨i, hi⟩, rfl⟩
  rwa [hp] at this

/-- A homomorphism from the fundamental group is a choice of images of the letters for which the word
becomes `e`. -/
lemma homs {W : Word ℕ} (hW : W ≠ []) (h : V W = 1) (x : Surface W) :
    Nat.card (FundamentalGroup (Surface W) x →* G) =
      Nat.card {f : Letters W → G // FreeGroup.lift f (word W) = 1} := by
  obtain ⟨-, -, e, -⟩ := presentation hW (one_corner h)
  have e' : FundamentalGroup (Surface W) x ≃* PresentedGroup {word W} :=
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (corner' W 0)).trans
      (MulEquiv.inv' _)).trans e
  rw [Nat.card_congr (e'.monoidHomCongrLeftEquiv (N := G))]
  refine Nat.card_congr ⟨fun φ => ⟨fun a => φ (PresentedGroup.of a), ?_⟩,
    fun f => PresentedGroup.toGroup (f := f.1) (by rintro _ rfl; exact f.2), fun φ => ?_, fun f => ?_⟩
  · have : FreeGroup.lift (fun a => φ (PresentedGroup.of a)) = φ.comp (PresentedGroup.mk {word W}) :=
      FreeGroup.ext_hom _ _ fun a => by simp [PresentedGroup.of]
    rw [this, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
  · exact PresentedGroup.ext fun a => PresentedGroup.toGroup.of _
  · exact Subtype.ext (funext fun a => PresentedGroup.toGroup.of _)

/-- The product of the images of the letters along a word. -/
def along (F : ℕ → G) (W : Word ℕ) : G := (W.map fun x => if x.2 then F x.1 else (F x.1)⁻¹).prod

lemma lift_word {W : Word ℕ} (f : Letters W → G) (F : ℕ → G) (hF : ∀ a, f a = F a.1) :
    FreeGroup.lift f (word W) = along F W := by
  rw [word, FreeGroup.lift_mk, List.map_ofFn, along]
  congr 1
  conv_rhs => rw [← List.ofFn_getElem (xs := W), List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply, hF]
  change (bif W[i].2 then F W[i].1 else (F W[i].1)⁻¹) = _
  cases W[i].2 <;> rfl

lemma letters_handles {g a : ℕ} (h : a < 2 * g) :
    a ∈ Set.range fun i : Fin (handles g).length => (handles g)[i].1 := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem_handles.mpr h : (a, true) ∈ handles g)
  exact ⟨⟨i, hi⟩, congrArg Prod.fst e⟩

lemma letters_crosscaps {k a : ℕ} (h : a < k) :
    a ∈ Set.range fun i : Fin (crosscaps k).length => (crosscaps k)[i].1 := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem_crosscaps.mpr ⟨h, rfl⟩ : (a, true) ∈ crosscaps k)
  exact ⟨⟨i, hi⟩, congrArg Prod.fst e⟩

lemma lt_handles {g : ℕ} (a : Letters (handles g)) : a.1 < 2 * g := by
  obtain ⟨a, i, rfl⟩ := a
  exact mem_handles.mp (List.getElem_mem i.2)

lemma lt_crosscaps {k : ℕ} (a : Letters (crosscaps k)) : a.1 < k := by
  obtain ⟨a, i, rfl⟩ := a
  exact (mem_crosscaps.mp (List.getElem_mem i.2)).1

/-- The letter `2i` goes to `xᵢ` and the letter `2i + 1` to `yᵢ`. -/
def pairs {g : ℕ} (p : Fin g → G × G) (a : ℕ) : G :=
  if h : a / 2 < g then if a % 2 = 0 then (p ⟨a / 2, h⟩).1 else (p ⟨a / 2, h⟩).2 else 1

/-- The letter `i` goes to `xᵢ`. -/
def singles {k : ℕ} (x : Fin k → G) (a : ℕ) : G := if h : a < k then x ⟨a, h⟩ else 1

/-- The word of the sphere with `g` handles becomes a product of commutators. -/
lemma along_handles {g : ℕ} (p : Fin g → G × G) :
    along (pairs p) (handles g) = (List.ofFn fun i => comm (p i)).prod := by
  rw [along, handles, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have h1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
  have h2 : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  simp [pairs, SurfaceCounts.comm, h1, mul_assoc]

/-- The word of the sphere with `k` crosscaps becomes a product of squares. -/
lemma along_crosscaps {k : ℕ} (x : Fin k → G) :
    along (singles x) (crosscaps k) = (List.ofFn fun i => x i ^ 2).prod := by
  rw [along, crosscaps, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [singles, sq]

/-- The homomorphisms from the group of the sphere with `g` handles are counted in (a). -/
theorem homs_handles {g : ℕ} (hg : 1 ≤ g) (x : Surface (handles g)) :
    Nat.card (FundamentalGroup (Surface (handles g)) x →* G) = handleCount G g := by
  rw [homs (isWord_handles hg).1 (V_handles hg)]
  let e : (Letters (handles g) → G) ≃ (Fin g → G × G) :=
    { toFun := fun f i => (f ⟨2 * i, letters_handles (by omega)⟩, f ⟨2 * i + 1, letters_handles (by omega)⟩)
      invFun := fun p a => pairs p a.1
      left_inv := fun f => funext fun a => by
        have h := lt_handles a
        have h' : a.1 / 2 < g := by omega
        simp only [pairs, h', dite_true]
        split_ifs with c
        · exact congrArg f (Subtype.ext (by change 2 * (a.1 / 2) = a.1; omega))
        · exact congrArg f (Subtype.ext (by change 2 * (a.1 / 2) + 1 = a.1; omega))
      right_inv := fun p => funext fun i => by
        have h1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
        have h2 : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
        simp [pairs, h1, h2] }
  refine Nat.card_congr (e.subtypeEquiv fun f => ?_)
  rw [lift_word f (pairs (e f)) fun a => (congrFun (e.left_inv f) a).symm, along_handles]

/-- The homomorphisms from the group of the sphere with `k` crosscaps are counted in (b). -/
theorem homs_crosscaps {k : ℕ} (hk : 1 ≤ k) (x : Surface (crosscaps k)) :
    Nat.card (FundamentalGroup (Surface (crosscaps k)) x →* G) = squareCount G k := by
  rw [homs (isWord_crosscaps hk).1 (V_crosscaps hk)]
  let e : (Letters (crosscaps k) → G) ≃ (Fin k → G) :=
    { toFun := fun f i => f ⟨i, letters_crosscaps i.2⟩
      invFun := fun p a => singles p a.1
      left_inv := fun f => funext fun a => dite_eq_left (lt_crosscaps a)
      right_inv := fun p => funext fun i => by simp [singles] }
  refine Nat.card_congr (e.subtypeEquiv fun f => ?_)
  rw [lift_word f (singles (e f)) fun a => (congrFun (e.left_inv f) a).symm, along_crosscaps]

/-- Certifies `grp.rows.surfaces.proof`. Parts (a) and (b), for a complete list `τ` of irreducible
representations; the numbers of homomorphisms from the fundamental groups; the two groups with eight
elements. -/
theorem surfaces :
    (∀ {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι] {X : ι → Type*}
      [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, FiniteDimensional ℂ (X j)]
      {τ : ∀ j, Representation ℂ G (X j)}, Complete τ →
      (∀ g ≥ 1,
        (Nat.card {p : Fin g → G × G //
            (List.ofFn fun i => (p i).1 * (p i).2 * (p i).1⁻¹ * (p i).2⁻¹).prod = 1} : ℂ) =
          Nat.card G * ∑ j, ((Nat.card G : ℂ) / (τ j).character 1) ^ (2 * g - 2)) ∧
      ∀ k ≥ 1,
        (Nat.card {x : Fin k → G // (List.ofFn fun i => x i ^ 2).prod = 1} : ℂ) =
          (Nat.card G : ℂ) ^ (k - 1) *
            ∑ j, ((Nat.card G : ℂ)⁻¹ * ∑ g, (τ j).character (g ^ 2)) ^ k *
              (τ j).character 1 ^ (2 - (k : ℤ))) ∧
    (∀ {G : Type*} [Group G] [Finite G],
      (∀ g ≥ 1, ∀ x : Surface (handles g),
        Nat.card (FundamentalGroup (Surface (handles g)) x →* G) = handleCount G g) ∧
      ∀ k ≥ 1, ∀ x : Surface (crosscaps k),
        Nat.card (FundamentalGroup (Surface (crosscaps k)) x →* G) = squareCount G k) ∧
    (∀ g ≥ 1, handleCount (DihedralGroup 4) g = handleCount (QuaternionGroup 2) g) ∧
    (∀ k ≥ 1, Even k → squareCount (DihedralGroup 4) k = squareCount (QuaternionGroup 2) k) ∧
    squareCount (DihedralGroup 4) 3 = 288 ∧ squareCount (QuaternionGroup 2) 3 = 224 :=
  ⟨fun H => ⟨fun _ hg => handle_formula H hg, fun _ hk => crosscap_formula H hk⟩,
    ⟨fun _ hg x => homs_handles hg x, fun _ hk x => homs_crosscaps hk x⟩, eight⟩

end Arche.Lessons.Next.N11Rows.Surfaces
