import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-!
# Centralisers and the centre: first facts

The centraliser of an element or of a set and the centre are first given as the sets of the prose
(`commutingWith`, `centralising`, `centralSet`), and the subgroup tests are carried out by hand.
From the sandwich proposition on, Mathlib's `Subgroup.centralizer` and `Subgroup.center` are used.
-/

namespace Arche.Lessons.GroupProofs.Cosets.CentraliserBasics

open Subgroup

variable {G : Type*} [Group G]

/-- The set `C_G(x)` of the elements commuting with `x`. -/
def commutingWith (x : G) : Set G := {g | g * x = x * g}

/-- The set `C_G(S)` of the elements commuting with every element of `S`. -/
def centralising (S : Set G) : Set G := {g | ∀ s ∈ S, g * s = s * g}

/-- The set of central elements of `G`. -/
def centralSet (G : Type*) [Group G] : Set G := {z | ∀ g : G, z * g = g * z}

/-- The subgroup test for the elements commuting with `x`. -/
def pointCentraliser (x : G) : Subgroup G where
  carrier := commutingWith x
  one_mem' := by
    change 1 * x = x * 1
    rw [one_mul, mul_one]
  mul_mem' {a b} ha hb := by
    change a * x = x * a at ha
    change b * x = x * b at hb
    change a * b * x = x * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    change a * x = x * a at ha
    change a⁻¹ * x = x * a⁻¹
    have h : a⁻¹ * (a * x) * a⁻¹ = a⁻¹ * (x * a) * a⁻¹ := by rw [ha]
    rw [inv_mul_cancel_left, mul_assoc, mul_inv_cancel_right] at h
    exact h.symm

theorem mem_pointCentraliser {x g : G} : g ∈ pointCentraliser x ↔ g * x = x * g := Iff.rfl

/-- grp.cosets.centraliser.proof-subgroup-test. The subgroup test by hand for one element; for a set
the intersection of the point centralisers; and `S ⊆ C_G(g)` gives `⟨S⟩ ⊆ C_G(g)`. -/
theorem centraliser_by_subgroup_test :
    (∀ x : G, ∃ C : Subgroup G, (C : Set G) = commutingWith x ∧ x ∈ C) ∧
    (∀ S : Set G, ∃ C : Subgroup G, (C : Set G) = centralising S) ∧
    centralising (∅ : Set G) = Set.univ ∧
    (∀ S : Set G, centralising S = centralising (closure S : Set G)) ∧
    (∀ (S : Set G) (H : Subgroup G), H = closure S →
      centralising (H : Set G) = ⋂ s ∈ S, commutingWith s) ∧
    (∀ S T : Set G, S ⊆ T → centralising T ⊆ centralising S) ∧
    (∀ (H : Subgroup G) (x : H),
      Subtype.val '' commutingWith x = commutingWith (x : G) ∩ (H : Set G)) := by
  have inter (S : Set G) : centralising S = ⋂ s ∈ S, commutingWith s := by
    ext g
    simp only [centralising, commutingWith, Set.mem_ofPred_eq, Set.mem_iInter]
  have mono (S T : Set G) (h : S ⊆ T) : centralising T ⊆ centralising S :=
    fun g hg s hs => hg s (h hs)
  have gen (S : Set G) : centralising S = centralising (closure S : Set G) := by
    apply Set.Subset.antisymm
    · intro g hg
      have incl : S ⊆ pointCentraliser g := fun s hs => (hg s hs).symm
      have all : closure S ≤ pointCentraliser g := (closure_le _).mpr incl
      exact fun s hs => (mem_pointCentraliser.mp (all hs)).symm
    · exact mono _ _ subset_closure
  refine ⟨fun x => ⟨pointCentraliser x, rfl, mem_pointCentraliser.mpr rfl⟩, fun S => ?_, ?_, gen,
    ?_, mono, ?_⟩
  · refine ⟨⨅ s ∈ S, pointCentraliser s, ?_⟩
    rw [inter]
    simp only [coe_iInf]
    rfl
  · exact Set.eq_univ_of_forall fun g s hs => hs.elim
  · rintro S H rfl
    rw [← gen, inter]
  · intro H x
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨congrArg Subtype.val hh, h.2⟩
    · rintro ⟨hg, hH⟩
      exact ⟨⟨g, hH⟩, Subtype.ext hg, rfl⟩

/-- The set of the elements whose conjugation fixes `x` is a subgroup, because `c_{gh} = c_g ∘ c_h`. -/
def fixingByConjugation (x : G) : Subgroup G where
  carrier := {g | MulAut.conj g x = x}
  one_mem' := by
    change MulAut.conj 1 x = x
    rw [map_one, MulAut.one_apply]
  mul_mem' {g h} hg hh := by
    change MulAut.conj g x = x at hg
    change MulAut.conj h x = x at hh
    change MulAut.conj (g * h) x = x
    rw [map_mul, MulAut.mul_apply, hh, hg]
  inv_mem' {g} hg := by
    change MulAut.conj g x = x at hg
    change MulAut.conj g⁻¹ x = x
    calc MulAut.conj g⁻¹ x = MulAut.conj g⁻¹ (MulAut.conj g x) := by rw [hg]
      _ = MulAut.conj (g⁻¹ * g) x := by rw [map_mul, MulAut.mul_apply]
      _ = x := by rw [inv_mul_cancel, map_one, MulAut.one_apply]

/-- grp.cosets.centraliser.proof-fixed-points-of-conjugation. `g` commutes with `x` exactly when
`c_g(x) = x`, and the maps `c_g` compose as the elements multiply. -/
theorem centraliser_by_fixed_points (x : G) :
    ∃ C : Subgroup G, (C : Set G) = commutingWith x := by
  refine ⟨fixingByConjugation x, ?_⟩
  ext g
  change MulAut.conj g x = x ↔ g * x = x * g
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]

/-- grp.cosets.centre.proof-subgroup-test-then-conjugate. The subgroup test by hand, then
`g h g⁻¹ = h` for central `h`. -/
theorem centre_properties :
    ∃ Z : Subgroup G, (Z : Set G) = centralSet G ∧ Z = center G ∧
      (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧
      Z.Normal ∧
      (∀ H : Subgroup G, H ≤ Z → H.Normal ∧ ∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H) ∧
      (Z = ⊤ ↔ ∀ a b : G, a * b = b * a) ∧
      (∀ z : G, z ∈ Z ↔ Set.range (fun g : G => g * z * g⁻¹) = {z}) := by
  let Z : Subgroup G :=
    { carrier := centralSet G
      one_mem' := fun g => by rw [one_mul, mul_one]
      mul_mem' := fun {y z} hy hz g => by
        change ∀ g, y * g = g * y at hy
        change ∀ g, z * g = g * z at hz
        rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]
      inv_mem' := fun {z} hz g => by
        change ∀ g, z * g = g * z at hz
        have h : z⁻¹ * (z * g) * z⁻¹ = z⁻¹ * (g * z) * z⁻¹ := by rw [hz]
        rw [inv_mul_cancel_left, mul_assoc, mul_inv_cancel_right] at h
        exact h.symm }
  have memZ (z : G) : z ∈ Z ↔ ∀ g, z * g = g * z := Iff.rfl
  have fixed (z : G) (hz : z ∈ Z) (g : G) : g * z * g⁻¹ = z := by
    rw [← (memZ z).mp hz g, mul_inv_cancel_right]
  have sub (H : Subgroup G) (hH : H ≤ Z) :
      H.Normal ∧ ∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H := by
    have im (g : G) : (fun h => g * h * g⁻¹) '' (H : Set G) = H :=
      (Set.image_congr fun h hh => fixed h (hH hh) g).trans (Set.image_id' _)
    refine ⟨⟨fun h hh g => ?_⟩, im⟩
    have : g * h * g⁻¹ ∈ (H : Set G) := im g ▸ Set.mem_image_of_mem _ hh
    exact this
  refine ⟨Z, rfl, ?_, fun a ha b _ => ha b, (sub Z le_rfl).1, sub, ?_, fun z => ?_⟩
  · ext z
    rw [memZ, mem_center_iff]
    exact forall_congr' fun g => eq_comm
  · constructor
    · intro h a b
      exact (memZ a).mp (h ▸ mem_top a) b
    · intro h
      exact top_unique fun a _ => (memZ a).mpr (h a)
  · constructor
    · intro hz
      ext y
      constructor
      · rintro ⟨g, rfl⟩
        exact fixed z hz g
      · rintro rfl
        exact ⟨1, fixed _ hz 1⟩
    · intro h g
      have : g * z * g⁻¹ ∈ ({z} : Set G) := h ▸ Set.mem_range_self g
      exact (mul_inv_eq_iff_eq_mul.mp this).symm

/-- grp.cosets.centraliser-sandwich.proof-x-commutes-with-itself. The witness for the first strict
inclusion is `x` itself; the case of a central `x` is treated apart in part 4. -/
theorem centraliser_sandwich (x : G) :
    (center G ≤ centralizer {x} ∧ x ∈ centralizer ({x} : Set G) ∧
      closure ((center G : Set G) ∪ {x}) ≤ centralizer {x}) ∧
    (centralizer ({x} : Set G) = ⊤ ↔ x ∈ center G) ∧
    (x ∉ center G → center G < centralizer {x} ∧ centralizer ({x} : Set G) < ⊤) ∧
    ((¬ ∀ a b : G, a * b = b * a) → center G < centralizer {x}) := by
  have incl : center G ≤ centralizer {x} := fun z hz =>
    mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hz x).symm
  have self : x ∈ centralizer ({x} : Set G) := mem_centralizer_singleton_iff.mpr rfl
  have whole : centralizer ({x} : Set G) = ⊤ ↔ x ∈ center G := by
    constructor
    · intro h
      exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (h ▸ mem_top g)
    · intro h
      exact top_unique fun g _ => mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h g)
  have strict (hx : x ∉ center G) :
      center G < centralizer {x} ∧ centralizer ({x} : Set G) < ⊤ :=
    ⟨lt_of_le_of_ne incl fun h => hx (h.symm ▸ self),
      lt_top_iff_ne_top.mpr fun h => hx (whole.mp h)⟩
  refine ⟨⟨incl, self, (closure_le _).mpr (Set.union_subset incl ?_)⟩, whole, strict, ?_⟩
  · exact Set.singleton_subset_iff.mpr self
  · intro nonabelian
    by_cases hx : x ∈ center G
    · rw [whole.mpr hx]
      exact lt_top_iff_ne_top.mpr fun h => nonabelian fun a b =>
        (mem_center_iff.mp (h ▸ mem_top b : b ∈ center G) a)
    · exact (strict hx).1

/-- grp.cosets.centre-from-generators.proof-centraliser-of-generated-subgroup.
`C_G(S) = C_G(⟨S⟩) = C_G(G) = Z(G)`. -/
theorem centre_from_generators_by_closure (S : Set G) :
    center G ≤ centralizer S ∧ (closure S = ⊤ → center G = centralizer S) := by
  refine ⟨fun z hz => mem_centralizer_iff.mpr fun s _ => mem_center_iff.mp hz s, fun gen => ?_⟩
  have same : centralising S = centralising (closure S : Set G) :=
    centraliser_by_subgroup_test.2.2.2.1 S
  ext z
  have h : z ∈ centralising S ↔ z ∈ centralising (closure S : Set G) := by rw [same]
  rw [gen] at h
  constructor
  · intro hz
    exact mem_centralizer_iff.mpr fun s _ => mem_center_iff.mp hz s
  · intro hz
    exact mem_center_iff.mpr fun g =>
      (h.mp (fun s hs => (mem_centralizer_iff.mp hz s hs).symm) g (mem_top g)).symm

/-- grp.cosets.centre-from-generators.proof-induction-on-word-length. Induction on a word in `S` and
the inverses of `S`, with the last letter split off. -/
theorem centre_from_generators_by_words (S : Set G) :
    center G ≤ centralizer S ∧ (closure S = ⊤ → center G = centralizer S) := by
  have first : center G ≤ centralizer S :=
    fun z hz => mem_centralizer_iff.mpr fun s _ => mem_center_iff.mp hz s
  refine ⟨first, fun gen => le_antisymm first fun z hz => mem_center_iff.mpr fun g => ?_⟩
  have letter (s : G) (hs : s ∈ S) : z * s = s * z := (mem_centralizer_iff.mp hz s hs).symm
  have inverse (s : G) (hs : s ∈ S) : z * s⁻¹ = s⁻¹ * z := by
    have h : s⁻¹ * (z * s) * s⁻¹ = s⁻¹ * (s * z) * s⁻¹ := by rw [letter s hs]
    rw [inv_mul_cancel_left, mul_assoc, mul_inv_cancel_right] at h
    exact h.symm
  have word (l : List G) : (∀ t ∈ l, t ∈ S ∨ t⁻¹ ∈ S) → z * l.prod = l.prod * z := by
    induction l using List.reverseRecOn with
    | nil => intro _; rw [List.prod_nil, mul_one, one_mul]
    | append_singleton l t ih =>
      intro hl
      have ht : z * t = t * z := by
        rcases hl t (by simp) with h | h
        · exact letter t h
        · simpa only [inv_inv] using inverse t⁻¹ h
      rw [List.prod_append, List.prod_singleton, ← mul_assoc,
        ih fun u hu => hl u (List.mem_append_left _ hu), mul_assoc, ht, mul_assoc]
  have hg : g ∈ (closure S).toSubmonoid := (gen.symm ▸ mem_top g : g ∈ closure S)
  rw [closure_toSubmonoid] at hg
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
  exact (word l hl).symm

end Arche.Lessons.GroupProofs.Cosets.CentraliserBasics
