import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
Epic homomorphisms of groups are surjective (issue 480). The proof is replayed for `cat.group.epis`.
Mathlib's `GrpCat.epi_iff_surjective` and its construction are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.GroupEpis

open CategoryTheory

universe u v w

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- cat.group.epis.proof step 1. A surjective homomorphism can be cancelled on the right. -/
theorem cancelSurjective (f : G →* H) (hf : Function.Surjective f) {L : Type w} [Group L]
    (g h : H →* L) (e : g.comp f = h.comp f) : g = h := by
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact DFunLike.congr_fun e x

section Points

variable (K : Subgroup H)

/-- cat.group.epis. The left cosets of `K` and one further point `none`. -/
abbrev Points : Type v := Option (H ⧸ K)

/-- cat.group.epis.proof step 2. `y` sends `xK` to `yxK`. -/
def move (y : H) : H ⧸ K → H ⧸ K :=
  Quotient.lift (fun x => ((y * x : H) : H ⧸ K)) fun a b h => by
    refine QuotientGroup.eq.2 ?_
    have k : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.1 h
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem move_mul (y z : H) (c : H ⧸ K) : move K (y * z) c = move K y (move K z c) := by
  obtain ⟨x⟩ := c
  exact congrArg (fun a : H => (a : H ⧸ K)) (mul_assoc y z x)

theorem move_one (c : H ⧸ K) : move K 1 c = c := by
  obtain ⟨x⟩ := c
  exact congrArg (fun a : H => (a : H ⧸ K)) (one_mul x)

/-- cat.group.epis.proof step 2. The further point stays fixed. -/
def moveAll (y : H) : Points K → Points K
  | none => none
  | some c => some (move K y c)

/-- cat.group.epis.proof step 2. The first homomorphism. -/
def first : H →* Equiv.Perm (Points K) where
  toFun y :=
    { toFun := moveAll K y
      invFun := moveAll K y⁻¹
      left_inv := by
        rintro (_ | c)
        · rfl
        · refine congrArg some ?_
          rw [← move_mul, inv_mul_cancel, move_one]
      right_inv := by
        rintro (_ | c)
        · rfl
        · refine congrArg some ?_
          rw [← move_mul, mul_inv_cancel, move_one] }
  map_one' := by
    apply Equiv.ext
    rintro (_ | c)
    · rfl
    · exact congrArg some (move_one K c)
  map_mul' y z := by
    apply Equiv.ext
    rintro (_ | c)
    · rfl
    · exact congrArg some (move_mul K y z c)

open Classical in
/-- cat.group.epis.proof step 3. Exchange the coset `K` and the further point. -/
noncomputable def exchange : Equiv.Perm (Points K) :=
  Equiv.swap (some ((1 : H) : H ⧸ K)) none

theorem exchange_coset : exchange K (some ((1 : H) : H ⧸ K)) = none := by
  classical exact Equiv.swap_apply_left _ _

theorem exchange_point : exchange K none = some ((1 : H) : H ⧸ K) := by
  classical exact Equiv.swap_apply_right _ _

theorem exchange_other {z : Points K} (h : z ≠ some ((1 : H) : H ⧸ K)) (h' : z ≠ none) :
    exchange K z = z := by
  classical exact Equiv.swap_apply_of_ne_of_ne h h'

/-- cat.group.epis.proof step 3. The second homomorphism, `τ λ(y) τ⁻¹`. -/
noncomputable def second : H →* Equiv.Perm (Points K) where
  toFun y := exchange K * first K y * (exchange K)⁻¹
  map_one' := by rw [map_one, mul_one, mul_inv_cancel]
  map_mul' y z := by
    symm
    calc
      exchange K * first K y * (exchange K)⁻¹ * (exchange K * first K z * (exchange K)⁻¹)
          = exchange K * first K y * ((exchange K)⁻¹ * exchange K) * first K z *
              (exchange K)⁻¹ := by simp only [mul_assoc]
      _ = exchange K * (first K y * first K z) * (exchange K)⁻¹ := by
        rw [inv_mul_cancel, mul_one, mul_assoc (exchange K)]
      _ = exchange K * first K (y * z) * (exchange K)⁻¹ := by rw [map_mul]

/-- The coset `K` is fixed by exactly the elements of `K`. -/
theorem fixes (y : H) : first K y (some ((1 : H) : H ⧸ K)) = some ((1 : H) : H ⧸ K) ↔ y ∈ K := by
  have e : first K y (some ((1 : H) : H ⧸ K)) = some ((y : H) : H ⧸ K) :=
    congrArg (fun a : H => some (a : H ⧸ K)) (mul_one y)
  rw [e]
  constructor
  · intro h
    have k := QuotientGroup.eq.1 (Option.some.inj h)
    rw [mul_one] at k
    exact (inv_mem_iff (x := y)).1 k
  · intro h
    refine congrArg some (QuotientGroup.eq.2 ?_)
    rw [mul_one]
    exact K.inv_mem h

/-- cat.group.epis.proof step 4. An element of `K` fixes both exchanged points, so it commutes with the
exchange, and the two homomorphisms agree. -/
theorem agree (k : H) (hk : k ∈ K) : first K k = second K k := by
  have fixCoset := (fixes K k).2 hk
  have fixPoint : first K k none = none := rfl
  have commute : first K k * exchange K = exchange K * first K k := by
    apply Equiv.ext
    intro z
    change first K k (exchange K z) = exchange K (first K k z)
    by_cases h : z = some ((1 : H) : H ⧸ K)
    · rw [h, exchange_coset, fixCoset, exchange_coset, fixPoint]
    · by_cases h' : z = none
      · rw [h', exchange_point, fixPoint, exchange_point, fixCoset]
      · rw [exchange_other K h h', exchange_other K]
        · exact fun e => h ((first K k).injective (e.trans fixCoset.symm))
        · exact fun e => h' ((first K k).injective (e.trans fixPoint.symm))
  change first K k = exchange K * first K k * (exchange K)⁻¹
  rw [← commute, mul_assoc, mul_inv_cancel, mul_one]

/-- cat.group.epis.proof step 5. An element outside `K` moves the coset `K` under the first
homomorphism and fixes it under the second. -/
theorem differ (y : H) (hy : y ∉ K) :
    first K y (some ((1 : H) : H ⧸ K)) ≠ some ((1 : H) : H ⧸ K) ∧
    second K y (some ((1 : H) : H ⧸ K)) = some ((1 : H) : H ⧸ K) := by
  refine ⟨fun h => hy ((fixes K y).1 h), ?_⟩
  have back : (exchange K)⁻¹ (some ((1 : H) : H ⧸ K)) = none :=
    Equiv.Perm.inv_eq_iff_eq.2 (exchange_point K).symm
  change exchange K (first K y ((exchange K)⁻¹ (some ((1 : H) : H ⧸ K)))) = _
  rw [back]
  exact exchange_point K

end Points

/-- cat.group.epis.proof steps 2–5. The two homomorphisms for an image that is not all of `H`. -/
theorem twoHomomorphisms (f : G →* H) (hf : f.range ≠ ⊤) :
    first f.range ≠ second f.range ∧ (first f.range).comp f = (second f.range).comp f := by
  constructor
  · intro e
    obtain ⟨y, hy⟩ : ∃ y, y ∉ f.range := by
      by_contra h
      exact hf ((Subgroup.eq_top_iff' _).2 fun y => not_not.1 fun hy => h ⟨y, hy⟩)
    obtain ⟨h₁, h₂⟩ := differ f.range y hy
    rw [← e] at h₂
    exact h₁ h₂
  · exact MonoidHom.ext fun x => agree f.range (f x) ⟨x, rfl⟩

/-- cat.group.epis.proof, the paragraph that compares with sets. Two colours form a group `L`. If the
colouring of `K` by `blue` and the rest by `gold` and the function that is always `blue` are both
homomorphisms, then `K` is normal of index 2. -/
theorem colouring (K : Subgroup H) (hK : K ≠ ⊤) {L : Type w} [Group L] (blue gold : L)
    (two : ∀ l : L, l = blue ∨ l = gold) (g h : H →* L) (hb : ∀ y, g y = blue)
    (hh : ∀ y, (y ∈ K → h y = blue) ∧ (y ∉ K → h y = gold)) (ne : blue ≠ gold) :
    blue = 1 ∧ K = h.ker ∧ K.Normal ∧ K.index = 2 := by
  have one : blue = 1 := (hb 1).symm.trans (map_one g)
  have ker : K = h.ker := by
    ext y
    rw [MonoidHom.mem_ker, ← one]
    refine ⟨(hh y).1, fun e => ?_⟩
    by_contra hy
    exact ne (e.symm.trans ((hh y).2 hy))
  refine ⟨one, ker, ker ▸ h.normal_ker, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra k
    exact hK ((Subgroup.eq_top_iff' _).2 fun y => not_not.1 fun hy => k ⟨y, hy⟩)
  rw [Subgroup.index_eq_two_iff]
  refine ⟨y, fun z => ?_⟩
  have hz : h (z * y) = h z * gold := by rw [map_mul, (hh y).2 hy]
  have gg : gold * gold = blue := by
    rcases two (gold * gold) with e | e
    · exact e
    · have g1 : gold = 1 := mul_left_cancel (e.trans (mul_one gold).symm)
      exact absurd (one.trans g1.symm) ne
  by_cases hzK : z ∈ K
  · refine .inr ⟨hzK, fun k => ?_⟩
    rw [(hh z).1 hzK, one, one_mul, (hh _).1 k] at hz
    exact ne hz
  · refine .inl ⟨?_, hzK⟩
    by_contra k
    rw [(hh z).2 hzK, gg, (hh _).2 k] at hz
    exact ne hz.symm

/-- cat.group.epis.proof, where the hypotheses enter. For a normal `K` the quotient map and the trivial
homomorphism agree on `K` and differ outside it. -/
theorem normalCase (K : Subgroup H) [K.Normal] (hK : K ≠ ⊤) :
    (∀ k ∈ K, QuotientGroup.mk' K k = (1 : H →* H ⧸ K) k) ∧
    QuotientGroup.mk' K ≠ (1 : H →* H ⧸ K) := by
  refine ⟨fun k hk => (QuotientGroup.eq_one_iff k).2 hk, fun e => hK ?_⟩
  exact (Subgroup.eq_top_iff' _).2 fun y =>
    (QuotientGroup.eq_one_iff y).1 (DFunLike.congr_fun e y)

/-- cat.group.epis, all claims: the equivalence, the two homomorphisms, and the finite case. Test
groups `L` range over the universe of `H`. -/
theorem epicIffSurjective (f : G →* H) :
    ((∀ (L : Type v) [Group L] (g h : H →* L), g.comp f = h.comp f → g = h) ↔
      Function.Surjective f) ∧
    (f.range ≠ ⊤ →
      first f.range ≠ second f.range ∧ (first f.range).comp f = (second f.range).comp f) ∧
    (Finite H → Finite (Points f.range) ∧ Finite (Equiv.Perm (Points f.range)) ∧
      ((∀ (L : Type v) [Group L] [Finite L] (g h : H →* L), g.comp f = h.comp f → g = h) ↔
        Function.Surjective f)) := by
  refine ⟨⟨fun e => ?_, fun hf L _ g h => cancelSurjective f hf g h⟩, twoHomomorphisms f,
    fun _ => ?_⟩
  · by_contra hf
    obtain ⟨n, a⟩ := twoHomomorphisms f fun k => hf (MonoidHom.range_eq_top.1 k)
    exact n (e _ _ _ a)
  · have fin : Finite (H ⧸ f.range) := Finite.of_surjective _ Quotient.mk_surjective
    have finPoints : Finite (Points f.range) := inferInstance
    have finPerm : Finite (Equiv.Perm (Points f.range)) := inferInstance
    refine ⟨finPoints, finPerm, fun e => ?_, fun hf L _ _ g h => cancelSurjective f hf g h⟩
    by_contra hf
    obtain ⟨n, a⟩ := twoHomomorphisms f fun k => hf (MonoidHom.range_eq_top.1 k)
    exact n (e _ _ _ a)

/-- cat.group.epis, read in the category of groups of one universe. -/
theorem epiIffSurjective {A B : GrpCat.{u}} (f : A ⟶ B) : Epi f ↔ Function.Surjective f.hom := by
  rw [← (epicIffSurjective f.hom).1]
  constructor
  · intro _ L _ g h e
    exact congrArg GrpCat.Hom.hom
      ((cancel_epi f).1 (GrpCat.hom_ext e : f ≫ GrpCat.ofHom g = f ≫ GrpCat.ofHom h))
  · exact fun h => ⟨fun a b e => GrpCat.hom_ext (h _ _ _ (congrArg GrpCat.Hom.hom e))⟩

end Arche.Lessons.Category.GroupEpis
