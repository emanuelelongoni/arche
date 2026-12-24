import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.End
import Mathlib.Order.Minimal
import Mathlib.Tactic

/-!
The first half of step 6 of the proof of `grp.permutation-groups.onan-scott`: a subgroup of a power
of a nonabelian simple group that projects onto each factor is a product of diagonal groups.
-/

noncomputable section

namespace Arche.Lessons.SolvableGrowth.OnanScottDiagonal

variable {ι T : Type*} [DecidableEq ι] [Group T]

/-- `f` lies in the partial product `T_J`. -/
def Supp (J : Finset ι) (f : ι → T) : Prop := ∀ j ∉ J, f j = 1

/-- The part of `f` in `T_J`. -/
def cut (J : Finset ι) (f : ι → T) : ι → T := fun j => if j ∈ J then f j else 1

lemma cut_supp (J : Finset ι) (f : ι → T) : Supp J (cut J f) := fun j hj => by simp [cut, hj]

omit [DecidableEq ι] in
lemma Supp.mono {J I : Finset ι} (h : J ⊆ I) {f : ι → T} (hf : Supp J f) : Supp I f :=
  fun j hj => hf j fun h' => hj (h h')

omit [DecidableEq ι] in
lemma Supp.conj {J : Finset ι} {f : ι → T} (hf : Supp J f) (s : ι → T) : Supp J (s * f * s⁻¹) :=
  fun j hj => by simp [hf j hj]

/-- One part. If `S` projects onto the factors in `I ≠ ∅`, there are a nonempty `J ⊆ I` and
automorphisms `α_j` such that `S ∩ T_J` is the diagonal group `D_J`, and it contains the
`J`-part of each element of `S ∩ T_I`. -/
lemma one_part [IsSimpleGroup T] (hZ : ∀ z : T, (∀ t, z * t = t * z) → z = 1)
    (S : Subgroup (ι → T)) (I : Finset ι) (hI : I.Nonempty)
    (hS : ∀ i ∈ I, ∀ t, ∃ f ∈ S, Supp I f ∧ f i = t) :
    ∃ J ⊆ I, J.Nonempty ∧ ∃ α : ι → MulAut T,
      (∀ t : T, cut J (fun j => α j t) ∈ S) ∧
      ∀ s ∈ S, Supp I s → ∃ t, ∀ j ∈ J, s j = α j t := by
  classical
  -- a smallest set `J` with `S ∩ T_J ≠ 1`
  obtain ⟨J, hJ⟩ := exists_minimal_of_wellFoundedLT
    (fun J : Finset ι => J ⊆ I ∧ ∃ f ∈ S, Supp J f ∧ f ≠ 1) (by
      obtain ⟨i, hi⟩ := hI
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      obtain ⟨f, hf, h1, h2⟩ := hS i hi t
      exact ⟨I, subset_rfl, f, hf, h1, fun h => ht (by rw [← h2, h]; rfl)⟩)
  obtain ⟨hJI, f₀, hf₀, hf₀J, hf₀1⟩ := hJ.prop
  -- the projections of `S ∩ T_J` are injective
  have hinj : ∀ j ∈ J, ∀ f ∈ S, Supp J f → f j = 1 → f = 1 := by
    intro j hj f hf hfJ h1
    by_contra hne
    have := hJ.le_of_le (y := J.erase j) ⟨(Finset.erase_subset _ _).trans hJI, f, hf, fun i hi => by
      by_cases hij : i = j
      · rw [hij, h1]
      · exact hfJ i fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩), hne⟩ (Finset.erase_subset _ _)
    exact Finset.notMem_erase j J (this hj)
  have hJne : J.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hf₀1 (funext fun i => hf₀J i (Finset.notMem_empty i))
  -- and surjective, because the image is a normal subgroup of a simple group
  have hsurj : ∀ j ∈ J, ∀ t, ∃ f ∈ S, Supp J f ∧ f j = t := by
    intro j hj
    let A : Subgroup T :=
      { carrier := {t | ∃ f ∈ S, Supp J f ∧ f j = t}
        one_mem' := ⟨1, one_mem _, fun _ _ => rfl, rfl⟩
        mul_mem' := by
          rintro _ _ ⟨f, hf, h1, rfl⟩ ⟨g, hg, h2, rfl⟩
          exact ⟨f * g, mul_mem hf hg, fun i hi => by simp [h1 i hi, h2 i hi], rfl⟩
        inv_mem' := by
          rintro _ ⟨f, hf, h1, rfl⟩
          exact ⟨f⁻¹, inv_mem hf, fun i hi => by simp [h1 i hi], rfl⟩ }
    have hA : A.Normal := by
      refine ⟨?_⟩
      rintro _ ⟨f, hf, h1, rfl⟩ t
      obtain ⟨s, hs, -, rfl⟩ := hS j (hJI hj) t
      exact ⟨s * f * s⁻¹, mul_mem (mul_mem hs hf) (inv_mem hs), h1.conj s, rfl⟩
    have hAt : A = ⊤ := by
      refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal A).resolve_left fun h => ?_
      have : f₀ j ∈ A := ⟨f₀, hf₀, hf₀J, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      exact hf₀1 (hinj j hj f₀ hf₀ hf₀J this)
    intro t
    have : t ∈ A := hAt ▸ Subgroup.mem_top t
    exact this
  -- the diagonal group, with a parameter in the factor `j₀`
  obtain ⟨j₀, hj₀⟩ := hJne
  choose d hdS hdJ hdt using hsurj j₀ hj₀
  have huniq : ∀ j ∈ J, ∀ f ∈ S, ∀ g ∈ S, Supp J f → Supp J g → f j = g j → f = g := by
    intro j hj f hf g hg h1 h2 h
    refine (inv_mul_eq_one.1 (hinj j hj (f⁻¹ * g) (mul_mem (inv_mem hf) hg) ?_ ?_))
    · intro i hi; simp [h1 i hi, h2 i hi]
    · simp [h]
  have hdmul : ∀ a b, d (a * b) = d a * d b := fun a b =>
    huniq j₀ hj₀ _ (hdS _) _ (mul_mem (hdS a) (hdS b)) (hdJ _)
      (fun i hi => by simp [hdJ a i hi, hdJ b i hi]) (by simp [hdt])
  let α (j : ι) : MulAut T := if hj : j ∈ J then
      MulEquiv.ofBijective (MonoidHom.mk' (fun t => d t j) fun a b => by
        rw [hdmul]; rfl)
        ⟨fun a b (h : d a j = d b j) => by
            rw [← hdt a, ← hdt b, huniq j hj _ (hdS a) _ (hdS b) (hdJ a) (hdJ b) h],
          fun t => by
            obtain ⟨f, hf, h1, h2⟩ := hsurj j hj t
            refine ⟨f j₀, ?_⟩
            change d (f j₀) j = t
            rw [huniq j₀ hj₀ _ (hdS _) f hf (hdJ _) h1 (hdt _), h2]⟩
    else 1
  have hα : ∀ j ∈ J, ∀ t, α j t = d t j := fun j hj t => by
    simp only [α, hj, dite_true]; rfl
  have hcut : ∀ t, cut J (fun j => α j t) = d t := fun t => funext fun j => by
    by_cases hj : j ∈ J
    · simp only [cut, hj, ite_true, hα j hj]
    · simp only [cut, hj, ite_false, hdJ t j hj]
  refine ⟨J, hJI, ⟨j₀, hj₀⟩, α, fun t => (hcut t).symm ▸ hdS t, fun s hs _ => ?_⟩
  -- `D_J` is its own normaliser: in the coordinates `t_j = α_j⁻¹(s_j)` the family is constant
  have hconst : ∀ j ∈ J, (α j).symm (s j) = (α j₀).symm (s j₀) := by
    intro j hj
    have key : ∀ i ∈ J, ∀ t, ∀ u, (s * d t * s⁻¹ = d u) →
        (α i).symm (s i) * t * ((α i).symm (s i))⁻¹ = u := by
      intro i hi t u h
      apply (α i).injective
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, hα i hi, hα i hi, ← h]
      rfl
    refine (inv_mul_eq_one.1 (hZ _ fun t => ?_)).symm
    have hc : s * d t * s⁻¹ = d ((s * d t * s⁻¹) j₀) :=
      huniq j₀ hj₀ _ (mul_mem (mul_mem hs (hdS t)) (inv_mem hs)) _ (hdS _) ((hdJ t).conj s)
        (hdJ _) (hdt _).symm
    have h1 := key j hj t _ hc
    have h2 := key j₀ hj₀ t _ hc
    rw [← h2] at h1
    calc _ = ((α j₀).symm (s j₀))⁻¹ * ((α j).symm (s j) * t * ((α j).symm (s j))⁻¹)
          * (α j).symm (s j) := by group
      _ = _ := by rw [h1]; group
  exact ⟨(α j₀).symm (s j₀), fun j hj => by rw [← hconst j hj, MulEquiv.apply_symm_apply]⟩

/-- The induction. The parts are the sets on which the function `c` is constant. -/
lemma parts_aux [IsSimpleGroup T] (hZ : ∀ z : T, (∀ t, z * t = t * z) → z = 1)
    (S : Subgroup (ι → T)) (n : ℕ) : ∀ I : Finset ι, I.card ≤ n →
    (∀ i ∈ I, ∀ t, ∃ f ∈ S, Supp I f ∧ f i = t) →
    ∃ (c : ι → ι) (α : ι → MulAut T), (∀ i ∈ I, c i ∈ I) ∧
      ∀ f, Supp I f → (f ∈ S ↔ ∃ t : ι → T, ∀ i ∈ I, f i = α i (t (c i))) := by
  induction n with
  | zero =>
    intro I hI _
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hI)
    refine ⟨id, fun _ => 1, by simp, fun f hf => ?_⟩
    have : f = 1 := funext fun i => hf i (Finset.notMem_empty i)
    subst this
    exact ⟨fun _ => ⟨1, by simp⟩, fun _ => one_mem _⟩
  | succ n ih =>
    intro I hI hS
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact ih ∅ (by simp) hS
    obtain ⟨J, hJI, ⟨j₀, hj₀⟩, α, hαS, hαs⟩ := one_part hZ S I hne hS
    -- `S ∩ T_I = D_J × (S ∩ T_{I ∖ J})`
    have hsplit : ∀ s ∈ S, Supp I s → cut (I \ J) s ∈ S := by
      intro s hs hsI
      obtain ⟨t, ht⟩ := hαs s hs hsI
      have : cut (I \ J) s = (cut J fun j => α j t)⁻¹ * s := by
        funext j
        by_cases hj : j ∈ J
        · simp [cut, hj, ht j hj]
        · by_cases hjI : j ∈ I
          · simp [cut, hj, hjI]
          · simp [cut, hj, hjI, hsI j hjI]
      rw [this]
      exact mul_mem (inv_mem (hαS t)) hs
    obtain ⟨c, β, hc, hβ⟩ := ih (I \ J) (by
        have h1 := Finset.card_sdiff_add_card_eq_card hJI
        have h2 : 0 < J.card := Finset.card_pos.2 ⟨j₀, hj₀⟩
        omega) (by
        intro i hi t
        obtain ⟨f, hf, h1, h2⟩ := hS i (Finset.mem_sdiff.1 hi).1 t
        exact ⟨_, hsplit f hf h1, cut_supp _ _, by simp only [cut, hi, ite_true, h2]⟩)
    refine ⟨fun i => if i ∈ J then j₀ else c i, fun i => if i ∈ J then α i else β i, ?_, ?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [hj, ite_true]; exact hJI hj₀
      · simp only [hj, ite_false]
        exact (Finset.mem_sdiff.1 (hc i (Finset.mem_sdiff.2 ⟨hi, hj⟩))).1
    · intro f hf
      constructor
      · intro hfS
        obtain ⟨t, ht⟩ := hαs f hfS hf
        obtain ⟨u, hu⟩ := (hβ _ (cut_supp (I \ J) f)).1 (hsplit f hfS hf)
        refine ⟨fun i => if i ∈ J then t else u i, fun i hi => ?_⟩
        by_cases hj : i ∈ J
        · simp only [hj, ite_true, hj₀, ht i hj]
        · have h1 := Finset.mem_sdiff.2 ⟨hi, hj⟩
          have h2 := (Finset.mem_sdiff.1 (hc i h1)).2
          have h3 := hu i h1
          simp only [cut, h1, ite_true] at h3
          simp only [hj, ite_false, h2, h3]
      · rintro ⟨t, ht⟩
        have h1 : cut (I \ J) f ∈ S := (hβ _ (cut_supp _ _)).2 ⟨t, fun i hi => by
          obtain ⟨hiI, hj⟩ := Finset.mem_sdiff.1 hi
          have := ht i hiI
          simp only [hj, ite_false] at this
          simp only [cut, hi, ite_true, this]⟩
        have h2 : f = (cut J fun j => α j (t j₀)) * cut (I \ J) f := by
          funext i
          by_cases hj : i ∈ J
          · have := ht i (hJI hj)
            simp only [hj, ite_true] at this
            simp [cut, hj, this]
          · by_cases hi : i ∈ I
            · simp [cut, hj, hi]
            · simp [cut, hj, hi, hf i hi]
        rw [h2]
        exact mul_mem (hαS _) h1

/-- Step 6, the general statement: if `S ≤ T^ι` projects onto each factor, `ι` is a disjoint union
of sets `J`, the fibres of `c`, such that `S` is the product of the groups
`D_J = {(α_j(t))_{j ∈ J} : t ∈ T}`. -/
theorem parts [Fintype ι] [IsSimpleGroup T] (hZ : ∀ z : T, (∀ t, z * t = t * z) → z = 1)
    (S : Subgroup (ι → T)) (hS : ∀ i t, ∃ f ∈ S, f i = t) :
    ∃ (c : ι → ι) (α : ι → MulAut T),
      ∀ f, f ∈ S ↔ ∃ t : ι → T, ∀ i, f i = α i (t (c i)) := by
  have hall (f : ι → T) : Supp Finset.univ f := fun j hj => absurd (Finset.mem_univ j) hj
  obtain ⟨c, α, -, h⟩ := parts_aux hZ S _ Finset.univ le_rfl fun i _ t => by
    obtain ⟨f, hf, h⟩ := hS i t
    exact ⟨f, hf, hall f, h⟩
  exact ⟨c, α, fun f => (h f (hall f)).trans (by simp)⟩

end Arche.Lessons.SolvableGrowth.OnanScottDiagonal
