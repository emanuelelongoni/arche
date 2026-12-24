import Arche.Lessons.SurfaceWords.Classification
import Arche.Lessons.SurfaceWords.Commutators

/-! top.surfaces.classification.proof, Step 2 and part (b): the commutator quotient of the group of `|W|` for
all words (`homology`), and that the characteristic and the property that each letter occurs with both
exponents depend only on the space (`invariant`). -/

open Set Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.DiscLoop Arche.Lessons.SurfaceWords.DiscAttached
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.SideGraph
open Arche.Lessons.SurfaceWords.GraphGroup Arche.Lessons.SurfaceWords.AttachedGroup
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing Arche.Lessons.SurfaceWords.WordGroup
open Arche.Lessons.SurfaceWords.Classification
namespace Arche.Lessons.SurfaceWords.Homology
noncomputable section

variable {α : Type*} {W : Word α}

/-! ### Step 2 -/

open Classical in
/-- The coefficient of `a` in the chain of the path `W`. -/
lemma coeff (hW : W ≠ []) (a : Letters W) :
    Multiplicative.toAdd (loopChain (edges hW) (bp W 0) (op (cls (loop hW)))) a =
      (W.count (a.1, true) : ℤ) - W.count (a.1, false) := by
  let ev : Multiplicative (Letters W → ℤ) →* Multiplicative ℤ := (Pi.evalAddMonoidHom _ a).toMultiplicative
  let G (x : α × Bool) : Multiplicative ℤ :=
    Multiplicative.ofAdd (if x.1 = a.1 then if x.2 then 1 else -1 else 0)
  have h1 : ev ((chain (edges hW)).val (loop hW)) = (W.map G).prod := by
    rw [val_loop, map_list_prod, List.map_ofFn]
    conv_rhs => rw [← List.ofFn_getElem (xs := W), List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply, chain_edge]
    have e : ev (Multiplicative.ofAdd (Pi.single (letter W i) 1)) =
        Multiplicative.ofAdd (if W[i].1 = a.1 then (1 : ℤ) else 0) := by
      change Multiplicative.ofAdd ((Pi.single (letter W i) 1 : Letters W → ℤ) a) = _
      rw [Pi.single_apply]
      congr 1
      refine if_congr ⟨fun h => (congrArg Subtype.val h).symm, fun h => (Subtype.ext h : letter W i = a).symm⟩ rfl rfl
    change ev _ = Multiplicative.ofAdd (if W[i].1 = a.1 then if W[i].2 then 1 else -1 else 0)
    cases W[i].2
    · simp only [Bool.false_eq_true, ite_false]
      rw [map_inv, e, ← ofAdd_neg]
      congr 1; split <;> simp
    · simp only [ite_true]; exact e
  have h2 (U : Word α) : Multiplicative.toAdd (U.map G).prod =
      (U.count (a.1, true) : ℤ) - U.count (a.1, false) := by
    induction U with
    | nil => rfl
    | cons x U ih =>
      obtain ⟨x, b⟩ := x
      rw [List.map_cons, List.prod_cons, toAdd_mul, ih]
      by_cases h : x = a.1
      · subst h; cases b <;> simp [G] <;> ring
      · simp [G, h]
  exact (congrArg Multiplicative.toAdd h1).trans (h2 W)


/-- The commutator quotient of the group of `|W|` is the quotient of the closed chains by the chain of `W`. -/
lemma to_chains (hW : W ≠ []) :
    ∃ w : LinearMap.ker (border (sides W)),
      (∀ a, (w : Letters W → ℤ) a = Multiplicative.toAdd (loopChain (edges hW) (bp W 0) (op (cls (loop hW)))) a) ∧
      Nonempty (Group.Abelianization (FundamentalGroup (Surface W) (corner' W 0)) ≃*
        Multiplicative (LinearMap.ker (border (sides W)) ⧸ AddSubgroup.zmultiples w)) := by
  classical
  have : Finite (verts (sides W)) := finite_range _
  have : Fintype (verts (sides W)) := Fintype.ofFinite _
  obtain ⟨p, hp, kp, -⟩ := group hW
  let Z := LinearMap.ker (border (sides W))
  let c := loopChain (edges hW) (bp W 0)
  have closed (a) : Multiplicative.toAdd (c a) ∈ Z := chain_closed _ (base_mem hW) a
  let q : FundamentalGroup (Border W) (bp W 0) →* Multiplicative Z :=
    { toFun := fun a => Multiplicative.ofAdd ⟨Multiplicative.toAdd (c (op a)), closed _⟩
      map_one' := by apply Multiplicative.toAdd.injective; apply Subtype.ext; simp [c]
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective; apply Subtype.ext
        change Multiplicative.toAdd (c (op (a * b))) = Multiplicative.toAdd (c (op a)) + Multiplicative.toAdd (c (op b))
        rw [op_mul, map_mul, toAdd_mul, add_comm] }
  refine ⟨Multiplicative.toAdd (q (cls (loop hW))), fun a => rfl, ?_⟩
  refine Commutators.quotient p _ hp kp q ?_ ?_
  · intro z
    obtain ⟨a, ha⟩ := chain_onto (v := bp W 0) (edges hW) _ (Multiplicative.toAdd z).2
    exact ⟨a.unop, Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd ha))⟩
  · intro a ha
    have ha : loopChain (edges hW) (bp W 0) (op a) = 1 :=
      Multiplicative.toAdd.injective (congrArg (fun z : Multiplicative Z => ((Multiplicative.toAdd z : Z) : Letters W → ℤ)) ha)
    have k := chain_ker (edges hW) (base_mem hW) _ ha
    -- the same for the opposite group
    let i : (FundamentalGroup (Border W) (bp W 0))ᵐᵒᵖ →* FundamentalGroup (Border W) (bp W 0) :=
      (MulEquiv.inv' _).symm.toMonoidHom
    have := congrArg (Group.Abelianization.map i) k
    rw [Group.Abelianization.map_of, map_one, show i (op a) = a⁻¹ from rfl, map_inv, inv_eq_one] at this
    exact this

/-- `E - V + 1`, the rank of the closed chains. -/
lemma rank (hW : W ≠ []) : (Module.finrank ℤ (LinearMap.ker (border (sides W))) : ℤ) = 2 - chi W := by
  classical
  have : Finite (verts (sides W)) := finite_range _
  have : Fintype (verts (sides W)) := Fintype.ofFinite _
  have h := closed_rank (edges hW) (base_mem hW)
  rw [card_verts, ← Nat.card_eq_fintype_card (α := Letters W)] at h
  unfold chi E
  omega

section
variable [DecidableEq α]

lemma count_two (hW : IsWord W) (a : Letters W) : W.count (a.1, true) + W.count (a.1, false) = 2 := by
  have ha : a.1 ∈ names W := by
    obtain ⟨i, h⟩ := a.2
    exact h ▸ List.mem_map_of_mem (List.getElem_mem _)
  rw [← hW.2 _ ha]
  have (U : Word α) : U.count (a.1, true) + U.count (a.1, false) = (names U).count a.1 := by
    induction U with
    | nil => rfl
    | cons x U ih =>
      obtain ⟨x, b⟩ := x
      by_cases h : x = a.1
      · subst h; cases b <;> simp [names, ← ih] <;> ring
      · simp [names, h, ← ih]
  exact this W

/-- top.surfaces.classification (a), the second claim. The commutator quotient is `ℤ^(2-χ)` if each letter
occurs with both exponents, and `ℤ^(1-χ) ⊕ ℤ/2` otherwise. -/
theorem homology (hW : IsWord W) (x : Surface W) :
    (Both W → ∃ m : ℕ, (m : ℤ) = 2 - chi W ∧
      Nonempty (Group.Abelianization (FundamentalGroup (Surface W) x) ≃* Multiplicative (Fin m → ℤ))) ∧
    (¬ Both W → ∃ m : ℕ, (m : ℤ) = 1 - chi W ∧
      Nonempty (Group.Abelianization (FundamentalGroup (Surface W) x) ≃*
        Multiplicative ((Fin m → ℤ) × ZMod 2))) := by
  obtain ⟨w, hw, ⟨e⟩⟩ := to_chains hW.1
  let Z := LinearMap.ker (border (sides W))
  let e' := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x
    (corner' W 0)).abelianizationCongr.trans e
  have hr := rank hW.1
  have co (a) : (w : Letters W → ℤ) a = (W.count (a.1, true) : ℤ) - W.count (a.1, false) := by
    classical
    rw [hw]; convert coeff hW.1 a
  have mem (a : α) (ha : a ∈ names W) : a ∈ range fun i : Fin W.length => W[i].1 := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, hi⟩, rfl⟩
  constructor
  · -- the class of `W` is 0
    intro b
    have w0 : w = 0 := by
      apply Subtype.ext
      funext a
      have ha : a.1 ∈ names W := by
        obtain ⟨i, h⟩ := a.2
        exact h ▸ List.mem_map_of_mem (List.getElem_mem _)
      have h1 := List.count_pos_iff.mpr (b _ ha).1
      have h2 := List.count_pos_iff.mpr (b _ ha).2
      have := count_two hW a
      rw [co]
      change _ = (0 : ℤ)
      omega
    refine ⟨_, hr, ⟨e'.trans (AddEquiv.toMultiplicative (AddEquiv.trans ?_
      (Module.finBasis ℤ Z).equivFun.toAddEquiv))⟩⟩
    rw [w0, AddSubgroup.zmultiples_zero_eq_bot]
    exact QuotientAddGroup.quotientBot
  · -- the class of `W` is `2s`, where `s` has a coefficient `±1`
    intro b
    let s : Letters W → ℤ := fun a => if W.count (a.1, false) = 0 then 1 else if W.count (a.1, true) = 0 then -1 else 0
    have ws : (w : Letters W → ℤ) = 2 • s := by
      funext a
      have := count_two hW a
      rw [co]
      change _ = 2 • (if W.count (a.1, false) = 0 then 1 else if W.count (a.1, true) = 0 then -1 else 0 : ℤ)
      split
      · simp; omega
      · split <;> simp <;> omega
    have hs : s ∈ Z := by
      have h := w.2
      rw [ws, LinearMap.mem_ker, map_nsmul] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    obtain ⟨a, ha, hb⟩ : ∃ a ∈ names W, ¬ ((a, true) ∈ W ∧ (a, false) ∈ W) := by
      unfold Both at b; push Not at b ⊢; exact b
    let a' : Letters W := ⟨a, mem a ha⟩
    have unit : s a' * s a' = 1 := by
      change (if W.count (a, false) = 0 then 1 else if W.count (a, true) = 0 then -1 else 0 : ℤ) *
        (if W.count (a, false) = 0 then 1 else if W.count (a, true) = 0 then -1 else 0) = 1
      split
      · rfl
      · split
        · rfl
        · exact absurd ⟨List.count_pos_iff.mp (by omega), List.count_pos_iff.mp (by omega)⟩ hb
    let f : Z →+ ℤ := (AddMonoidHom.mulLeft (s a')).comp ((Pi.evalAddMonoidHom _ a').comp Z.subtype.toAddMonoidHom)
    obtain ⟨m, hm, ⟨g⟩⟩ := Commutators.quotient_twice (⟨s, hs⟩ : Z) f unit
    have w2 : w = 2 • (⟨s, hs⟩ : Z) := Subtype.ext ws
    refine ⟨m, by have : Module.finrank ℤ Z = Module.finrank ℤ (LinearMap.ker (border (sides W))) := rfl; omega,
      ⟨e'.trans (AddEquiv.toMultiplicative (AddEquiv.trans ?_ g))⟩⟩
    rw [w2]

/-! ### Part (b) -/

lemma rank_le {m n : ℕ} (e : (Fin m → ℤ) × ZMod 2 ≃+ (Fin n → ℤ) × ZMod 2) : m ≤ n := by
  let f : (Fin m → ℤ) →+ (Fin n → ℤ) := (AddMonoidHom.fst _ _).comp (e.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have hf : Function.Injective f.toIntLinearMap := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
    have h : e (x, 0) = (0, (e (x, 0)).2) := Prod.ext hx rfl
    have h2 : e (2 • (x, 0)) = 0 := by
      rw [map_nsmul, h]
      refine Prod.ext (by simp) ?_
      change 2 • (e (x, 0)).2 = 0
      rw [two_nsmul]; exact CharTwo.add_self_eq_zero _
    have h3 := congrArg Prod.fst ((map_eq_zero_iff e e.injective).mp h2)
    exact (smul_eq_zero.mp (show 2 • x = 0 from h3)).resolve_left two_ne_zero
  simpa using LinearMap.finrank_le_finrank_of_injective hf

lemma no_torsion {m n : ℕ} (e : (Fin m → ℤ) ≃+ (Fin n → ℤ) × ZMod 2) : False := by
  have h : 2 • e.symm (0, 1) = 0 := by
    rw [← map_nsmul, show 2 • ((0, 1) : (Fin n → ℤ) × ZMod 2) = 0 from Prod.ext (by simp) rfl, map_zero]
  have := (smul_eq_zero.mp h).resolve_left two_ne_zero
  have := (map_eq_zero_iff e.symm e.symm.injective).mp this
  exact one_ne_zero (α := ZMod 2) (congrArg Prod.snd this)

/-- A homeomorphism gives an isomorphism of the groups. -/
def homeo_group {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (h x) :=
  MonoidHom.toMulEquiv (push (⟨h, h.continuous⟩ : C(X, Y)) rfl)
    (push (⟨h.symm, h.symm.continuous⟩ : C(Y, X)) (h.symm_apply_apply x))
    (MonoidHom.ext fun a => by
      obtain ⟨p, rfl⟩ := cls_surj a
      rw [MonoidHom.comp_apply, push_cls, push_cls]
      exact cls_congr fun t => h.symm_apply_apply _)
    (MonoidHom.ext fun a => by
      obtain ⟨p, rfl⟩ := cls_surj a
      rw [MonoidHom.comp_apply, push_cls, push_cls]
      exact cls_congr fun t => h.apply_symm_apply _)

/-- top.surfaces.classification (b). The number `χ` and the property that each letter occurs with both
exponents depend only on the space `|W|`. -/
theorem invariant {β : Type*} [DecidableEq β] {W' : Word β} (hW : IsWord W) (hW' : IsWord W')
    (h : Surface W ≃ₜ Surface W') : chi W = chi W' ∧ (Both W ↔ Both W') := by
  let x := corner' W 0
  let e : FundamentalGroup (Surface W) x ≃* FundamentalGroup (Surface W') (h x) :=
    homeo_group h x
  let e := e.abelianizationCongr
  have a := homology hW x
  have a' := homology hW' (h x)
  by_cases b : Both W <;> by_cases b' : Both W'
  · obtain ⟨m, hm, ⟨f⟩⟩ := a.1 b
    obtain ⟨n, hn, ⟨g⟩⟩ := a'.1 b'
    let k : (Fin m → ℤ) ≃+ (Fin n → ℤ) := MulEquiv.toAdditive (f.symm.trans (e.trans g))
    have := k.toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_pi, Fintype.card_fin] at this
    exact ⟨by omega, by simp [b, b']⟩
  · obtain ⟨m, hm, ⟨f⟩⟩ := a.1 b
    obtain ⟨n, hn, ⟨g⟩⟩ := a'.2 b'
    exact (no_torsion (MulEquiv.toAdditive (f.symm.trans (e.trans g)))).elim
  · obtain ⟨m, hm, ⟨f⟩⟩ := a.2 b
    obtain ⟨n, hn, ⟨g⟩⟩ := a'.1 b'
    exact (no_torsion (MulEquiv.toAdditive (g.symm.trans (e.symm.trans f)))).elim
  · obtain ⟨m, hm, ⟨f⟩⟩ := a.2 b
    obtain ⟨n, hn, ⟨g⟩⟩ := a'.2 b'
    have h1 := rank_le (MulEquiv.toAdditive (f.symm.trans (e.trans g)))
    have h2 := rank_le (MulEquiv.toAdditive (g.symm.trans (e.symm.trans f)))
    exact ⟨by omega, by simp [b, b']⟩

end

end
end Arche.Lessons.SurfaceWords.Homology
