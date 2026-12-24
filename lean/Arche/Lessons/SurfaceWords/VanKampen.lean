import Arche.Lessons.SurfaceWords.PathValues

/-! top.surfaces.van-kampen.proof, Steps 1 to 3: the group of a union of two open sets.

Mathlib multiplies the classes of loops in the reverse order: in `FundamentalGroup X x` the product `a * b`
is the class of the loop `b` followed by the loop `a`. So a homomorphism to `G` gives values of paths in
the opposite group `Gᵐᵒᵖ`. For the theorem this makes no difference. -/

open Set unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.PathValues
namespace Arche.Lessons.SurfaceWords.VanKampen

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] {x : X}

/-- The class of a loop. -/
def cls (p : Path x x) : FundamentalGroup X x := FundamentalGroup.fromPath (.mk p)

lemma cls_surj (a : FundamentalGroup X x) : ∃ p, cls p = a := by
  obtain ⟨⟨p⟩⟩ := a; exact ⟨p, rfl⟩

lemma cls_eq {p q : Path x x} : cls p = cls q ↔ p.Homotopic q :=
  ⟨fun h => Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h),
    fun h => congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)⟩

lemma cls_trans (p q : Path x x) : cls (p.trans q) = cls q * cls p := rfl

lemma cls_refl : cls (Path.refl x) = 1 := rfl

lemma cls_symm (p : Path x x) : cls p.symm = (cls p)⁻¹ := rfl

lemma map_cls (f : C(X, Y)) (p : Path x x) :
    FundamentalGroup.map f x (cls p) = cls (p.map f.continuous) := rfl

/-- The homomorphism from the fundamental group that a rule for all paths gives. -/
def homOf (Ψ : Val X Gᵐᵒᵖ) (x : X) : FundamentalGroup X x →* G where
  toFun a := unop (Quotient.lift (s := Path.Homotopic.setoid x x) Ψ.val (fun _ _ => Ψ.homotopic) a.toPath)
  map_one' := congrArg unop (Ψ.refl x)
  map_mul' a b := by
    obtain ⟨p, rfl⟩ := cls_surj a
    obtain ⟨q, rfl⟩ := cls_surj b
    exact congrArg unop (Ψ.trans q p)

lemma homOf_cls (Ψ : Val X Gᵐᵒᵖ) (p : Path x x) : homOf Ψ x (cls p) = unop (Ψ.val p) := rfl

/-- The loop `c_y γ c_z⁻¹`. -/
noncomputable def close (c : ∀ y, Path x y) {y z : X} (p : Path y z) : Path x x := (c y).trans (p.trans (c z).symm)

/-- The values `f[c_y γ c_z⁻¹]` of the paths. -/
noncomputable def valOf (c : ∀ y, Path x y) (f : FundamentalGroup X x →* G) : Val X Gᵐᵒᵖ where
  val p := op (f (cls (close c p)))
  homotopic h := congrArg (fun a => op (f a))
    (cls_eq.mpr ((Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _))))
  trans p q := by
    rw [← op_mul, ← map_mul, ← cls_trans]
    refine congrArg (fun a => op (f a)) (cls_eq.mpr (Path.Homotopic.Quotient.eq.mp ?_))
    have e {a b d : X} (u : Path.Homotopic.Quotient b a) (v : Path.Homotopic.Quotient a d) :
        u.symm.trans (u.trans v) = v := by simp [← Path.Homotopic.Quotient.trans_assoc]
    simp [close, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, e]

lemma valOf_loop (c : ∀ y, Path x y) (hc : c x = Path.refl x) (f : FundamentalGroup X x →* G)
    (p : Path x x) : (valOf c f).val p = op (f (cls p)) := by
  refine congrArg (fun a => op (f a)) (cls_eq.mpr (Path.Homotopic.Quotient.eq.mp ?_))
  simp [close, hc, Path.Homotopic.Quotient.mk_trans]

lemma valOf_injective (c : ∀ y, Path x y) (hc : c x = Path.refl x) {f f' : FundamentalGroup X x →* G}
    (h : valOf c f = valOf c f') : f = f' := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨p, rfl⟩ := cls_surj a
  have := congrArg (fun Φ : Val X Gᵐᵒᵖ => Φ.val p) h
  simp only [valOf_loop c hc] at this
  exact op_injective this

/-- Paths `c_y`, where `c_x` is constant. -/
lemma exists_ways [PathConnectedSpace X] (x : X) : ∃ c : ∀ y, Path x y, c x = Path.refl x := by
  classical
  refine ⟨fun y => if h : x = y then (Path.refl x).cast rfl h.symm else PathConnectedSpace.somePath x y, ?_⟩
  simp

lemma trans_congr {y z w y' z' w' : X} {p : Path y z} {q : Path z w} {p' : Path y' z'} {q' : Path z' w'}
    (h : ∀ t, p t = p' t) (k : ∀ t, q t = q' t) (t : I) : (p.trans q) t = (p'.trans q') t := by
  rw [Path.trans_apply, Path.trans_apply]; split_ifs
  exacts [h _, k _]

lemma close_congr {S : Set X} (hx : x ∈ S) (c : ∀ y, Path x y) (d : ∀ y : S, Path ⟨x, hx⟩ y)
    (h : ∀ y t, c y.1 t = d y t) (f : C(I, X)) (hf : ∀ t, f t ∈ S) :
    close c (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) = (close d (into f hf)).map continuous_subtypeVal := by
  refine Path.ext (funext fun t => ?_)
  unfold close
  rw [Path.map_trans, Path.map_trans]
  exact trans_congr (h ⟨f 0, hf 0⟩) (trans_congr (fun _ => rfl) fun _ => h ⟨f 1, hf 1⟩ _) t

/-- The inclusion of a subspace. -/
abbrev incl (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- top.surfaces.van-kampen.proof, the first claim. -/
theorem van_kampen {U V : Set X} (oU : IsOpen U) (oV : IsOpen V) (cover : U ∪ V = univ)
    (cU : IsPathConnected U) (cV : IsPathConnected V) (cUV : IsPathConnected (U ∩ V)) (hx : x ∈ U ∩ V)
    (f : FundamentalGroup U ⟨x, hx.1⟩ →* G) (g : FundamentalGroup V ⟨x, hx.2⟩ →* G)
    (agree : ∀ a : FundamentalGroup (U ∩ V : Set X) ⟨x, hx⟩,
      f (FundamentalGroup.map (⟨inclusion inter_subset_left, continuous_inclusion _⟩ : C((U ∩ V : Set X), U))
          ⟨x, hx⟩ a) =
      g (FundamentalGroup.map (⟨inclusion inter_subset_right, continuous_inclusion _⟩ : C((U ∩ V : Set X), V))
          ⟨x, hx⟩ a)) :
    ∃! h : FundamentalGroup X x →* G, (∀ a, h (FundamentalGroup.map (incl U) ⟨x, hx.1⟩ a) = f a) ∧
      ∀ b, h (FundamentalGroup.map (incl V) ⟨x, hx.2⟩ b) = g b := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.mp cU
  have := isPathConnected_iff_pathConnectedSpace.mp cV
  have := isPathConnected_iff_pathConnectedSpace.mp cUV
  -- the paths `c_y`
  obtain ⟨c, hc⟩ := exists_ways (⟨x, hx⟩ : (U ∩ V : Set X))
  let cu : ∀ y : U, Path (⟨x, hx.1⟩ : U) y := fun y =>
    if h : y.1 ∈ V then (c ⟨y.1, y.2, h⟩).map (continuous_inclusion inter_subset_left)
    else PathConnectedSpace.somePath _ _
  let cv : ∀ y : V, Path (⟨x, hx.2⟩ : V) y := fun y =>
    if h : y.1 ∈ U then (c ⟨y.1, h, y.2⟩).map (continuous_inclusion inter_subset_right)
    else PathConnectedSpace.somePath _ _
  have cu_eq (y : (U ∩ V : Set X)) (t) : cu ⟨y, y.2.1⟩ t = inclusion inter_subset_left (c y t) := by
    simp only [cu, y.2.2, dite_true]; rfl
  have cv_eq (y : (U ∩ V : Set X)) (t) : cv ⟨y, y.2.2⟩ t = inclusion inter_subset_right (c y t) := by
    simp only [cv, y.2.1, dite_true]; rfl
  have cu_x : cu ⟨x, hx.1⟩ = Path.refl _ := Path.ext (funext fun t => by
    rw [cu_eq ⟨x, hx⟩, hc]; rfl)
  have cv_x : cv ⟨x, hx.2⟩ = Path.refl _ := Path.ext (funext fun t => by
    rw [cv_eq ⟨x, hx⟩, hc]; rfl)
  let S : Bool → Set X := fun b => if b then U else V
  have oS : ∀ b, IsOpen (S b) := by rintro (_ | _); exacts [oV, oU]
  have all : ∀ y, ∃ b, y ∈ S b := fun y => by
    rcases (cover ▸ mem_univ y : y ∈ U ∪ V) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  let Φ : ∀ b, Val (S b) Gᵐᵒᵖ := fun b => match b with
    | true => valOf cu f
    | false => valOf cv g
  -- on `U ∩ V` both formulas agree
  have both (φ : C(I, X)) (hu : ∀ t, φ t ∈ U) (hv : ∀ t, φ t ∈ V) :
      (valOf cu f).val (into φ hu) = (valOf cv g).val (into φ hv) := by
    have h (t) : φ t ∈ U ∩ V := ⟨hu t, hv t⟩
    have e₁ : close cu (into φ hu) = (close c (into φ h)).map (continuous_inclusion inter_subset_left) := by
      refine Path.ext (funext fun t => ?_)
      unfold close
      rw [Path.map_trans, Path.map_trans]
      exact trans_congr (cu_eq ⟨φ 0, h 0⟩) (trans_congr (fun _ => rfl) fun _ => cu_eq ⟨φ 1, h 1⟩ _) t
    have e₂ : close cv (into φ hv) = (close c (into φ h)).map (continuous_inclusion inter_subset_right) := by
      refine Path.ext (funext fun t => ?_)
      unfold close
      rw [Path.map_trans, Path.map_trans]
      exact trans_congr (cv_eq ⟨φ 0, h 0⟩) (trans_congr (fun _ => rfl) fun _ => cv_eq ⟨φ 1, h 1⟩ _) t
    change op (f (cls _)) = op (g (cls _))
    rw [e₁, e₂]
    exact congrArg op (agree (cls (close c (into φ h))))
  have ag : Agree Φ := by
    rintro (_ | _) (_ | _) φ hi hj
    · rfl
    · exact (both φ hj hi).symm
    · exact both φ hi hj
    · rfl
  -- Steps 1 and 2
  obtain ⟨Ψ, hΨ⟩ := glue oS all ag
  -- Step 3: the homomorphism, and that it is the only one
  have val_f (p : Path (⟨x, hx.1⟩ : U) ⟨x, hx.1⟩) :
      Ψ.val (p.map continuous_subtypeVal) = op (f (cls p)) := by
    let φ : C(I, X) := (incl U).comp p.toContinuousMap
    have e : Ψ.val (p.map continuous_subtypeVal) = Ψ.val (⟨φ, rfl, rfl⟩ : Path (φ 0) (φ 1)) :=
      Ψ.congr fun t => rfl
    rw [e]
    calc _ = (valOf cu f).val (into φ fun t => (p t).2) := hΨ true φ _
      _ = (valOf cu f).val p := Val.congr _ fun t => rfl
      _ = _ := valOf_loop cu cu_x f p
  have val_g (p : Path (⟨x, hx.2⟩ : V) ⟨x, hx.2⟩) :
      Ψ.val (p.map continuous_subtypeVal) = op (g (cls p)) := by
    let φ : C(I, X) := (incl V).comp p.toContinuousMap
    have e : Ψ.val (p.map continuous_subtypeVal) = Ψ.val (⟨φ, rfl, rfl⟩ : Path (φ 0) (φ 1)) :=
      Ψ.congr fun t => rfl
    rw [e]
    calc _ = (valOf cv g).val (into φ fun t => (p t).2) := hΨ false φ _
      _ = (valOf cv g).val p := Val.congr _ fun t => rfl
      _ = _ := valOf_loop cv cv_x g p
  have hom : (∀ a, homOf Ψ x (FundamentalGroup.map (incl U) ⟨x, hx.1⟩ a) = f a) ∧
      ∀ b, homOf Ψ x (FundamentalGroup.map (incl V) ⟨x, hx.2⟩ b) = g b := by
    constructor
    · intro a
      obtain ⟨p, rfl⟩ := cls_surj a
      exact congrArg unop (val_f p)
    · intro b
      obtain ⟨p, rfl⟩ := cls_surj b
      exact congrArg unop (val_g p)
  -- each loop in `X` is a product of loops `c_y γ c_z⁻¹` in `U` or in `V`
  refine ⟨homOf Ψ x, hom, fun h' H' => ?_⟩
  have H := hom
  generalize homOf Ψ x = h at H ⊢
  let d : ∀ y : X, Path x y := fun y =>
    if m : y ∈ U then (cu ⟨y, m⟩).map continuous_subtypeVal
    else (cv ⟨y, (cover ▸ mem_univ y : y ∈ U ∪ V).resolve_left m⟩).map continuous_subtypeVal
  have du (y : U) (t) : d y.1 t = cu y t := by simp only [d, y.2, dite_true]; rfl
  have dv (y : V) (t) : d y.1 t = cv y t := by
    by_cases m : y.1 ∈ U
    · rw [show d y.1 t = cu ⟨y, m⟩ t from du ⟨y, m⟩ t]
      exact (congrArg Subtype.val (cu_eq ⟨y, m, y.2⟩ t)).trans (congrArg Subtype.val (cv_eq ⟨y, m, y.2⟩ t)).symm
    · simp only [d, m, dite_false]; rfl
  have d_x : d x = Path.refl x := Path.ext (funext fun t => by
    rw [du ⟨x, hx.1⟩, cu_x]; rfl)
  refine valOf_injective d d_x (ext_cover oS all ?_)
  rintro (_ | _) φ hφ
  · change op (h' (cls _)) = op (h (cls _))
    rw [close_congr hx.2 d cv dv φ hφ]
    exact congrArg op ((H'.2 (cls (close cv (into φ hφ)))).trans (H.2 _).symm)
  · change op (h' (cls _)) = op (h (cls _))
    rw [close_congr hx.1 d cu du φ hφ]
    exact congrArg op ((H'.1 (cls (close cu (into φ hφ)))).trans (H.1 _).symm)

end Arche.Lessons.SurfaceWords.VanKampen
