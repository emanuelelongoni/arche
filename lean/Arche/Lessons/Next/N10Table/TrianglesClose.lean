import Arche.Lessons.Next.N10Table.TwoTriangles
import Arche.Lessons.Conics.TangentMap

/-!
geo.table.triangles-close.proof: the six sides of the two triangles touch one conic, and this conic
has five tangents in common with the inner ellipse, so it is the inner ellipse.

The plane is `ℝ × ℝ`, and `(x, y)` is the point `(x : y : 1)` of the projective plane. `Touches E.curve P Q`
says that the line through `P` and `Q` has exactly one point in common with the ellipse.
-/

namespace Arche.Lessons.Next.N10Table.TrianglesClose
open Matrix
open Arche.Lessons.PlaneCurves
open Basic Lines Conics SharedC PascalConverse TwoTriangles
open Arche.Lessons.Conics.TangentMap (Ellipse Touches mem_line)
open scoped Classical
noncomputable section

/-! ### Ellipses as conics of the projective plane -/

/-- The vector `(x, y, 1)`. -/
def vec (P : ℝ × ℝ) : Fin 3 → ℝ := ![P.1, P.2, 1]

lemma vec_ne (P : ℝ × ℝ) : vec P ≠ 0 := fun h => by simpa [vec] using congrFun h 2

/-- The point `(x : y : 1)`. -/
def pt (P : ℝ × ℝ) : Plane ℝ := Projectivization.mk ℝ (vec P) (vec_ne P)

lemma pt_injective : Function.Injective pt := by
  intro P Q h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp [vec] at h0 h1 h2
  subst h2
  exact Prod.ext (by linarith) (by linarith)

/-- The symmetric matrix of an ellipse. -/
def mat (E : Ellipse) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![E.a, E.b, -(E.a * E.m + E.b * E.n);
     E.b, E.c, -(E.b * E.m + E.c * E.n);
     -(E.a * E.m + E.b * E.n), -(E.b * E.m + E.c * E.n),
       E.a * E.m ^ 2 + 2 * E.b * E.m * E.n + E.c * E.n ^ 2 - 1]

variable (E S : Ellipse)

lemma mat_symm : (mat E).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mat_unit : IsUnit (mat E).det := by
  have : (mat E).det = -(E.a * E.c - E.b ^ 2) := by simp [mat, det_fin_three]; ring
  rw [this, isUnit_iff_ne_zero]
  exact neg_ne_zero.2 E.det_pos.ne'

lemma mat_form (P : ℝ × ℝ) : vec P ⬝ᵥ mat E *ᵥ vec P = E.q P := by
  simp [mat, vec, mulVec, dotProduct, Fin.sum_univ_three, Ellipse.q]; ring

lemma mem_curve (P : ℝ × ℝ) : pt P ∈ Γ (mat E) ↔ P ∈ E.curve := by
  rw [pt, mem_mk, mat_form]; rfl

/-- The point `P + t (Q - P)`. -/
def at_ (P Q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (P.1 + t * (Q.1 - P.1), P.2 + t * (Q.2 - P.2))

lemma mem_at {P Q X : ℝ × ℝ} : X ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ↔ ∃ t, X = at_ P Q t := by
  rw [mem_line]
  refine exists_congr fun t => Eq.congr_right ?_
  ext <;> simp [at_]

lemma at_injective {P Q : ℝ × ℝ} (h : P ≠ Q) : Function.Injective (at_ P Q) := by
  intro s t e
  by_contra st
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [at_] at a b
  have a' : (s - t) * (Q.1 - P.1) = 0 := by linarith
  have b' : (s - t) * (Q.2 - P.2) = 0 := by linarith
  exact h (Prod.ext (by linarith [(mul_eq_zero.1 a').resolve_left (sub_ne_zero.2 st)])
    (by linarith [(mul_eq_zero.1 b').resolve_left (sub_ne_zero.2 st)]))

/-- The mixed value of the form at two points. -/
def mix (P Q : ℝ × ℝ) : ℝ := vec P ⬝ᵥ mat E *ᵥ vec Q

/-- On the line through `P` and `Q` the equation is quadratic. -/
lemma q_at (P Q : ℝ × ℝ) (t : ℝ) : E.q (at_ P Q t) =
    (E.q P - 2 * mix E P Q + E.q Q) * t ^ 2 + 2 * (mix E P Q - E.q P) * t + E.q P := by
  simp [mix, at_, mat, vec, mulVec, dotProduct, Fin.sum_univ_three, Ellipse.q]; ring

lemma lead_pos {P Q : ℝ × ℝ} (h : P ≠ Q) : 0 < E.q P - 2 * mix E P Q + E.q Q := by
  have := E.pos (Q.1 - P.1) (Q.2 - P.2) (fun e => h (Prod.ext
    (by linarith [congrArg Prod.fst e]) (by linarith [congrArg Prod.snd e])))
  refine this.trans_eq ?_
  simp [mix, mat, vec, mulVec, dotProduct, Fin.sum_univ_three, Ellipse.q]; ring

lemma one_root {α β γ : ℝ} (h : 0 < α) :
    (∃ s, ∀ t, α * t ^ 2 + 2 * β * t + γ = 0 ↔ t = s) ↔ α * γ - β ^ 2 = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have h1 := (hs s).2 rfl
    have h2 := (hs (-(2 * β) / α - s)).1 (by
      have : α * (-(2 * β) / α - s) ^ 2 + 2 * β * (-(2 * β) / α - s) + γ
        = α * s ^ 2 + 2 * β * s + γ := by field_simp; ring
      rw [this, h1])
    have h3 : β = -(α * s) := by
      have : -(2 * β) / α = 2 * s := by linarith
      rw [div_eq_iff h.ne'] at this
      linarith
    subst h3
    linear_combination α * h1
  · intro h0
    refine ⟨-β / α, fun t => ?_⟩
    have : α * (α * t ^ 2 + 2 * β * t + γ) = (α * t + β) ^ 2 := by linear_combination h0
    rw [← mul_right_inj' h.ne', mul_zero, this, sq_eq_zero_iff, eq_div_iff h.ne']
    constructor <;> intro <;> linarith

lemma touches_disc {P Q : ℝ × ℝ} (h : P ≠ Q) :
    Touches E.curve P Q ↔ E.q P * E.q Q - mix E P Q ^ 2 = 0 := by
  have e : E.q P * E.q Q - mix E P Q ^ 2 = (E.q P - 2 * mix E P Q + E.q Q) * E.q P
      - (mix E P Q - E.q P) ^ 2 := by ring
  rw [e, ← one_root (lead_pos E h)]
  simp only [← q_at]
  constructor
  · rintro ⟨M, hM⟩
    have hM' : M ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ E.curve := hM.symm ▸ Set.mem_singleton M
    obtain ⟨s, hs⟩ := mem_at.1 hM'.1
    refine ⟨s, fun t => ?_⟩
    rw [← (at_injective h).eq_iff (a := t) (b := s), ← hs,
      ← Set.mem_singleton_iff (a := at_ P Q t) (b := M), ← hM]
    exact ⟨fun h' => ⟨mem_at.2 ⟨t, rfl⟩, h'⟩, fun h' => h'.2⟩
  · rintro ⟨s, hs⟩
    refine ⟨at_ P Q s, Set.ext fun X => ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨t, rfl⟩ := mem_at.1 h1
      rw [(hs t).1 h2]; rfl
    · rintro rfl
      exact ⟨mem_at.2 ⟨s, rfl⟩, (hs s).2 rfl⟩

/-- `(x × y)ᵀ adj(N) (x × y) = (xᵀNx)(yᵀNy) - (xᵀNy)²`. -/
lemma gram {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (x y : Fin 3 → ℝ) :
    (x ⨯₃ y) ⬝ᵥ N.adjugate *ᵥ (x ⨯₃ y) = (x ⬝ᵥ N *ᵥ x) * (y ⬝ᵥ N *ᵥ y) - (x ⬝ᵥ N *ᵥ y) ^ 2 := by
  have h1 : N 1 0 = N 0 1 := hN.apply 0 1
  have h2 : N 2 0 = N 0 2 := hN.apply 0 2
  have h3 : N 2 1 = N 1 2 := hN.apply 1 2
  simp [adjugate_fin_three, cross_apply, mulVec, dotProduct, Fin.sum_univ_three, h1, h2, h3]
  ring

/-- The line through `P` and `Q` touches the ellipse exactly if it is a tangent of the conic. -/
lemma touches_iff {P Q : ℝ × ℝ} (h : P ≠ Q) :
    Touches E.curve P Q ↔ IsTangent (mat E) (line (pt P) (pt Q)) := by
  have ne := pt_injective.ne h
  rw [touches_disc E h]
  refine Iff.trans ?_ (step_one (mat_symm E) (mat_unit E) (side_ne ne)).symm
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ _ (vec_ne P)
  obtain ⟨d, hd⟩ := Projectivization.exists_smul_eq_mk_rep ℝ _ (vec_ne Q)
  have e : side (pt P) (pt Q) = ((c : ℝ) * d) • (vec P ⨯₃ vec Q) := by
    rw [side, pt, pt, ← hc, ← hd, Units.smul_def, Units.smul_def, LinearMap.map_smul₂, map_smul,
      smul_smul]
  rw [e, form_smul, inv_def, smul_mulVec, dotProduct_smul, gram (mat_symm E), mat_form, mat_form,
    Ring.inverse_eq_inv', smul_eq_mul, mul_eq_zero, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (mul_ne_zero c.ne_zero d.ne_zero)),
    or_iff_right (inv_ne_zero (mat_unit E).ne_zero)]
  rfl

lemma touches_symm {D : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} (h : Touches D P Q) : Touches D Q P := by
  unfold Touches at *; rwa [Set.pair_comm]

variable {E S}

/-- Through a point pass at most two tangents of an ellipse, and a line has at most two points in
common with `S`. -/
lemma third {P X Y Z : ℝ × ℝ} (hP : P ∈ S.curve) (hX : X ∈ S.curve) (hY : Y ∈ S.curve)
    (hZ : Z ∈ S.curve) (PX : P ≠ X) (PY : P ≠ Y) (PZ : P ≠ Z) (tX : Touches E.curve P X)
    (tY : Touches E.curve P Y) (tZ : Touches E.curve P Z) : X = Y ∨ X = Z ∨ Y = Z := by
  by_contra! ne
  obtain ⟨XY, XZ, YZ⟩ := ne
  let L {Q : ℝ × ℝ} (h : P ≠ Q) : Plane ℝ :=
    Projectivization.mk ℝ (side (pt P) (pt Q)) (side_ne (pt_injective.ne h))
  have mem {Q : ℝ × ℝ} (h : P ≠ Q) (t : Touches E.curve P Q) : L h ∈ Γ (mat E)⁻¹ :=
    (mem_mk _).2 ((step_one (mat_symm E) (mat_unit E) (side_ne (pt_injective.ne h))).1 ((touches_iff E h).1 t))
  have thr {Q : ℝ × ℝ} (h : P ≠ Q) : On (pt P).rep (L h) := by
    rw [on_mk, dotProduct_comm, ← on_iff]; exact on_left _ _
  have dif {Q R : ℝ × ℝ} (h : P ≠ Q) (h' : P ≠ R) (QR : Q ≠ R) (hQ : Q ∈ S.curve)
      (hR : R ∈ S.curve) : L h ≠ L h' := by
    intro e
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 e
    refine no_three (mat_symm S) (mat_unit S) ((mem_curve S P).2 hP) ((mem_curve S Q).2 hQ)
      ((mem_curve S R).2 hR) (pt_injective.ne h) (pt_injective.ne h') (pt_injective.ne QR)
      (side_ne (pt_injective.ne h)) ⟨on_left _ _, on_right _ _, ?_⟩
    rw [on_iff, ← hc, smul_dotProduct, on_iff.1 (on_right _ _), smul_zero]
  exact no_three (mat_symm E).inv (isUnit_nonsing_inv_det _ (mat_unit E)) (mem PX tX) (mem PY tY)
    (mem PZ tZ) (dif PX PY XY hX hY) (dif PX PZ XZ hX hZ) (dif PY PZ YZ hY hZ) (pt P).rep_ne_zero
    ⟨thr PX, thr PY, thr PZ⟩

/-- Step 1, the second points. A line through a point `P` of `S` that touches the inner ellipse passes
through the interior of `S`, so its second point on `S` is different from `P`. -/
lemma second (h : E.curve ⊆ S.inside) {P X Q : ℝ × ℝ} (PX : P ≠ X) (t : Touches E.curve P X)
    (hQ : (line[ℝ, P, X] : Set (ℝ × ℝ)) ∩ S.curve = {P, Q}) :
    P ∈ S.curve ∧ Q ∈ S.curve ∧ P ≠ Q ∧ Touches E.curve P Q ∧ line[ℝ, P, Q] = line[ℝ, P, X] := by
  have hP' : P ∈ (line[ℝ, P, X] : Set (ℝ × ℝ)) ∩ S.curve := hQ ▸ by simp
  have hQ' : Q ∈ (line[ℝ, P, X] : Set (ℝ × ℝ)) ∩ S.curve := hQ ▸ by simp
  have PQ : P ≠ Q := by
    rintro rfl
    obtain ⟨M, hM⟩ := t
    have hM : M ∈ (line[ℝ, P, X] : Set (ℝ × ℝ)) ∩ E.curve := hM ▸ rfl
    obtain ⟨s, rfl⟩ := mem_at.1 hM.1
    have neg : S.q (at_ P X s) < 0 := h hM.2
    have hP0 : S.q P = 0 := hP'.2
    have lead := lead_pos S PX
    rw [q_at, hP0] at neg
    rw [hP0] at lead
    set α := 0 - 2 * mix S P X + S.q X
    set β := mix S P X
    -- the second zero of the quadratic equation
    have z : S.q (at_ P X (-(2 * β) / α)) = 0 := by
      rw [q_at, hP0]
      change α * _ ^ 2 + 2 * (β - 0) * _ + 0 = 0
      field_simp; ring
    have mem : at_ P X (-(2 * β) / α) ∈ (line[ℝ, P, X] : Set (ℝ × ℝ)) ∩ S.curve :=
      ⟨mem_at.2 ⟨_, rfl⟩, z⟩
    rw [hQ] at mem
    have e : at_ P X (-(2 * β) / α) = at_ P X 0 := by
      have : at_ P X 0 = P := by simp [at_]
      rw [this]; simpa using mem
    have := at_injective PX e
    rw [div_eq_zero_iff, or_iff_left lead.ne'] at this
    have β0 : β = 0 := by linarith
    rw [β0] at neg
    nlinarith [sq_nonneg s]
  have same : line[ℝ, P, Q] = line[ℝ, P, X] := by
    obtain ⟨r, hr⟩ := mem_at.1 hQ'.1
    have nr : r ≠ 0 := by rintro rfl; exact PQ (by rw [hr]; simp [at_])
    refine SetLike.coe_injective (Set.ext fun Y => ?_)
    rw [mem_at, mem_at, hr]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u * r, by ext <;> simp [at_] <;> ring⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u / r, by ext <;> simp [at_] <;> field_simp⟩
  exact ⟨hP'.2, hQ'.2, PQ, by unfold Touches at *; rwa [same], same⟩

/-- The triangle `ABC` has its corners on `S`, and its sides touch `E`. -/
structure Fits (S E : Ellipse) (A B C : ℝ × ℝ) : Prop where
  hA : A ∈ S.curve
  hB : B ∈ S.curve
  hC : C ∈ S.curve
  AB : A ≠ B
  BC : B ≠ C
  CA : C ≠ A
  tAB : Touches E.curve A B
  tBC : Touches E.curve B C
  tCA : Touches E.curve C A

lemma Fits.rot {A B C : ℝ × ℝ} (h : Fits S E A B C) : Fits S E B C A :=
  ⟨h.hB, h.hC, h.hA, h.BC, h.CA, h.AB, h.tBC, h.tCA, h.tAB⟩

/-- A tangent of the inner ellipse through a corner `A` is `AB` or `AC`, and its second point on `S`
is `B` or `C`. -/
lemma Fits.next {A B C X : ℝ × ℝ} (h : Fits S E A B C) (hX : X ∈ S.curve) (AX : A ≠ X)
    (t : Touches E.curve A X) : X = B ∨ X = C := by
  rcases third h.hA hX h.hB h.hC AX h.AB h.CA.symm t h.tAB (touches_symm h.tCA) with e | e | e
  exacts [.inl e, .inr e, absurd e h.BC]

/-- The case in which the point `A'` is the corner `A`. -/
lemma Fits.corner {A B C X Y : ℝ × ℝ} (h : Fits S E A B C) (hX : X ∈ S.curve) (hY : Y ∈ S.curve)
    (AX : A ≠ X) (AY : A ≠ Y) (XY : X ≠ Y) (tX : Touches E.curve A X) (tY : Touches E.curve A Y) :
    Touches E.curve X Y := by
  rcases h.next hX AX tX with rfl | rfl <;> rcases h.next hY AY tY with rfl | rfl
  exacts [absurd rfl XY, h.tBC, touches_symm h.tBC, absurd rfl XY]

/-- geo.table.triangles-close.proof. The inner ellipse `E` lies in the interior of `S`, and `ABC` is a
triangle with its corners on `S` whose sides touch `E`. Two different lines through the point `A'` of
`S`, given by the points `X` and `Y`, touch `E`, and `B'` and `C'` are their second points on `S`.
Then `B'` and `C'` are different, and the line `B'C'` touches `E`. -/
theorem triangles_close {S E : Ellipse} (h : E.curve ⊆ S.inside) {A B C : ℝ × ℝ}
    (hA : A ∈ S.curve) (hB : B ∈ S.curve) (hC : C ∈ S.curve) (AB : A ≠ B) (BC : B ≠ C) (CA : C ≠ A)
    (tAB : Touches E.curve A B) (tBC : Touches E.curve B C) (tCA : Touches E.curve C A)
    {A' B' C' X Y : ℝ × ℝ} (AX : A' ≠ X) (AY : A' ≠ Y) (tX : Touches E.curve A' X)
    (tY : Touches E.curve A' Y) (two : line[ℝ, A', X] ≠ line[ℝ, A', Y])
    (hB' : (line[ℝ, A', X] : Set (ℝ × ℝ)) ∩ S.curve = {A', B'})
    (hC' : (line[ℝ, A', Y] : Set (ℝ × ℝ)) ∩ S.curve = {A', C'}) :
    B' ≠ C' ∧ Touches E.curve B' C' := by
  have F : Fits S E A B C := ⟨hA, hB, hC, AB, BC, CA, tAB, tBC, tCA⟩
  obtain ⟨sA, sB, nB, tB, lB⟩ := second h AX tX hB'
  obtain ⟨-, sC, nC, tC, lC⟩ := second h AY tY hC'
  have BC' : B' ≠ C' := by rintro rfl; exact two (lB.symm.trans lC)
  refine ⟨BC', ?_⟩
  by_cases a : A' = A
  · subst a; exact F.corner sB sC nB nC BC' tB tC
  by_cases b : A' = B
  · subst b; exact F.rot.corner sB sC nB nC BC' tB tC
  by_cases c : A' = C
  · subst c; exact F.rot.rot.corner sB sC nB nC BC' tB tC
  -- Step 1: the second points are not corners of the first triangle
  have new {Q : ℝ × ℝ} (nQ : A' ≠ Q) (tQ : Touches E.curve A' Q) : Q ≠ A ∧ Q ≠ B ∧ Q ≠ C := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact (F.next sA nQ.symm (touches_symm tQ)).elim b c
    · exact (F.rot.next sA nQ.symm (touches_symm tQ)).elim c a
    · exact (F.rot.rot.next sA nQ.symm (touches_symm tQ)).elim a b
  obtain ⟨b1, b2, b3⟩ := new nB tB
  obtain ⟨c1, c2, c3⟩ := new nC tC
  -- Step 2
  let p : Fin 6 → ℝ × ℝ := ![A, B, C, A', B', C']
  have nd : [A, B, C, A', B', C'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨AB, CA.symm, Ne.symm a, b1.symm, c1.symm⟩, ⟨BC, Ne.symm b, b2.symm, c2.symm⟩,
      ⟨Ne.symm c, b3.symm, c3.symm⟩, ⟨nB, nC⟩, BC'⟩
  have pinj : Function.Injective p := List.nodup_ofFn.1 (by simpa [p, List.ofFn_succ] using nd)
  have cinj : Function.Injective (pt ∘ p) := pt_injective.comp pinj
  have cM (i) : (pt ∘ p) i ∈ Γ (mat S) := by
    refine (mem_curve S _).2 ?_
    fin_cases i
    exacts [hA, hB, hC, sA, sB, sC]
  obtain ⟨N, hN, uN, ⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := two_triangles (mat_symm S) (mat_unit S)
    (A := pt A) (B := pt B) (C := pt C) (A' := pt A') (B' := pt B') (C' := pt C')
    (by simpa using nd.map pt_injective) (by
      simp only [List.forall_mem_cons, mem_curve]
      exact ⟨hA, hB, hC, sA, sB, sC, by simp⟩)
  have zN (i) : dualSide cinj i ∈ Γ N⁻¹ := by
    rw [dual_tangent cinj hN uN]
    fin_cases i
    exacts [h1, h2, h6, h5, h4, h3]
  -- the five common tangents
  have tan (i : Fin 6) : dualSide cinj i ∈ Γ (mat E)⁻¹ ↔ Touches E.curve (p (e₁ i)) (p (e₂ i)) := by
    rw [dual_tangent cinj (mat_symm E) (mat_unit E), touches_iff E (pinj.ne (e_ne i))]; rfl
  have zE (i) (hi : i ≠ 3) : dualSide cinj i ∈ Γ (mat E)⁻¹ := by
    rw [tan]
    fin_cases i
    exacts [tAB, tBC, touches_symm tC, absurd rfl hi, tB, tCA]
  have tinj := inj (step_two (mat_symm S) (mat_unit S) cinj cM)
  obtain ⟨r, -, hr⟩ := five_common hN.inv (mat_symm E).inv (isUnit_nonsing_inv_det _ uN)
    (isUnit_nonsing_inv_det _ (mat_unit E)) ((Finset.univ.erase (3 : Fin 6)).image (dualSide cinj))
    (by rw [Finset.card_image_of_injective _ tinj]; simp)
    (by simp only [Finset.mem_image]; rintro _ ⟨i, -, rfl⟩; exact zN i)
    (by
      simp only [Finset.mem_image]; rintro _ ⟨i, hi, rfl⟩
      exact zE i (Finset.ne_of_mem_erase hi))
  refine (tan 3).1 ?_
  have z := zN 3
  change _ ⬝ᵥ _ = _ at z ⊢
  rw [hr, smul_mulVec, dotProduct_smul, z, smul_zero]

end
end Arche.Lessons.Next.N10Table.TrianglesClose
