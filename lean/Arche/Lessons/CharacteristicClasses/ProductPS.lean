import Arche.Lessons.CharacteristicClasses.Axis

/-! Step 3 of top.bundles.projective-bundle.proof: the cohomology of `Y × K P^m`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.ProductPS
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Cup hiding one
open Arche.Lessons.CharacteristicClasses.Cohomology
open Arche.Lessons.CharacteristicClasses.Cross Arche.Lessons.CharacteristicClasses.Iterate
open Arche.Lessons.CharacteristicClasses.Power Arche.Lessons.CharacteristicClasses.Hyper
open Arche.Lessons.CharacteristicClasses.Axis
open scoped LinearAlgebra.Projectivization

variable {K : Type} [RCLike K] {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d n : ℕ}

/-- `π^*b ∪ a^i` in the degree `n`, for `b` in the degree `n - di`; it is `0` for `di > n`. -/
def term (π : C(X,Y)) (a : HC R X ∅ d) (n i : ℕ) : HC R Y ∅ (n - d*i) →ₗ[R] HC R X ∅ n :=
  if h : d*i ≤ n then ((ab (Nat.sub_add_cancel h)).flip (pw a i)).comp (pul π _) else 0
lemma term_eq (π : C(X,Y)) (a : HC R X ∅ d) {i : ℕ} (h : d*i ≤ n) (b) :
    term π a n i b = ab (Nat.sub_add_cancel h) (pul π _ b) (pw a i) := by rw [term,dite_eq_left h]; rfl
lemma pul_term {X' : Type} [TopologicalSpace X'] (φ : C(X',X)) (π : C(X,Y)) (a : HC R X ∅ d) (i : ℕ) (b) :
    pul φ n (term π a n i b) = term (π.comp φ) (pul φ d a) n i b := by
  by_cases h : d*i ≤ n
  · rw [term_eq _ _ h,term_eq _ _ h,pul_ab,pul_pw]
    exact congrArg (fun s => ab _ s _) (pull_comp φ π _ _ (Set.mapsTo_empty _ _) _ b)
  · rw [term,term,dite_eq_right h,dite_eq_right h]; exact map_zero _

/-- Every element of `H^n(X)` is in exactly one way a sum `∑_{i<k} π^*b_i ∪ a^i`. -/
def Free (π : C(X,Y)) (a : HC R X ∅ d) (k : ℕ) : Prop := ∀ (n : ℕ) (z : HC R X ∅ n),
  ∃! b : ∀ i : Fin k, HC R Y ∅ (n - d*i), (∀ i : Fin k, n < d*i → b i = 0) ∧ z = ∑ i : Fin k, term π a n i (b i)

set_option maxHeartbeats 800000 in
/-- The step: `X' ⊆ X` with the complement data. -/
lemma free_step (π : C(X,Y)) (a : HC R X ∅ d) (W : Set X) {X' : Type} [TopologicalSpace X'] (j : C(X',X)) (hj : ∀ x, j x ∈ W)
    (hW : ∀ n (x : HC R W ∅ n), pul (⟨fun x => ⟨j x,hj x⟩,by fun_prop⟩ : C(X',W)) n x = 0 → x = 0) {k : ℕ}
    (ih : Free (R := R) (π.comp j) (pul j d a) k)
    (T : ∀ n, HC R Y ∅ n → HC R X W (n + d*k)) (hT : ∀ n, Bijective (T n)) (hT0 : ∀ n, T n 0 = 0)
    (hTa : ∀ n b, abs' R W _ (T n b) = ab rfl (pul π n b) (pw a k))
    (hlow : ∀ n, n < d*k → ∀ x : HC R X W n, x = 0) : Free (R := R) π a (k+1) := by
  obtain ⟨D,i₀,e₁,e₂,e₃,-⟩ := triple (R := R) (A := W) (B := ∅) (Set.empty_subset W)
  let j' : C(X',W) := ⟨fun x => ⟨j x,hj x⟩,by fun_prop⟩
  have jj (n) (x : HC R X ∅ n) : pul j' n (rest R W n x) = pul j n x := pull_comp j' (val W) _ _ (Set.mapsTo_empty _ _) n x
  -- a class that vanishes on `X'` comes from `(X,W)`
  have lift (n) (x : HC R X ∅ n) (h : pul j n x = 0) : ∃ y, abs' R W n y = x :=
    (e₁ n x).mp (hW n _ ((jj n x).trans h))
  have kill (n) (y : HC R X W n) : pul j n (abs' R W n y) = 0 := by
    rw [← jj]
    exact (congrArg (pul j' n) ((e₁ n _).mpr ⟨y,rfl⟩)).trans (map_zero _)
  -- the restriction to `X'` is surjective, so classes of `(X,W)` inject
  have sj (n) (x : HC R W ∅ n) : ∃ y : HC R X ∅ n, rest R W n y = x := by
    obtain ⟨b,⟨-,hb⟩,-⟩ := ih n (pul j' n x)
    refine ⟨∑ i : Fin k, term π a n i (b i),sub_eq_zero.mp (hW n _ ?_)⟩
    refine (map_sub (pul j' n) _ _).trans (sub_eq_zero.mpr ?_)
    rw [jj,map_sum,hb]
    exact Finset.sum_congr rfl fun i _ => pul_term j π a i _
  have inj (n) (y : HC R X W n) (h : abs' R W n y = 0) : y = 0 := by
    cases n with
    | zero => exact i₀ (h.trans (map_zero _).symm)
    | succ n =>
      obtain ⟨x,rfl⟩ := (e₃ n y).mp h
      obtain ⟨z,rfl⟩ := sj n x
      exact (e₂ n _).mpr ⟨z,rfl⟩
  have top (n) (h : d*k ≤ n) (b : HC R Y ∅ (n - d*k)) : ∃ y : HC R X W n, abs' R W n y = term π a n k b ∧ (y = 0 → b = 0) := by
    obtain ⟨l,rfl⟩ : ∃ l, n = l + d*k := ⟨n - d*k,by omega⟩
    have e : l + d*k - d*k = l := Nat.add_sub_cancel _ _
    rw [term_eq π a h]
    have gen : ∀ (q : ℕ) (hq : q + d*k = l + d*k) (hq' : q = l) (b : HC R Y ∅ q),
        ∃ y : HC R X W (l + d*k), abs' R W _ y = ab hq (pul π _ b) (pw a k) ∧ (y = 0 → b = 0) := by
      rintro q hq rfl b
      exact ⟨T q b,hTa q b,fun h => (hT q).1 (h.trans (hT0 q).symm)⟩
    exact gen _ _ e b
  have cover (n) (h : d*k ≤ n) (y : HC R X W n) : ∃ b, abs' R W n y = term π a n k b := by
    obtain ⟨l,rfl⟩ : ∃ l, n = l + d*k := ⟨n - d*k,by omega⟩
    have e : l + d*k - d*k = l := Nat.add_sub_cancel _ _
    obtain ⟨b,rfl⟩ := (hT l).2 y
    have gen : ∀ (q : ℕ) (hq : q + d*k = l + d*k) (hq' : q = l),
        ∃ b' : HC R Y ∅ q, abs' R W _ (T l b) = ab hq (pul π _ b') (pw a k) := by
      rintro q hq rfl; exact ⟨b,hTa q b⟩
    obtain ⟨b',hb'⟩ := gen _ (Nat.sub_add_cancel h) e
    exact ⟨b',by rw [term_eq π a h,hb']⟩
  -- the last term vanishes on `X'`
  have last (n) (b) : pul j n (term π a n k b) = 0 := by
    by_cases h : d*k ≤ n
    · obtain ⟨y,hy,-⟩ := top n h b
      rw [← hy,kill]
    · rw [term,dite_eq_right h]; exact map_zero _
  have uniq (n) (c : ∀ i : Fin (k+1), HC R Y ∅ (n - d*i)) (hc : ∀ i : Fin (k+1), n < d*i → c i = 0)
      (h : ∑ i : Fin (k+1), term π a n i (c i) = 0) : c = 0 := by
    rw [Fin.sum_univ_castSucc] at h
    have h' := congrArg (pul j n) h
    have hz : pul j n (term π a n (Fin.last k : Fin (k+1)) (c (Fin.last k))) = 0 := last n _
    rw [map_add,hz,add_zero,map_sum,map_zero] at h'
    have h₁ : (fun i : Fin k => c i.castSucc) = 0 := (ih n 0).unique
      ⟨fun i hi => hc i.castSucc hi,by rw [← h']; exact Finset.sum_congr rfl fun i _ => pul_term j π a i _⟩
      ⟨fun _ _ => rfl,by simp⟩
    have h₂ : c (Fin.last k) = 0 := by
      by_cases hk : d*k ≤ n
      · have hs : ∑ i : Fin k, term π a n i.castSucc (c i.castSucc) = 0 := Finset.sum_eq_zero fun i _ => by
          rw [show c i.castSucc = 0 from congrFun h₁ i]; exact map_zero _
        rw [hs,zero_add] at h
        obtain ⟨y,hy,hb⟩ := top n hk (c (Fin.last k))
        exact hb (inj n y (hy.trans h))
      · exact hc _ (not_le.mp hk)
    funext i
    refine Fin.lastCases h₂ (fun i => ?_) i
    exact congrFun h₁ i
  intro n z
  obtain ⟨b,⟨hb₀,hb⟩,-⟩ := ih n (pul j n z)
  obtain ⟨y,hy⟩ := lift n (z - ∑ i : Fin k, term π a n i (b i)) (by
    rw [map_sub,map_sum,hb,sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => (pul_term j π a i _).symm)
  have hl : ∃ c : HC R Y ∅ (n - d*k), (n < d*k → c = 0) ∧ abs' R W n y = term π a n k c := by
    by_cases hk : d*k ≤ n
    · obtain ⟨c,hc⟩ := cover n hk y
      exact ⟨c,fun h => absurd h (not_lt.mpr hk),hc⟩
    · exact ⟨0,fun _ => rfl,by rw [hlow n (not_le.mp hk) y,map_zero,map_zero]⟩
  obtain ⟨c,hc₀,hc⟩ := hl
  let B : ∀ i : Fin (k+1), HC R Y ∅ (n - d*i) := Fin.snoc (α := fun i : Fin (k+1) => HC R Y ∅ (n - d*i)) b c
  have B₁ (i : Fin k) : B i.castSucc = b i := Fin.snoc_castSucc (α := fun i : Fin (k+1) => HC R Y ∅ (n - d*i)) c b i
  have B₂ : B (Fin.last k) = c := Fin.snoc_last (α := fun i : Fin (k+1) => HC R Y ∅ (n - d*i)) c b
  have B₀ : ∀ i : Fin (k+1), n < d*i → B i = 0 := fun i => by
    refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
    · rw [B₂]; exact hc₀ h
    · rw [B₁]; exact hb₀ i h
  have Bz : z = ∑ i : Fin (k+1), term π a n i (B i) := by
    rw [Fin.sum_univ_castSucc,B₂]
    simp only [B₁]
    refine (sub_eq_iff_eq_add'.mp ?_)
    exact hy.symm.trans hc
  refine ⟨B,⟨B₀,Bz⟩,fun B' ⟨h₀,h⟩ => sub_eq_zero.mp (uniq n (B' - B) (fun i hi => ?_) ?_)⟩
  · rw [Pi.sub_apply,h₀ i hi,B₀ i hi,sub_zero]
  · simp only [Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
    rw [← h,← Bz,sub_self]

/-! ### The space `Y × K P^m` -/
lemma It_zero : ∀ {m : ℕ} (O : Fin m → Set X) (hO : ∀ i, IsOpen (O i)) (α : ∀ i, HC R X (O i) d),
    It O hO α (0 : HC R X ∅ n) = 0
  | 0, O, hO, α => by rw [It]; exact map_zero _
  | m+1, O, hO, α => by rw [It,It_zero]; exact (congrFun (congrArg _ (map_zero _)) _).trans (LinearMap.zero_apply _)
lemma It_congr {m : ℕ} {O O' : Fin m → Set X} (e : O = O') (hO : ∀ i, IsOpen (O i)) (hO' : ∀ i, IsOpen (O' i))
    (α : ∀ i, HC R X (O i) d) (α' : ∀ i, HC R X (O' i) d) (h : ∀ i, Set.MapsTo (.id X : C(X,X)) (O' i) (O i))
    (hα : ∀ i, pull R (.id X) (h i) d (α i) = α' i) (g : Set.MapsTo (.id X : C(X,X)) (U O') (U O)) (x : HC R X ∅ n) :
    pull R (.id X) g _ (It O hO α x) = It O' hO' α' x := by
  subst e
  have : α = α' := funext fun i => (pull_id (h i) d (α i)).symm.trans (hα i)
  subst this
  exact pull_id g _ _

/-- The inclusion of the lines in `K^{m+1}`. -/
def incl' {m : ℕ} : V K m →ₗ[K] V K (m+1) where
  toFun v := Fin.snoc v 0
  map_add' v w := funext fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_smul' c v := funext fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
lemma incl_inj {m : ℕ} : Injective (incl' (K := K) (m := m)) := fun v w h => funext fun j => by
  have := congrFun h j.castSucc
  simpa [incl'] using this
def inc (K : Type) [RCLike K] (m : ℕ) : C(PS K m,PS K (m+1)) :=
  ⟨Projectivization.map incl' incl_inj,Projectivization.continuous_map _ (LinearMap.continuous_of_finiteDimensional _)⟩
lemma inc_mk {m : ℕ} (v : V K m) (hv : v ≠ 0) :
    inc K m (.mk K v hv) = .mk K (Fin.snoc v 0) (fun h => hv (incl_inj (h.trans (map_zero _).symm))) := rfl

/-- The union of the charts `x_i ≠ 0`, `i < m`: the complement of the point `q`. -/
abbrev Wh (K : Type) [RCLike K] (m : ℕ) : Set (PS K m) := U fun i : Fin m => Ch' i.castSucc
lemma mem_Wh {m : ℕ} (v : V K m) (hv : v ≠ 0) : Projectivization.mk K v hv ∈ Wh K m ↔ ∃ i : Fin m, v i.castSucc ≠ 0 :=
  exists_congr fun i => mem_ch _ _ _
/-- The space `P ∖ q` can be deformed to the hyperplane `x_m = 0`. -/
lemma retract (m : ℕ) : ∃ (ρ : C(Wh K (m+1),PS K m)) (G : C(I × Wh K (m+1),Wh K (m+1))),
    (∀ ℓ, (G (0,ℓ)).1 = inc K m (ρ ℓ)) ∧ ∀ ℓ, G (1,ℓ) = ℓ := by
  let F₁ : PUnit × V K (m+1) → V K m := fun p i => p.2 i.castSucc
  obtain ⟨ρ,hρ⟩ := flow (K := K) (Wh K (m+1)) F₁ (by fun_prop) (fun _ _ _ => rfl) (fun t v hv h g => by
    obtain ⟨i,hi⟩ := (mem_Wh v hv).mp h
    exact hi (congrFun g i))
  let F : I × V K (m+1) → V K (m+1) := fun p => Fin.snoc (fun i : Fin (m+1) => p.2 i.castSucc) (((p.1:ℝ):K) * p.2 (Fin.last (m+1)))
  have hF : Continuous F := continuous_pi fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [F,Fin.snoc_last]
      exact (RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul (by fun_prop)
    · simp only [F,Fin.snoc_castSucc]; fun_prop
  have Fc (t v) (i : Fin (m+1)) : F (t,v) i.castSucc = v i.castSucc := Fin.snoc_castSucc (α := fun _ => K) _ _ _
  obtain ⟨G,hG⟩ := flow (K := K) (Wh K (m+1)) F hF (fun t c v => funext fun j => by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [F,Fin.snoc_last,Pi.smul_apply,smul_eq_mul]; ring
      · simp only [F,Fin.snoc_castSucc,Pi.smul_apply]) (fun t v hv h g => by
    obtain ⟨i,hi⟩ := (mem_Wh v hv).mp h
    exact hi (by rw [← Fc t v,g]; rfl))
  have hGm (p) : G p ∈ Wh K (m+1) := by
    obtain ⟨t,⟨ℓ,hℓ⟩⟩ := p
    induction ℓ using Projectivization.ind with | h v hv =>
    rw [hG,mem_Wh]
    obtain ⟨i,hi⟩ := (mem_Wh v hv).mp hℓ
    exact ⟨i,by rw [Fc]; exact hi⟩
  refine ⟨⟨fun ℓ => ρ (⟨⟩,ℓ),by fun_prop⟩,⟨fun p => ⟨G p,hGm p⟩,G.continuous.subtype_mk _⟩,fun ⟨ℓ,hℓ⟩ => ?_,fun ⟨ℓ,hℓ⟩ => ?_⟩
  · induction ℓ using Projectivization.ind with | h v hv =>
    change G (0,_) = inc K m (ρ (⟨⟩,_))
    rw [hG,hρ,inc_mk]
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,?_⟩
    rw [one_smul]
    change Fin.snoc _ _ = Fin.snoc _ _
    congr 1; simp
  · induction ℓ using Projectivization.ind with | h v hv =>
    refine Subtype.ext ?_
    change G (1,_) = _
    rw [hG]
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,?_⟩
    rw [one_smul]; symm
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [F]
    · exact Fc _ _ _

/-- What Step 3 needs from the classes `a` of the projective spaces. -/
structure Classes {u : HC R K {x | x ≠ 0} (d+1)} (hu : Gen K (d+1) u) (a : ∀ m, HC R (PS K m) ∅ (d+1)) : Prop where
  gen : ∀ x : HC R (PS K 1) ∅ (d+1), ∃ r : R, x = r • a 1
  free : ∀ r : R, r • a 1 = 0 → r = 0
  line : ∀ {m} (i : Fin m), pul (J i) (d+1) (a m) = a 1
  hyper : ∀ m, pul (inc K m) (d+1) (a (m+1)) = a m

lemma empty_zero [IsEmpty X] (x : HC R X ∅ n) : x = 0 := by
  obtain ⟨f,hf,rfl⟩ := Cochains.rep x
  have : f = 0 := cc_ext fun σ => isEmptyElim (σ (corner 0))
  refine (cl_zero _).mpr ?_
  rw [this]; exact Submodule.zero_mem _

set_option maxHeartbeats 800000 in
/-- Step 3 of top.bundles.projective-bundle.proof: part (a) for `Y × PS K m`, under the hypothesis
`Classes hu a` on the classes `a m`. That the classes of the line bundles `γ_m` satisfy `Classes` is
not proved in this folder, so this is not a certificate of the atom. -/
theorem product {u : HC R K {x | x ≠ 0} (d+1)} (hu : Gen K (d+1) u) {a : ∀ m, HC R (PS K m) ∅ (d+1)}
    (A : Classes hu a) : ∀ (m : ℕ) (Y : Type) [TopologicalSpace Y],
      Free (R := R) (ContinuousMap.fst : C(Y × PS K m,Y)) (pul ContinuousMap.snd (d+1) (a m)) (m+1) := by
  -- the step for one `m`, if the space without the point is known
  have key (m : ℕ) (Y : Type) [TopologicalSpace Y] {X' : Type} [TopologicalSpace X'] (j : C(X',Y × PS K m))
      (hj : ∀ x, (j x).2 ∈ Wh K m)
      (hW : ∀ n (x : HC R {p : Y × PS K m | p.2 ∈ Wh K m} ∅ n),
        pul (⟨fun x => ⟨j x,hj x⟩,by fun_prop⟩ : C(X',{p : Y × PS K m | p.2 ∈ Wh K m})) n x = 0 → x = 0)
      (ih : Free (R := R) (ContinuousMap.fst.comp j) (pul j (d+1) (pul ContinuousMap.snd (d+1) (a m))) m) :
      Free (R := R) (ContinuousMap.fst : C(Y × PS K m,Y)) (pul ContinuousMap.snd (d+1) (a m)) (m+1) := by
    choose α hα using fun i : Fin m => concentrate (R := R) (K := K) i.castSucc (a m)
    choose r hr hr' using fun i : Fin m => axis hu A.gen A.free i (A.line i) (α i) (hα i)
    let O : Fin m → Set (Y × PS K m) := fun i => {p | p.2 ∈ Ch' i.castSucc}
    have hO i : IsOpen (O i) := (ch_open _).preimage continuous_snd
    let β : ∀ i, HC R (Y × PS K m) (O i) (d+1) := fun i => pull R ContinuousMap.snd (fun _ h => h) (d+1) (α i)
    let c : C(Y × (Fin m → K),Fin m → K) := ContinuousMap.snd
    let Φ : C(Y × (Fin m → K),Y × PS K m) := ⟨fun p => (p.1,chart K m p.2),by fun_prop⟩
    have hΦO i : Φ ⁻¹' O i = Oc c i := Set.ext fun p => chart_mem p.2 i
    have hΦ : Φ ⁻¹' U O = U (Oc c) := Set.ext fun p => exists_congr fun i => chart_mem p.2 i
    have hΦ' : Set.MapsTo Φ (U (Oc c)) (U O) := fun p h => by rw [← hΦ] at h; exact h
    obtain ⟨g,hg₁,hg₂⟩ := chart_inv (K := K) m
    have hn (w) : chart K m w ∈ Ch' (K := K) (Fin.last m) := by
      refine (mem_ch _ _ _).mpr ?_
      rw [sn,Fin.snoc_last (α := fun _ => K)]; exact one_ne_zero
    have ex (n) : Bijective (pull R Φ hΦ' n) := by
      refine bij_congr hΦ (fun _ h => h) _ (excise (R := R) Φ (U_open hO) {p | p.2 ∈ Ch' (Fin.last m)}
        ((ch_open _).preimage continuous_snd) ⟨fun p => (p.1.1,g ⟨p.1.2,p.2⟩),by fun_prop⟩ (fun p => hn p.2)
        (fun p => Prod.ext rfl (hg₁ p.2 _)) (fun p => Prod.ext rfl (hg₂ ⟨p.1.2,p.2⟩))
        (Set.eq_univ_of_forall fun p => ?_) n)
      obtain ⟨y,ℓ⟩ := p
      induction ℓ using Projectivization.ind with | h v hv =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      revert hi
      refine Fin.lastCases (fun hi => ?_) (fun i hi => ?_) i
      · exact .inr ((mem_ch _ v hv).mpr hi)
      · exact .inl ⟨i,(mem_ch _ v hv).mpr hi⟩
    obtain ⟨it₁,it₂⟩ := iterated hu m (Y × (Fin m → K)) Y (.refl _) ContinuousMap.fst c (fun _ => rfl) r hr
    have hT (n) (b : HC R Y ∅ n) : pull R Φ hΦ' _ (It O hO β (pul ContinuousMap.fst n b)) =
        It (Oc c) (fun i => off_open _) (al u c r) (pul ContinuousMap.fst n b) := by
      have h₁ := It_pull (R := R) Φ O hO β (pul ContinuousMap.fst n b)
      have h₂ : pul Φ n (pul (R := R) ContinuousMap.fst n b) = pul ContinuousMap.fst n b :=
        pull_comp Φ ContinuousMap.fst _ _ (Set.mapsTo_empty _ _) n b
      rw [h₂] at h₁
      have e₀ (i : Fin m) : pull R (.id _) (A := Oc c i) (fun p h => (chart_mem p.2 i).mpr h) (d+1)
          (pull R Φ (A := Φ ⁻¹' O i) (fun _ h => h) (d+1) (β i)) = al u c r i := by
        have hq : Set.MapsTo ((chart K m).comp c) (Oc c i) (Ch' i.castSucc) := fun p h => (chart_mem p.2 i).mpr h
        have hco : Set.MapsTo c (Oc c i) (Oc (.id (Fin m → K)) i) := fun _ h => h
        have hq' : Set.MapsTo Φ (Oc c i) (O i) := hq
        have hs : Set.MapsTo Φ (Φ ⁻¹' O i) (O i) := fun _ h => h
        have e₁ := (pull_comp (R := R) (.id _) Φ (fun p h => (chart_mem p.2 i).mpr h) hs hq' (d+1) (β i)).trans
          (pull_comp Φ ContinuousMap.snd hq' (fun _ h => h) hq (d+1) (α i))
        exact e₁.trans ((pull_comp c (chart K m) hco (fun w h => (chart_mem w i).mpr h) hq (d+1) (α i)).symm.trans
          ((congrArg (pull R c hco (d+1)) (hr' i)).trans
            (pull_comp c (co (.id _) i) hco (fun _ h => h) (fun _ h => h) (d+1) (r i • u))))
      have g₀ : Set.MapsTo (.id _ : C(Y × (Fin m → K),Y × (Fin m → K))) (U (Oc c)) (U fun i => Φ ⁻¹' O i) := hΦ'
      have h₃ := It_congr (R := R) (funext hΦO) (fun i => (hO i).preimage Φ.continuous) (fun i => off_open _)
        (fun i => pull R Φ (fun _ h => h) (d+1) (β i)) (al u c r) (fun i p h => (chart_mem p.2 i).mpr h) e₀ g₀ (pul ContinuousMap.fst n b)
      rw [← h₃,← h₁]
      exact (pull_comp (.id _) Φ _ _ hΦ' _ _).symm
    refine free_step (R := R) ContinuousMap.fst (pul ContinuousMap.snd (d+1) (a m)) (U O) j hj hW ih
      (fun n b => It O hO β (pul ContinuousMap.fst n b)) (fun n => ?_) (fun n => ?_) (fun n b => ?_) (fun n hn x => ?_)
    · have := it₁ n
      rw [show (fun y => It (Oc c) (fun i => off_open _) (al u c r) (pul (R := R) ContinuousMap.fst n y)) =
        (pull R Φ hΦ' _) ∘ (fun b => It O hO β (pul ContinuousMap.fst n b)) from funext fun b => (hT n b).symm] at this
      exact (Function.Bijective.of_comp_iff' (ex _) _).mp this
    · rw [map_zero]; exact It_zero _ _ _
    · refine It_abs _ O hO β (fun i => ?_) _
      rw [← hα i]
      exact (pull_comp (.id _) ContinuousMap.snd _ _ (Set.mapsTo_empty _ _) (d+1) (α i)).trans
        (pull_comp ContinuousMap.snd (.id _) _ _ (Set.mapsTo_empty _ _) (d+1) (α i)).symm
    · exact (ex n).1 ((it₂ n hn _).trans (map_zero _).symm)
  intro m
  induction m with
  | zero =>
    intro Y _
    have hE : IsEmpty {p : Y × PS K 0 | p.2 ∈ Wh K 0} := ⟨fun p => p.2.choose.elim0⟩
    refine key 0 Y (X' := PEmpty) ⟨fun x => x.elim,continuous_of_discreteTopology⟩ (fun x => x.elim)
      (fun n x _ => empty_zero x) (fun n z => ⟨fun i => i.elim0,⟨fun i => i.elim0,?_⟩,fun b _ => funext fun i => i.elim0⟩)
    rw [empty_zero z]; simp
  | succ m ih =>
    intro Y _
    obtain ⟨ρ,G,hG₀,hG₁⟩ := retract (K := K) m
    have hj (ℓ : PS K m) : inc K m ℓ ∈ Wh K (m+1) := by
      induction ℓ using Projectivization.ind with | h v hv =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      rw [inc_mk,mem_Wh]
      exact ⟨i,by rw [Fin.snoc_castSucc (α := fun _ => K)]; exact hi⟩
    let j : C(Y × PS K m,Y × PS K (m+1)) := ⟨fun p => (p.1,inc K m p.2),by fun_prop⟩
    refine key (m+1) Y j (fun p => hj p.2) (fun n x hx => ?_) ?_
    · let j' : C(Y × PS K m,{p : Y × PS K (m+1) | p.2 ∈ Wh K (m+1)}) := ⟨fun p => ⟨j p,hj p.2⟩,by fun_prop⟩
      let ρ' : C({p : Y × PS K (m+1) | p.2 ∈ Wh K (m+1)},Y × PS K m) := ⟨fun p => (p.1.1,ρ ⟨p.1.2,p.2⟩),by fun_prop⟩
      let H : (j'.comp ρ').Homotopy (.id _) := {
        toFun := fun q => ⟨(q.2.1.1,(G (q.1,⟨q.2.1.2,q.2.2⟩)).1),(G (q.1,⟨q.2.1.2,q.2.2⟩)).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun q => Subtype.ext (Prod.ext rfl (hG₀ _))
        map_one_left := fun q => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (hG₁ _))) }
      have h := LinearMap.congr_fun (homotopic (R := R) (A := ∅) (B := ∅) H (fun _ _ h => h.elim)
        (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) n) x
      rw [pull_id] at h
      have hx : pul j' n x = 0 := hx
      rw [← h]
      refine (pull_comp ρ' j' (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) _ n x).symm.trans ?_
      exact (congrArg (pul ρ' n) hx).trans (map_zero _)
    · have h₁ : pul j (d+1) (pul (R := R) ContinuousMap.snd (d+1) (a (m+1))) = pul ContinuousMap.snd (d+1) (a m) := by
        rw [← A.hyper m]
        exact (pull_comp j ContinuousMap.snd _ _ (Set.mapsTo_empty _ _) _ _).trans
          (pull_comp ContinuousMap.snd (inc K m) _ _ (Set.mapsTo_empty _ _) _ _).symm
      rw [h₁]
      exact ih Y
end Arche.Lessons.CharacteristicClasses.ProductPS
