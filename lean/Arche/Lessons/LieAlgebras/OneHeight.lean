import Arche.Lessons.LieAlgebras.Casimir

/-! The end of step 2 and steps 3 and 4 of ring.lie.sl2-reducible.proof: if `C` has only one eigenvalue,
all quotients in a chain are the same `V_m`, the generalised eigenspace `W` of `h` for `m` is an
eigenspace, and a basis of `W` splits the space into copies of `V_m`. -/
noncomputable section
namespace Arche.Lessons.LieAlgebras.OneHeight
open Module Module.End
open Sl2 (Space up down wt unitVec chain)
open Shared Casimir

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {H E F : Module.End ℂ V} [FiniteDimensional ℂ V]

/-- The multiplicity of `μ` in `V_l`. -/
lemma modelCount (l : ℕ) (μ : ℂ) :
    finrank ℂ (maxGenEigenspace (wt l) μ) = Nat.card {k : Fin (l+1) // (l:ℂ) - 2 * k.val = μ} := by
  obtain ⟨_,g,c⟩ := diagonal (H := wt l) (Pi.basisFun ℂ (Fin (l+1))) (fun k => (l:ℂ) - 2 * k.val)
    (fun k => by rw [Pi.basisFun_apply]; exact (Sl2.model l).1 k) μ
  rw [g,c]

/-- The eigenvalues of `h` with multiplicities are those of the quotients. -/
lemma chainCount {ls : List ℕ} {U : Submodule ℂ V} (c : Chain H E F ls U) (μ : ℂ) :
    finrank ℂ ↥(U ⊓ maxGenEigenspace H μ) =
      (ls.map fun l => finrank ℂ (maxGenEigenspace (wt l) μ)).sum := by
  induction c with
  | nil => simp
  | cons c T g ih => rw [layerCount g,ih,List.map_cons,List.sum_cons]

lemma chainDim {ls : List ℕ} {U : Submodule ℂ V} (c : Chain H E F ls U) :
    finrank ℂ U = (ls.map fun l => l + 1).sum := by
  induction c with
  | nil => simp
  | @cons ls U U' l c T g ih =>
    have rn := LinearMap.finrank_range_add_finrank_ker (T.domRestrict U')
    have r : LinearMap.range (T.domRestrict U') = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x,hx,h⟩ := g.onto y
      exact ⟨⟨x,hx⟩,h⟩
    have k : LinearMap.ker (T.domRestrict U') = U.comap U'.subtype := by
      ext ⟨x,hx⟩; exact g.ker x hx
    rw [r,k,(Submodule.comapSubtypeEquivOfLe g.le).finrank_eq,finrank_top,modelDim] at rn
    rw [List.map_cons,List.sum_cons,← ih,rn]

omit [FiniteDimensional ℂ V] in
/-- `C` acts on each quotient `V_l` of the chain as the number `l(l+2)/2`. So if `C - c` is nilpotent,
then `c` is this number. -/
lemma chainValue {c : ℂ} {N : ℕ} (nil : ∀ x, ((casimir H E F - c • 1) ^ N) x = 0) {ls : List ℕ}
    {U : Submodule ℂ V} (ch : Chain H E F ls U) : ∀ l ∈ ls, (l:ℂ) * (l + 2) / 2 = c := by
  induction ch with
  | nil => simp
  | @cons ls U U' l ch T g ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨x,hx,hy⟩ := g.onto (unitVec k 0)
      have pow (n : ℕ) : ((casimir H E F - c • 1) ^ n) x ∈ U' ∧
          T (((casimir H E F - c • 1) ^ n) x) = ((k:ℂ) * (k + 2) / 2 - c) ^ n • unitVec k 0 := by
        induction n with
        | zero => exact ⟨hx,by simpa using hy⟩
        | succ n ih =>
          set z := ((casimir H E F - c • 1) ^ n) x
          have zC : casimir H E F z ∈ U' ∧ T (casimir H E F z) =
              casimir (wt k) (up k) (down k) (T z) := by
            have a := g.sh _ ih.1
            have b := g.se _ ih.1
            have d := g.sf _ ih.1
            refine ⟨U'.add_mem (U'.add_mem (g.se _ d) (g.sf _ b)) (U'.smul_mem _ (g.sh _ a)),?_⟩
            simp only [casimir,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,map_add,
              map_smul,g.th _ ih.1,g.th _ a,g.te _ ih.1,g.te _ d,g.tf _ ih.1,g.tf _ b]
          have e : ((casimir H E F - c • 1) ^ (n+1)) x = casimir H E F z - c • z := by
            rw [pow_succ',mul_apply_eq_comp]; rfl
          rw [e]
          refine ⟨U'.sub_mem zC.1 (U'.smul_mem _ ih.1),?_⟩
          rw [map_sub,zC.2,onModel,map_smul,ih.2,pow_succ]
          module
      have z := (pow N).2
      rw [nil,map_zero,eq_comm,smul_eq_zero] at z
      have ne : unitVec k 0 ≠ 0 := fun h => by simpa [unitVec] using congrFun h 0
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (z.resolve_right ne))
    · exact ih k hk

/-- The map `m ↦ m(m+2)/2` is injective for `m ≥ 0`. -/
lemma valueInj {l m : ℕ} (h : (l:ℂ) * (l + 2) / 2 = (m:ℂ) * (m + 2) / 2) : l = m := by
  have : (l:ℂ) * (l + 2) = m * (m + 2) := by linear_combination 2 * h
  have : l * (l + 2) = m * (m + 2) := by exact_mod_cast this
  nlinarith [lt_trichotomy l m |>.elim (fun h => (by nlinarith : False).elim)
    (fun h => h.elim id fun h => (by nlinarith : False).elim)]

omit [FiniteDimensional ℂ V] in
/-- `e` and `f` shift the generalised eigenspaces of `h`. -/
lemma shiftGen {A : Module.End ℂ V} {d : ℂ} (h : ∀ x, H (A x) = A (H x) + d • A x) {μ : ℂ} {x : V}
    (hx : x ∈ maxGenEigenspace H μ) : A x ∈ maxGenEigenspace H (μ + d) := by
  obtain ⟨k,hk⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  refine (mem_maxGenEigenspace _ _ _).mpr ⟨k,?_⟩
  have (n : ℕ) (y : V) : ((H - (μ + d) • 1) ^ n) (A y) = A (((H - μ • 1) ^ n) y) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,← ih]
      congr 1
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul,h]
      module
  rw [this,hk,map_zero]

/-- The product `h(h-1)⋯(h-k+1)`. -/
def falling (H : Module.End ℂ V) : ℕ → Module.End ℂ V
  | 0 => 1
  | k+1 => falling H k * (H - (k:ℂ) • 1)

section top
variable (t : Triple H E F) {W : Submodule ℂ V} (hW : ∀ w ∈ W, H w ∈ W) (eW : ∀ w ∈ W, E w = 0)
include t hW eW

omit [FiniteDimensional ℂ V] hW eW in
lemma weightDown (k : ℕ) (w : V) : H ((F ^ k) w) = (F ^ k) (H w) - (2 * k : ℂ) • (F ^ k) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,t.hf,ih,map_sub,map_smul]
    push_cast
    module

omit [FiniteDimensional ℂ V] hW in
/-- Step 3: `e f^{k+1} w = (k+1) f^k (h-k) w` if `ew = 0`. -/
lemma raise (k : ℕ) {w : V} (hw : w ∈ W) :
    E ((F ^ (k+1)) w) = ((k:ℂ) + 1) • (F ^ k) ((H - (k:ℂ) • 1) w) := by
  induction k with
  | zero => simp [t.ef,eW w hw]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,t.ef,ih,weightDown t,map_smul,← mul_apply_eq_comp F,← pow_succ']
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul]
    push_cast
    module

omit [FiniteDimensional ℂ V] in
/-- Step 3: `e^k f^k w = k! h(h-1)⋯(h-k+1) w`. -/
lemma raiseAll (k : ℕ) {w : V} (hw : w ∈ W) :
    (E ^ k) ((F ^ k) w) = (k.factorial : ℂ) • falling H k w := by
  induction k generalizing w with
  | zero => simp [falling]
  | succ k ih =>
    have : (H - (k:ℂ) • 1) w ∈ W := W.sub_mem (hW _ hw) (W.smul_mem _ hw)
    rw [pow_succ E,mul_apply_eq_comp,raise t eW k hw,map_smul,ih this,falling,mul_apply_eq_comp,
      Nat.factorial_succ,smul_smul]
    push_cast
    rfl
end top

omit [FiniteDimensional ℂ V] in
/-- On the generalised eigenspace for `m` the operators `h, h-1, …, h-m+1` are injective. -/
lemma fallingInj {m k : ℕ} (hk : k ≤ m) {w : V} (hw : w ∈ maxGenEigenspace H (m:ℂ))
    (h : falling H k w = 0) : w = 0 := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih =>
    have mem : (H - (k:ℂ) • 1) w ∈ maxGenEigenspace H (m:ℂ) :=
      Submodule.sub_mem _ (mapsTo_maxGenEigenspace_of_comm (Commute.refl H) _ hw)
        (Submodule.smul_mem _ _ hw)
    have z := ih (by omega) mem h
    have eig : w ∈ maxGenEigenspace H (k:ℂ) :=
      eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (sub_eq_zero.mp z))
    exact Submodule.disjoint_def.mp ((independent_maxGenEigenspace H).pairwiseDisjoint
      (show (k:ℂ) ≠ m by exact_mod_cast (by omega : k ≠ m))) w eig hw

/-- Step 3. If all quotients are `V_m`, let `W` be the generalised eigenspace of `h` for `m`. Its
dimension is the number `r` of the quotients, and `ew = 0` and `hw = mw` on `W`. -/
theorem topSpace (t : Triple H E F) {m : ℕ} {ls : List ℕ} (c : Chain H E F ls ⊤)
    (all : ∀ l ∈ ls, l = m) :
    finrank ℂ (maxGenEigenspace H (m:ℂ)) = ls.length ∧
      ∀ w ∈ maxGenEigenspace H (m:ℂ), E w = 0 ∧ H w = (m:ℂ) • w := by
  have e : ls = List.replicate ls.length m := List.eq_replicate_iff.mpr ⟨rfl,all⟩
  have count (μ : ℂ) : finrank ℂ (maxGenEigenspace H μ) =
      ls.length * Nat.card {k : Fin (m+1) // (m:ℂ) - 2 * k.val = μ} := by
    have := chainCount c μ
    rw [top_inf_eq] at this
    rw [this]
    conv_lhs => rw [e]
    simp [modelCount]
  have none {μ : ℂ} (h : ∀ k : ℕ, k ≤ m → (m:ℂ) - 2 * k ≠ μ) {x : V}
      (hx : x ∈ maxGenEigenspace H μ) : x = 0 := by
    have : IsEmpty {k : Fin (m+1) // (m:ℂ) - 2 * k.val = μ} :=
      ⟨fun k => h k.val.val (by omega) k.prop⟩
    have z := count μ
    rw [Nat.card_of_isEmpty,mul_zero,Submodule.finrank_eq_zero] at z
    rwa [z,Submodule.mem_bot] at hx
  have eW : ∀ w ∈ maxGenEigenspace H (m:ℂ), E w = 0 := fun w hw => by
    refine none (μ := (m:ℂ) + 2) (fun k _ h => ?_) (shiftGen t.he hw)
    have : (k:ℂ) + 1 = 0 := by linear_combination -h / 2
    exact (Nat.cast_add_one_ne_zero k) this
  have hW : ∀ w ∈ maxGenEigenspace H (m:ℂ), H w ∈ maxGenEigenspace H (m:ℂ) :=
    fun w hw => mapsTo_maxGenEigenspace_of_comm (Commute.refl H) _ hw
  have fW (k : ℕ) {w : V} (hw : w ∈ maxGenEigenspace H (m:ℂ)) :
      (F ^ k) w ∈ maxGenEigenspace H ((m:ℂ) - 2 * k) := by
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      convert shiftGen t.hf ih using 2
      push_cast; ring
  refine ⟨?_,fun w hw => ⟨eW w hw,?_⟩⟩
  · rw [count]
    have : Unique {k : Fin (m+1) // (m:ℂ) - 2 * k.val = m} :=
      ⟨⟨⟨0,by simp⟩⟩,fun k => Subtype.ext (Fin.ext (by
        have : (k.val.val:ℂ) = 0 := by linear_combination -k.prop / 2
        exact Nat.cast_eq_zero.mp this))⟩
    rw [Nat.card_unique,mul_one]
  · have w' : (H - (m:ℂ) • 1) w ∈ maxGenEigenspace H (m:ℂ) :=
      Submodule.sub_mem _ (hW _ hw) (Submodule.smul_mem _ _ hw)
    -- `f^{m+1} W = 0`, since `-m-2` is no eigenvalue, so `f^m w' = 0`
    have zero : (F ^ (m+1)) w = 0 := none (fun k hk h => by
      have : (k:ℂ) = m + 1 := by push_cast at h; linear_combination -h / 2
      have : k = m + 1 := by exact_mod_cast this
      omega) (fW (m+1) hw)
    have low := raise t eW m hw
    rw [zero,map_zero,eq_comm,smul_eq_zero] at low
    have low := low.resolve_left (Nat.cast_add_one_ne_zero m)
    -- apply `e` repeatedly
    have up := raiseAll t hW eW m w'
    rw [low,map_zero,eq_comm,smul_eq_zero] at up
    have up := up.resolve_left (by exact_mod_cast m.factorial_ne_zero)
    exact sub_eq_zero.mp (fallingInj le_rfl w' up)

/-- Step 4. A basis `w₁, …, w_r` of `W` splits `V` into the spaces spanned by `w_i, fw_i, …, f^m w_i`,
each isomorphic to `V_m`. -/
theorem split (t : Triple H E F) {m : ℕ} {ls : List ℕ} (c : Chain H E F ls ⊤)
    (all : ∀ l ∈ ls, l = m) :
    ∃ T : (Fin ls.length → Space m) ≃ₗ[ℂ] V, (∀ x, T (each (fun _ => wt m) x) = H (T x)) ∧
      (∀ x, T (each (fun _ => up m) x) = E (T x)) ∧
      ∀ x, T (each (fun _ => down m) x) = F (T x) := by
  obtain ⟨dim,W⟩ := topSpace t c all
  let w := finBasisOfFinrankEq ℂ (maxGenEigenspace H (m:ℂ)) dim
  have part (i) : ∃ S : Space m →ₗ[ℂ] V, S (unitVec m 0) = (w i).val ∧ S.comp (wt m) = H.comp S ∧
      S.comp (up m) = E.comp S ∧ S.comp (down m) = F.comp S := by
    have := W _ (w i).prop
    obtain ⟨l,S,h,_,b,g⟩ := Sl2.embedding H E F this.2 this.1
      (fun h => w.ne_zero i (Subtype.ext h)) t.hf t.ef
    have : m = l := by exact_mod_cast h
    subst this
    exact ⟨S,b 0,g⟩
  choose S top sh se sf using part
  let T : (Fin ls.length → Space m) →ₗ[ℂ] V := ∑ i, (S i).comp (LinearMap.proj i)
  have Tx (x) : T x = ∑ i, S i (x i) := by simp [T]
  have th (x) : T (each (fun _ => wt m) x) = H (T x) := by
    rw [Tx,Tx,map_sum]; exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (sh i) _
  have te (x) : T (each (fun _ => up m) x) = E (T x) := by
    rw [Tx,Tx,map_sum]; exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (se i) _
  have tf (x) : T (each (fun _ => down m) x) = F (T x) := by
    rw [Tx,Tx,map_sum]; exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (sf i) _
  -- if the kernel is not 0, it contains a vector with `eu = 0` and `hu = μu`
  have inj : LinearMap.ker T = ⊥ := by
    by_contra ne
    have : Nontrivial (LinearMap.ker T) := Submodule.nontrivial_iff_ne_bot.mpr ne
    have kh : ∀ x ∈ LinearMap.ker T, each (fun _ => wt m) x ∈ LinearMap.ker T := fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢; rw [th,hx,map_zero]
    have ke : ∀ x ∈ LinearMap.ker T, each (fun _ => up m) x ∈ LinearMap.ker T := fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢; rw [te,hx,map_zero]
    have kf : ∀ x ∈ LinearMap.ker T, each (fun _ => down m) x ∈ LinearMap.ker T := fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢; rw [tf,hx,map_zero]
    have t' := (Triple.each fun _ : Fin ls.length => triple m).restrict kh ke kf
    obtain ⟨_,⟨u,hu⟩,un,eu,_⟩ := Sl2.highest _ _ t'.he
    have eu (i) : up m (u i) = 0 := congrFun (congrArg Subtype.val eu) i
    -- it is a combination of the top vectors
    have ui (i) : u i = u i 0 • unitVec m 0 := by
      ext ⟨k,hk⟩
      cases k with
      | zero => simp [unitVec]
      | succ k =>
        have lt : k < m := by omega
        have z := congrFun (eu i) ⟨k,by omega⟩
        simp [up,lt,Sl2.coeff m k lt] at z
        simpa [unitVec,Pi.single_apply,Fin.ext_iff] using z
    -- the top vectors go to the independent `w_i`
    have rel : ∑ i, u i 0 • w i = 0 := by
      apply Subtype.ext
      rw [LinearMap.mem_ker,Tx] at hu
      rw [Submodule.coe_sum,Submodule.coe_zero,← hu]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [ui i,map_smul,top]
      rfl
    have z := Fintype.linearIndependent_iff.mp w.linearIndependent _ rel
    exact un (Subtype.ext (funext fun i => (ui i).trans (by rw [z i,zero_smul]; rfl)))
  have fin : finrank ℂ (Fin ls.length → Space m) = finrank ℂ V := by
    have e : ls = List.replicate ls.length m := List.eq_replicate_iff.mpr ⟨rfl,all⟩
    have := chainDim c
    rw [finrank_top] at this
    rw [this]
    conv_rhs => rw [e]
    simp [Module.finrank_pi_fintype]
  exact ⟨T.linearEquivOfInjective (LinearMap.ker_eq_bot.mp inj) fin,th,te,tf⟩

end Arche.Lessons.LieAlgebras.OneHeight
