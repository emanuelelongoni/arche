import Arche.Lessons.Induction.Support

noncomputable section
open Representation Module Finset
open Arche.Lessons.Induction.Support
namespace Arche.Lessons.Astra.ClaimsCharacters1.Methane

abbrev G := Equiv.Perm (Fin 4)
def fixed (g : G) := (univ.filter fun i => g i = i).card
def std (g : G) : ℤ := fixed g - (1 : ℤ)
def parity (g : G) : ℤ := Equiv.Perm.sign g
def vib (g : G) : ℤ := (fixed g + (1:ℤ)) * std g - std g - parity g * std g
def two (g : G) : ℤ := vib g - 1 - std g - std g

set_option maxHeartbeats 1000000 in
lemma tally : (∑ g : G, std g * std g⁻¹) = 24 ∧ (∑ g : G, two g * two g⁻¹) = 24 := by
  decide +kernel


/-- Act on a function on the four vertices by permuting coordinates.
The sum-zero part gives ordinary space for the centred tetrahedron. -/
def vertices : Representation ℂ G (Fin 4 → ℂ) where
  toFun g := { toFun := fun x i => x (g⁻¹ i)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' g h := by ext; simp

lemma vertices_trace : vertices.character = fun g => (fixed g : ℂ) := by
  funext g
  rw [character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 4)), Matrix.trace]
  simp [vertices, Pi.single_apply, fixed, eq_comm]
  simp [Equiv.eq_symm_apply, eq_comm]

def total : (Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' k x := by simp [mul_sum]

def space : Subrepresentation vertices where
  toSubmodule := LinearMap.ker total
  apply_mem_toSubmodule g v hv := by
    change ∑ i, v (g⁻¹ i) = 0
    rw [Equiv.sum_comp]
    exact hv

def center : (Fin 4 → ℂ) →ₗ[ℂ] space.toSubmodule where
  toFun v := ⟨fun i => v i - (∑ j, v j) / 4, by
    change ∑ i, (v i - (∑ j, v j) / 4) = 0
    simp [sum_sub_distrib]; ring⟩
  map_add' x y := by ext; simp [sum_add_distrib]; ring
  map_smul' k x := by ext; simp [← mul_sum]; ring

lemma space_trace : space.toRepresentation.character = fun g => (std g : ℂ) := by
  funext g
  let av : (Fin 4 → ℂ) →ₗ[ℂ] ℂ := (4 : ℂ)⁻¹ • total
  let j : ℂ →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.pi fun _ => LinearMap.id
  let i := space.toSubmodule.subtype
  let r := space.toRepresentation g
  have e : vertices g = (i.comp r).comp center + j.comp av := by
    apply LinearMap.ext; intro v; funext t
    change v (g⁻¹ t) = (v (g⁻¹ t) - (∑ k, v k)/4) + 4⁻¹ * (∑ k, v k)
    ring
  have h : center.comp (i.comp r) = r := by
    ext x t
    change (r x).val t - (∑ k, (r x).val k) / 4 = (r x).val t
    rw [show ∑ k, (r x).val k = 0 from (r x).property]
    ring
  have c : av.comp j = 1 := by
    apply LinearMap.ext; intro x
    change 4⁻¹ * (∑ _ : Fin 4, x) = x
    simp
  have q := congrFun vertices_trace g
  change LinearMap.trace ℂ _ (vertices g) = _ at q
  rw [e, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' av, h, c, LinearMap.trace_one] at q
  change LinearMap.trace ℂ _ r = _
  simp only [finrank_self, Nat.cast_one] at q
  simp [std, ← q]


def signLine : Representation ℂ G ℂ :=
  (algebraMap ℂ (End ℂ ℂ)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign))

lemma sign_trace : signLine.character = fun g => (parity g : ℂ) := by
  funext g
  change LinearMap.trace ℂ ℂ (algebraMap ℂ (End ℂ ℂ) (parity g : ℂ)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one]; simp

section
variable {H V W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

lemma prod_trace (ρ : Representation ℂ H V) (σ : Representation ℂ H W) :
    (ρ.prod σ).character = ρ.character + σ.character := by
  funext g
  exact LinearMap.trace_prodMap' _ _

lemma chars_add {x y : H → ℂ} (hx : x ∈ Chars ℂ H) (hy : y ∈ Chars ℂ H) :
    x + y ∈ Chars ℂ H := by
  obtain ⟨_,ρ,rfl⟩ := hx
  obtain ⟨_,σ,rfl⟩ := hy
  rw [← prod_trace]
  exact char_mem _

def liftRow (f : H → ℤ) : H → ℂ := fun g => (f g : ℂ)

variable [Finite H]

lemma tally_pr [Fintype H] (x y : H → ℤ) :
    pr (liftRow x) (liftRow y) =
      (Nat.card H : ℂ)⁻¹ * ↑(∑ g : H, x g * y g⁻¹) := by
  unfold pr
  rw [Subsingleton.elim (Fintype.ofFinite H) (inferInstance : Fintype H)]
  simp [liftRow]

lemma irred [Fintype H] (x : H → ℤ) (hv : liftRow x ∈ Virt ℂ H)
    (hn : ∑ g, x g * x g⁻¹ = (Fintype.card H : ℤ)) {d : ℕ} (hd : x 1 = d) :
    liftRow x ∈ Irr ℂ H := by
  refine irr_of_norm hv ?_ (n := d) (by simp [liftRow,hd])
  rw [tally_pr, hn, Nat.card_eq_fintype_card, Int.cast_natCast, inv_mul_cancel₀]
  exact_mod_cast Fintype.card_pos.ne'

lemma trivial_irred : (1 : H → ℂ) ∈ Irr ℂ H := by
  refine irr_of_norm (AddSubgroup.subset_closure chars_one) ?_ (n := 1) (by simp)
  simp [pr, ← Nat.card_eq_fintype_card, Nat.card_pos.ne']
end

abbrev shift := space.toRepresentation
/-- Axial vectors transform by the spatial action and the orientation sign. -/
abbrev turn := signLine.tprod shift
/-- The five atoms are four vertices and one fixed centre. -/
abbrev atoms := vertices.prod (Representation.trivial ℂ G ℂ)
abbrev displacement := atoms.tprod shift
def full (g : G) : ℤ := (fixed g + (1:ℤ)) * std g

lemma displacement_trace : displacement.character = liftRow full := by
  rw [char_tensor, prod_trace, vertices_trace, space_trace]
  funext g
  simp [liftRow,full,character, Representation.trivial]

lemma remaining :
    displacement.character - shift.character - turn.character = liftRow vib := by
  rw [displacement_trace, char_tensor, sign_trace, space_trace]
  funext g
  simp [vib, full, liftRow]

lemma irr3 : liftRow std ∈ Irr ℂ G := by
  apply irred _ _ _ (d := 3)
  · decide
  · rw [show liftRow std = shift.character from space_trace.symm]
    exact AddSubgroup.subset_closure (char_mem _)
  · rw [tally.1]
    decide

lemma irr2 : liftRow two ∈ Irr ℂ G := by
  refine irred _ ?_ ?_ (d := 2) (by decide)
  · have e : liftRow two = liftRow vib - 1 - shift.character - shift.character := by
      rw [space_trace]
      funext g
      simp [liftRow, two]
    rw [e, ← remaining]
    have h (ρ : G → ℂ) (hρ : ρ ∈ Chars ℂ G) : ρ ∈ Virt ℂ G := AddSubgroup.subset_closure hρ
    repeat' first | apply sub_mem | exact h _ (char_mem _) | exact h _ chars_one
  · rw [tally.2]
    decide



lemma parts : liftRow vib = 1 + liftRow two + liftRow std + liftRow std := by
  funext g
  simp [liftRow,two]; ring

/-- One copy of each of the three different simple rows. -/
def once (g : G) : ℤ := 1 + two g + std g

lemma once_char : liftRow once ∈ Chars ℂ G := by
  have e : liftRow once = 1 + liftRow two + liftRow std := by
    funext g
    simp [liftRow,once]
  rw [e]
  exact chars_add (chars_add chars_one (irr_sub irr2)) (irr_sub irr3)

lemma once_inner : pr (liftRow vib) (liftRow once) = 4 := by
  rw [tally_pr, show (∑ g, vib g * once g⁻¹) = 96 by decide +kernel,
      Nat.card_eq_fintype_card, show Fintype.card G = 24 by decide]
  norm_num

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- On the multiplicity space the force map acts by postcomposition. -/
def post (R : ρ.IntertwiningMap ρ) : End ℂ (σ.IntertwiningMap ρ) where
  toFun T := R.comp T
  map_add' T U := by
    apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    exact map_add R (T x) (U x)
  map_smul' a T := by
    apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    exact map_smul R a (T x)

lemma lifts (hρ : ρ.character = liftRow vib) (hσ : σ.character = liftRow once)
    (R : ρ.IntertwiningMap ρ) (a : ℂ) (ha : End.HasEigenvalue R.toLinearMap a) :
    ∃ T, (post ρ σ R).HasEigenvector a T := by
  let E : Subrepresentation ρ := ⟨End.eigenspace R.toLinearMap a, by
    intro g v hv
    rw [End.mem_eigenspace_iff] at hv ⊢
    change R (ρ g v) = _
    rw [R.isIntertwining]
    change ρ g (R.toLinearMap v) = _
    rw [hv,map_smul]⟩
  let j : E.toRepresentation.IntertwiningMap ρ := ⟨E.toSubmodule.subtype, fun _ => rfl⟩
  have positive : 0 < finrank ℂ (E.toRepresentation.IntertwiningMap ρ) := by
    obtain ⟨v,hv,hne⟩ := ha.exists_hasEigenvector
    apply finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨j, fun e => hne (congrArg (fun T : E.toRepresentation.IntertwiningMap ρ =>
      T ⟨v,hv⟩) e)⟩
  have eq : σ.character + σ.character = ρ.character + (1 + liftRow two) := by
    rw [hρ,hσ,parts]
    funext g
    simp [liftRow,once]
    ring
  obtain ⟨_,B,hB⟩ := chars_add chars_one (irr_sub irr2)
  have e := congrArg (fun f => pr f E.toRepresentation.character) eq
  simp only [pr_add, ← hB, pr_char] at e
  have q : finrank ℂ (E.toRepresentation.IntertwiningMap σ) +
      finrank ℂ (E.toRepresentation.IntertwiningMap σ) =
      finrank ℂ (E.toRepresentation.IntertwiningMap ρ) +
      finrank ℂ (E.toRepresentation.IntertwiningMap B) := by exact_mod_cast e
  have d : 0 < finrank ℂ (σ.IntertwiningMap E.toRepresentation) := by
    have d' : (finrank ℂ (σ.IntertwiningMap E.toRepresentation) : ℂ) =
        finrank ℂ (E.toRepresentation.IntertwiningMap σ) := by
      rw [← pr_char, ← pr_char, pr_symm]
    have e' : finrank ℂ (σ.IntertwiningMap E.toRepresentation) =
        finrank ℂ (E.toRepresentation.IntertwiningMap σ) := by exact_mod_cast d'
    omega
  obtain ⟨T,hT⟩ := finrank_pos_iff_exists_ne_zero.mp d
  refine ⟨j.comp T, End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    exact End.mem_eigenspace_iff.mp (T x).property
  · intro he
    apply hT
    apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    apply Subtype.ext
    exact congrArg (fun U : σ.IntertwiningMap ρ => U x) he

/-- This bounds every commuting map, including every symmetric one. -/
lemma bound (hρ : ρ.character = liftRow vib) (R : ρ.IntertwiningMap ρ)
    (s : Finset ℂ) (hs : ∀ x ∈ s, End.HasEigenvalue R.toLinearMap x) : s.card ≤ 4 := by
  obtain ⟨_,A,hA⟩ := once_char
  have d : finrank ℂ (A.IntertwiningMap ρ) = 4 := by
    have e := pr_char A ρ
    rw [hρ,hA,once_inner] at e
    exact_mod_cast e.symm
  choose v hv using fun x : ↥s => lifts ρ A hρ hA R x (hs x x.property)
  have q := ((post ρ A R).eigenvectors_linearIndependent' (fun x : ↥s => (x : ℂ))
    Subtype.coe_injective v hv).fintype_card_le_finrank
  rwa [d, Fintype.card_coe] at q
end

/-- Mark the first k sites. The subgroup preserves the marked set as a whole. -/
def marked (k : ℕ) : Subgroup G where
  carrier := {g | ∀ i, (g i).val < k ↔ i.val < k}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh i := (hg (h i)).trans (hh i)
  inv_mem' {g} hg i := by simpa using (hg (g⁻¹ i)).symm

instance decideMarked (k : ℕ) : DecidablePred (fun g => g ∈ marked k) :=
  fun g => inferInstanceAs (Decidable (∀ i : Fin 4, (g i).val < k ↔ i.val < k))

abbrev K := ↥(marked 1)
abbrev L := ↥(marked 2)
def small (g : K) : ℤ := std g.val - 1
def flipAt (i : Fin 4) (g : L) : ℤ := if g.val i = i then 1 else -1

set_option maxHeartbeats 1000000 in
lemma counts : Fintype.card K = 6 ∧ Fintype.card L = 4 ∧
    (∑ g : K, small g * small g⁻¹) = 6 ∧
    (∀ g : K, vib g.val = 3 + 3 * small g) ∧
    (∀ g : L, vib g.val = 4 + 2 * flipAt 0 g + 2 * flipAt 2 g + parity g.val) ∧
    (∀ (g h : L) (i : Fin 4), flipAt i (g*h) = flipAt i g * flipAt i h) := by
  decide +kernel


lemma small_irr : liftRow small ∈ Irr ℂ K := by
  refine irred _ ?_ ?_ (d := 2) (by decide)
  · have e : liftRow small = liftRow std ∘ (marked 1).subtype - 1 := by
      funext g
      simp [small, liftRow]
    rw [e]
    exact sub_mem (AddSubgroup.subset_closure (chars_comp _ (irr_sub irr3)))
      (AddSubgroup.subset_closure chars_one)
  · rw [counts.2.2.1, counts.1]; rfl

lemma line_irr (f : L → ℤ) (h : f 1 = 1) (m : ∀ g h, f (g*h) = f g * f h) :
    liftRow f ∈ Irr ℂ L := by
  let φ : L →* ℤ := ⟨⟨f, h⟩,m⟩
  let r : Representation ℂ L ℂ := (algebraMap ℂ (End ℂ ℂ)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp φ)
  refine irred _ ?_ ?_ (d := 1) h
  · have eq : liftRow f = r.character := by
      funext g
      change (f g : ℂ) = LinearMap.trace ℂ ℂ (algebraMap ℂ (End ℂ ℂ) (f g : ℂ))
      rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one]; simp
    rw [eq]
    exact AddSubgroup.subset_closure (char_mem _)
  · simp [← m, h]

lemma flip_irr (i : Fin 4) : liftRow (flipAt i) ∈ Irr ℂ L :=
  line_irr _ (by simp [flipAt]) (fun g h => counts.2.2.2.2.2 g h i)

lemma parity_irr : liftRow (fun g : L => parity g.val) ∈ Irr ℂ L :=
  line_irr _ (by simp [parity]) (by intros; simp [parity])

/-! Turning the character sums into actual equivariant decompositions. -/
section
variable {H : Type*} [Group H] [Finite H] {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def blocks {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (S : ∀ i, Representation ℂ H (U i)) : Representation ℂ H (∀ i, U i) where
  toFun g := LinearMap.pi fun i => ((S i) g).comp (LinearMap.proj i)
  map_one' := by apply LinearMap.ext; intro v; funext i; simp
  map_mul' g h := by apply LinearMap.ext; intro v; funext i; simp

lemma pieces (ρ : Representation ℂ H V) :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation ρ),
      (∀ i, IsIrreducible (S i).toRepresentation) ∧
      ρ.character = (∑ i, (S i).toRepresentation.character) ∧
      Nonempty (ρ.Equiv (blocks fun i => (S i).toRepresentation)) := by
  obtain ⟨n,S,p,j,hS,hp,hj⟩ := splitSimple ρ
  have hc : ρ.character = (∑ i, (S i).toRepresentation.character) := by
    funext x
    rw [Finset.sum_apply, character,
      splitTrace (fun i => (p i).toLinearMap) (fun i => (j i).toLinearMap) hj]
    refine sum_congr rfl fun i _ => ?_
    unfold character
    congr 1
    apply LinearMap.ext
    intro y
    change p i (ρ x (j i y)) = _
    rw [(p i).isIntertwining, hp]
  let P := LinearMap.pi fun i => (p i).toLinearMap
  have inj : Function.Injective P := by
    intro x y h
    have t (i) : p i x = p i y := congrFun h i
    exact (hj x).symm.trans (by simp_rw [t]; exact hj y)
  have d : finrank ℂ V = finrank ℂ (∀ i, (S i).toSubmodule) := by
    have hd := congrFun hc 1
    simp only [Finset.sum_apply, char_one] at hd
    rw [finrank_pi_fintype]
    exact_mod_cast hd
  refine ⟨n,S,hS,hc,⟨.mk (LinearEquiv.ofBijective P
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp inj⟩) ?_⟩⟩
  intro g
  apply LinearMap.ext
  intro x
  funext i
  exact IntertwiningMap.isIntertwining ρ (S i).toRepresentation (p i) g x

open scoped Classical in
lemma mult {ι : Type*} [Fintype ι] (f : ι → H → ℂ) (hf : ∀ i, f i ∈ Irr ℂ H)
    (c : H → ℂ) (hc : c ∈ Irr ℂ H) :
    pr (∑ i, f i) c = (Fintype.card {i // f i = c} : ℂ) := by
  have orth (i : ι) : pr (f i) c = if f i = c then (1:ℂ) else 0 := by
    split_ifs with he
    · rw [he,pr_self hc]
    · obtain ⟨_,a,ha,ea⟩ := hf i
      obtain ⟨_,b,hb,eb⟩ := hc
      rw [← ea, ← eb] at he ⊢
      exact pr_ne b a he
  calc
    _ = ∑ i, pr (f i) c := by
      unfold pr
      simp only [Finset.sum_apply, sum_mul, ← mul_sum]
      rw [sum_comm]
    _ = _ := by simp [orth,Fintype.card_subtype]

lemma same_rep (ρ : Representation ℂ H V) (σ : Representation ℂ H W)
    (hc : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  classical
  obtain ⟨n,S,hS,hs,⟨p⟩⟩ := pieces ρ
  obtain ⟨m,T,hT,ht,⟨q⟩⟩ := pieces σ
  let f := fun i => (S i).toRepresentation.character
  let g := fun i => (T i).toRepresentation.character
  have hf : ∀ i, f i ∈ Irr ℂ H := by intro i; have := hS i; exact irr_mem _
  have hg : ∀ i, g i ∈ Irr ℂ H := by intro i; have := hT i; exact irr_mem _
  have cardinal (c : H → ℂ) : Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    by_cases he : c ∈ Irr ℂ H
    · have e := congrArg (fun a => pr a c) (hs.symm.trans (hc.trans ht))
      change pr (∑ i, f i) c = pr (∑ i, g i) c at e
      rw [mult f hf c he, mult g hg c he] at e
      exact_mod_cast e
    · have nf (i) : f i ≠ c := by rintro rfl; exact he (hf i)
      have ng (i) : g i ≠ c := by rintro rfl; exact he (hg i)
      simp [nf,ng]
  let d := fun c => Fintype.equivOfCardEq (cardinal c)
  let u := _root_.Equiv.ofFiberEquiv d
  have each (i) : Nonempty ((S i).toRepresentation.Equiv (T (u i)).toRepresentation) := by
    have := hS i
    exact iso_of_char _ _ (_root_.Equiv.ofFiberEquiv_map d i)
  let e := fun i => (each i).some
  let a := LinearEquiv.piCongrRight (fun i => (e i).toLinearEquiv)
  let b := LinearEquiv.piCongrLeft ℂ (fun k => ↥(T k).toSubmodule) u
  refine ⟨(p.trans (.mk (a.trans b) ?_)).trans q.symm⟩
  intro z
  apply LinearMap.ext
  intro x
  funext j
  obtain ⟨k,rfl⟩ := u.surjective j
  have bb (y) : b y (u k) = y k := congrFun (b.symm_apply_apply y) k
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, bb, blocks, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.pi_apply, LinearMap.proj_apply]
  exact IntertwiningMap.isIntertwining _ _ (e k).toIntertwiningMap z (x k)
end

/-- Irreducibles realized in the dimension read from their value at 1. -/
lemma realize {H : Type*} [Group H] {f : H → ℂ} {d : ℕ} (h : f ∈ Irr ℂ H)
    (hd : f 1 = d) :
    ∃ ρ : Representation ℂ H (Fin d → ℂ), IsIrreducible ρ ∧ ρ.character = f := by
  obtain ⟨n,ρ,hirr,rfl⟩ := h
  rw [char_one, finrank_pi, Fintype.card_fin, Nat.cast_inj] at hd
  subst n
  exact ⟨ρ,hirr,rfl⟩

abbrev Row (H : Type*) [Group H] (d : ℕ) := Representation ℂ H (Fin d → ℂ)
abbrev vibSum (A : Row G 1) (B : Row G 2) (C : Row G 3) :=
  ((A.prod B).prod C).prod C

/-- The tetrahedral model in complex coordinates. The ordering of the four
sites is arbitrary. The centre is the origin of the hyperplane of sum zero.
A small rotation uses axial vectors, with a sign for orientation reversal.
The decomposition and the eigenvalue bound both hold up to equivariant
isomorphism, without any condition on possible mixing of the two copies. -/
theorem certificate :
    Fintype.card G = 24 ∧
    displacement.character 1 = 15 ∧ shift.character 1 = 3 ∧ turn.character 1 = 3 ∧
    ∃ (A : Row G 1) (B : Row G 2) (C : Row G 3),
      IsIrreducible A ∧ IsIrreducible B ∧ IsIrreducible C ∧
      (vibSum A B C).character 1 = 9 ∧
      (vibSum A B C).character = liftRow vib ∧
      Nonempty (displacement.Equiv ((shift.prod turn).prod (vibSum A B C))) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), Nonempty (displacement.Equiv ((shift.prod turn).prod ρ)) →
        Nonempty (ρ.Equiv (vibSum A B C)) ∧
        ∀ (R : ρ.IntertwiningMap ρ) (s : Finset ℂ),
          (∀ x ∈ s, End.HasEigenvalue R.toLinearMap x) → s.card ≤ 4 := by
  have full1 : displacement.character 1 = 15 := by
    rw [displacement_trace]
    simp [liftRow,show full 1 = 15 by decide]
  have shift1 : shift.character 1 = 3 := by
    rw [space_trace]
    simp [show std 1 = 3 by decide]
  have turn1 : turn.character 1 = 3 := by
    rw [char_tensor,Pi.mul_apply,shift1,sign_trace]
    simp [parity]
  obtain ⟨A,ha,ea⟩ := realize (H := G) trivial_irred (d := 1) (by simp)
  obtain ⟨B,hb,eb⟩ := realize irr2 (d := 2) (by simp [liftRow,show two 1 = 2 by decide])
  obtain ⟨C,hc,ec⟩ := realize irr3 (d := 3) (by simp [liftRow,show std 1 = 3 by decide])
  have e : (vibSum A B C).character = liftRow vib := by
    rw [prod_trace,prod_trace,prod_trace,ea,eb,ec,← parts]
  refine ⟨by decide,full1,shift1,turn1,A,B,C,ha,hb,hc,?_,e,?_,?_⟩
  · rw [e]; simp [liftRow,show vib 1 = 9 by decide]
  · apply same_rep
    rw [prod_trace, prod_trace, e, ← remaining]
    abel
  · rintro V _ _ _ ρ ⟨i⟩
    have h := char_iso i
    rw [prod_trace,prod_trace] at h
    have hρ : ρ.character = liftRow vib := by rw [← remaining,h]; abel
    exact ⟨same_rep _ _ (hρ.trans e.symm),bound ρ hρ⟩

abbrev thrice {H : Type*} [Group H] {d : ℕ} (A : Row H d) := (A.prod A).prod A
abbrev nine (A B C D : Row L 1) :=
  (((((thrice A).prod A).prod (B.prod B)).prod (C.prod C)).prod D)

/-- Restrict the same nine-dimensional representation to the stabilizers
of one site and of an unordered pair of sites. In the latter case the
four line characters have multiplicities 4, 2, 2, 1. -/
theorem heavy {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : Nonempty (displacement.Equiv ((shift.prod turn).prod ρ))) :
    finrank ℂ V = 9 ∧ Fintype.card K = 6 ∧ Fintype.card L = 4 ∧
    (∃ (A : Row K 1) (B : Row K 2), IsIrreducible A ∧ IsIrreducible B ∧
      Nonempty (Representation.Equiv (ρ.comp (marked 1).subtype) ((thrice A).prod (thrice B)))) ∧
    ∃ A B C D : Row L 1, IsIrreducible A ∧ IsIrreducible B ∧ IsIrreducible C ∧
      IsIrreducible D ∧ Nonempty (Representation.Equiv (ρ.comp (marked 2).subtype) (nine A B C D)) := by
  obtain ⟨i⟩ := hρ
  have h := char_iso i
  rw [prod_trace,prod_trace] at h
  have e : ρ.character = liftRow vib := by rw [← remaining,h]; abel
  refine ⟨?_,counts.1,counts.2.1,?_,?_⟩
  · have h1 := congrFun e 1
    rw [char_one] at h1
    simp only [liftRow,show vib 1 = 9 by decide] at h1
    exact_mod_cast h1
  · obtain ⟨A,ha,ea⟩ := realize (H := K) trivial_irred (d := 1) (by simp)
    obtain ⟨B,hb,eb⟩ := realize small_irr (d := 2) (by simp [liftRow,show small 1 = 2 by decide])
    refine ⟨A,B,ha,hb,same_rep _ _ ?_⟩
    rw [prod_trace,prod_trace,prod_trace,prod_trace,prod_trace,ea,eb]
    funext g
    change ρ.character g.val = _
    rw [e]
    simp [liftRow, counts.2.2.2.1 g]
    ring
  · obtain ⟨A,ha,ea⟩ := realize (H := L) trivial_irred (d := 1) (by simp)
    obtain ⟨B,hb,eb⟩ := realize (flip_irr 0) (d := 1) (by simp [liftRow,flipAt])
    obtain ⟨C,hc,ec⟩ := realize (flip_irr 2) (d := 1) (by simp [liftRow,flipAt])
    obtain ⟨D,hd,ed⟩ := realize parity_irr (d := 1) (by simp [liftRow,parity])
    refine ⟨A,B,C,D,ha,hb,hc,hd,same_rep _ _ ?_⟩
    simp only [nine,thrice,prod_trace,ea,eb,ec,ed]
    funext g
    change ρ.character g.val = _
    rw [e]
    simp [liftRow,counts.2.2.2.2.1 g]
    ring

end Arche.Lessons.Astra.ClaimsCharacters1.Methane
