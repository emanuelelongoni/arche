import Arche.Lessons.First.W1Types.Inductive
import Arche.Lessons.First.W1Types.Trees
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Notation

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.logic.objects.constructors.a-world-of-points`, stated in the
section "One rule for all". Lean gives to each inductive type the rule of `logic.typed.inductive` as its
recursor. The trees are those of the certificate of `logic.typed.no-type-of-types`, with one constructor
`node(a, f)`, where `f : K(a) → T`.
-/

noncomputable section

namespace Arche.Developments.AWorldOfPoints.Claim3
open Arche.Lessons.First.W1Types
open Inductive (Two N)
open Trees (Tree)

universe u v w

/-- The two labels -/
inductive Label : Type
  | leaf | fork

/-- `K(leaf) = 0` and `K(fork) = 2` -/
def K : Label → Type := Label.rec Empty Two

/-- The number of leaves: `1` for a leaf, and for a fork the sum over the two branches -/
def leaves : Tree K → ℕ :=
  Tree.rec fun a _ => Label.rec (motive := fun a => (K a → ℕ) → ℕ) (fun _ => 1)
    (fun h => h Two.tt + h Two.ff) a

/-- The number of forks: `0` for a leaf, and for a fork one more than in the two branches -/
def forks : Tree K → ℕ :=
  Tree.rec fun a _ => Label.rec (motive := fun a => (K a → ℕ) → ℕ) (fun _ => 0)
    (fun h => h Two.tt + h Two.ff + 1) a

/-- One leaf more than forks, by the rule for trees -/
theorem leaves_eq (t : Tree K) : leaves t = forks t + 1 := by
  induction t with
  | node a f ih =>
    cases a with
    | leaf => rfl
    | fork =>
      have h1 := ih Two.tt
      have h2 := ih Two.ff
      change leaves (f Two.tt) + leaves (f Two.ff) = forks (f Two.tt) + forks (f Two.ff) + 1 + 1
      omega

/-- The claim `m3`. -/
theorem certificate :
    -- the rule for `0`: nothing to do
    (∀ C : Empty → Type v, Nonempty (∀ t, C t)) ∧
    -- the rule for `N`, with its computation
    (∀ (C : N → Type v) (c : C .zero) (e : ∀ n, C n → C (.s n)),
      ∃ h : ∀ n, C n, h .zero = c ∧ ∀ n, h (.s n) = e n (h n)) ∧
    -- the rule for lists
    (∀ (A : Type u) (C : List A → Type v) (c : C []) (e : ∀ a l, C l → C (a :: l)),
      ∃ h : ∀ l, C l, h [] = c ∧ ∀ a l, h (a :: l) = e a l (h l)) ∧
    -- the length of a list; there is only one such function
    (∀ A : Type u, ∃! length : List A → N,
      length [] = .zero ∧ ∀ a l, length (a :: l) = .s (length l)) ∧
    -- the rule for trees with the labels `A` and the branches `K(a)`
    (∀ (A : Type u) (K : A → Type w) (C : Tree K → Type v)
      (e : ∀ a (f : K a → Tree K), (∀ k, C (f k)) → C (.node a f)),
      ∃ h : ∀ t, C t, ∀ a f, h (.node a f) = e a f fun k => h (f k)) ∧
    -- leaves and forks, for the labels `leaf` with `K = 0` and `fork` with `K = 2`
    (K .leaf = Empty ∧ K .fork = Two) ∧
    (∀ f : K .leaf → Tree K, leaves (.node .leaf f) = 1 ∧ forks (.node .leaf f) = 0) ∧
    (∀ f : K .fork → Tree K,
      leaves (.node .fork f) = leaves (f Two.tt) + leaves (f Two.ff) ∧
      forks (.node .fork f) = forks (f Two.tt) + forks (f Two.ff) + 1) ∧
    (∀ t : Tree K, leaves t = forks t + 1) ∧
    -- a tournament: the leaves are the players and the forks the games
    ∀ (t : Tree K) (w : ℕ), leaves t = w → 1 ≤ w ∧ forks t = w - 1 := by
  refine ⟨fun C => ⟨Empty.rec⟩, fun C c e => ⟨N.rec c e, rfl, fun _ => rfl⟩,
    fun A C c e => ⟨List.rec c e, rfl, fun _ _ => rfl⟩, fun A => ?_,
    fun A K C e => ⟨Tree.rec e, fun _ _ => rfl⟩, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩, leaves_eq, fun t w h => ?_⟩
  · refine ⟨List.rec .zero fun _ _ n => .s n, ⟨rfl, fun _ _ => rfl⟩, fun g hg => funext fun l => ?_⟩
    induction l with
    | nil => exact hg.1
    | cons a l ih => exact (hg.2 a l).trans (congrArg N.s ih)
  · have := leaves_eq t
    omega

end Arche.Developments.AWorldOfPoints.Claim3
