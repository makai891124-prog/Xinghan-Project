import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Function
import Mathlib.Data.List.Basic

/-! Tests of all continuations, including the empty continuation. -/
namespace Ninth.Residual

variable {X I O M : Type} (step : X → I → X) (out : X → O)

def trace (x : X) (w : List I) : O := out (w.foldl step x)
abbrev Kernel := Set.range (trace step out)
def encode (x : X) : Kernel step out := ⟨trace step out x,x,rfl⟩
def read (q : Kernel step out) : O := q.val []
def push (q : Kernel step out) (i : I) : Kernel step out :=
  ⟨fun w => q.val (i :: w),by obtain ⟨f,x,h⟩ := q; subst f; exact ⟨step x i,rfl⟩⟩

theorem obeys (x : X) (i : I) : read step out (encode step out x) = out x ∧
    push step out (encode step out x) i = encode step out (step x i) := ⟨rfl,rfl⟩

theorem generates (q : Kernel step out) (w : List I) :
    read step out (w.foldl (push step out) q) = q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => exact ih _

theorem all_tested (q r : Kernel step out) (h : q ≠ r) :
    ∃ w : List I, read step out (w.foldl (push step out) q) ≠
      read step out (w.foldl (push step out) r) := by
  simp only [generates]
  by_contra! hh
  exact h (Subtype.ext (funext hh))

variable (δ : M → I → M) (see : M → O) (f : X → M)
variable (tr : ∀ x i, δ (f x) i = f (step x i)) (obs : ∀ x, see (f x) = out x)
include tr obs

theorem simulate (x : X) : trace δ see (f x) = trace step out x := by
  funext w
  induction w generalizing x with
  | nil => exact obs x
  | cons i w ih =>
    simp only [trace,List.foldl_cons,tr] at *
    exact ih _

theorem lower [Finite M] (full : Function.Surjective f) :
    Nat.card (Kernel step out) ≤ Nat.card M := by
  have eq : Set.range (trace δ see) = Set.range (trace step out) := by
    ext g
    constructor
    · rintro ⟨m,rfl⟩
      obtain ⟨x,rfl⟩ := full m
      exact ⟨x,(simulate step out δ see f tr obs x).symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨f x, simulate step out δ see f tr obs x⟩
  unfold Kernel
  rw [← eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization (trace δ see))
    (Set.rangeFactorization_surjective)

theorem exact_quotient (full : Function.Surjective f)
    (tested : Function.Injective (trace δ see)) :
    ∃ e : M ≃ Kernel step out, ∀ x, e (f x) = encode step out x := by
  let g : M → Kernel step out := fun m => ⟨trace δ see m,
    by obtain ⟨x,rfl⟩ := full m; exact ⟨x,(simulate step out δ see f tr obs x).symm⟩⟩
  have spec : ∀ x, g (f x) = encode step out x :=
    fun x => Subtype.ext (simulate step out δ see f tr obs x)
  have inj : Function.Injective g := fun x y h => tested (congrArg Subtype.val h)
  have sur : Function.Surjective g := by
    rintro ⟨t,x,e⟩
    subst t
    exact ⟨f x,spec x⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,spec⟩

end Ninth.Residual
