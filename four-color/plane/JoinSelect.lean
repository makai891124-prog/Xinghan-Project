import JoinTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}


def bit (b : Bool) : Bit := if b then 1 else 0

def lit (w : Bit) : Bool := decide (w = 1)

lemma lit_bit : ∀ b, lit (bit b) = b := by decide

lemma use_eq : ∀ (a b v : Bit) (t : Bool), 1 = a+b+v →
    bit (t ^^ (!lit v)) + b = bit t + a := by decide

def pick (G : Hypermap D) (v : D → Bit) (x : D) : Bool :=
  lit (v x + v (G.edge x))

variable [Fintype D]

theorem Sent.select (h : G.Plain) (p : Perfect G M) (w : Sent G M (fun _ => 1)) :
    ∃ H, Cover G M H := by
  obtain ⟨u,v,r,s⟩ := w
  refine ⟨pick G v,p,⟨?_,?_⟩,?_⟩
  · intro x
    rw [pick,pick,G.plain_eq h,add_comm]
  · apply (lap_iff G.faceI _).mp
    apply by_labels (fun x t => bit t + u x)
    · intro x a b e
      have i := add_right_cancel e
      exact (lit_bit a).symm.trans ((congrArg lit i).trans (lit_bit b))
    intro x t
    exact use_eq _ _ _ _ (s x)
  intro x d
  cases e : M x with
  | true => rfl
  | false =>
    have k : M (G.edge x) = false := (p.both x).trans e
    rw [pick,r x e,r _ k] at d
    contradiction

end Pairing

end Xinghan.Plane
