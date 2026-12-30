import JoinCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
abbrev Bit := Fin 2
variable {f g u v a₁ b₁ : D → Bit} {x y : D}


def here (x y : D) : Bit := if y = x then 1 else 0

/-- An arbitrary binary load can be cancelled by pairs along faces
    and pairs crossing chosen edges. -/
def Sent (G : Hypermap D) (M : D → Bool) (f : D → Bit) : Prop :=
  ∃ u v : D → Bit, (∀ x, M x = false → v x = 0) ∧
    ∀ x, f x = u x + u (G.face x) + (v x + v (G.edge x))

lemma double (i : Bit) : i + i = 0 := (by decide : ∀ i : Bit, i+i = 0) i

lemma Sent.zero (G : Hypermap D) (M : D → Bool) : Sent G M (fun _ => 0) := by
  exact ⟨fun _ => 0,fun _ => 0,fun _ _ => rfl,fun _ => rfl⟩

lemma Sent.add (p : Sent G M f) (q : Sent G M g) : Sent G M (fun x => f x + g x) := by
  obtain ⟨u,v,r,s⟩ := p
  obtain ⟨a,b,t,w⟩ := q
  refine ⟨fun x => u x + a x,fun x => v x + b x,?_,?_⟩
  · intro x d
    dsimp only
    rw [r x d,t x d,add_zero]
  intro x
  dsimp only
  rw [s x,w x]
  ac_rfl

lemma Sent.mul (p : Sent G M f) (w : Bit) : Sent G M (fun x => w * f x) := by
  obtain ⟨u,v,r,s⟩ := p
  refine ⟨fun x => w * u x,fun x => w * v x,fun x d => by dsimp only; rw [r x d,mul_zero],?_⟩
  intro x
  dsimp only
  rw [s x,mul_add,mul_add,mul_add]

lemma Sent.sum (S : Finset D) (F : D → D → Bit) (p : ∀ x, Sent G M (F x)) :
    Sent G M (fun y => ∑ x ∈ S, F x y) := by
  induction S using Finset.induction_on with
  | empty => simpa using Sent.zero G M
  | @insert x S h ih =>
    simp only [Finset.sum_insert h]
    exact (p x).add ih

end Pairing

end Xinghan.Plane
