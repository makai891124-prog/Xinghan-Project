import RimProbeLoneLoop

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {F H : ℕ → V → Hue} {u v w : ℕ × V} {t m : ℕ}
variable {D : ℕ × V → Prop}

open Relation
variable {i j : ℕ}

def stayPut (R : V → V → Prop) (x : V) (S : Finset V) (F H : ℕ → V → Hue) (a : V) (i j : ℕ) :=
  slotMove R x S F H (i,a) (j,a)

lemma stayPut.cut (e : ReflTransGen (stayPut R x S F H a) 0 j) (w : i < j) :
    ¬tonePair (H i a) (F (i+1) a) := by
  induction e with
  | refl => omega
  | @tail y z _ edge ih =>
    by_cases t : i < y
    · exact ih t
    rcases edge.2.2 with ⟨u,_⟩|⟨_,⟨u,v⟩|⟨u,v⟩⟩
    · change y=z at u
      omega
    · change y+1=z at u
      have g : y=i := by omega
      subst y z
      exact v
    change z+1=y at u
    omega

lemma stayPut.jump (m : a ∈ S.erase x) (k : i < 10) (l : tonePair (F i a) (F (i+1) a))
    (r : tonePair (H i a) (H (i+1) a)) (d : ¬tonePair (H i a) (F (i+1) a)) :
    stayPut R x S F H a i (i+1) :=
  ⟨⟨Nat.le_of_lt k,m,fun w => d (w ▸ l)⟩,⟨k,m,fun w => d (w.symm ▸ r)⟩,
    .inr ⟨rfl,.inl ⟨rfl,d⟩⟩⟩

theorem stayPut.iff_cut (m : a ∈ S.erase x)
    (l : ∀ i, tonePair (F i a) (F (i+1) a)) (r : ∀ i, tonePair (H i a) (H (i+1) a)) :
    ReflTransGen (stayPut R x S F H a) 0 10 ↔ ∀ i < 10, ¬tonePair (H i a) (F (i+1) a) := by
  refine ⟨fun w _ k => stayPut.cut w k,fun d => ?_⟩
  suffices ∀ j ≤ 10, ReflTransGen (stayPut R x S F H a) 0 j from this _ le_rfl
  intro j w
  induction j with
  | zero => exact .refl
  | succ i ih =>
    exact (ih (by omega)).tail (stayPut.jump m w (l i) (r i) (d i w))
end Frontier

end Xinghan.Plane
