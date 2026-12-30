import RimProbeLoneTest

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

variable [Fintype V]

theorem FullFan.always_one
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ a ∈ S.erase x, insideTwo R x p a ∧
      (∀ i, turnsDown (B i a) (B (i+1) a)) ∧
      ∀ n, ReflTransGen (stayPut R x S (fromTick B n) (fromTick B (n+10)) a) 0 10 := by
  obtain ⟨n,a,r,w,o,_,y,_,t⟩ := h.moving_star z k c d b
  have m := Finset.mem_erase.mpr ⟨w.1,(z.names _ _ (t 0).1).1⟩
  have rot (i : ℕ) : turnsDown (B i a) (B (i+1) a) := by
    have j := o.runs (i+18-n)
    unfold fromTick at j
    rw [show n+(2+(i+18-n))=i+20 by omega,show n+(2+(i+18-n+1))=i+1+20 by omega,
      h.twenty z k d b i a w.1,h.twenty z k d b (i+1) a w.1] at j
    exact j
  exact ⟨a,m,w,rot,fun s => (h.one_track z k d b m s).mpr fun i => rot (s+i)⟩
end Frontier

end Xinghan.Plane
