import ThirteenSurgeryLegs

/-! 把两条路在真正触及三角形以前的可达区域区分开。 -/

namespace Xinghan.Joint.Surgery

open Xinghan.Joint.Stream Pulse Shore
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def branch (G : Graph V) (A : V → Prop) (x a i : V) :=
  Walk G.edge (fun u => (A u ∨ u = a) ∧ u ≠ x) a i

theorem branch.near {i : V} (w : branch G A x a i) : (A i ∨ i = a) ∧ i ≠ x := w.ends

theorem branch.to_arm (p : Xinghan.Joint.Crossing.arm G A a x) (n : a ≠ x) :
    Xinghan.Joint.Crossing.arm G (branch G A x a) x a := by
  obtain ⟨w,e,r⟩ := first_hit (reverse_walk (arm_walk p)) n
  exact ⟨w,e,Fixed.stay_inside r fun _ q => q⟩

theorem legs.no_mix (p : legs G A x a b) (q : legs G B y a b)
    (g : legs G K z a b) (pl : Planar G) (e : G.edge y z) (m : G.edge y x)
    (n : G.edge z x) (ab : a ≠ b)
    (d : separateSets A B) (f : separateSets A K) (r : separateSets B K) :
    separateSets (branch G A x a) (branch G A x b) := by
  intro i u v
  apply p.cut q g pl e m n ab d f r
  exact (Fixed.stay_inside u fun _ t =>
    ⟨t.ends.1.imp_right Or.inl,t.ends.2⟩).append
      (reverse_walk (Fixed.stay_inside v fun _ t => ⟨t.ends.1.imp_right Or.inr,t.ends.2⟩))

theorem legs.no_across (p : legs G A x a b) (q : legs G B y a b)
    (ab : a ≠ b) (d : separateSets A B) :
    separateSets (branch G A x a) (branch G B y b) := by
  intro i u v
  have m := u.near.1
  have n := v.near.1
  have f := p.right
  have g := q.left
  have e := d i
  grind only

def fan (G : Graph V) (A B K : V → Prop) (x y z a i : V) :=
  branch G A x a i ∨ branch G B y a i ∨ branch G K z a i

end Xinghan.Joint.Surgery
