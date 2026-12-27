import ThirteenSurgeryHit

/-! 到三角形某一个角的两组接线。每一组都在本块内，不使用另两个角。 -/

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

def separateSets (A B : V → Prop) := ∀ i, A i → ¬B i

theorem separateSets.symm (n : separateSets A B) : separateSets B A :=
  fun _ g f => n _ f g

structure legs (G : Graph V) (A : V → Prop) (x a b : V) : Prop where
  base : A x
  left : ¬A a
  right : ¬A b
  fst : arm G A a x
  snd : arm G A b x

theorem legs.flip (p : legs G A x a b) : legs G A x b a :=
  ⟨p.base,p.right,p.left,p.snd,p.fst⟩

theorem legs.cut (p : legs G A x a b) (q : legs G B y a b)
    (g : legs G K z a b) (pl : Planar G) (e : G.edge y z) (m : G.edge y x)
    (n : G.edge z x) (ab : a ≠ b)
    (d : separateSets A B) (f : separateSets A K) (r : separateSets B K) :
    ¬ Walk G.edge (fun i => (A i ∨ i = a ∨ i = b) ∧ i ≠ x) a b := by
  let J := fun i => A i ∨ i = a ∨ i = b
  have ax : a ≠ x := fun h => p.left (h.symm ▸ p.base)
  have bx : b ≠ x := fun h => p.right (h.symm ▸ p.base)
  have h := three_links (J := J) pl e
    (fun _ w u => u.elim (fun t => d _ t w) (fun t =>
      t.elim (fun k => q.left (k ▸ w)) (fun k => q.right (k ▸ w))))
    (fun _ w u => u.elim (fun t => f _ t w) (fun t =>
      t.elim (fun k => g.left (k ▸ w)) (fun k => g.right (k ▸ w))))
    r q.fst q.snd (arm_at q.base m) g.fst g.snd (arm_at g.base n) ab ax bx
  intro k
  rcases h with t|t|t
  · exact t k
  · apply t
    exact reverse_walk (Fixed.stay_inside (arm_walk p.snd) fun i v => by
      have w := v.ends
      have u := p.left
      unfold J
      grind only)
  apply t
  exact reverse_walk (Fixed.stay_inside (arm_walk p.fst) fun i v => by
    have w := v.ends
    have u := p.right
    unfold J
    grind only)

end Xinghan.Joint.Surgery
