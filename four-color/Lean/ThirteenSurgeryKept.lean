import ThirteenSurgerySeam

/-! 最小面表中任何出现的点都不能被一个保留外圈的团切掉。 -/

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

theorem minimum.kept (s : minimum G Y fs) (bd : oriented (border Y))
    (q : seam G A K) (fix : ∀ i, A (Y i)) (k : K x) (v₀ : Seen fs a) : A a := by
  obtain ⟨b,c,m⟩ := v₀
  have edge := (read_cyclic s.1 m).1
  have diff (u : V) (p : K u) : pull A u a ≠ pull A u b := by
    rcases m with h|h|h
    · exact (s.essential bd q fix p h).1
    · exact (s.essential bd q fix p h).2.2
    exact (s.essential bd q fix p h).2.1
  apply Classical.byContradiction
  intro n
  by_cases p : A b
  · exact diff b (q.2 _ _ p n (G.symm edge)) (by simp [pull,n,p])
  exact diff x k (by simp [pull,n,p])

def side (G : Graph V) (K : V → Prop) (x a : V) :=
  K a ∨ Walk G.edge (fun i => ¬K i) x a

theorem side_seam (x : V) (cl : ∀ a b, K a → K b → a ≠ b → G.edge a b) :
    seam G (side G K x) K := by
  refine ⟨cl,?_⟩
  intro a b h n e
  rcases h with p|p
  · exact p
  exact False.elim (n (.inr (p.step (.inl e) (fun k => n (.inl k)))))

theorem minimum.same_piece (s : minimum G Y fs) (bd : oriented (border Y))
    (cl : ∀ a b, K a → K b → a ≠ b → G.edge a b) (k : K y)
    (fix : ∀ i, side G K x (Y i)) (p : Seen fs a) (q : Seen fs b)
    (m : ¬K a) (n : ¬K b) : Walk G.edge (fun i => ¬K i) a b :=
  (reverse_walk ((s.kept bd (side_seam x cl) fix k p).resolve_left m)).append
    ((s.kept bd (side_seam x cl) fix k q).resolve_left n)

end Xinghan.Joint.Surgery
