import ThirteenFillRimSpoke

/-! 预先指定一个要避开的顶点后，辐条仍然出现在某个非分离无弦圈中。若这些圈均为三角形，就得到第二个邻点。 -/

namespace Xinghan.Joint.FillRim

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Surgery Xinghan.Joint.Eliminate
open Xinghan.Shadow (Seat)
open Xinghan.Ten (border)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def triangular (G : Graph V) (s : List V) :=
  ∀ D, peripheral G s D → D.length = 3

theorem net_zero_add (x y : V) : additive (fun D => flow D x y = 0) :=
  ⟨rfl,fun p q t => by rw [t,p,q,Int.add_zero]⟩

theorem in_ring (sup : Supports G s) (k : resilient G s)
    (r : Rim G v l) (g : 3 ≤ l.length) (m : G.edge v a)
    (mb : b ∈ s) (bv : b ≠ v) (ba : b ≠ a) :
    ∃ D, peripheral G s D ∧ b ∉ nodes D ∧ flow D a v ≠ 0 := by
  obtain ⟨D,h,t,n⟩ := close_spoke sup k r g m bv ba
  apply Classical.byContradiction
  intro e
  have p := test_at sup k mb (net_zero_add a v)
    (fun E f z => Classical.byContradiction fun y => e ⟨_,f,z,y⟩) a D h t
  omega

theorem common_other (sup : Supports G s) (k : resilient G s) (t : triangular G s)
    (r : Rim G v l) (g : 3 ≤ l.length) (m : G.edge v a)
    (mb : b ∈ s) (bv : b ≠ v) (ba : b ≠ a) :
    ∃ i, G.edge v i ∧ G.edge a i ∧ i ≠ b := by
  obtain ⟨D,p,h,n⟩ := in_ring sup k r g m mb bv ba
  obtain ⟨y,c⟩ := p.closed
  obtain ⟨z,w,rfl⟩ := three_walk c (t _ p)
  have e := travel_uses c
  have d : G.edge y z := e _ _ (by simp [sides])
  have f : G.edge z w := e _ _ (by simp [sides])
  have l : G.edge w y := e _ _ (by simp [sides])
  simp only [nodes,sides,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at h
  have u := net_mem n
  simp only [sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at u
  have := G.symm d
  have := G.symm f
  have := G.symm l
  rcases u with (k|k|k)|(k|k|k)
  · exact ⟨w,by grind only⟩
  · exact ⟨y,by grind only⟩
  · exact ⟨z,by grind only⟩
  · exact ⟨w,by grind only⟩
  · exact ⟨y,by grind only⟩
  exact ⟨z,by grind only⟩

end Xinghan.Joint.FillRim
