import FourteenChambersTriangles

/-! 每个三角形至少有一条边避开中心，因而能与同一张面表对接。 -/

namespace Xinghan.Joint.Chambers

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Crease (side)
variable {P : V → V → V → Prop}

theorem rotate (p : spread G P) (t : tri G x y z) :
    P x y z ↔ P y z x :=
  ⟨p.roll _ _ _ t, fun u => p.roll _ _ _ t.roll.roll (p.roll _ _ _ t.roll u)⟩

theorem touch (m : Completion.scene G s v Y fs) (p : spread G P)
    (t : tri G x y z) (u : x ≠ v) (r : y ≠ v) :
    ∃ a b c, side fs a b c ∧ (P x y z ↔ P a b c) := by
  obtain ⟨w,n⟩ := from_edge m ⟨t.1,u,r⟩
  exact ⟨x,y,w,n,p.cross _ _ _ _ t (disk m n),p.cross _ _ _ _ (disk m n) t⟩

theorem meet (m : Completion.scene G s v Y fs) (p : spread G P) (t : tri G x y z) :
    ∃ a b c, side fs a b c ∧ (P x y z ↔ P a b c) := by
  by_cases u : x = v
  · subst x
    rw [rotate p t]
    exact touch m p t.roll (fun q => G.irr _ (q ▸ t.1)) (fun q => G.irr _ (q ▸ t.2.2))
  by_cases r : y = v
  · subst y
    rw [rotate p t,rotate p t.roll]
    exact touch m p t.roll.roll (fun q => G.irr _ (q ▸ t.2.1)) u
  exact touch m p t u r

theorem linked (m : Completion.scene G s v Y fs) (p : spread G P)
    (t : tri G x y z) (q : P x y z) (n : tri G a b c) : P a b c := by
  have r : Crease.spreads fs P :=
    ⟨fun _ _ _ f => p.swap _ _ _ (disk m f),
      fun _ _ _ f => p.roll _ _ _ (disk m f),
      fun _ _ _ _ f h => p.cross _ _ _ _ (disk m f) (disk m h)⟩
  obtain ⟨_,_,_,f,h⟩ := meet m p t
  obtain ⟨_,_,_,g,k⟩ := meet m p n
  exact k.mpr (Crease.all_faces m r f (h.mp q) g)

theorem network (m : Completion.scene G s v Y fs) : net G := by
  obtain ⟨x,y,z,u⟩ := Crease.some_face m
  exact ⟨⟨x,y,z,disk m (.inl u)⟩,fun _ _ e => covered m e,
    fun _ p _ _ _ t q _ _ _ n => linked m p t q n⟩

end Xinghan.Joint.Chambers
