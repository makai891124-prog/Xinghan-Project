import FourteenThreeMasksResult

/-! 把面表扩展到原图全部三角形，只借面表证明相接性。 -/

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

def tri (G : Graph V) (x y z : V) : Prop :=
  G.edge x y ∧ G.edge y z ∧ G.edge z x

theorem tri.swap (t : tri G x y z) : tri G y x z :=
  ⟨G.symm t.1,G.symm t.2.2,G.symm t.2.1⟩

theorem tri.roll (t : tri G x y z) : tri G y z x :=
  ⟨t.2.1,t.2.2,t.1⟩

structure spread (G : Graph V) (P : V → V → V → Prop) : Prop where
  swap : ∀ x y z, tri G x y z → P x y z → P y x z
  roll : ∀ x y z, tri G x y z → P x y z → P y z x
  cross : ∀ x y z w, tri G x y z → tri G x y w → P x y z → P x y w

structure net (G : Graph V) : Prop where
  start : ∃ x y z, tri G x y z
  cover : ∀ x y, G.edge x y → ∃ z, tri G x y z
  linked : ∀ P, spread G P → ∀ x y z, tri G x y z → P x y z →
    ∀ a b c, tri G a b c → P a b c

theorem disk (m : Completion.scene G s v Y fs) (n : side fs x y z) : tri G x y z :=
  ⟨(n.edge m).1,(n.roll.edge m).1,(n.roll.roll.edge m).1⟩

theorem from_edge (m : Completion.scene G s v Y fs) (e : (cut G v).edge x y) :
    ∃ z, side fs x y z := by
  obtain ⟨f,h,r|r⟩ := (m.edges _ _).mpr e
  · obtain ⟨z,t⟩ := Gauge.side_hit (List.mem_flatMap.mpr ⟨f,h,r⟩)
    exact ⟨z,.inl t⟩
  obtain ⟨z,t⟩ := Gauge.side_hit (List.mem_flatMap.mpr ⟨f,h,r⟩)
  exact ⟨z,.inr t⟩

theorem center (m : Completion.scene G s v Y fs) (e : G.edge v x) :
    ∃ z, tri G v x z := by
  have h : ∃ i, x = Y i := by
    have k := (m.wheel.rim.2 x).mpr e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with k|k|k|k|k
    · exact ⟨.p,k⟩
    · exact ⟨.q,k⟩
    · exact ⟨.r,k⟩
    · exact ⟨.s,k⟩
    exact ⟨.t,k⟩
  obtain ⟨i,rfl⟩ := h
  exact ⟨_,e,m.wheel.ring i,G.symm (m.wheel.spoke _)⟩

theorem covered (m : Completion.scene G s v Y fs) (e : G.edge x y) : ∃ z, tri G x y z := by
  by_cases u : x = v
  · subst x; exact center m e
  by_cases r : y = v
  · subst y
    obtain ⟨z,t⟩ := center m (G.symm e)
    exact ⟨z,t.swap⟩
  obtain ⟨z,t⟩ := from_edge m ⟨e,u,r⟩
  exact ⟨z,disk m t⟩

end Xinghan.Joint.Chambers
