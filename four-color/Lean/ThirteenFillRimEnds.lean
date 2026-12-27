import ThirteenFillRimUnpack

/-! 剩下的两点各自必须接到已选点列的一端。不能接到同一端，否则该端已有三个邻点。 -/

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

theorem ends (h : Critical G s) (pl : Planar G) (t : twoAround G v)
    (r : Rim G v [a,b,c,d,e]) (ab : G.edge a b) (ac : G.edge a c) :
    G.edge d e ∧ ((G.edge d b ∧ G.edge e c) ∨ (G.edge d c ∧ G.edge e b)) := by
  have n := r.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false] at n
  have va := (r.2 a).mp (by simp)
  have vb := (r.2 b).mp (by simp)
  have vc := (r.2 c).mp (by simp)
  have vd := (r.2 d).mp (by simp)
  have ve := (r.2 e).mp (by simp)
  have full (i) (m : G.edge v i) (k : G.edge a i) : i = b ∨ i = c := no_third h pl va vb vc m ab ac
    k (by grind only)
  have nb : G.edge d b → G.edge e b → False := by
    intro p q
    have z := no_third h pl vb va vd ve (G.symm ab) (G.symm p) (G.symm q) (by grind only)
    grind only
  have nc : G.edge d c → G.edge e c → False := by
    intro p q
    have z := no_third h pl vc va vd ve (G.symm ac) (G.symm p) (G.symm q) (by grind only)
    grind only
  have nd : ¬G.edge d a := by
    intro z
    have := full d vd (G.symm z)
    grind only
  have ne : ¬G.edge e a := by
    intro z
    have := full e ve (G.symm z)
    grind only
  have list (u) (m : G.edge v u) : u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e := by
    simpa using (r.2 _).mpr m
  have step (u z : V) (m : G.edge v u) (off : ¬G.edge u a)
      (y : (u = d ∧ z = e) ∨ (u = e ∧ z = d)) : G.edge u b ∨ G.edge u c := by
    obtain ⟨i,q,f,k⟩ := t.other m z
    have := list _ q
    have := G.irr u
    grind only
  have i := step d e vd nd (.inl ⟨rfl,rfl⟩)
  have j := step e d ve ne (.inr ⟨rfl,rfl⟩)
  have r₀ : (G.edge d b ∧ G.edge e c) ∨ (G.edge d c ∧ G.edge e b) := by grind only
  refine ⟨?_,r₀⟩
  have next {x} (m : G.edge v x) (u : ¬G.edge d b ∨ x ≠ b)
      (l : ¬G.edge d c ∨ x ≠ c) (g : G.edge d x) : G.edge d e := by
    have := list _ m
    have := G.irr d
    grind only
  rcases r₀ with f|f
  · obtain ⟨x,u,y,w⟩ := t.other vd b
    exact next u (.inr w) (.inl (fun n => nc n f.2)) y
  obtain ⟨x,u,y,w⟩ := t.other vd c
  exact next u (.inl (fun n => nb n f.2)) (.inr w) y

end Xinghan.Joint.FillRim
