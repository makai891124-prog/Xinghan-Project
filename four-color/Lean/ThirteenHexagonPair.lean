import ThirteenHexagonSingle

/-! 两个有向单位不能投到同一个有向块对，每个单位都有唯一逆向搭档。 -/

namespace Xinghan.Joint.Hexagon

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible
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


variable {r i₀ : V} {L : List V}
variable {B₀ : V → V → Prop}

structure paired (E : List (Edge V)) (B₀ : V → V → Prop) : Prop where
  refl : ∀ {i}, point E i → B₀ i i
  symm : ∀ {i j}, B₀ i j → B₀ j i
  trans : ∀ {i j k}, B₀ i j → B₀ j k → B₀ i k
  separate : ∀ {i j}, 0 < flow E i j → ¬B₀ i j
  unique : ∀ {i j k l}, 0 < flow E i j → 0 < flow E k l → B₀ i k → B₀ j l → i = k ∧ j = l
  reply : ∀ {i j}, 0 < flow E i j → ∃ x y, 0 < flow E y x ∧ B₀ i x ∧ B₀ j y

theorem ring.rotate (p : ring E a b c d e r) : ring E b c d e r a := by
  obtain ⟨n,u,v,w,g,y,k⟩ := p
  refine ⟨?_,v,w,g,y,k,u⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at *
  grind only

theorem paired.skip (m : paired E B₀) (u : 0 < flow E a b) (v : 0 < flow E b c)
    (w : 0 < flow E c d) (p : B₀ a c) : ¬B₀ b d :=
  fun t => not_reverse u v (m.unique u w p t).1

theorem paired.neighbor_pair (m : paired E B₀) (p : ring E a b c d e r) (q : six E h) :
    B₀ a c ↔ ¬B₀ b d ∧ ¬B₀ r b := by
  have tbl := p.table q
  obtain ⟨_,u,v,w,g,i,k⟩ := p
  constructor
  · intro r
    exact ⟨m.skip u v w r,fun e => m.skip k u v e r⟩
  rintro ⟨n,l⟩
  obtain ⟨x,y,yx,ax,j⟩ := m.reply u
  have t := (tbl y x).mp yx
  simp only [order,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at t
  have a₀ := m.separate u
  have b₀ := m.separate v
  have c₀ := m.separate k
  have d₀ := m.symm j
  have e₀ := m.symm ax
  grind only

end Xinghan.Joint.Hexagon
