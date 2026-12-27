import ThirteenCoreTwo

/-! 删除五圈上一条边的两端，剩下三席仍接通。 -/

namespace Xinghan.Joint.Core

open Xinghan.Joint.Stream Pulse Shore Surgery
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

theorem rim_arc (G : Graph V) (nd : [x,y,a,b,c].Nodup)
    (ab : G.edge a b) (bc : G.edge b c) (i : V) (m : i ∈ [x,y,a,b,c]) :
    side G (fun u => u = x ∨ u = y) b i := by
  let K := fun u => u = x ∨ u = y
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at nd
  have p : ¬K a := by unfold K; grind only
  have q : ¬K b := by unfold K; grind only
  have r : ¬K c := by unfold K; grind only
  simp only [List.mem_cons,List.not_mem_nil] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|h
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr (.step (.start q) (.inr ab) p)
  · exact .inr (.start q)
  · exact .inr (.step (.start q) (.inl bc) r)
  exact False.elim h

open Xinghan.Shadow.Seat

theorem rim_link (w : Fixed.Wheel G v Y) (m : (x,y) ∈ border Y) :
    ∃ b, ∀ i, side (cut G v) (fun u => u = x ∨ u = y) b (Y i) := by
  have nd := w.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at nd
  simp only [border,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · exact ⟨Y s,fun i => rim_arc _ w.rim.1 (w.edge r) (w.edge s) _ (by cases i <;> simp)⟩
  · exact ⟨Y t,fun i => rim_arc _ (by simp [Shadow.next]; grind only) (w.edge s) (w.edge t) _ (by cases i <;> simp [Shadow.next])⟩
  · exact ⟨Y p,fun i => rim_arc _ (by simp [Shadow.next]; grind only) (w.edge t) (w.edge p) _ (by cases i <;> simp [Shadow.next])⟩
  · exact ⟨Y q,fun i => rim_arc _ (by simp [Shadow.next]; grind only) (w.edge p) (w.edge q) _ (by cases i <;> simp [Shadow.next])⟩
  · exact ⟨Y r,fun i => rim_arc _ (by simp [Shadow.next]; grind only) (w.edge q) (w.edge r) _ (by cases i <;> simp [Shadow.next])⟩
  exact False.elim h
end Xinghan.Joint.Core
