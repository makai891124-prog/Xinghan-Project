import ThirteenCoreRim

/-! 五圈边上的第三点至多一个，轮心提供另一侧。 -/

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

theorem rim_ends (w : Fixed.Wheel G v Y) (m : (x,y) ∈ border Y) :
    (cut G v).edge x y ∧ G.edge v x ∧ G.edge v y := by
  have step (i : Seat) : (cut G v).edge (Y i) (Y (Shadow.next i)) ∧
      G.edge v (Y i) ∧ G.edge v (Y (Shadow.next i)) :=
    ⟨w.edge i,(w.rim.2 _).mp (by cases i <;> simp),
      (w.rim.2 _).mp (by cases i <;> simp [Shadow.next])⟩
  simp only [border,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · exact step .p
  · exact step .q
  · exact step .r
  · exact step .s
  · exact step .t
  exact False.elim h

theorem single_rim (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : (x,y) ∈ border Y) (p : corner (cut G v) fs x y a)
    (r : corner (cut G v) fs x y b) : a = b := by
  apply Classical.byContradiction
  intro ab
  obtain ⟨xy,vx,vy⟩ := rim_ends w m
  obtain ⟨u,f⟩ := rim_link w m
  obtain ⟨ax,ay⟩ := neq_ends p
  obtain ⟨bx,by₀⟩ := neq_ends r
  let K := fun i => i = x ∨ i = y
  have cl : ∀ i j, K i → K j → i ≠ j → (cut G v).edge i j := by
    have := (cut G v).symm xy
    unfold K
    grind only
  have path := q.same_piece (rim_clean w) cl (show K x from .inl rfl) f p.2.2 r.2.2
    (by unfold K; grind only) (by unfold K; grind only)
  have path' : Walk (cut G v).edge (avoid3 x y v) a b := by
    have lift {i} (t : Walk (cut G v).edge (fun i => ¬K i) a i) : i ≠ v := by
      cases t with
      | start => exact p.1.2.2
      | step _ e _ => exact ((undirect e)).2.2
    exact Fixed.stay_inside path (fun _ t =>
      ⟨fun h => t.ends (.inl h),fun h => t.ends (.inr h),lift t⟩)
  exact three_paths_forbidden w.planar xy.1 p.1.1 r.1.1 (G.symm vx) p.2.1.1 r.2.1.1
    (G.symm vy) ab p.1.2.2 r.1.2.2 (keep_walk (G := cut G v) (fun _ _ e => e.1) path')
    (reverse_walk (around w q xy p.1 p.2.1 r.2.2 ⟨bx,by₀,Ne.symm ab⟩))
    (reverse_walk (around w q xy r.1 r.2.1 p.2.2 ⟨ax,ay,ab⟩))
end Xinghan.Joint.Core
