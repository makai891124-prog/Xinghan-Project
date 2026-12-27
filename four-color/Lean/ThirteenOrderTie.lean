import ThirteenOrderParallel

/-! 临时连接两根是在原图内沿轮辐收缩后删边。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}

theorem tie_minor (vx : G.edge v x) (vy : G.edge v y) :
    Minor G (tie (cut G v) x y) := by
  have yv : y ≠ v := fun e => G.irr _ (e ▸ vy)
  apply (Minor.contract vx).trans
  apply Minor.sub
  rintro i j (h | ⟨ne,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · exact ⟨by rintro rfl; exact G.irr _ h.1,i,j,h.1,rename_off h.2.1,rename_off h.2.2⟩
  · exact ⟨ne,v,_,vy,rename_at _ _,rename_off yv⟩
  exact ⟨ne,_,v,G.symm vy,rename_off yv,rename_at _ _⟩

theorem add_port {F R : V → Prop} (p : port G F R a) (n : ¬F x ∨ ¬F y) :
    port (tie G x y) F R a := by
  obtain ⟨b,h,t,u⟩ := p
  exact ⟨b,h,tie_walk x y t,fun i hi w => u i hi (tie_back w n)⟩

theorem add_pairs {F L R : V → Prop} (m : pairs G F L R) (n : ¬F x ∨ ¬F y) :
    pairs (tie G x y) F L R :=
  ⟨fun _ h => add_port (m.toRight _ h) n,fun _ h => add_port (m.toLeft _ h) n⟩

theorem Strip.tie_in {L : Bool → V → Prop} {i : Bool}
    (q : Strip G L i a l z) (x y : V) : Strip (tie G x y) L i a l z := by
  induction q with
  | stop h => exact .stop h
  | step h e n _ ih => exact .step h (.inl e) n ih

end Xinghan.Joint.Ordered
