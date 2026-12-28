import FourteenFourRootsTable

/-! 同一对三角面同时落在四个指定的根里。第三点所属的根也由这份实现确定。 -/

namespace Xinghan.Joint.FourRoots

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}
open Xinghan.Joint.StripFlow
open Xinghan.Joint.RootAxis
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
variable {g : V → Color}
open Xinghan.Joint.RootCurrent
open Xinghan.Joint.PairMeter (value)
variable {K : V → Prop}

def box (G : Graph V) (v : V) (Y : Seat → V) (fs : List (Face V)) (g : V → Color)
    (x y z w : V) :=
  CyclicFace fs x y z ∧ CyclicFace fs y x w ∧ ¬Core.outer Y x y ∧ Kempe.Distinct g x y z w ∧
  (g x).1 = (g y).1 ∧ bd G v Y g z ∧ ac G v Y g w ∧ ab G v g (Y .q) x ∧ cd G v g (Y .s) y ∧
  ((ac G v Y g x ∧ bd G v Y g y ∧ ab G v g (Y .q) z ∧ cd G v g (Y .s) w) ∨
   (bd G v Y g x ∧ ac G v Y g y ∧ cd G v g (Y .s) z ∧ ab G v g (Y .q) w))

theorem corners (m : sheet G v Y fs)
    (d : narrow G v Y fs g x y) (i : ab G v g (Y .q) x) (j : cd G v g (Y .s) y) :
    ∃ z w, box G v Y fs g x y z w := by
  obtain ⟨_,u,h,z,w,f,t,k,r,p⟩ := d
  obtain ⟨_,e,l⟩ := tri_edges m.shortest.1.1 f
  obtain ⟨_,a,b⟩ := tri_edges m.shortest.1.1 t
  have n := i.ends
  have q := j.ends
  have v₀ := k.ends
  have v₁ := r.ends
  have v₂ := p.qr
  have v₃ := p.ps
  have v₄ := p.pr
  have v₅ := p.qs
  refine ⟨z,w,f,t,u,p,?_,k,r,i,j,?_⟩
  · rcases h with ⟨s₁,s₂⟩|⟨s₁,s₂⟩ <;>
      have a₁ := s₁.ends <;> have a₂ := s₂.ends <;>
      simp only [Two,tones] at n q a₁ a₂ <;> grind only
  rcases h with ⟨s₁,s₂⟩|⟨s₁,s₂⟩
  · refine .inl ⟨s₁,s₂,.step i (.inr l) ?_,.step j (.inr b) ?_⟩ <;>
      have a₁ := s₁.ends <;> have a₂ := s₂.ends <;>
      simp only [Two,tones] at n q a₁ a₂ v₀ v₁ ⊢ <;> grind only
  refine .inr ⟨s₁,s₂,.step j (.inl e) ?_,.step i (.inl a) ?_⟩ <;>
    have a₁ := s₁.ends <;> have a₂ := s₂.ends <;>
    simp only [Two,tones] at n q a₁ a₂ v₀ v₁ ⊢ <;> grind only

end Xinghan.Joint.FourRoots
