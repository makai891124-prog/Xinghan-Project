import ThirteenPulseChoice

/-! 同一张图上的两个端点。双正必负，混合必正。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Pulse

open ViewPair (atAC atDB atAA atDA atCB atCC atCA)

structure StarRun.Coherent (run : StarRun P Q R j p₀ q₀) (fs : List (Face V))
    (u z : V) : Prop extends run.Sole u z where
  surf : Surface (cut G v).edge x fs
  tight : P.tightRows
  missing : P.bothLost
  triangles : TriangleSpan (cut G v).edge

variable {n : Int} {r s : Bool}

theorem StarRun.hit_values (k : run.hitCount fs u z r s n) : run.firstAt z r ∧ run.lastAt z s := by
  obtain ⟨_,_,f₀,f₁,_⟩ := k
  exact ⟨first_seen f₀,last_seen f₁⟩

theorem StarRun.Coherent.other (h : run.Coherent fs u z) :
    run.flip.Coherent fs z u :=
  ⟨h.toSole.swap,h.surf,h.tight,h.missing,h.triangles⟩

theorem StarRun.Coherent.transfer (h : run.Coherent fs u z) (ne : n ≠ 0)
    (k : run.hitCount fs u z r s n) :
    run.flip.hitCount fs z u (!r) (!s) (-n) :=
  h.toSole.reverse_count h.surf h.tight h.missing h.triangles ne k

theorem StarRun.Coherent.pp (h : run.Coherent fs u z)
    (k : run.hitCount fs u z true true n) : n < 0 := by
  obtain ⟨a,d,p,q,g⟩ := h.toSole.main_edge h.surf (.inl (hit_values k).1)
  exact (h.toSole.record h.surf h.tight h.missing h.triangles p q k) ▸ g

theorem StarRun.Coherent.mp (h : run.Coherent fs u z)
    (k : run.hitCount fs u z false true n) : 0 < n := by
  obtain ⟨a,d,p,q,_,g⟩ := h.toSole.first_edge h.surf (.inr (hit_values k).2) (hit_values k).1
  exact (h.toSole.record h.surf h.tight h.missing h.triangles p q k) ▸ g

theorem StarRun.Coherent.pm (h : run.Coherent fs u z)
    (k : run.hitCount fs u z true false n) : 0 < n := by
  obtain ⟨a,d,p,q,_,g⟩ := h.toSole.last_edge h.surf (.inl (hit_values k).1) (hit_values k).2
  exact (h.toSole.record h.surf h.tight h.missing h.triangles p q k) ▸ g

end Xinghan.Joint
