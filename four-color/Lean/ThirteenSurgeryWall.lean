import ThirteenSurgeryMiddle

/-! 同一分量内的连接与外部两个连通块三者共用真实顶点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery

theorem Panel.bit_walk (P : Panel G v x l f c) (p : P.onBit j u) (q : P.onBit j z) :
    Walk (cut G v).edge (P.onBit j) u z := by
  have aux {y} (r : Reach (cut G v).edge c u y) : Walk (cut G v).edge (P.onBit j) u y := by
    have g := (BitFiber.tag_eq (lanePin x l) r).symm.trans p
    induction r with
    | start => exact .start p
    | step k e _ ih =>
      exact .step (ih ((BitFiber.tag_eq (lanePin x l) k).symm.trans p))
        (.inl (e.elim (fun h => h.1) (fun h => (cut G v).symm h.1))) g
  exact aux (P.on_path p q)

theorem Panel.seen_net (p : flow (linkTable fs u) a b ≠ 0) : Seen fs u := by
  rcases net_mem p with m|m <;> exact ⟨_,_,mem_table.mp m⟩

variable {k : Bool}

theorem Panel.no_middle (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (p : flow (linkTable fs u) a b ≠ 0)
    (sz : Seen fs z) (sw : Seen fs w) (q : P.reaches j σ k a b z)
    (r : P.reaches j σ k a b w) (uz : u ≠ z) (uw : u ≠ w) (zw : z ≠ w)
    (mid : ¬avoids (cut G v) (P.onBit j) z w u) : False := by
  obtain ⟨ua,ub,ab⟩ := real_corner mini.1 p
  have split := P.edge_split out on m n ua ub ab σ k
  have ring := P.around_triangle mini out on m n p sz sw q.1 r.1 uz uw
  have sub : ∀ i j, (cut G v).edge i j → (joinedGraph G v x).edge i j :=
    fun _ _ e => .inl e
  have h := (middle_legs (P.bit_walk q.1 on) (P.bit_walk r.1 on) uz uw mid).keep sub
  have left : legs (joinedGraph G v x) (P.bank j σ k a) a z w :=
    ⟨region.self _ _ m,fun t => t.ends.1 q.1,fun t => t.ends.1 r.1,q.2.1,r.2.1⟩
  have right : legs (joinedGraph G v x) (P.bank j σ k b) b z w :=
    ⟨region.self _ _ n,fun t => t.ends.1 q.1,fun t => t.ends.1 r.1,q.2.2,r.2.2⟩
  exact left.triangle_blocks right h P.joined_planar (.inl ab) (.inl ((cut G v).symm ub))
    (.inl ua) zw (fun _ i j => region.disjoint split i j)
    (fun _ i j => i.ends.1 j.1) (fun _ i j => i.ends.1 j.1) (keep_walk sub ring)
end Xinghan.Joint
