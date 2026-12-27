import ThirteenBoundaryCounter

/-! 唯一回应时整份整数反号，保留三个位置的物理同一性。 -/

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

open Xinghan.Joint.Shore Pulse

variable {k : Bool}

theorem Panel.get_counter (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (w₀ : flow (linkTable fs u) a b ≠ 0) (σ : Bits G v x l c) (k : Bool) :
    ∃ z d e, P.counter j σ k u a b z d e ∧
      ((0 < flow (linkTable fs u) a b ∧ flow (linkTable fs z) d e < 0) ∨
       (flow (linkTable fs u) a b < 0 ∧ 0 < flow (linkTable fs z) d e)) := by
  by_cases p : 0 < flow (linkTable fs u) a b
  · obtain ⟨z,d,e,h,ne,r,s,g⟩ := P.bank_reply surf t out on m n p σ k
    have f := flow_skew (linkTable fs z) e d
    obtain ⟨ze,_,dz⟩ := edges_of_cyclic surf (mem_table.mp
      (positive_mem (show 0 < flow (linkTable fs z) e d by omega)))
    exact ⟨z,d,e,⟨h,ne.symm,(cut G v).symm dz,ze,r,s⟩,.inl ⟨p,g⟩⟩
  have := flow_skew (linkTable fs u) b a
  obtain ⟨z,e,d,h,ne,r,s,g⟩ := P.bank_reply surf t out on n m (by omega) σ k
  have f := flow_skew (linkTable fs z) d e
  have v₀ : 0 < flow (linkTable fs z) d e := by omega
  obtain ⟨zd,_,ez⟩ := edges_of_cyclic surf (mem_table.mp (positive_mem v₀))
  exact ⟨z,d,e,⟨h,ne.symm,zd,(cut G v).symm ez,s,r⟩,.inr ⟨by omega,v₀⟩⟩

theorem Panel.real_corner (surf : Surface (cut G v).edge x fs)
    (p : flow (linkTable fs u) a b ≠ 0) :
    (cut G v).edge u a ∧ (cut G v).edge u b ∧ (cut G v).edge a b := by
  rcases net_mem p with m|m
  · obtain ⟨ua,ab,bu⟩ := edges_of_cyclic surf (mem_table.mp m)
    exact ⟨ua,(cut G v).symm bu,ab⟩
  obtain ⟨ub,ba,au⟩ := edges_of_cyclic surf (mem_table.mp m)
  exact ⟨(cut G v).symm au,ub,(cut G v).symm ba⟩

theorem Panel.exact_counter (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (w₀ : flow (linkTable fs u) a b ≠ 0) (σ : Bits G v x l c) (k : Bool)
    (intact : unbroken (cut G v) (P.onBit j)) :
    ∃ z d e, P.counter j σ k u a b z d e ∧
      flow (linkTable fs z) d e = -flow (linkTable fs u) a b ∧
      ∀ z' d' e', P.counter j σ k u a b z' d' e' → z = z' ∧ d = d' ∧ e = e' := by
  obtain ⟨ua,ub,ab⟩ := real_corner surf w₀
  obtain ⟨z,d,e,c₀,_⟩ := P.get_counter surf t out on m n w₀ σ k
  have h := P.one_counter intact ab (P.edge_split out on m n ua ub ab σ k)
    (P.reach_at on m n σ k ua ub) c₀
  refine ⟨z,d,e,c₀,?_,fun _ _ _ p => P.same_counter t out c₀ h p⟩
  obtain ⟨g,y,zd,ze,s,r⟩ := c₀
  exact P.far_value surf t out on m n ua ub g y zd ze s r h

end Xinghan.Joint
