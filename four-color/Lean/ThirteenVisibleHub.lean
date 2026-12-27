import ThirteenVisibleActive

/-! 同一分量的三个不同外邻点不能在分量外再共享两个邻点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.nearJ.arm_from (h : P.nearJ j a) (on : P.onBit j z) :
    arm (joinedGraph G v x) (P.onBit j) a z := by
  obtain ⟨_,u,k,g⟩ := h
  exact ⟨u,.inl g,keep_walk (fun _ _ m => .inl m) (P.bit_walk on k)⟩

theorem Panel.no_triple (P : Panel G v x l f c)
    (p : P.nearJ j a) (q : P.nearJ j b) (r : P.nearJ j z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (dn : ¬P.onBit j d) (en : ¬P.onBit j e) (de : d ≠ e)
    (da : (cut G v).edge d a) (db : (cut G v).edge d b) (dz : (cut G v).edge d z)
    (ea : (cut G v).edge e a) (eb : (cut G v).edge e b) (ez : (cut G v).edge e z) :
    False := by
  obtain ⟨u,on,_⟩ := p.2
  obtain ⟨H,M,f,y,ua,ub,uz⟩ := pack_arms (p.arm_from on) (q.arm_from on) (r.arm_from on)
  have du : d ≠ u := fun t => dn (t.symm ▸ on)
  have eu : e ≠ u := fun t => en (t.symm ▸ on)
  apply (P.joined_planar H f.minor).2
  refine ⟨[d,e,u],[a,b,z],rfl,rfl,by simp [de,du,eu],by simp [ab,az,bz],?_⟩
  intro i k m n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
  rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl
  · exact f.outer _ _ (dn ∘ y _) (p.1 ∘ y _) (.inl da)
  · exact f.outer _ _ (dn ∘ y _) (q.1 ∘ y _) (.inl db)
  · exact f.outer _ _ (dn ∘ y _) (r.1 ∘ y _) (.inl dz)
  · exact f.outer _ _ (en ∘ y _) (p.1 ∘ y _) (.inl ea)
  · exact f.outer _ _ (en ∘ y _) (q.1 ∘ y _) (.inl eb)
  · exact f.outer _ _ (en ∘ y _) (r.1 ∘ y _) (.inl ez)
  · exact ua p.1
  · exact ub q.1
  exact uz r.1

end Xinghan.Joint
