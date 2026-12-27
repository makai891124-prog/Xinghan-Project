import ThirteenVisibleSix

/-! 从同色三点取六条真实余边，验证它们的无向端点两两不同。 -/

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


theorem Panel.activeSix.vertices (h : P.activeSix j fs σ) :
    ∃ l : List V, l.Nodup ∧ l.length = 6 ∧ ∀ a ∈ l, P.liveGate j fs a := by
  obtain ⟨⟨a,b,z,n,p⟩,d,e,w,m,q⟩ := h
  have ne := (has_palette P.chart P.pair).ad
  refine ⟨[a,b,z] ++ [d,e,w],?_,rfl,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨n,m,?_⟩
    rintro i h _ g rfl
    exact ne ((p i h).2.symm.trans (q i g).2)
  intro i t
  exact (List.mem_append.mp t).elim (fun u => (p i u).1) (fun u => (q i u).1)

theorem Panel.activeSix.edges (h : P.activeSix j fs σ)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) :
    ∃ l : List (Edge V), l.Nodup ∧ l.length = 6 ∧
      ∀ p ∈ l, P.current j fs p.1 p.2 ≠ 0 ∧ (cut G v).edge p.1 p.2 ∧
        P.start σ p.1 = f A ∧ P.start σ p.2 = f D ∧ p.swap ∉ l := by
  obtain ⟨a,b,z,n,p⟩ := h.1
  obtain ⟨d,e,de,ad,ae⟩ := (p a (by simp)).1.two mini.1
  obtain ⟨r,s,rs,br,bs⟩ := (p b (by simp)).1.two mini.1
  obtain ⟨u,w,uw,zu,zw⟩ := (p z (by simp)).1.two mini.1
  let L := [(a,d),(a,e),(b,r),(b,s),(z,u),(z,w)]
  have base : ∀ i ∈ L, P.current j fs i.1 i.2 ≠ 0 ∧ P.start σ i.1 = f A := by
    intro i g
    have := (p a (by simp)).2
    have := (p b (by simp)).2
    have := (p z (by simp)).2
    simp only [L,List.mem_cons,List.not_mem_nil] at g
    grind only
  refine ⟨L,?_,rfl,?_⟩
  · simp only [L,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at *
    grind only
  intro i g
  obtain ⟨m,k⟩ := base _ g
  obtain ⟨_,ne,c⟩ := Panel.current.opposite mini out m σ
  exact ⟨m,(Panel.current.near mini out m).1,k,c.resolve_left (fun r => ne (k.trans r.symm)),
    fun w => ne (k.trans (base _ w).2.symm)⟩

end Xinghan.Joint
