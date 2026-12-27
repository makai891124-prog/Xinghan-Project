import ThirteenInnerEqual

/-! 把交叠结论写成只使用两张分组图的空间判据。 -/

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


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}


def Panel.splitOverlap (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  ∃ m d w, Q.outBC m ∧ d ≠ w ∧ Q.onBit m d ∧ Q.onBit m w ∧
    Walk (cut G v).edge (fun v => (P.frame v).ad) d w ∧
    Walk (cut G v).edge (Q.onBit m) d w ∧ P.crossGap Q d w

def Panel.joinedOverlap (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  ∀ m d w, Q.outBC m → Q.onBit m d → Q.onBit m w →
    Walk (cut G v).edge (fun v => (P.frame v).ad) d w →
    Walk (cut G v).edge (fun v => (P.frame v).ad ∧ Q.onBit m v) d w

theorem Panel.no_join (P : Panel G v x l f c) (h : P.splitOverlap Q) : ¬P.joinedOverlap Q := by
  obtain ⟨m,d,w,out,_,s,t,p,_,gap⟩ := h
  intro all
  have z := all m d w out s t p
  obtain ⟨a,k,n⟩ := (gap _ z).1 (fun _ e => e.1)
  exact (Q.frame_good a).mp n (out _ k.2).1

theorem Panel.walk_change {U T : V → Prop} (r : Walk (cut G v).edge U d w)
    (g : ∀ a, U a → T a) : Walk (cut G v).edge T d w := by
  induction r with
  | start h => exact .start (g _ h)
  | step _ e h ih => exact ih.step e (g _ h)

theorem Panel.separate_points (P : Panel G v x l f c) (h : P.splitOverlap Q) :
    ∃ m d w u z, Q.onBit m d ∧ Q.onBit m w ∧ Q.onBit m u ∧
      (P.frame d).ad ∧ (P.frame w).ad ∧ (P.frame u).bc ∧
      (P.frame z).ad ∧ (Q.frame z).ad ∧ d ≠ w ∧ d ≠ u ∧ w ≠ u ∧
      d ≠ z ∧ w ≠ z ∧ u ≠ z := by
  obtain ⟨m,d,w,out,ne,s,t,p,q,gap⟩ := h
  obtain ⟨z,r,e⟩ := (gap _ p).1 (fun _ v => v)
  obtain ⟨u,k,b⟩ := (gap _ q).2 (fun _ v => (out _ v).1)
  have a := (Reduction.reverse_walk p).ends
  have l := p.ends
  have no {v} (t : Q.onBit m v) (eq : v = z) : False :=
    (Q.frame_good z).mp e (out _ (eq ▸ t)).1
  exact ⟨m,d,w,u,z,s,t,k,a,l,b,r,e,ne,
    fun h => (P.frame_good u).mp (h ▸ a) b,fun h => (P.frame_good u).mp (h ▸ l) b,
    no s,no t,no k⟩

variable (run : AdRun P Q j p₀ q₀)

include run in
theorem AdRun.overlap (wall : P.wallBC j k)
    (surf : Surface (cut G v).edge x fs) : P.splitOverlap Q := by
  obtain ⟨m,_,_,out,_,all,a,b,d,u,z,w,t,_,y,_,ne,s,v,gap⟩ := run.paired_gaps wall surf
  refine ⟨m,d,w,out,ne,all _ _ _ t,all _ _ _ y,?_,v,gap⟩
  exact Panel.walk_change s (fun a e => e.elim (fun h => (run.relation _ h.1).1) (fun h => h.1.1))
end Xinghan.Joint
