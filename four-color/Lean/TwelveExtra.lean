import TwelveTwo
import TwelveOrdered
import TwelveCross

/-! 比较两份记录时，至少一个交点必在五个已知点之外。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Two)

def Setup.extraCrossings (P : Setup G v x l f c) (σ τ : Bits G v x l c) (a b y z w : V) :=
  ∀ R : V → Prop,
    Walk (cut G v).edge (fun d => R d ∧ Two (P.half σ) (f B) (f D) d) (x q) (x t) →
    ∃ m n, R m ∧ R n ∧ m ≠ n ∧ ¬ (cut G v).edge m n ∧
      Two (P.half σ) (f B) (f D) m ∧ Two (P.half σ) (f B) (f D) n ∧
      P.acHalf τ p m ∧ P.acHalf τ s n ∧ P.halfFree σ m ∧ P.halfFree σ n ∧
      P.half σ m ≠ P.half τ m ∧ P.half σ n ≠ P.half τ n ∧
      m ∉ [a,b,y,z,w] ∧ n ∉ [a,y,z,w] ∧
      (n = b → ∃ k, k ∉ P.bc ∧ P.out σ k ≠ P.out τ k)

theorem Setup.extra_crossings (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) {es : List (V × V)}
    (blocks : P.bothBlocks fs σ i es u a b y z w)
    (sa : P.half σ a = P.half τ a) (sy : P.half σ y = P.half τ y)
    (sz : P.half σ z = P.half τ z) (sw : P.half σ w = P.half τ w) :
    P.extraCrossings σ τ a b y z w := by
  intro R path
  obtain ⟨m,n,rm,rn,ne,apart,dm,dn,mp,ns,fm,fn',_,_,cm,cn⟩ :=
    P.two_encounters hs ht surface go go' same same' diff nz R path
  have skip {d : V} (change : P.half σ d ≠ P.half τ d) : d ∉ [a,y,z,w] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl) <;> contradiction
  obtain ⟨_,l2,l3,_⟩ := blocks.levels
  have edge := blocks.step.2.1
  have notB : m ≠ b := by
    rintro rfl
    exact (P.ac_apart ht mp (P.changed_three hs ht surface go go' diff edge l2 l3 cm)).1 rfl
  refine ⟨m,n,rm,rn,ne,apart,dm,dn,mp,ns,fm,fn',cm,cn,?_,skip cn,?_⟩
  · have avoid := skip cm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at avoid ⊢
    grind only
  · rintro rfl
    exact (P.stable_23_or_output hs ht surface go go' same same' diff edge l2 l3 sa).resolve_left cn

end Xinghan.Joint
