import ThirteenAdAddress

/-! 两个分支共用一张表和它的任意一次简单圈分解。各自取得正量的圈可以不同。 -/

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

def Panel.tenOn (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j k : K G v x l c) (fs : List (Face V)) (xs : List (List (Edge V))) :=
  lineSum Q.pulse (P.word j k fs) = 2 ∧
  (∀ a b, P.wordStep j k fs a b → ¬(Q.frame a).gateBC ∧ ¬(Q.frame b).gateBC) ∧
  ∃ es ∈ xs, P.LongTurn Q j k fs es ∧
    ∀ t : Int, t = 0 ∨ t = 1 →
      P.readsOn Q j k fs es t Frame.lc Frame.la ∧
      P.readsOn Q j k fs es t Frame.ld Frame.lb

def Panel.sharedWall (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (j : K G v x l c) (fs : List (Face V)) :=
  ∃ k, P.wallBC j k ∧
    (∃ xs, SplitInto (P.wordStep j k fs) (P.word j k fs) xs) ∧
    ∀ xs, SplitInto (P.wordStep j k fs) (P.word j k fs) xs →
      P.tenOn Q j k fs xs ∧ P.tenOn R j k fs xs

variable (run : AdRun P Q j p₀ q₀)


include run

theorem AdRun.ten_on (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    {xs : List (List (Edge V))}
    (h : SplitInto (P.wordStep j k fs) (P.word j k fs) xs) : P.tenOn Q j k fs xs := by
  obtain ⟨es,m,a⟩ := run.hot_circle wall surf h
  exact ⟨run.word_sum surf wall,fun _ _ => run.no_gate wall surf,
    es,m,a,run.address wall surf a⟩

theorem AdRun.joint_wall (other : AdRun P R j (!p₀) (!q₀))
    (fill : TriangleSpan (cut G v).edge) (surf : Surface (cut G v).edge x fs) :
    P.sharedWall Q R j fs := by
  obtain ⟨k,w⟩ := run.wall fill surf
  exact ⟨k,w,P.split_word run.relation w surf,fun _ h =>
    ⟨run.ten_on w surf h,other.ten_on w surf h⟩⟩

omit run in
theorem Panel.wall_size (P : Panel G v x l f c) (h : P.sharedWall Q R j fs) :
    ∃ k, P.wallBC j k ∧ ∃ us : List V, us.Nodup ∧ 10 ≤ us.length ∧ ∀ u ∈ us, P.onBit k u := by
  obtain ⟨k,w,⟨xs,t⟩,g⟩ := h
  obtain ⟨es,_,r,_⟩ := (g xs t).1.2.2
  obtain ⟨_,_,n,_⟩ := r.simple
  exact ⟨k,w,_,n,by rw [List.length_map]; exact r.long,r.sites⟩

end Xinghan.Joint
