import ThirteenAdCurl

/-! 两批过程可使用同一份配对。总数从五圈的两个单位得到。 -/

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

variable (run : AdRun P Q j p₀ q₀)


variable {ts : List (Joined V)}

noncomputable def AdRun.paid (z : Joined V) : Int :=
  run.signedOpposite (z.src,z.dst,z.left) + run.signedOpposite (z.dst,z.src,z.right)

theorem AdRun.all_turns (surf : Surface (cut G v).edge x fs) :
    ((fs.flatMap rotateThree).map run.signedOpposite).sum = 2 := by
  let w := fun e : Edge V => run.patch e.1 e.2
  have eq (xs : List (Face V)) (sub : xs ⊆ fs) :
      ((xs.flatMap rotateThree).map run.signedOpposite).sum = ((xs.flatMap sides).map w).sum := by
    induction xs with
    | nil => rfl
    | cons z rest ih =>
      obtain ⟨a,b,d⟩ := z
      obtain ⟨m,n,o⟩ := surf.1 _ (sub List.mem_cons_self)
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,
         List.sum_append,List.sum_append,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
         ←run.patch_face m n o]
      simp [sides,w,Int.add_assoc]
  obtain ⟨_,inside,order⟩ := surf
  have outer : ((border x).map w).sum = 2 := run.patch_rim
  rw [eq fs (fun _ m => m),Ten.perm_sum (order.map w),List.map_append,List.sum_append,
    List.map_append,List.sum_append,Ten.sum_opposite w run.patch_skew,outer]
  omega

theorem AdRun.mobile_sum (surf : Surface (cut G v).edge x fs) :
    ((P.looseTurns fs).map run.signedOpposite).sum = 2 := by
  have f (xs : List (Face V)) :
      ((xs.filter (P.mobileEdges ∘ cornerEdge)).map run.signedOpposite).sum =
      (xs.map run.signedOpposite).sum := by
    induction xs with
    | nil => rfl
    | cons z rest ih =>
      obtain ⟨a,b,d⟩ := z
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      split
      · rw [List.map_cons,List.sum_cons,ih]
      next k =>
        have no : ¬P.loosePair a b := fun m => k (decide_eq_true m)
        rw [ih]
        simp [signedOpposite,jump,no]
  exact (f _).trans (run.all_turns surf)

theorem AdRun.total (surf : Surface (cut G v).edge x fs) (matchUp : P.pairedTurns fs ts) :
    (ts.map run.paid).sum = 2 := by
  have f (xs : List (Joined V)) :
      ((xs.flatMap Joined.both).map run.signedOpposite).sum = (xs.map run.paid).sum := by
    induction xs with
    | nil => rfl
    | cons z rest ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
      simp [Joined.both,paid,Int.add_assoc]
  rw [← f,←Ten.perm_sum (matchUp.map run.signedOpposite)]
  exact run.mobile_sum surf

end Xinghan.Joint
