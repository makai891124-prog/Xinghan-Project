import ThirteenStar

/-! 任意边界配对的有向面表上，每一批的总读数为十二。 -/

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


theorem Panel.edge_reversed (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b : V) :
    P.sixEdge Q j φ a b = - P.sixEdge Q j φ b a := by
  have h := P.chord_reverse Q j φ a b
  have k := ViewPair.edgeSix_reverse (P.slice Q φ a) (P.slice Q φ b)
  unfold sixEdge
  split <;> split <;> first | omega | grind only

theorem Panel.star_rim (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (bad : ¬ DoubleUse G v) :
    lineSum (P.sixEdge Q j φ) (border x) = 12 := by
  have off (a : Seat) : ¬P.onBit j (x a) := by
    unfold onBit
    rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨a,rfl⟩)]
    simp
  have e := P.chord_rim Q j φ (P.all_live_of_bad bad (fun _ => false))
    (Q.all_live_of_bad bad (fun _ => false))
  simp [sixEdge,lineSum,border,off] at *
  omega

theorem Panel.total_six (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) : (fs.map (P.sixFace Q j φ)).sum = 12 := by
  let w := fun e : Edge V => P.sixEdge Q j φ e.1 e.2
  have eq (xs : List (Face V)) :
      (xs.map (P.sixFace Q j φ)).sum = ((xs.flatMap sides).map w).sum := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      simp [sides,sixFace,w,Int.add_assoc]
  obtain ⟨_,inside,order⟩ := surf
  have outer : ((border x).map w).sum = 12 :=
    P.star_rim Q j φ bad
  rw [eq,Ten.perm_sum (order.map w),List.map_append,List.sum_append,List.map_append,
    List.sum_append,Ten.sum_opposite w (P.edge_reversed Q j φ),outer]
  omega

theorem Panel.sum_star (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (surf : Surface (cut G v).edge x fs)
    (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ) :
    ((P.star j fs).map (P.sixFace Q j ι)).sum = 12 := by
  rw [← P.total_six Q j ι bad surf]
  have k (L : List (Face V)) (sub : L ⊆ fs) : ((P.star j L).map (P.sixFace Q j ι)).sum =
      (L.map (P.sixFace Q j ι)).sum := by
    induction L with
    | nil => rfl
    | cons t L ih =>
      have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      unfold star at rest ⊢
      by_cases y : P.touches j t
      · simp [y,rest]
      obtain ⟨a,b,d⟩ := t
      obtain ⟨ab,bd,da⟩ := surf.1 (a,b,d) (sub List.mem_cons_self)
      have e := P.six_outside Q bad go cutting ab bd da y
      simp [y,e,rest]
  exact k _ (fun _ m => m)

end Xinghan.Joint
