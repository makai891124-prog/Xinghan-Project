import ThirteenFanParity

/-! 接触面计重总数为偶数，无需先假设它们形成简单圈。 -/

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

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}


theorem Panel.parity_face (P : Panel G v x l f c)
    (out : P.outBC j) (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) :
    (P.parityEdge j a b + P.parityEdge j b d + P.parityEdge j d a -
      unitOf (P.touches j (a,b,d))) % 2 = 0 := by
  by_cases hit : P.touches j (a,b,d)
  · rw [unitOf,ite_eq_left hit]
    rcases hit with h|h|h
    · have v := P.parity_corner out ab bd da h
      omega
    · have v := P.parity_corner out bd da ab h
      omega
    have v := P.parity_corner out da ab bd h
    omega
  have u := hit
  simp only [touches,not_or] at u
  simp [unitOf,hit,parityEdge,u.1,u.2.1,u.2.2]

theorem Panel.star_even (P : Panel G v x l f c)
    (out : P.outBC j) (surf : Surface (cut G v).edge x fs) :
    (P.star j fs).length % 2 = 0 := by
  let W := fun e : Edge V => P.parityEdge j e.1 e.2
  have off (o : Seat) : ¬ P.onBit j (x o) := by
    unfold onBit
    rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨o,rfl⟩)]
    simp
  have bd : ((border x).map W).sum = 0 := by simp [border,W,parityEdge,off]
  have total : ((fs.flatMap sides).map W).sum = 0 := by
    obtain ⟨ins,ord⟩ := surf.2
    have rev (a b : V) : W (a,b) = -W (b,a) := P.parity_reverse j _ _
    rw [Ten.perm_sum (ord.map _),List.map_append,List.sum_append,List.map_append,
      List.sum_append,Ten.sum_opposite _ rev,bd]
    omega
  have add (xs : List (Face V)) (sub : xs ⊆ fs) :
      (((xs.flatMap sides).map W).sum - ((P.star j xs).length : Int)) % 2 = 0 := by
    induction xs with
    | nil => simp [star]
    | cons e xs ih =>
      have h := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      obtain ⟨a,b,d⟩ := e
      obtain ⟨ab,bd,da⟩ := surf.1 (a,b,d) (sub List.mem_cons_self)
      have k := P.parity_face out ab bd da
      simp only [star,W,List.flatMap_cons,List.map_append,List.sum_append,sides,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at h ⊢
      by_cases m : P.touches j (a,b,d) <;> simp [m,unitOf] at k ⊢ <;> omega
  have r := add fs (fun _ m => m)
  rw [total] at r
  omega

end Xinghan.Joint
