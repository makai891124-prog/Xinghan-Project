import ThirteenInnerFace

/-! 等式覆盖每次面出现。内表按反向记，与外表在任一初始极性上各带一个净单位。 -/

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

variable (run : AdRun P Q j p₀ q₀)


include run

theorem AdRun.carry_face (δ : Int) (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : CyclicFace fs a b d) :
    P.carry Q δ j k a b + P.carry Q δ j k b d + P.carry Q δ j k d a =
      ((rotateThree (a,b,d)).map (P.surplus Q δ j k)).sum := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf h
  simp only [rotateThree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  by_cases l : P.onBit k a
  · by_cases r : P.onBit k b
    · have := run.two_carry δ wall surf h l r
      omega
    by_cases t : P.onBit k d
    · have := run.two_carry δ wall surf (cyclic_next (cyclic_next h)) t l
      omega
    have := Panel.one_carry P Q δ wall ab bd da l r t
    omega
  by_cases r : P.onBit k b
  · by_cases t : P.onBit k d
    · have := run.two_carry δ wall surf (cyclic_next h) r t
      omega
    have := Panel.one_carry P Q δ wall bd da ab r t l
    omega
  by_cases t : P.onBit k d
  · have := Panel.one_carry P Q δ wall da ab bd t l r
    omega
  simp [Panel.carry,Panel.surplus,Panel.flagWeight,Panel.insideCharge,Panel.track,l,r,t]

theorem AdRun.carry_total (δ : Int) (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ((fs.flatMap rotateThree).map (P.surplus Q δ j k)).sum = 0 := by
  let w := fun e : Edge V => P.carry Q δ j k e.1 e.2
  have eq (xs : List (Face V)) (sub : xs ⊆ fs) :
      ((xs.flatMap rotateThree).map (P.surplus Q δ j k)).sum = ((xs.flatMap sides).map w).sum := by
    induction xs with
    | nil => rfl
    | cons z rest ih =>
      obtain ⟨a,b,d⟩ := z
      have t : CyclicFace fs a b d := .inl (sub List.mem_cons_self)
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,
         List.sum_append,List.sum_append,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
         ←run.carry_face δ wall surf t]
      simp [sides,w,Int.add_assoc]
  have outer : ((border x).map w).sum = 0 := by
    simp [border,w,Panel.carry,P.rim_tag_off]
  obtain ⟨_,inside,order⟩ := surf
  rw [eq fs (fun _ m => m),Ten.perm_sum (order.map w),List.map_append,List.sum_append,
    List.map_append,List.sum_append,Ten.sum_opposite w (Panel.carry_skew P Q δ j k),outer]
  omega

theorem AdRun.inside_total (δ : Int) (ht : δ = 0 ∨ δ = 1) (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ((fs.flatMap rotateThree).map (P.insideCharge Q δ j k)).sum = 1 := by
  have h (us : List (Face V)) : (us.map (P.surplus Q δ j k)).sum =
      (us.map (P.flagWeight j k (P.sideStep Q δ))).sum - (us.map (P.insideCharge Q δ j k)).sum := by
    induction us with
    | nil => simp
    | cons z us ih =>
      simp only [List.map_cons,List.sum_cons,ih,Panel.surplus]
      omega
  have v := run.carry_total δ wall surf
  rw [h,←P.word_eq,run.half_word wall surf δ ht] at v
  omega

end Xinghan.Joint
