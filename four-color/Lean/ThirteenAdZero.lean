import ThirteenAdBalance

/-! 点势的抵消在原面表上完成，不要求边的出现互不重复。 -/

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

theorem Panel.track_face (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (wall : P.wallBC j k) (φ₀ : V → Int)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    P.weighFrom j k φ₀ a b + P.weighFrom j k φ₀ b d + P.weighFrom j k φ₀ d a =
      ((rotateThree (a,b,d)).map (P.flagWeight j k (fun i h => φ₀ h - φ₀ i))).sum := by
  simp only [rotateThree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  by_cases r : mask c a = mask c b
  · have := P.track_base rel wall φ₀ ab r d
    omega
  by_cases t : mask c b = mask c d
  · have := P.track_base rel wall φ₀ bd t a
    omega
  have l : mask c d = mask c a := by
    cases i : mask c a <;> cases h : mask c b <;> cases l : mask c d <;> grind only
  have := P.track_base rel wall φ₀ da l b
  omega

theorem Panel.word_balanced (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) (φ₀ : V → Int) :
    lineSum (fun a b => φ₀ b - φ₀ a) (P.word j k fs) = 0 := by
  let w := fun e : Edge V => P.weighFrom j k φ₀ e.1 e.2
  have eq (xs : List (Face V)) (sub : xs ⊆ fs) :
      ((xs.flatMap rotateThree).map (P.flagWeight j k (fun a b => φ₀ b - φ₀ a))).sum =
      ((xs.flatMap sides).map w).sum := by
    induction xs with
    | nil => rfl
    | cons z rest ih =>
      obtain ⟨a,b,d⟩ := z
      obtain ⟨m,n,o⟩ := surf.1 _ (sub List.mem_cons_self)
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,
         List.sum_append,List.sum_append,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
         ←P.track_face rel wall φ₀ m n o]
      simp [sides,w,Int.add_assoc]
  have outer : ((border x).map w).sum = 0 := by
    simp [border,w,weighFrom,P.rim_tag_off]
  obtain ⟨_,inside,order⟩ := surf
  rw [P.word_eq,eq fs (fun _ m => m),Ten.perm_sum (order.map w),List.map_append,List.sum_append,
    List.map_append,List.sum_append,Ten.sum_opposite w (P.weighFrom_skew j k φ₀),outer]
  omega

theorem Panel.word_mem (P : Panel G v x l f c) :
    (a,b) ∈ P.word j k fs ↔
    P.onBit k a ∧ P.onBit k b ∧ ∃ d, P.focus j d ∧ CyclicFace fs a b d := by
  constructor
  · intro h
    obtain ⟨⟨u,w,d⟩,m,z⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ : u = a ∧ w = b := Prod.mk.inj z
    obtain ⟨x,y⟩ := List.mem_filter.mp m
    exact ⟨(of_decide_eq_true y).1,(of_decide_eq_true y).2.1,
      d,(of_decide_eq_true y).2.2,rotate_mem.mp x⟩
  rintro ⟨u,v,d,l,h⟩
  exact List.mem_map.mpr ⟨(a,b,d),List.mem_filter.mpr
    ⟨rotate_mem.mpr h,decide_eq_true ⟨u,v,l⟩⟩,rfl⟩

end Xinghan.Joint
