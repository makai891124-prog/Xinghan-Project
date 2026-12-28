import FourteenOrdersDivide

/-! 若三角形平方和中五的次数为奇数，三点必须共享同一五次幂因子，除尽后仍满足模五方程。 -/

namespace Xinghan.Joint.Orders

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
variable {α β γ δ ι κ : Int} {u₁ u₂ u₃ : V → Int}
open Xinghan.Joint.Moments (score equal_score gapValue extend)
open Xinghan.Joint.FiveScalar (dark swap roll collision unpack)
variable {n q r : Nat}

theorem scaling (α β γ ι : Int) :
    score (ι*α) (ι*β) (ι*γ) = ι*ι * score α β γ := by
  unfold score gapValue
  grind only

def aligned (α β γ : Int) :=
  ∃ (r : Nat) (a b c : Int), reduced α r a ∧ reduced β r b ∧ reduced γ r c ∧
    5 ∣ score a b c

theorem up (h : aligned α β γ) : aligned (5*α) (5*β) (5*γ) := by
  obtain ⟨r,a,b,c,i,j,k,u⟩ := h
  exact ⟨_,_,_,_,step i,step j,step k,u⟩

theorem divisible (n : Nat) (δ : Int) : (5 : Int) ∣ 25^n * (5*δ) :=
  ⟨25^n*δ,by grind only⟩

theorem align (u : odd (score α β γ)) : aligned α β γ := by
  obtain ⟨n,δ,h,k⟩ := u
  induction n generalizing α β γ
  all_goals
    have i : 5 ∣ score α β γ := by rw [h]; exact divisible _ _
    by_cases e : 5 ∣ α
    · obtain ⟨j,r⟩ := dark i e
      obtain ⟨a,rfl⟩ := e
      obtain ⟨b,rfl⟩ := j
      obtain ⟨c,rfl⟩ := r
      rw [scaling] at h
      first
      | (rw [Int.pow_zero,Int.one_mul] at h; omega)
      | (rw [Int.pow_succ] at h; apply up; rename_i n ih; apply ih; rw [Int.mul_assoc] at h; grind only)
    have j : ¬5 ∣ β := fun b => e (dark (by rwa [swap β α γ]) b).1
    have r : ¬5 ∣ γ := fun c => e (dark (by rwa [roll γ α β]) c).1
    exact ⟨0,α,β,γ,⟨by simp,e⟩,⟨by simp,j⟩,⟨by simp,r⟩,i⟩

theorem common (u : odd (score α β γ)) :
    reading α = reading β ∧ reading β = reading γ ∧
    ¬5 ∣ unit α ∧ ¬5 ∣ unit β ∧ ¬5 ∣ unit γ ∧ 5 ∣ score (unit α) (unit β) (unit γ) := by
  obtain ⟨r,a,b,c,i,j,k,h⟩ := align u
  rw [(known i).1,(known j).1,(known k).1,(known i).2,(known j).2,(known k).2]
  exact ⟨rfl,rfl,i.2,j.2,k.2,h⟩

end Xinghan.Joint.Orders
