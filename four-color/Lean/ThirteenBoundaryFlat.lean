import ThirteenBoundaryBorder

/-! 外部二分产生的边权。在同一侧沿任一实边走动，整行权值不变。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def twinRow (W : V → V → Int) (a b : V) := ∀ d, W a d = W b d

theorem twinRow.symm (f : twinRow W a b) : twinRow W b a :=
  fun _ => (f _).symm

theorem twinRow.trans (f : twinRow W a b) (g : twinRow W b c) : twinRow W a c :=
  fun _ => (f _).trans (g _)

theorem twinRow.null (f : twinRow W a b) (k : skew W) : W a b = 0 := by
  rw [f b]
  have := k b b
  omega

theorem twinRow.turn (f : twinRow W a b) (k : skew W) (c : V) : W c a = W c b := by
  rw [k c a,k c b,f c]

theorem twinRow.bend (f : twinRow W a b) (k : skew W) (c : V) :
    W a b + W b c + W c a = 0 := by
  rw [f.null k,k c a,f c]
  omega

theorem binary_flat (k : skew W) (col : V → Bool)
    (f : ∀ a b, G.edge a b → ¬J a → ¬J b → col a = col b → twinRow W a b) :
    flatOff G J W := by
  intro a b c p q r x y z
  by_cases u : col a = col b
  · exact (f _ _ p x y u).bend k c
  by_cases v : col b = col c
  · have := (f _ _ q y z v).bend k a
    omega
  have t : col c = col a := by
    have m : ∀ a b c : Bool, a ≠ b → b ≠ c → c = a := by
      intro i j l
      cases i <;> cases j <;> cases l <;> simp
    exact m _ _ _ u v
  have := (f _ _ r z x t).bend k b
  omega

open Xinghan.Shadow.Seat

theorem rim_three (k : skew W) (pr : twinRow W (Y p) (Y r))
    (rs : twinRow W (Y r) (Y .s)) : total (border Y) W = 0 := by
  have g := (pr.trans rs).bend k (Y t)
  have m := pr.bend k (Y q)
  simp only [border,total_cons,rs.null k,show total ([] : List (V × V)) W = 0 from rfl]
  have := k (Y r) (Y q)
  have := k (Y q) (Y p)
  rw [pr.null k] at m
  rw [(pr.trans rs).null k] at g
  omega

theorem rim_split (k : skew W) (pq : twinRow W (Y p) (Y q))
    (qr : twinRow W (Y q) (Y r)) (st : twinRow W (Y .s) (Y t)) :
    total (border Y) W = 0 := by
  simp only [border,total_cons,pq.null k,qr.null k,st.null k,
    show total ([] : List (V × V)) W = 0 from rfl]
  rw [k (Y t) (Y p),←(pq.trans qr) (Y .s),st.turn k]
  omega

end Xinghan.Joint.Shore
