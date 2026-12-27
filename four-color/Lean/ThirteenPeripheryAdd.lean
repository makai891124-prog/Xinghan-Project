import ThirteenCompareResult

/-! 只要求空链合格、整数净量能沿实边相加。一次证明同时用于三角面分解和闭走积分。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

structure additive (P : List (Edge V) → Prop) : Prop where
  zero : P []
  sum : ∀ {A B C}, P A → P B → (∀ x y, flow C x y = flow A x y + flow B x y) → P C

theorem net_add (E D : List (Edge V)) (x y : V) :
    flow (E ++ D) x y = flow E x y + flow D x y := total_append _ _ _

theorem net_nil (x y : V) : flow [] x y = 0 := rfl

theorem net_pair (a b x y : V) : flow [(a,b)] x y + flow [(b,a)] x y = 0 := by
  rw [flow,flow,total_cons,total_cons,unit_skew x y a b]
  simp [total]
  omega

theorem additive.move (p : additive P) (h : P A)
    (k : ∀ x y, flow B x y = flow A x y) : P B :=
  p.sum h p.zero fun x y => by rw [net_nil,Int.add_zero,k]

theorem additive.append (p : additive P) (h : P A) (k : P B) : P (A ++ B) :=
  p.sum h k (net_add A B)

theorem additive.turn (p : additive P) (h : P (A ++ B)) : P (B ++ A) :=
  p.move h fun _ _ => by rw [net_add,net_add,Int.add_comm]

theorem additive.pair (p : additive P) (a b : V) : P [(a,b),(b,a)] := by
  apply p.move p.zero
  intro x y
  exact (net_add [(a,b)] [(b,a)] _ _).trans (net_pair _ _ _ _)

end Xinghan.Joint.Periphery
