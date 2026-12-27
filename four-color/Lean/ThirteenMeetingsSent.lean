import ThirteenMeetingsRow

/-! 余段同时收缩时，外部绕路仍避开第三个余段的像。 -/

namespace Xinghan.Joint.Meetings

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}


variable {π : V → V}

theorem sent_edge (p : carries G H π) (e : G.edge i j)
    (m : π i = a) (n : π j = b) (d : a ≠ b) : H.edge a b := by
  subst a b
  exact p _ _ e d

theorem sent_port (p : carries G H π) (e : port G S x)
    (m : π x = x) (n : ∀ i, S i → π i = a) (d : a ≠ x) : H.edge x a := by
  obtain ⟨i,k,b⟩ := e
  exact H.symm (sent_edge p b (n _ k) m d)

theorem sent_avoid (p : carries G H π) (h : peripheral G s D) (e : meeting D x y)
    (l : ∀ i, i ≠ x → i ≠ y → π i ≠ x ∧ π i ≠ y)
    (r : ∀ i, π i = c → restOf D x y i)
    (m : π a = a) (n : π b = b) (u : a ∈ s) (v : b ∈ s)
    (k : a ∉ nodes D) (t : b ∉ nodes D) :
    Walk H.edge (Crossing.avoid3 x y c) a b := by
  obtain ⟨lx,ly,_⟩ := share_edge h.tocircuit e
  have g := p.walk (T := Crossing.avoid3 x y c) (h.connected _ _ u v k t) (by
    intro i no
    obtain ⟨i₁,i₂⟩ := l i (fun f => no (f.symm ▸ lx)) (fun f => no (f.symm ▸ ly))
    exact ⟨i₁,i₂,fun f => no (r _ f).1⟩)
  rwa [m,n] at g

end Xinghan.Joint.Meetings
