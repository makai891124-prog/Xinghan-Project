import ThirteenPeripheryOrder

/-! 把三段各自闭合，逐条核对整数净次数。即使三路反复合流，合计也只剩下原来的那条简单圈。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

theorem three_sum (t : lastRegion G s x P S) (p : additive P)
    (h : shortest G P S a D) (k : parts G D a b c)
    (m : a ≠ b) (n : b ≠ c) (r : a ≠ c)
    (f : contact G S z a) (g : contact G S z b) (l : contact G S z c) : False := by
  obtain ⟨E,F,L,rfl,u,v,w⟩ := k
  obtain ⟨ec,fa,lb⟩ := separate (h.simple p) u v w m n r
  obtain ⟨A,A',y⟩ := f.choose
  obtain ⟨B,B',q⟩ := g.choose
  obtain ⟨C,C',d⟩ := l.choose
  obtain ⟨e₁,o⟩ := avoids_add.mp h.off
  obtain ⟨e₂,e₃⟩ := avoids_add.mp e₁
  have i := y.arc t q u e₂ l.1 r n ec
  have j := q.arc t d v e₃ f.1 m.symm r.symm fa
  have b := d.arc t y w o g.1 n.symm m lb
  apply h.bad
  apply p.sum (p.append i j) b
  intro x y₁
  simp only [net_add,y.eq,q.eq,d.eq]
  omega

theorem lastRegion.shallow (t : lastRegion G s x P S)
    (u : Supports G s) (r : resilient G s) (p : additive P)
    (m : z ∈ s) : ¬ deep G S z := by
  intro k
  obtain ⟨i,D,h⟩ := t.first
  obtain ⟨a,b,c,y,z₁,d,f,g,l⟩ := three_contacts u r t.toregion (h.circuit p) h.off m k
  obtain ⟨A,B,rfl,j⟩ := h.turn p (t.must h f.1)
  rcases order_three j.route (t.must j g.1) (t.must j l.1) with o|o
  · exact three_sum t p j o y z₁ d f g l
  exact three_sum t p j o d z₁.symm y f l g

end Xinghan.Joint.Periphery
