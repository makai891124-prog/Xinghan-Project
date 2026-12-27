import ThirteenPeripheryMax

/-! 三连通在这里只用来绕开任选的两个点。若连通区外还有不紧邻它的点，就从这个点向外边界找三条可合流的路。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

def resilient (G : Graph V) (s : List V) :=
  ∀ a b z x, z ∈ s → x ∈ s → z ≠ a → z ≠ b → x ≠ a → x ≠ b →
    Walk G.edge (fun i => i ≠ a ∧ i ≠ b) z x

def deep (G : Graph V) (S : V → Prop) (z : V) := ¬S z ∧ ¬beside G S z

def contact (G : Graph V) (S : V → Prop) (z i : V) :=
  beside G S i ∧ ∃ u, Walk G.edge (deep G S) z u ∧ G.edge u i

theorem first_out (h : deep G S z) (l : Walk G.edge T z x) :
    Walk G.edge (deep G S) z x ∨ ∃ i, T i ∧ contact G S z i := by
  induction l with
  | start => exact .inl (.start h)
  | @step i j p e k ih =>
    rcases ih with m|m
    · have d := undirect e
      by_cases b : beside G S j
      · exact .inr ⟨_,k,b,_,m,d⟩
      have n : ¬S j := fun g => m.ends.2 ⟨m.ends.1,j,g,G.symm d⟩
      exact .inl (.step m e ⟨n,b⟩)
    exact .inr m

theorem get_contact (r : resilient G s) (h : region G s x S) (m : z ∈ s) (k : deep G S z)
    (za : z ≠ a) (zb : z ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    ∃ i, (i ≠ a ∧ i ≠ b) ∧ contact G S z i := by
  have p := r a b z x m (h.inside _ h.root) za zb xa xb
  exact (first_out k p).resolve_left fun d => d.ends.1 h.root

end Xinghan.Joint.Periphery
