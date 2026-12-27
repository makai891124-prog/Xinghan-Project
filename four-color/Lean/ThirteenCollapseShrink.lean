import ThirteenFillRimResult

/-! 逐边收缩一块真实连通区域。操作只沿图上的边进行，区域外的每一条实边都保留。 -/

namespace Xinghan.Joint.Collapse

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery

def rooted (G : Graph V) (S : V → Prop) (x : V) :=
  S x ∧ ∀ i, S i → Walk G.edge S x i

theorem leave (w : Walk G.edge S x y) (m : T x) :
    T y ∨ ∃ i j, T i ∧ ¬T j ∧ S j ∧ G.edge i j := by
  induction w with
  | start => exact .inl m
  | @step i j _ e k ih =>
    rcases ih with h|h
    · by_cases p : T j
      · exact .inl p
      exact .inr ⟨i,j,h,p,k,undirect e⟩
    exact .inr h

theorem finish (u : Supports G s) (r : rooted G S x)
    {H : Graph V} {T : V → Prop} (p : Folded G H T x) (sup : Supports H s)
    (sub : ∀ i, T i → S i) : ∃ L, Folded G L S x ∧ Supports L s := by
  by_cases k : ∀ i, S i → T i
  · have e : S = T := funext fun _ => propext ⟨k _,sub _⟩
    exact ⟨_,e.symm ▸ p,sup⟩
  simp only [not_forall] at k
  obtain ⟨y,m,n⟩ := k
  obtain ⟨i,j,l,g,b,e⟩ := (leave (r.2 y m) p.root).resolve_left n
  have h := p.more (p.front i j l g e) g
  have t := less_room (u.2 _ _ e).2 g
  exact finish u r h (image_support sup (sup.2 _ _ (p.front i j l g e)).1) (fun a z => z.elim (sub _) (fun q => q.symm ▸ b))
termination_by room s T

theorem shrink (u : Supports G s) (r : rooted G S x) : ∃ L, Folded G L S x ∧ Supports L s :=
  finish u r (Folded.first G x) u (by rintro i rfl; exact r.1)

end Xinghan.Joint.Collapse
