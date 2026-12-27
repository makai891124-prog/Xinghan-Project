import ThirteenExcursionLeave

/-! 一段外部路径连成一片真实分支。只保留一组实边接触关系，允许沿路回头。 -/

namespace Xinghan.Joint.Excursion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse
open Xinghan.Joint.Crossing (arm)

variable {K M R : V → Prop} {m n : V}

def port (G : Graph V) (S : V → Prop) (a : V) := ∃ i, S i ∧ G.edge i a

structure bridge (G : Graph V) (S : V → Prop) (x a b : V) : Prop where
  root : rooted G S x
  left : port G S a
  right : port G S b

theorem port.to_part (p : port G S a) (k : T a) : adjoining G S T := by
  obtain ⟨i,l,e⟩ := p
  exact ⟨i,_,l,k,e⟩

theorem port.in_support (p : port G S a) (s₀ : Supports G s) (h : rooted G S x) : x ∈ s := by
  obtain ⟨i,l,e⟩ := p
  have k := h.2 i l
  suffices ∀ y, Walk G.edge S x y → y ∈ s → x ∈ s from this i k (s₀.2 _ _ e).1
  intro y w m
  induction w with
  | start => exact m
  | step _ r _ ih => exact ih (s₀.2 _ _ (undirect r)).1

theorem bridge_of_arms (p : arm G S a x) (q : arm G S b x) :
    bridge G (Walk G.edge S x) x a b := by
  obtain ⟨i,e,k⟩ := p
  obtain ⟨j,f,l⟩ := q
  exact ⟨⟨.start k.begins,fun _ u => Fixed.stay_inside u (fun _ t => t)⟩,
    ⟨_,k,G.symm e⟩,⟨_,l,G.symm f⟩⟩

theorem excursion.take (p : excursion G K S T) :
    ∃ a b x R, K a ∧ S a ∧ T a ∧ K b ∧ S b ∧ ¬T b ∧
      bridge G R x a b ∧ (∀ i, R i → K i ∧ ¬S i) := by
  obtain ⟨a,b,x,u,v,w,y,z,g,h,k⟩ := p
  exact ⟨_,_,_,_,u,v,w,y,z,g,bridge_of_arms h k,fun _ m => m.ends⟩

end Xinghan.Joint.Excursion
