import ThirteenCollapseInterlace

/-! 两片外部区域只要能在圆周之外相连，就可以把联络路截到第一次接触另一片的位置。 -/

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

variable {S₁ S₂ S₃ S₄ : V → Prop}

theorem before_hit (h : Walk G.edge U x y) (g : ¬ T x) :
    Walk G.edge (fun i => U i ∧ ¬T i) x y ∨
    adjoining G (Walk G.edge (fun i => U i ∧ ¬T i) x) T := by
  induction h with
  | start p => exact .inl (.start ⟨p,g⟩)
  | @step i j _ e m ih =>
    rcases ih with a|a
    · by_cases z : T j
      · exact .inr ⟨i,j,a,z,undirect e⟩
      exact .inl (.step a e ⟨m,z⟩)
    exact .inr a

theorem extend_to (h : Walk G.edge U x y) (p : rooted G S x) (q : T y)
    (k : ∀ i, S i → U i) (d : disjoint S T) :
    ∃ F, rooted G F x ∧ (∀ i, S i → F i) ∧ (∀ i, F i → U i) ∧
      disjoint F T ∧ adjoining G F T := by
  let F := Walk G.edge (fun i => U i ∧ ¬T i) x
  have g := d x p.1
  have e := (before_hit h g).resolve_left fun t => t.ends.2 q
  refine ⟨F,⟨.start ⟨k _ p.1,g⟩,fun _ r => Fixed.stay_inside r (fun _ m => m)⟩,
    ?_,fun _ l => l.ends.1,fun _ l => l.ends.2,e⟩
  exact fun i m => Fixed.stay_inside (p.2 i m) fun _ t => ⟨k _ t.ends,d _ t.ends⟩

theorem clear_from (k : ∀ i, S i → ¬U i)
    (a : ∀ i, S₁ i → U i) (b : ∀ i, S₂ i → U i)
    (c : ∀ i, S₃ i → U i) (d : ∀ i, S₄ i → U i) : clearOf S S₁ S₂ S₃ S₄ :=
  ⟨fun i h g => k i h (a i g),fun i h g => k i h (b i g),
   fun i h g => k i h (c i g),fun i h g => k i h (d i g)⟩

end Xinghan.Joint.Collapse
