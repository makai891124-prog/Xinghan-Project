import ThirteenCollapseLink

/-! 四段圆周、两片交替接入又彼此相连的区域，收缩后直接形成三对三完全二部图。 -/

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

theorem interlace (sup : Supports G s) (pl : Planar G)
    (p : rooted G S₁ a) (q : rooted G S₂ b) (r : rooted G S₃ c) (l : rooted G S₄ d)
    (m : rooted G S x) (n : rooted G T y) (f : fourParts S₁ S₂ S₃ S₄)
    (g : clearOf S S₁ S₂ S₃ S₄) (k : clearOf T S₁ S₂ S₃ S₄) (h : disjoint S T)
    (ab : adjoining G S₁ S₂) (bc : adjoining G S₂ S₃)
    (cd : adjoining G S₃ S₄) (da : adjoining G S₄ S₁)
    (xa : adjoining G S S₁) (xc : adjoining G S S₃)
    (yb : adjoining G T S₂) (yd : adjoining G T S₄) (xy : adjoining G S T) : False := by
  let L := [(x,S),(y,T),(a,S₁),(b,S₂),(c,S₃),(d,S₄)]
  have parts : ∀ t ∈ L, rooted G t.2 t.1 := by
    intro t u
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨a₁,a₂,a₃,b₁,b₂,c₁⟩ := f
  obtain ⟨g₁,g₂,g₃,g₄⟩ := g
  obtain ⟨k₁,k₂,k₃,k₄⟩ := k
  have sep : L.Pairwise apart := by
    simp only [L,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,List.Pairwise.nil,and_true,apart]
    grind only
  obtain ⟨H,π,h₀,u,w⟩ := pack sup parts sep
  have e := fun {i j A B} => w.link (a := i) (b := j) (S := A) (T := B) u
  have i := a₂.ne p r
  have j := b₂.ne q l
  have y₁ := (k₁.ne n p).symm
  have y₃ := (k₃.ne n r).symm
  have x₂ := (g₂.ne m q).symm
  have x₄ := (g₄.ne m l).symm
  apply (pl H h₀).2
  refine ⟨[a,c,y],[b,d,x],rfl,rfl,by simp [i,y₁,y₃],by simp [j,x₂,x₄],?_⟩
  intro i j u₀ v₀
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u₀ v₀
  rcases u₀ with rfl|rfl|rfl <;> rcases v₀ with rfl|rfl|rfl
  · exact e (by simp [L]) (by simp [L]) (a₁.ne p q) ab
  · exact e (by simp [L]) (by simp [L]) (a₃.ne p l) da.symm
  · exact e (by simp [L]) (by simp [L]) ((g₁.ne m p).symm) xa.symm
  · exact e (by simp [L]) (by simp [L]) ((b₁.ne q r).symm) bc.symm
  · exact e (by simp [L]) (by simp [L]) (c₁.ne r l) cd
  · exact e (by simp [L]) (by simp [L]) ((g₃.ne m r).symm) xc.symm
  · exact e (by simp [L]) (by simp [L]) (k₂.ne n q) yb
  · exact e (by simp [L]) (by simp [L]) (k₄.ne n l) yd
  · exact e (by simp [L]) (by simp [L]) ((h.ne m n).symm) xy.symm

end Xinghan.Joint.Collapse
