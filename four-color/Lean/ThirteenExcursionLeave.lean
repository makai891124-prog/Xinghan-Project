import ThirteenCollapseJoin

/-! 只要一条路从一类标记走到另一类标记，又不能直接跨边，就必有一段在标记集合之外同时接触两类。 -/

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

def landed (G : Graph V) (K S T : V → Prop) (i : V) :=
  (S i ∧ T i) ∨ (¬ S i ∧ ∃ a, K a ∧ S a ∧ T a ∧ arm G (fun j => K j ∧ ¬S j) a i)

def excursion (G : Graph V) (K S T : V → Prop) :=
  ∃ a b z, K a ∧ S a ∧ T a ∧ K b ∧ S b ∧ ¬T b ∧
    arm G (fun j => K j ∧ ¬S j) a z ∧ arm G (fun j => K j ∧ ¬S j) b z

def blocked (G : Graph V) (K S T : V → Prop) :=
  ∀ a b, K a → S a → T a → K b → S b → ¬T b → ¬G.edge a b

theorem advance (n : blocked G K S T) (p : landed G K S T i)
    (u : K i) (e : G.edge i j) (v : K j) :
    landed G K S T j ∨ excursion G K S T := by
  by_cases f : S j
  · by_cases b : T j
    · exact .inl (.inl ⟨f,b⟩)
    rcases p with q|⟨k,a,c,d,t,w⟩
    · exact (n i j u q.1 q.2 v f b e).elim
    exact .inr ⟨a,j,i,c,d,t,v,f,b,w,i,G.symm e,.start ⟨u,k⟩⟩
  left
  right
  refine ⟨f,?_⟩
  rcases p with g|⟨l,a,b,c,d,x,m₀,k⟩
  · exact ⟨i,u,g.1,g.2,j,e,.start ⟨v,f⟩⟩
  exact ⟨a,b,c,d,x,m₀,reverse_walk ((reverse_walk k).step (.inl e) ⟨v,f⟩)⟩

theorem goes_outside (n : blocked G K S T) (p : Walk G.edge K i j)
    (h : S i) (k : T i) (g : S j) (f : ¬ T j) : excursion G K S T := by
  suffices landed G K S T j ∨ excursion G K S T from
    this.resolve_left fun r => r.elim (fun t => f t.2) (fun t => t.1 g)
  clear f g
  induction p with
  | start => exact .inl (.inl ⟨h,k⟩)
  | step p e l ih =>
    rcases ih with u|u
    · exact advance n u p.ends (undirect e) l
    exact .inr u

end Xinghan.Joint.Excursion
