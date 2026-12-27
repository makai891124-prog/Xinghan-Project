import ThirteenPeripheryReach

/-! 沿外邻点的路行至接触点，再沿同样的路返回。用两份相反读数保留每个实边的净次数。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

def inside (D : List (Edge V)) (S : V → Prop) :=
  ∀ a b, (a,b) ∈ D → S a ∧ S b

theorem inside.join (p : inside A S) (q : inside B S) : inside (A ++ B) S := by
  intro x y m
  exact (List.mem_append.mp m).elim (p x y) (q x y)

theorem inside.avoid (p : inside A T) (q : ∀ i, T i → ¬S i) : avoids A S := by
  intro i m
  obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp m
  exact q a (p a b h).1

theorem turn_back (h : Travel G.edge a b D) (k : inside D T) :
    ∃ E, Travel G.edge b a E ∧ inside E T ∧ ∀ i j, flow E i j = -flow D i j := by
  induction h with
  | here => exact ⟨[],.here _,fun _ _ m => (List.not_mem_nil m).elim,by simp [net_nil]⟩
  | @next x y z D e h ih =>
    obtain ⟨p,q⟩ := k _ _ List.mem_cons_self
    obtain ⟨E,m,t,l⟩ := ih fun _ _ g => k _ _ (List.mem_cons_of_mem _ g)
    refine ⟨_,m.join (.next (G.symm e) (.here _)),t.join ?_,?_⟩
    · intro a b g
      have r := List.mem_singleton.mp g
      have u : a = y := congrArg Prod.fst r
      have w : b = x := congrArg Prod.snd r
      exact ⟨u.symm ▸ q,w.symm ▸ p⟩
    intro i j
    change flow (E ++ [(y,x)]) i j = -flow ([(x,y)] ++ D) i j
    rw [net_add,net_add,l]
    have := net_pair x y i j
    omega

theorem from_walk (h : Walk G.edge T a b) :
    ∃ D, Travel G.edge a b D ∧ inside D T := by
  induction h with
  | start => exact ⟨[],.here _,fun _ _ m => (List.not_mem_nil m).elim⟩
  | @step i j r e k ih =>
    obtain ⟨D,d,t⟩ := ih
    refine ⟨_,d.join (.next (undirect e) (.here _)),t.join ?_⟩
    intro a b m
    simp only [List.mem_singleton,Prod.mk.injEq] at m
    exact ⟨m.1.symm ▸ r.ends,m.2.symm ▸ k⟩

end Xinghan.Joint.Periphery
