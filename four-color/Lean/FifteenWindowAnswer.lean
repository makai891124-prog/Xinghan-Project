import FifteenWindowRun

/-!
在所有段内观测上，合格轮表保证解释至少出现一次。任意历史之后的最后一轮仍可能发生不可见的换卷。若已知末段完整包含能够还原的轮表，就能确认最后一段。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def Protects (d n : Nat) (X : Crowd) (L : Schedule) :=
  ∀ V : List Segment,V.length≤n+1 → history V=L → Looks d X V → Occurs d X V

theorem answer (h : d≠1) (n : Nat) :
    (∀ X,Protects d n X (if d=0 ∨ d%2=1 then ordinary n else paired n)) ∧
    (∀ L,Protects d n deep L →
      if d=0 ∨ d%2=1 then span 7 n≤L.length else span 8 n≤L.length) := by
  split
  next v =>
    have a : Reads d eight ∧ Width d deep 7 := by
      rcases v with rfl|x
      · exact ⟨exact_eight.2.1,room deep_room⟩
      exact ⟨odd_case x,mod_many (by omega) _⟩
    exact ⟨fun X => observed.mp ((ordinary_hits a.1 n).2.1 X),fun _ t =>
      lower a.2 (observed.mpr t)⟩
  next v =>
    have u : 0<d := by omega
    have k : d%2=0 := by omega
    exact ⟨fun X => observed.mp ((paired_hits d n).2.1 X),fun _ t =>
      lower (mod_two u k _) (observed.mpr t)⟩

theorem came_but_left (P : Schedule) (l : Route) (u : P≠[]) (h : d≠1) :
    ∃ Y,Looks d (alone 30) [(P,alone 30),([l],Y)] ∧
      Occurs d (alone 30) [(P,alone 30),([l],Y)] ∧ Differs d (alone 30) Y := by
  obtain ⟨j,_,v,w⟩ := always_two l h
  refine ⟨_,?_,⟨(P,alone 30),List.mem_cons_self,u,fun _ _ => rfl⟩,w⟩
  intro t g _
  rcases List.mem_cons.mp g with rfl|r
  · exact ⟨rfl,fun _ _ _ => rfl⟩
  rw [List.mem_singleton.mp r]
  exact v

theorem rested (h : Reads d S) (a : Looks d X [(P,Z),(S,Y)]) (v : S≠[]) :
    ∀ i<31,X i%d=Y i%d :=
  h X Y (a (S,Y) (by simp) v)

end Xinghan.Marked.Listen.Hear.Census.Window
