import FifteenTurnCycles

/-!
每个相邻窗口共用一轮。要排除从未出现的静态解释，每允许一次变化，至少需要再增加八轮。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def Keeps (n : Nat) (L : Cycle) := ∀ X,Window.Safe 0 X n L

theorem join_windows (p : Reads 0 (L++[l])) (q : Keeps n (l::R)) :
    Keeps (n+1) (L++l::R) := fun X =>
  Window.next_cut (Window.lock (by simp) (p X)) (q X)

theorem used_next (z : Reads 0 (L.take 9)) (h : 8<L.length)
    (b : Keeps n (L.drop 8)) : Keeps (n+1) L := by
  have u := List.drop_eq_getElem_cons h
  rw [u] at b
  have v : L.take 9=L.take 8++[L[8]] := by rw [List.take_add_one,List.getElem?_eq_getElem h];rfl
  rw [v] at z
  have a := join_windows z b
  rwa [← u,List.take_append_drop] at a

theorem final (z : Reads 0 (L.take 9)) (a : L≠[]) : Keeps 1 L := by
  intro X
  apply Window.one
  apply Window.lock a
  intro Y h
  exact z _ _ ⟨h.1,fun l p => h.2 _ (List.mem_of_mem_take p)⟩

theorem prefix_new {M : Cycle} (p : Keeps n L) : Keeps n (M++L) :=
  fun X t => p X (Window.later t)

theorem necessary (h : Compatible L) (z : Large X)
    (u : Window.Safe 0 X (n+1) L) : 8*(n+1)+1≤L.length := by
  induction n generalizing L with
  | zero => exact exact_lower22 h z (Window.tight (Window.last u)).2
  | succ n ih =>
    obtain ⟨P,e,S,rfl,b,c⟩ := Window.must_cut u
    have g : Compatible (P++[e]) := by
      intro l a
      apply h
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
      exact a.elim .inl (fun t => .inr (.inl t))
    have k := exact_lower22 g z b
    have t := ih (fun _ a => h _ (List.mem_append_right _ a)) c
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.mul_succ] at k t ⊢
    omega

theorem enough (p : Keeps (n+1) L) (h : Compatible L) : 8*(n+1)+1≤L.length :=
  necessary h (X:=fun _ => deepSize) (fun _ _ => Nat.le_refl _) (p _)

end Xinghan.Marked.Listen.Hear.Census.Turn
