import FifteenWindowAttain

/-!
至多 n 次换卷下，若有人把本来从未真实出现的解释当作静态答案，必须能发现矛盾。精确轮数与费用同时达到，轮次允许任意多。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

theorem normal (h : Reads d eight) (t : Width d X 7) (n : Nat) :
    Optimal d n (span 7 n) (budget 7 n 0) (ordinary n) := by
  refine ⟨ordinary_hits h n,?_⟩
  intro S g
  exact ⟨lower t (g X),fun p => (cost_base t (g X) p).2⟩

def deep : Crowd := fun _ => roomSize

theorem deep_room : Rich deep := fun _ _ => Nat.le_refl _

theorem integers (n : Nat) :
    Optimal 0 n (span 7 n) (budget 7 n 0) (ordinary n) :=
  normal exact_eight.2.1 (room deep_room) n

theorem odd (u : 1<d) (v : d%2=1) (n : Nat) :
    Optimal d n (span 7 n) (budget 7 n 0) (ordinary n) :=
  normal (odd_case v) (mod_many u deep) n

theorem even (u : 0<d) (v : d%2=0) (n : Nat) :
    Optimal d n (span 8 n) (budget 8 n (toll n)) (paired n) := by
  refine ⟨paired_hits d n,?_⟩
  intro S g
  exact ⟨lower (mod_two u v deep) (g deep),fun p => (cost_even u v (g deep) p).2⟩

theorem one_change :
    Optimal 0 1 15 2145 (ordinary 1) ∧ Optimal 2 1 17 2437 (paired 1) :=
  ⟨integers 1,even (by decide) rfl 1⟩

theorem two_changes :
    Optimal 0 2 22 3146 (ordinary 2) ∧ Optimal 2 2 25 3587 (paired 2) :=
  ⟨integers 2,even (by decide) rfl 2⟩

end Xinghan.Marked.Listen.Hear.Census.Window
