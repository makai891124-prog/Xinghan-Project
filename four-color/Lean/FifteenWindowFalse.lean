import FifteenWindowOptimum

/-!
前四轮持卷 5，后五轮持卷 25 的单人实验。全体记录与一位始终拿卷 21 的人完全相同。即使能唯一恢复静态解释，也不保证该解释曾经出现。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def alone (i : Nat) := Census.one (i-1)

def agrees (P : Schedule) (i j : Nat) :=
  P.all fun l => (List.range (l.length+1)).all fun n =>
    decide (dark (l.take n) (i-1)=dark (l.take n) (j-1))

theorem same_person (v : i-1<31) (w : j-1<31) (h : agrees L i j=true) :
    Agree d L (alone i) (alone j) := by
  have p (l : Route) (g : dark l (i-1)=dark l (j-1)) :
      left (alone i) l=left (alone j) l := by rw [alone,alone,person _ v,person _ w,g]
  refine ⟨congrArg (·%d) (p [] rfl),?_⟩
  intro l a t
  apply congrArg (·%d)
  apply p
  have r := List.all_eq_true.mp h l a
  have z := of_decide_eq_true (List.all_eq_true.mp r _ (List.mem_range.mpr
    (by omega : min t l.length<l.length+1)))
  by_cases g : t≤l.length
  · rwa [Nat.min_eq_left g] at z
  rw [Nat.min_eq_right (by omega : l.length≤t),List.take_length] at z
  rwa [List.take_of_length_le (by omega : l.length≤t)]

theorem nonzero (h : d≠1) : 1%d≠0%d := by
  by_cases g : d=0
  · rw [g];decide
  rw [Nat.mod_eq_of_lt (by omega : 1<d),Nat.zero_mod]
  decide

theorem separate_one (a : i-1<31) (b : i-1≠j-1) (u : d≠1) :
    Differs d (alone i) (alone j) := by
  refine ⟨i-1,a,?_⟩
  simp only [alone,Census.one,ite_true,ite_eq_right b]
  exact nonzero u

theorem switch_works (h : d≠1) : Drift d (alone 21) 2 nine := by
  have x : Agree d (nine.take 4) (alone 21) (alone 5) :=
    same_person (by decide) (by decide) (by decide +kernel)
  have y : Agree d (nine.drop 4) (alone 21) (alone 25) :=
    same_person (by decide) (by decide) (by decide +kernel)
  refine ⟨nine.take 4,nine.drop 4,(List.take_append_drop _ _).symm,?_,?_⟩
  · exact .inr ⟨_,x,separate_one (by decide) (by decide) h⟩
  exact ⟨_,[],(List.append_nil _).symm,.inr ⟨_,y,separate_one (by decide) (by decide) h⟩,rfl⟩

theorem misled (h : d≠1) :
    Pins d (alone 21) nine ∧ ¬Safe d (alone 21) 2 nine :=
  ⟨unit (certify extra_ok) d _,fun k => k (switch_works h)⟩

end Xinghan.Marked.Listen.Hear.Census.Window
