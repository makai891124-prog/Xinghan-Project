import FifteenListenWrite
import FifteenMirrorSize
import FifteenRecallSize

/-!
把刚才的可写性和可读性接起来。内部任意可改有 243 类，内部封住只有 10 类。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}

def exhibit : Mode → State
  | off => ⟨.z,.z,.z,.z,.z⟩
  | live r j => ⟨r,j+.a,j+.b,.z,.z⟩

theorem exhibited (m : Mode) : answer (exhibit m)=m := by
  cases m with
  | off => rfl
  | live r j => cases j <;> rfl

theorem full (m : Mode) : sealed (fill (exhibit m))=m := by
  rw [summary_eq,saved,exhibited]

def rank (x : State) :=
  dots x.total+3*(dots x.core+3*(dots x.first+3*(dots x.second+3*dots x.third)))

def trit (n : Nat) := Mirror.atP (n%3)

def back (n : Nat) : State := ⟨trit n,trit (n/3),trit (n/9),trit (n/27),trit (n/81)⟩

theorem trit_has (n : Nat) : dots (trit n)=n%3 := Mirror.dot_back (by omega)

theorem into (x : State) : rank x < 243 := by
  have := dot_bound x.total
  have := dot_bound x.core
  have := dot_bound x.first
  have := dot_bound x.second
  have := dot_bound x.third
  unfold rank
  omega

theorem onto {n : Nat} (h : n<243) : rank (back n)=n := by
  simp only [rank,back,trit_has]
  omega

theorem unrank (x : State) : back (rank x)=x := by
  rcases x with ⟨r,u,v,c,d⟩
  have := dot_bound r
  have := dot_bound u
  have := dot_bound v
  have := dot_bound c
  have := dot_bound d
  simp only [rank,back,trit]
  congr 1 <;> apply (congrArg Mirror.atP _).trans (Mirror.point_back _) <;> omega

def id3 : Mode → Nat
  | off => 0
  | live r j => 1+dots r+3*dots j

def resume3 (n : Nat) :=
  if n=0 then off else live (trit (n-1)) (trit ((n-1)/3))

theorem name3 (m : Mode) : id3 m<10 ∧ resume3 (id3 m)=m := by
  cases m with
  | off => decide
  | live r j =>
    have := dot_bound r
    have := dot_bound j
    refine ⟨by simp only [id3]; omega,?_⟩
    rw [resume3,ite_eq_right (show id3 (live r j)≠0 by simp only [id3]; omega)]
    simp only [id3,trit]
    congr 1 <;> apply (congrArg Mirror.atP _).trans (Mirror.point_back _) <;> omega

theorem number3 {n : Nat} (h : n<10) : id3 (resume3 n)=n := by
  unfold resume3
  split
  · exact (show n=0 by assumption).symm
  simp only [id3,trit_has]
  omega

end Xinghan.Marked.Listen
