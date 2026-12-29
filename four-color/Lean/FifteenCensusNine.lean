import FifteenCensusParity

/-!
奇偶性计数需要至少九轮。总人数与五条基边只记一次，之后每轮再记至多三位。八轮至多三十位，容不下三十一位。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def tails (P : List (List Border)) := P.flatMap fun l => [l.take 2,l.take 3,l.take 4]
def compact (P : List (List Border)) := baseRows++tails P
def lightForm (P : List (List Border)) (X : Crowd) := (compact P).map fun l => left X l%2

theorem reduced (u : same 2 (compact P) X Y) : same 2 (rows P) X Y := by
  have t : same 2 baseRows X Y := fun l w => u l (List.mem_append_left _ w)
  intro L k
  rcases List.mem_cons.mp k with rfl|k
  · exact t [] List.mem_cons_self
  obtain ⟨l,a,x⟩ := List.mem_flatMap.mp k
  rcases List.mem_cons.mp x with rfl|x
  · exact five_bits t l
  exact u _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,a,x⟩))

theorem tiny (X : Crowd) :
    (lightForm P X).length=6+3*P.length ∧ ∀ i∈lightForm P X,i<2 := by
  have g : (tails P).length=3*P.length := by
    induction P with
    | nil => rfl
    | cons l P ih =>
      simp only [tails,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
      omega
  refine ⟨?_,?_⟩
  · rw [lightForm,List.length_map,compact,List.length_append,g]
    rfl
  intro i r
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp r
  exact Nat.mod_lt _ (by decide)

theorem nine_lower (h : Reads 2 P) : 9≤P.length := by
  obtain ⟨R,r,s,u⟩ := shortened P
  have t : Identifies (lightForm R) 2 := by
    intro X Y x y a
    have w : same 2 (compact R) X Y := line (s:=compact R)
      (f:=fun t => left X t%2) (g:=fun t => left Y t%2) a
    intro i b
    have e := h X Y (u _ _ _ (outline s (reduced w))) _ b
    rwa [Nat.mod_eq_of_lt (x _ b),Nat.mod_eq_of_lt (y _ b)] at e
  have k := capacity (b:=2) (a:=2) (k:=6+3*R.length) (by decide)
    _ (fun X _ => tiny X) t
  apply Classical.byContradiction
  intro f
  exact Nat.not_lt_of_ge k (Nat.pow_lt_pow_right (by decide : 1<2) (by omega))

theorem eight_fail (k : P.length≤8) :
    ∃ X Y : Crowd,Agree 2 P X Y ∧ ∃ i<31,X i%2≠Y i%2 := by
  apply Classical.byContradiction
  intro a
  have h : Reads 2 P := by
    intro X Y u i z
    apply Classical.byContradiction
    intro e
    exact a ⟨X,Y,u,i,z,e⟩
  have := nine_lower h
  omega

end Xinghan.Marked.Listen.Hear.Census
