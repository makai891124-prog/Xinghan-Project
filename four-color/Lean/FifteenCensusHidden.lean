import FifteenCensusBargain

/-!
四张相对面全异号的答卷，各来一人。任意第一问恰好留下两人。凡是基准费用不到 149 的完整轮次，第二问以后已一个不剩。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces Q Tree Mean
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {t : Border} {x y : State}

def one (i : Nat) : Crowd := fun j => if j=i then 1 else 0
def plus (X Y : Crowd) : Crowd := fun j => X j+Y j
def fourMasks : Crowd := plus (plus (one 10) (one 12)) (plus (one 18) (one 20))
def doubled : Crowd := scale 4 (one 10)

theorem person (l : List Border) (u : i<31) :
    left (one i) l=(dark l i).toNat := by
  have h (n : Nat) : tally (one i) (dark l) n=if i<n then (dark l i).toNat else 0 := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [tally,ih,one]
      by_cases t : n=i
      · subst n; cases dark l i <;> simp
      rw [ite_eq_right t]
      split <;> split <;> split <;> omega
  rw [left,h,ite_eq_left u]

theorem join (X Y : Crowd) (l : List Border) :
    left (plus X Y) l=left X l+left Y l := by
  have h (n : Nat) : tally (plus X Y) (dark l) n=tally X (dark l) n+tally Y (dark l) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tally,tally,tally,ih,plus]
      split <;> omega
  exact h _

theorem four_left (l : List Border) :
    left fourMasks l=((dark l 10).toNat+(dark l 12).toNat)+
      ((dark l 18).toNat+(dark l 20).toNat) := by
  rw [fourMasks,join,join,join,person _ (by decide),person _ (by decide),
    person _ (by decide),person _ (by decide)]

theorem halves (e : Border) : left fourMasks [e]=2 := by
  rw [four_left]
  obtain ⟨i,r,s⟩ := e
  cases i <;> cases r <;> cases s <;> rfl

theorem none_left (u : score (label e) (label t)<20) (l : List Border) :
    left fourMasks (e::t::l)=0 := by
  have z {i : Nat} (v : Opp (faceAt i)) : dark (e::t::l) i=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have a := dark_iff.mp h
    exact pass u v ((a e (by simp)).trans (a t (by simp)).symm)
  rw [four_left,z (i:=10) (by intro j;cases j <;> rfl),
    z (i:=12) (by intro j;cases j <;> rfl),z (i:=18) (by intro j;cases j <;> rfl),
    z (i:=20) (by intro j;cases j <;> rfl)]
  rfl

theorem blind (u : Connected l) (v : price l<149) (n : Nat) :
    left fourMasks (l.take n)%2=0 := by
  have j := Faces.five u
  match l,n with
  | _,0 => rw [List.take_zero];rfl
  | [],_ => simp at j
  | [_],_ => simp at j
  | e::t::L,1 => rw [List.take_succ_cons,List.take_zero,halves]
  | e::t::L,n+2 =>
    rw [List.take_succ_cons,List.take_succ_cons,none_left (scarce u v)]


theorem always_even (l : List Border) : left doubled l%2=0 := by
  rw [doubled,left,expand_group]
  omega

theorem always_same (v : proper P) (q : ∀ l∈P,price l<149) : Agree 2 P fourMasks doubled :=
  ⟨rfl,fun l a n => (blind (v l a) (q l a) n).trans (always_even _).symm⟩

theorem exceptional (v : proper P) (h : Reads 2 P) : ∃ l∈P,149≤price l := by
  apply Classical.byContradiction
  intro t
  have q : ∀ l∈P,price l<149 := fun l a => Int.lt_of_not_ge (fun y => t ⟨l,a,y⟩)
  have z := h _ _ (always_same v q) 12 (by decide)
  exact (by decide : fourMasks 12%2≠doubled 12%2) z

theorem break_even :
    left fourMasks []=left doubled [] ∧
    left fourMasks [rim 11,rim 4]=1 ∧ left doubled [rim 11,rim 4]%2=0 :=
  ⟨rfl,rfl,always_even _⟩

end Xinghan.Marked.Listen.Hear.Census
