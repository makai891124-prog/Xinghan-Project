import FifteenPathSuffix

/-!
复核第一次不符时，可能是新答案有错，也可能是该组此前的一处有错。把前一种接在所有断点后面，只问单独一位即可二分定位。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {o : Order s} {c : Spent n} {z : Reads} {i j k t : Nat}

def placed (o : Order s) (z : Reads) (i k p : Nat) (w : Word n) :=
  (p=k ∧ quiet o z w) ∨ (p<k ∧ shifted o z i p w)

def band (o : Order s) (z : Reads) (i k a b : Nat) (c : Spent n) :=
   ∀ w, c w ≤ 1 → c w=1 ∧ ∃ p, a≤p ∧ p<b ∧ placed o z i k p w

theorem unique {p} {w v : Word n}
    (h : placed o z i k p w) (g : placed o z i k p v) : w=v := by
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases g with ⟨u,r⟩|⟨u,r⟩
  · exact one_quiet b r
  · omega
  · omega
  exact one_shift b r

theorem indicator {p m} {w : Word n}
    (h : placed o z i k p w) (r : m≤k) (u : k≤size s i) :
    (atPos o w i m ^^ predict z i m)=decide (p<m) := by
  rcases h with ⟨rfl,g⟩|⟨_,g⟩
  · simp [g i m (by omega),Nat.not_lt.mpr r]
  simpa using g i m (by omega)

theorem done {a b} (h : band o z i k a b c) (r : b≤a+1) :
    Walk o t c := by
  apply Walk.done
  intro x y l m
  obtain ⟨_,p,u,q,px⟩ := h x l
  obtain ⟨_,p',v,s',py⟩ := h y m
  have e : p=p' := by omega
  subst p'
  exact unique px py

theorem locate {a b} (h : band o z i k a b c) (r : k≤size s i)
    (u : b≤k+1) (room : b≤a+2^t) : Walk o t c := by
  induction t generalizing c a b with
  | zero => exact done h (by simpa using room)
  | succ d ih =>
    by_cases one : b≤a+1
    · exact done h one
    let m := min (b-1) (a+2^d)
    have p : m≤k := by unfold m;omega
    rw [Nat.pow_succ] at room
    apply askHere (j:=i) (k:=m) (by omega)
    intro v
    have q (w : Word n) (l : step c (readOne o i m) v w ≤1) :
        step c (readOne o i m) v w=1 ∧ ∃ j, a≤j ∧ j<b ∧ placed o z i k j w ∧
          (v ^^ predict z i m)=decide (j<m) := by
      obtain ⟨s,j,g,f,y⟩ := h w (by unfold step at l;omega)
      obtain ⟨x,r'⟩ := single s l
      exact ⟨x,j,g,f,y,by rw [←r'];exact indicator y p r⟩
    by_cases yes : (v ^^ predict z i m)=true
    · apply ih (a:=a) (b:=m) _ (by omega) (by unfold m;omega)
      intro w l
      obtain ⟨x,j,f,_,y,g⟩ := q w l
      rw [yes] at g
      exact ⟨x,j,f,of_decide_eq_true g.symm,y⟩
    apply ih (a:=m) (b:=b) _ u (by unfold m;omega)
    intro w l
    obtain ⟨x,j,_,f,y,g⟩ := q w l
    have ii : m≤j := by
      rw [g] at yes
      simp at yes
      exact yes
    exact ⟨x,j,ii,f,y⟩

end Xinghan.Marked.Contact.Span.Echo.Local
