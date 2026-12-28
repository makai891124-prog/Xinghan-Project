import FifteenEchoVolume

/-!
第一次矛盾之后，所有剩下的候选者都花完了错误额度。按从哪一位开始整段翻转来编号，就能只用实在的单点参照做二分。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}

def Tail (k p : Nat) (z w : Word n) :=
  ∀ j, j ≤ k → (wire w j ^^ wire z j)=decide (p<j)

def Named (z : Word n) (cap p : Nat) (w : Word n) :=
  (p=cap ∧ w=z) ∨ (p<cap ∧ Tail n p z w)

theorem ground (w : Word n) (k : Nat) : ask w (0,k)=wire w k := by simp [ask,wire_zero]

theorem unique {z w v : Word n} {cap p} (x : Named z cap p w) (y : Named z cap p v) : w=v := by
  rcases x with ⟨a,k⟩ | ⟨a,k⟩ <;> rcases y with ⟨b,h⟩ | ⟨b,h⟩
  · exact k.trans h.symm
  · omega
  · omega
  apply wire_ext
  intro i m
  have e := (k i m).trans (h i m).symm
  cases f : wire z i <;> simp [f] at e <;> exact e

theorem threshold {z w : Word n} {cap p t} (h : Named z cap p w)
    (s : t≤cap) (k : cap≤n) :
    (ask w (0,t) ^^ wire z t)=decide (p<t) := by
  rw [ground]
  rcases h with ⟨rfl,rfl⟩ | ⟨_,h⟩
  · simp [Nat.not_lt.mpr s]
  exact h t (by omega)

theorem shrunk (t : Nat) (u : Bool) (c : Spent n) (w : Word n)
    (old : c w=1) (now : step c (0,t) u w ≤ 1) :
    step c (0,t) u w=1 ∧ ask w (0,t)=u := by
  unfold step at *
  split at now <;> first | omega | (rename_i a; simp [a,old])

def pool (c : Spent n) (z : Word n) (cap a b : Nat) :=
   ∀ w, c w ≤ 1 → c w=1 ∧ ∃ i, a≤i ∧ i<b ∧ Named z cap i w

/-- Once every surviving word has spent the error, the remaining alternatives
    are ordered suffixes. Their cut indices lie in the half-open interval [a,b).
    Index cap, if present, means no change to the tentative word. -/
theorem locate {c : Spent n} {z : Word n} {cap a b d}
    (h : pool c z cap a b) (v : cap≤n) (m : b≤cap+1)
    (room : b≤a+2^d) : Solves d c := by
  induction d generalizing c a b with
  | zero =>
    apply Solves.done
    intro w x p q
    obtain ⟨_,i,y₁,y₂,y₃⟩ := h w p
    obtain ⟨_,j,x₁,x₂,x₃⟩ := h x q
    have eq : i=j := by simp at room;omega
    subst j
    exact unique y₃ x₃
  | succ d ih =>
    by_cases one : b≤a+1
    · apply Solves.done
      intro w x p q
      obtain ⟨_,i,y₁,y₂,y₃⟩ := h w p
      obtain ⟨_,j,x₁,x₂,x₃⟩ := h x q
      have eq : i=j := by omega
      subst j
      exact unique y₃ x₃
    let t := min (b-1) (a+2^d)
    have lt : t ≤ cap := by unfold t;omega
    rw [Nat.pow_succ] at room
    apply Solves.query (0,t)
    intro u
    have q (w : Word n) (l : step c (0,t) u w ≤1) :
        step c (0,t) u w=1 ∧ ∃ i, a≤i ∧ i<b ∧ Named z cap i w ∧
          (u ^^ wire z t)=decide (i<t) := by
      obtain ⟨s,i,g,j,p⟩ := h w (by unfold step at l;omega)
      obtain ⟨x,y⟩ := shrunk t u c w s l
      exact ⟨x,i,g,j,p,by rw [←y];exact threshold p lt v⟩
    by_cases yes : (u ^^ wire z t)=true
    · apply ih (a:=a) (b:=t) _ (by omega) (by unfold t;omega)
      intro w l
      obtain ⟨k,i,f,_,p,g⟩ := q w l
      rw [yes] at g
      exact ⟨k,i,f,of_decide_eq_true g.symm,p⟩
    apply ih (a:=t) (b:=b) _ m (by unfold t;omega)
    intro w l
    obtain ⟨k,i,_,f,p,g⟩ := q w l
    have ii : t≤i := by
      rw [g] at yes
      simp at yes
      exact yes
    exact ⟨k,i,ii,f,p⟩

end Xinghan.Marked.Contact.Span.Echo
