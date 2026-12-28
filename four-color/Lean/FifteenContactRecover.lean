import FifteenContactShortcut

/-!
在任意时刻共错报至多 e 次，五组各 e+1 的总预算就够了。证明只用成对消去和三个可保留的前缀。
-/
namespace Xinghan.Marked.Contact.Fault

def asked : Cost := pay nil sel true
def askedA : Cost := pay asked a false

/-- Three reusable prefix states. -/
structure Plan (e : Nat) : Prop where
  low : Streak e (5*(e+1)) all nil sel false
  left : Streak e (5*(e+1)-1) all asked a true
  right : Streak e (5*(e+1)-2) all askedA b true

theorem plan (e : Nat) : Plan e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    have h0 : Prior e (5*(e+1)) all nil sel false := by
      intro m
      exact prior _ (ih (e-1) (by omega)).low (by omega) m
    have h1 : Prior e (5*(e+1)-1) all asked a true := by
      intro m
      exact prior _ (ih (e-1) (by omega)).left (by omega) m
    have h2 : Prior e (5*(e+1)-2) all askedA b true := by
      intro m
      exact prior _ (ih (e-1) (by omega)).right (by omega) m
    have bad : Win e all (pay askedA b false) (5*(e+1)-2-1) := by
      have charge (x : Kind) : 1 ≤ pay askedA b false 1 x := by
        simp only [askedA,asked,pay,fee,nil,half]
        cases ask x a <;> cases ask x b <;> decide
      by_cases m : 0<e
      · have again := (ih (e-1) (by omega)).low 0 (by omega)
        rw [nocharge,Nat.sub_zero] at again
        apply restrict again (by omega)
        intro x hx _
        have f := charge x
        exact ⟨hx,by unfold nil; omega⟩
      apply Win.done
      intro x y _ _ hx _
      have := charge x
      omega
    have R : Streak e (5*(e+1)-2) all askedA b true := by
      refine start (by omega) h2 ?_ bad
      have first := root (fun i => simulate (clearB i)) e false 1 (by omega)
      have m : 5*(e+1)-2-(e+1)=budget e (2+1)-1 := by unfold budget; omega
      rw [m]
      apply locked first
      intro x
      simp only [askedA,asked,pay,nil]
      omega
    have L : Streak e (5*(e+1)-1) all asked a true := by
      refine start (by omega) h1 ?_ ?_
      · rw [show 5*(e+1)-1-(e+1)=budget e 3 by unfold budget; omega]
        exact locked (simulate clearA e) fun _ => Nat.zero_le _
      have other := R 0 (by omega)
      rw [nocharge,Nat.sub_zero] at other
      exact other
    refine ⟨?_,L,R⟩
    refine start (by omega) h0 ?_ ?_
    · apply restrict (locked (c:=nil) (simulate clearLow e) fun _ => Nat.le_refl _)
        (by unfold budget; omega)
      exact fun x px _ => ⟨px,Nat.le_refl _⟩
    have other := L 0 (by omega)
    rw [nocharge,Nat.sub_zero] at other
    exact other

theorem recover (e : Nat) : robust e (5*(e+1)) := by
  have h := (plan e).low 0 (by omega)
  rwa [nocharge,Nat.sub_zero] at h

end Xinghan.Marked.Contact.Fault
