import FifteenContactMargins

/-!
每个真值发送两份，按总错位数收费。两位不同可以看出有一次错误，却不必假定哪一位正确。
-/
namespace Xinghan.Marked.Contact.Fault

/-- Two final binary slots can always be removed if one fewer error is allowed.
    Indeed, the two survivors could answer the last two slots as x and then y. -/
theorem trim {e p c t} (h : Win (e+1) p c t) : Win e p c (t-2) := by
  induction h with
  | done stop =>
    exact Win.done fun x y px py hx hy => stop x y px py (by omega) (by omega)
  | @split c t q hs ih =>
    by_cases small : t < 2
    · apply Win.done
      intro x y px py hx hy
      apply imitate (hs (ask x q)) px py
      · simp [pay,fee]; omega
      simp only [pay,fee]
      split <;> omega
    rw [show t+1-2 = (t-2)+1 by omega]
    exact Win.split q ih

/-- The received pair is either bb (cost 0 or 2), or b(!b) (cost exactly 1).
    c counts contradictory equal-bit replies. r is the bit allowance after
    paying for past unequal-bit pairs. -/
inductive Double (p : Pool) : Nat → Cost → Nat → Prop where
  | done {r c t} (h : ∀ x y, p x → p y → 2*c x ≤ r → 2*c y ≤ r → x=y) :
      Double p r c t
  | split {r c t} (q : Kind) (same : ∀ b, Double p r (pay c q b) t)
      (diff : ∀ _ : Bool, 0 < r → Double p (r-1) c t) : Double p r c (t+1)

theorem allow_time {p r c t s} (h : Double p r c t) (m : t ≤ s) :
    Double p r c s := by
  induction h generalizing s with
  | done stop => exact Double.done stop
  | split q _ _ same diff =>
    cases s with
    | zero => omega
    | succ s =>
      apply Double.split q
      · exact fun bit => same bit (by omega)
      exact fun bit hx => diff bit hx (by omega)

/-- A mixed pair drops the bit allowance by one. Even-to-odd uses trim,
    odd-to-even simply consumes the reserve slot. -/
theorem double_upper {p c t} (r : Nat) (h : Win (r/2) p c t) :
    Double p r c (t+r%2) := by
  induction r using Nat.strongRecOn generalizing c t with
  | ind r ih =>
    induction h with
    | done stop =>
      exact Double.done fun x y px py hx hy => stop x y px py (by omega) (by omega)
    | @split c t q hs next =>
      rw [show t+1+r%2 = t+r%2+1 by omega]
      apply Double.split q next
      intro _ pos
      have old := Win.split q hs
      by_cases odd : r%2=1
      · rw [show r/2=(r-1)/2 by omega] at old
        exact allow_time (ih (r-1) (by omega) old) (by omega)
      rw [show r/2=(r-1)/2+1 by omega] at old
      have shorter := trim old
      by_cases full : t=0
      · have zero : Win ((r-1)/2) p c 0 := by simpa [full] using shorter
        cases zero with
        | done stop =>
          exact Double.done fun x y px py hx hy => stop x y px py (by omega) (by omega)
      exact allow_time (ih (r-1) (by omega) shorter) (by omega)

/-- For odd budget force a mixed first reply, then use equal pairs only. -/
theorem double_lower {p r c t} (h : Double p r c t) :
    Win (r/2) p c (t-r%2) := by
  induction h with
  | done stop =>
    exact Win.done fun x y px py hx hy => stop x y px py (by omega) (by omega)
  | @split r c t q _ _ same diff =>
    by_cases even : r%2=0
    · rw [even,Nat.sub_zero]
      apply Win.split q
      intro d
      simpa only [even,Nat.sub_zero] using same d
    have forced := diff false (by omega)
    rwa [show r/2 = (r-1)/2 by omega,
      show t+1-r%2 = t-(r-1)%2 by omega]

theorem double_exact (r t : Nat) :
    Double all r nil t ↔ 5*(r/2+1)+r%2 ≤ t := by
  constructor
  · intro h
    have m := necessary (double_lower h)
    omega
  intro m
  exact allow_time (double_upper r (recover _)) m

end Xinghan.Marked.Contact.Fault
