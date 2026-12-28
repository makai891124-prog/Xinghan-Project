import FifteenContactRecover

/-!
真话路径上的提前排除原则。最后 e 问中可以模仿另一张牌，因此竞争者必须在更早的时候已经全部出局。
-/
namespace Xinghan.Marked.Contact.Fault

def dist (x y : Kind) : List Kind → Nat
  | [] => 0
  | q::l => fee q (ask x q) 1 y + dist x y l

/-- If y is still possible, answer exactly as y would for all remaining steps.
    No plan with that many spare errors on x can distinguish them. -/
theorem imitate {e p c t} (h : Win e p c t) {x y}
    (hx : p x) (hy : p y) (mx : c x+t ≤ e) (my : c y ≤ e) : x=y := by
  induction h with
  | done stop => exact stop x y hx hy (by omega) my
  | split q _ ih =>
    apply ih (ask y q)
    · simp only [pay,fee]
      split <;> omega
    simpa [pay,fee] using my

def Forced (e : Nat) (p : Pool) (c : Cost) (x : Kind) (l : List Kind) :=
  ∀ y, p y → x ≠ y → e < c y + dist x y l

/-- Along the truthful branch the last e time slots cannot be used to exclude
    a rival for the first time. Use a padded prefix if an early leaf is reached. -/
theorem force_prefix {e p c t} (h : Win e p c t) (x : Kind) (hx : p x) (fresh : c x=0)
    (i : Nat) (size : t ≤ i+e) : ∃ l, l.length=i ∧ Forced e p c x l := by
  induction i generalizing c t with
  | zero =>
    refine ⟨[],rfl,?_⟩
    intro y hy ne
    simp only [dist,Nat.add_zero]
    exact Nat.lt_of_not_ge fun bad => ne (imitate h hx hy (by omega) bad)
  | succ i ih =>
    cases h with
    | done stop =>
      refine ⟨List.replicate (i+1) .silent,by simp,?_⟩
      intro y hy ne
      have ht : e < c y := Nat.lt_of_not_ge fun bad => ne (stop x y hx hy (by omega) bad)
      omega
    | split q step =>
      obtain ⟨l,len,f⟩ := ih (step (ask x q)) (by simp [pay,fee,fresh]) (by omega)
      refine ⟨q::l,by simp [len],?_⟩
      intro y hy ne
      have m := f y hy ne
      simp only [dist,pay,Nat.add_assoc] at m ⊢
      exact m

theorem tail {e t q} (step : ∀ b, Win e all (pay nil q b) t)
    (x : Kind) (i : Nat) (size : t ≤ i+e) :
    ∃ l, l.length=i ∧ ∀ y, x ≠ y → e < dist x y (q::l) := by
  obtain ⟨l,len,m⟩ := force_prefix (step (ask x q)) x trivial (by simp [pay,fee,nil]) i size
  exact ⟨l,len,fun y ne => by simpa [dist,pay,nil] using m y trivial ne⟩

def weight (x i j k l q : Kind) : Nat :=
  fee q (ask x q) 1 i + fee q (ask x q) 1 j +
  fee q (ask x q) 1 k + fee q (ask x q) 1 l

theorem packed {x i j k l}
    (one : ∀ q, weight x i j k l q ≤ 1) (s : List Kind) :
    dist x i s + dist x j s + dist x k s + dist x l s ≤ s.length := by
  induction s with
  | nil => simp [dist]
  | cons q s ih =>
    have u := one q
    simp only [dist,weight,List.length_cons] at u ⊢
    omega

theorem first_needed {e t q} (step : ∀ b, Win e all (pay nil q b) t)
    (size : t ≤ 4*e+3+e) {x i j k l}
    (hi : x ≠ i) (hj : x ≠ j) (hk : x ≠ k) (hl : x ≠ l)
    (one : ∀ r, weight x i j k l r ≤ 1) :
    0 < weight x i j k l q := by
  obtain ⟨s,len,f⟩ := tail step x (4*e+3) size
  have a₁ := f i hi
  have a₂ := f j hj
  have a₃ := f k hk
  have a₄ := f l hl
  have cap := packed one s
  simp only [dist,weight] at a₁ a₂ a₃ a₄ ⊢
  omega

end Xinghan.Marked.Contact.Fault
