import FifteenContactCopies

namespace Xinghan.Marked.Contact.Fault.Tree

/-- The loss paid on the actually reported path, including detours. -/
def wrong (s : Tape) (x : Kind) : Tree → Nat
  | leaf _ => 0
  | node q l r =>
    let v₀ := s (node q l r) (ask x q)
    fee q v₀ 1 x + (if v₀ then wrong s x r else wrong s x l)

def realizes (e : Nat) (p : Pool) (f : Cost) (T : Tree) :=
  ∀ x, p x → ∀ s, f x + wrong s x T ≤ e → run s x T = x

theorem actual {p e f t} (h : Win e p f t) :
    ∃ T : Tree, T.depth ≤ t ∧ realizes e p f T := by
  induction h with
  | @done f t stop =>
    by_cases someLeft : ∃ x, p x ∧ f x ≤ e
    · obtain ⟨x,px,fx⟩ := someLeft
      refine ⟨leaf x,Nat.zero_le _,?_⟩
      intro y py s err
      exact stop x y px py fx (by omega)
    refine ⟨leaf .silent,Nat.zero_le _,?_⟩
    intro y py s err
    exact (someLeft ⟨y,py,by omega⟩).elim
  | @split f t q _ ih =>
    obtain ⟨l,ml,cl⟩ := ih false
    obtain ⟨r,mr,cr⟩ := ih true
    refine ⟨node q l r,by rw [depth]; omega,?_⟩
    intro x px s err
    rw [wrong] at err
    rw [run]
    cases h : s (node q l r) (ask x q)
    · apply cl x px s
      simpa [pay,h,Nat.add_assoc] using err
    apply cr x px s
    simpa [pay,h,Nat.add_assoc] using err

theorem build (e : Nat) : ∃ T : Tree,
    T.depth ≤ 5*(e+1) ∧ ∀ x s, wrong s x T ≤ e → run s x T=x := by
  obtain ⟨T,m,g⟩ := actual (recover e)
  exact ⟨T,m,fun x s h => g x trivial s (by simpa [nil] using h)⟩

end Xinghan.Marked.Contact.Fault.Tree
