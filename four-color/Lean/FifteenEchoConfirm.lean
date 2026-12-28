import FifteenEchoSuffix

/-!
如果前面还没有发现矛盾，给无错词预留一条路径和每一处未来可能说反的路径。在第一次不符的分支里，原词也必须保留。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}

/-- Either no deviation, or the first n responses already used the error
    and all subsequent letters on the tentative path have flipped. -/
def tentative (c : Spent n) (z : Word n) (a : Nat) :=
  ∀ w, c w ≤ 1 → w=z ∨ (c w=1 ∧ ∃ p, a≤p ∧ p<n ∧ Tail n p z w)

theorem finish {c : Spent n} {z : Word n} {a d}
    (h : tentative c z a) (s : a≤n) (room : n-a+d+1≤2^d) :
    Solves d c := by
  induction d generalizing c a with
  | zero =>
    have t (w : Word n) (m : c w≤1) : w=z := by
      rcases h w m with y | ⟨_,p,q,r,_⟩
      · exact y
      simp at room
      omega
    exact Solves.done (fun x y u v => (t x u).trans (t y v).symm)
  | succ d ih =>
    let k := min n (a+2^d-1)
    have p := pow_enough d
    have cap : k≤n := by unfold k;omega
    rw [Nat.pow_succ] at room
    apply Solves.query (0,k)
    intro u
    by_cases clean : wire z k=u
    · apply ih (a:=k) _ cap (by unfold k;omega)
      intro w m
      rcases h w (by unfold step at m;omega) with f | ⟨r,i,_,x,t⟩
      · exact Or.inl f
      obtain ⟨g,e⟩ := shrunk k u c w r m
      have test := t k cap
      rw [ground] at e
      rw [e,clean] at test
      simp at test
      exact Or.inr ⟨g,i,test,x,t⟩
    apply locate (z:=z) (a:=a) (b:=k+1) (cap:=k) _ cap (Nat.le_refl _) (by unfold k;omega)
    intro w m
    rcases h w (by unfold step at m;omega) with f | ⟨r,i,low,x,t⟩
    · subst w
      have inc : step c (0,k) u z=c z+1 := by simp [step,ground,clean]
      exact ⟨by omega,k,by unfold k;omega,by omega,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨g,e⟩ := shrunk k u c w r m
    have test := t k cap
    rw [ground] at e
    have lt : i<k := by
      apply Nat.lt_of_not_ge
      intro no
      rw [e,decide_eq_false (Nat.not_lt.mpr no)] at test
      simp at test
      exact clean test.symm
    exact ⟨g,i,low,by omega,Or.inr ⟨lt,t⟩⟩

end Xinghan.Marked.Contact.Span.Echo
