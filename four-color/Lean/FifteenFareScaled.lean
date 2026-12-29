import FifteenFareSheet

/-!
在给定的一批候选中，若任何能让它们作出不同回答的题都要花至少 m 点，那么不足 (n+1)m 点时最多分出二的 n 次方种。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def Costly (m : Nat) (g : Event) :=
  ∀ p, fee p<m → ∃ z, ∀ x,g x=true → lamp (shape p) x=z

theorem branch_use (e : exact g s) (a : State) (z : Bool) : exact (branch g a z) s :=
  fun x y h k => e x y (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp k).1

theorem costly_sub {m : Nat} (e : Costly m g) (a : State) (z : Bool) :
    Costly m (branch g a z) := by
  intro p v
  obtain ⟨u,t⟩ := e p v
  exact ⟨u,fun x w => t x (Bool.and_eq_true_iff.mp w).1⟩

theorem binary (n : Nat) : (1:Int)≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

theorem scaled {m : Nat} (e : exact g s) (h : Costly m g)
    (t : worst fee s < m*(n+1)) : cards g ≤ (2:Int)^n := by
  induction s generalizing g n with
  | stop =>
    have k := lonely g fun x y u v => e x y u v rfl
    exact Int.le_trans k (binary n)
  | fork p k ih =>
    rw [worst] at t
    by_cases u : fee p<m
    · obtain ⟨v,y⟩ := h p u
      have eq : branch g (shape p) v=g := by
        funext x
        by_cases a : g x=true
        · simp [branch,a,y x a]
        simp [branch,a]
      have step := less e v
      rw [eq] at step
      apply ih v step h
      cases v <;> omega
    cases n with
    | zero => rw [Nat.mul_one] at t; omega
    | succ n =>
      rw [Nat.mul_add,Nat.mul_one] at t
      have a := ih false (less e false) (costly_sub h _ _) (n:=n) (by omega)
      have b := ih true (less e true) (costly_sub h _ _) (n:=n) (by omega)
      rw [divided g (shape p),Int.pow_succ]
      omega

theorem one_layer (h : Stratum .a g) : Costly 2 g := by
  intro p f
  have u : (shape p).total≠P.a := by
    intro k
    have := one_cost k
    omega
  exact ⟨false,fun x t => different (by rw [h x t];exact u)⟩

theorem two_layer (h : Stratum .b g) : Costly 1 g := by
  intro p f
  have u : (shape p).total≠P.b := by
    intro k
    have := two_cost k
    omega
  exact ⟨false,fun x t => different (by rw [h x t];exact u)⟩

theorem zero_layer (h : Stratum .z g) (z : Bool)
    (a : ∀ x,g x=true → lamp (shape (stick bare)) x=z) : Costly 3 g := by
  intro p f
  by_cases u : (shape p).total=P.z
  · have k := (zero_cost u).resolve_right (by omega)
    rw [same_zero k]
    exact ⟨z,a⟩
  exact ⟨false,fun x t => different (by rw [h x t];exact u)⟩

end Xinghan.Marked.Listen.Hear.Fee
