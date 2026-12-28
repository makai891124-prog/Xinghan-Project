import FifteenEchoConfirm

/-!
依次比较第 0 与 1、1 与 2，直至末尾。若中间有一次错误，累积得到的词将从该位置一直反到最后。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}

def first (m : Nat) (c : Spent n) (z : Word n) :=
   ∀ w, c w ≤ 1 →
     (c w=0 ∧ ∀ i, i≤m → wire w i=wire z i) ∨
     (c w=1 ∧ ∃ p, p<m ∧ Tail m p z w)

theorem beginning (z : Word n) : first 0 (fun _ => 0) z := by
  intro w _
  exact Or.inl ⟨rfl,fun i m => by rw [show i=0 by omega,wire_zero,wire_zero]⟩

def write (z : Word n) (m : Nat) (u : Bool) : Word n :=
   fun i => if i.val=m then wire z m ^^ u else z i

theorem keep (z : Word n) {i m} (s : i≤m) (u : Bool) :
    wire (write z m u) i=wire z i := by
  simp only [wire,write]
  split
  · rw [ite_eq_right (by omega)]
  rfl

theorem next_wire (z : Word n) {m} (s : m<n) (u : Bool) :
    wire (write z m u) (m+1)=(wire z m ^^ u) := by
  exact (wire_letter (write z m u) ⟨m,s⟩).trans (ite_eq_left rfl)

theorem transition (z w : Word n) {m} (s : m<n) (u : Bool) :
    (wire w (m+1) ^^ wire (write z m u) (m+1)) =
    ((wire w m ^^ wire z m) ^^ (ask w (m,m+1) ^^ u)) := by
  rw [next_wire z s]
  simp only [ask]
  cases wire w m <;> cases wire z m <;> cases wire w (m+1) <;> cases u <;> rfl

theorem extend {m : Nat} {z : Word n} {c : Spent n} (s : m<n)
    (h : first m c z) (u : Bool) :
    first (m+1) (step c (m,m+1) u) (write z m u) := by
  intro w b
  have y := transition z w s u
  rcases h w (by unfold step at b;omega) with ⟨e,g⟩|⟨e,p,a,g⟩
  · rw [g m (Nat.le_refl _)] at y
    by_cases yes : ask w (m,m+1)=u
    · simp [yes] at y
      refine Or.inl ⟨by simp [step,e,yes],fun i k => ?_⟩
      by_cases l : i≤m
      · rw [keep _ l,g _ l]
      rw [show i=m+1 by omega]
      exact y
    have d : (ask w (m,m+1) ^^ u)=true := by
      generalize ask w (m,m+1)=v at *
      cases v <;> cases u <;> first | rfl | contradiction
    refine Or.inr ⟨by simp [step,e,yes],m,by omega,fun i k => ?_⟩
    by_cases l : i≤m
    · rw [keep _ l,g _ l];simp [Nat.not_lt.mpr l]
    rw [show i=m+1 by omega]
    simp [y,d]
  have yes : ask w (m,m+1)=u := by
    unfold step at b
    split at b <;> first | assumption | omega
  refine Or.inr ⟨by simp [step,e,yes],p,by omega,fun i k => ?_⟩
  by_cases l : i≤m
  · rw [keep _ l];exact g _ l
  rw [show i=m+1 by omega]
  simp [y,g m (Nat.le_refl _),a,show p<m+1 by omega,yes]

theorem terminal {c : Spent n} {z : Word n} (h : first n c z) : tentative c z 0 := by
  intro w u
  rcases h w u with ⟨_,r⟩|⟨e,p,a,g⟩
  · exact Or.inl (wire_ext r)
  exact Or.inr ⟨e,p,Nat.zero_le _,a,g⟩

theorem walk {c : Spent n} {z : Word n} {m r d : Nat}
    (start : first m c z) (length : m+r=n) (space : n+d+1 ≤ 2^d) :
    Solves (r+d) c := by
  induction r generalizing m z c with
  | zero =>
    rw [Nat.zero_add]
    have k : m=n := by omega
    subst m
    exact finish (terminal start) (Nat.zero_le _) (by simpa)
  | succ r ih =>
    rw [Nat.succ_add]
    apply Solves.query (m,m+1)
    intro u
    exact ih (extend (by omega) start u) (by omega)

theorem enough {d} (h : n+d+1≤2^d) : possible n (n+d) :=
  walk (beginning (fun _ => false)) (Nat.zero_add _) h

theorem sharp (n d : Nat) : possible n (n+d) ↔ n+d+1 ≤ 2^d :=
  ⟨need_extra,enough⟩

theorem exact_one (n t : Nat) : possible n t ↔ 2^n*(t+1) ≤ 2^t := by
  refine ⟨sphere_bound,fun h => ?_⟩
  have w : n≤t := by
    by_cases k : n≤t
    · exact k
    have b : 2^t<2^n := Nat.pow_lt_pow_right (by decide) (by omega)
    have u : 2^n ≤ 2^n*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [Nat.pow_add] at h
  exact enough (Nat.le_of_mul_le_mul_left h (by have := pow_enough n;omega))

end Xinghan.Marked.Contact.Span.Echo
