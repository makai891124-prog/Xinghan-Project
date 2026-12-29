import FifteenDiamondSpike

/-!
四面体去掉一条边，把留下的两个二度顶点作为接入处。四条斜边是 A、B、C、D，横边是 Z。
用端口号 i,j 连接两侧。端口值相等时恰有正反两种内部记录。
-/
namespace Xinghan.Marked.Diamond

open Q

inductive Side | A | B | C | D | Z | port
  deriving DecidableEq, Repr
open Side

abbrev Edge := Nat × Side

def inside (i : Nat) : List Edge := [(i,A),(i,B),(i,C),(i,D),(i,.Z)]

def tile (i j : Nat) : List (Star Edge) :=
  [((i,A),(i,B),(i,port)), ((i,A),(i,C),(i,.Z)),
   ((i,B),(i,D),(i,.Z)), ((i,C),(i,D),(j,port))]

/-- The two allowed signs are .a and .b. -/
def paint (x r : P) : Edge → P
  | (_,A) | (_,D) => x+r
  | (_,B) | (_,C) => x + -r
  | (_,.Z) | (_,port) => x

def Fits (i : Nat) (x r : P) (c : Edge → P) :=
  ∀ e ∈ inside i, c e = paint x r e

theorem inside_nodup (i : Nat) : (inside i).Nodup := by simp [inside]

theorem outside (i j : Nat) : (j,port) ∉ inside i := by simp [inside]

theorem other_tile {i k : Nat} (h : k ≠ i) (a : Side) : (k,a) ∉ inside i := by
  simp [inside,h]

theorem sign_cases (u₁ u₂ x : P) : distinct u₁ u₂ x ↔
    (u₁=x+P.a ∧ u₂=x + -P.a) ∨ (u₁=x+P.b ∧ u₂=x + -P.b) := by
  unfold distinct
  cases u₁ <;> cases u₂ <;> cases x <;> decide

theorem third (u₁ u₂ x y : P) (h : distinct u₁ u₂ x) (hy : u₁≠y) (hby : u₂≠y) : y=x := by
  revert h hy hby
  unfold distinct
  cases u₁ <;> cases u₂ <;> cases x <;> cases y <;> decide

theorem two_ports {u₁ u₂ c d h₀ u v : P} (s : distinct u₁ u₂ u) (p : distinct u₁ c h₀)
    (q : distinct u₂ d h₀) (t : distinct c d v) :
    h₀=u ∧ c=u₂ ∧ d=u₁ ∧ v=u := by
  have h := third u₁ u₂ u h₀ s (Ne.symm p.2.2) (Ne.symm q.2.2)
  subst h₀
  have f := third u₁ u u₂ c ⟨Ne.symm s.2.2,Ne.symm s.2.1,Ne.symm s.1⟩ p.1 (Ne.symm p.2.1)
  have g := third u₂ u u₁ d ⟨s.2.1,s.2.2,s.1⟩ q.1 (Ne.symm q.2.1)
  subst c; subst d
  exact ⟨rfl,rfl,rfl,third u₁ u₂ u v s t.2.1 (Ne.symm t.2.2)⟩

theorem fit_values (i : Nat) (x t : P) (c : Edge → P) :
    Fits i x t c ↔ c (i,A)=x+t ∧ c (i,B)=x + -t ∧ c (i,C)=x + -t ∧
      c (i,D)=x+t ∧ c (i,.Z)=x := by
  simp [Fits,inside,paint]

theorem proper_tile (i j : Nat) (c : Edge → P) :
    Proper (tile i j) c ↔ c (j,port)=c (i,port) ∧
      (Fits i (c (i,port)) .a c ∨ Fits i (c (i,port)) .b c) := by
  simp only [tile,proper_cons,passes,sum_zero_iff,fit_values]
  constructor
  · rintro ⟨s,p,q,t,_⟩
    obtain ⟨z,h,g,e⟩ := two_ports s p q t
    rw [h,g,z]
    rcases (sign_cases _ _ _).mp s with k|k
    · exact ⟨e,.inl ⟨k.1,k.2,k.2,k.1,rfl⟩⟩
    exact ⟨e,.inr ⟨k.1,k.2,k.2,k.1,rfl⟩⟩
  rintro ⟨e,h|h⟩ <;> obtain ⟨a,b,w,u,z⟩ := h <;>
    rw [a,b,w,u,z,e] <;> cases c (i,port) <;> simp [Proper,distinct] <;> decide

end Xinghan.Marked.Diamond
