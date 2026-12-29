import FifteenListenCube

/-!
从三处自由选择恢复全部内部指数。按参考输入外部条件，列出的四份记录各成立一次，而且已列尽。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}

theorem only_four (p : fits3 c) : Four (c 3) (c 4) (c 8) := by
  obtain ⟨u,v,w,s,t,h⟩ := upper p
  have g := p (3,4,6) (by simp [web])
  have r := p (5,8,9) (by simp [web])
  have q := p (7,10,11) (by simp [web])
  rw [passes,sum_zero_iff] at g r q
  apply decide_side u v w
  · exact g.1
  · rw [← s]; exact r.1
  rw [← t,← h]; exact Ne.symm q.2.2

theorem match_record (p : fits3 c) : ∀ e ∈ inner, c e=paint3 (c 3) (c 4) (c 8) e := by
  obtain ⟨_,_,_,s,t,h⟩ := upper p
  have g := p (3,4,6) (by simp [web])
  have r := p (5,8,9) (by simp [web])
  have q := p (6,9,10) (by simp [web])
  rw [passes,sum_zero_iff] at g r q
  have a : c 6=-(c 3+c 4) := remaining g
  have u : c 9=-(c 5+c 8) := remaining r
  have b : c 10=-(c 6+c 9) := remaining q
  rw [s,invp,nn] at u
  rw [a,u,invp,nn,invp,nn,twist,pn,pz] at b
  intro e m
  simp [inner] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact s
  · exact a
  · exact t
  · rfl
  · exact u
  · exact b
  exact h

theorem works (a : Four i j k) : fits3 (paint3 i j k) := by
  apply (test_one ..).mp
  rcases a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rfl

theorem fit_from (a : Four i j k) (h : ∀ e ∈ inner, c e = paint3 i j k e) :
    fits3 c := by
  have t : reference c = reference (paint3 i j k) := by
    funext e
    by_cases m : e∈inner
    · simp [reference,mix,m,h e m]
    simp [reference,mix,m]
  rw [fits3,t]; exact works a

def one (c : Nat → P) (i j k : P) := spike inner (paint3 i j k) c

theorem pick (p : fits3 c) (i j k : P) :
    one c i j k = if c 3=i ∧ c 4=j ∧ c 8=k then 1 else 0 := by
  split
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact spike_hit (match_record p)
  next h =>
    by_cases t : one c i j k=0
    · exact t
    have r := spike_case inner (paint3 i j k) c t
    exact (h ⟨r 3 (by simp [inner]),r 4 (by simp [inner]),r 8 (by simp [inner])⟩).elim

theorem miss (p : ¬fits3 c) (h : Four i j k) : one c i j k = 0 := by
  exact Classical.byContradiction fun u => p (fit_from h (spike_case _ _ _ u))

end Xinghan.Marked.Listen
