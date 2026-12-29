import FifteenTripleAction

/-!
用一个参考架 (0,1,2) 读出整张三线表。变量 h 只表示外部走向，域元本身来自完整的内部求和。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

def seed (v : Star E) (e : E) : P :=
  if e=v.2.1 then .a else if e=v.2.2 then .b else .z

def frame (v : Star E) (x h : P) : E → P := fun e => x + h * seed v e

theorem coordinates (a : (legs v).Nodup) (x h : P) :
    frame v x h v.1=x ∧ frame v x h v.2.1=x+h ∧ frame v x h v.2.2=x+ -h := by
  simp [legs] at a
  obtain ⟨⟨l,r⟩,z⟩ := a
  simp [frame,seed,l,r,Ne.symm z,timesz,timesa,timesb,zp]

theorem realize (a : (legs v).Nodup) (x h : P) (t : h ≠ .z) :
    passes v (frame v x h) := by
  obtain ⟨u,w,z⟩ := coordinates a x h
  rw [passes,u,w,z,sum_zero_iff]
  revert t
  unfold distinct
  cases h <;> cases x <;> decide

omit [DecidableEq E] in
theorem direction (x y w : P) (p : distinct x y w) :
    (y + -x ≠ .z) ∧ x + (y + -x)=y ∧ x + -(y + -x)=w := by
  revert p
  unfold distinct
  cases x <;> cases y <;> cases w <;> decide

theorem actual (a : (legs v).Nodup) (p : passes v c) :
    ∃ h : P, h ≠ .z ∧ ∀ e ∈ legs v, frame v (c v.1) h e = c e := by
  rw [passes,sum_zero_iff] at p
  obtain ⟨u,r,w⟩ := direction _ _ _ p
  refine ⟨_,u,?_⟩
  obtain ⟨a₀,a₁,a₂⟩ := coordinates a (c v.1) (c v.2.1 + -c v.1)
  intro e m
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact a₀
  · exact a₁.trans r
  exact a₂.trans w

def twistValue (h : P) (q : Q) := if h=.a then q else q*q

theorem reflected_seed (s : List E) (f : List (Star E)) (d : E → P) (v : Star E)
    {h : P} (t : h ≠ .z) :
    part s (test f) d (fun e => h * seed v e) =
      twistValue h (part s (test f) d (seed v)) := by
  cases h with
  | z => exact (t rfl).elim
  | a => simp [twistValue,atimes]
  | b => simp [twistValue,btimes,reflect]

theorem value (p : Patch s f v) (d : E → P) (x : P) {h : P} (t : h ≠ .z) :
    part s (test f) d (frame v x h) =
      exp (charge s d * x) * twistValue h (part s (test f) d (seed v)) := by
  unfold frame
  rw [slide_by p.nodup,reflected_seed s f d v t]

end Xinghan.Marked.Triple
