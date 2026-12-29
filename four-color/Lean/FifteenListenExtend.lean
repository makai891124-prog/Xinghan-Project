import FifteenListenLinear

/-!
同一总余数下，任意四元组都是两个真实点表的差。于是固定提问能区分所有点表，必然也能区分整个八维二元线性空间。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

def scheme (ts : List Probe) :=
  ∀ d b : Table, (∀ u ∈ ts, askAt d u=askAt b u) → All d b

def subset (r : P) (ts : List Probe) := ts.filter (fun u => decide (focus u=r))

theorem difference (q : Q) : ∃ i j : P, exp i + exp j = q := by
  rcases q with _|(_|_|_)
  · exact ⟨.z,.z,rfl⟩
  · exact ⟨.a,.b,rfl⟩
  · exact ⟨.z,.b,rfl⟩
  · exact ⟨.z,.a,rfl⟩

theorem possible (r : P) (v : Vec) :
    ∃ x y, x.total=r ∧ y.total=r ∧ link (lift x) (lift y)=v := by
  obtain ⟨i,j,h⟩ := difference v.x0
  obtain ⟨k,l,g⟩ := difference v.x1
  obtain ⟨m,n,t⟩ := difference v.x2
  obtain ⟨w,k3,s⟩ := difference v.x3
  refine ⟨⟨r,i,k,m,w⟩,⟨r,j,l,n,k3⟩,rfl,rfl,?_⟩
  simp only [lift,link,h,g,t,s]

theorem two_bits {a b : Dist} (h : a=.hi ↔ b=.hi) : a=b := by
  revert h
  cases a <;> cases b <;> decide

theorem extended {ts : List Probe} (p : scheme ts) (r : P) (v w : Vec)
    (h : ∀ u ∈ subset r ts, ray v u=ray w u) : v=w := by
  obtain ⟨x,y,hx,hy,e⟩ := possible r (link v w)
  have f : All (fill x) (fill y) := by
    apply p
    intro u hu
    apply two_bits
    simp only [beam,saved,hx,hy]
    by_cases q : focus u=r
    · have m := h u (by simp [subset,hu,q])
      have t := congrArg (fun f => ray f u) e
      simp only [added,m] at t
      have a : ray (lift x) u=ray (lift y) u := by
        revert t
        cases ray (lift x) u <;> cases ray (lift y) u <;> cases ray w u <;> decide
      rw [a]
    simp [q]
  rw [all_iff,saved,saved] at f
  have a (t : Q) : t+t=0 := (add_eq_dark ..).mpr rfl
  subst y
  have z : link v w=⟨0,0,0,0⟩ := by rw [← e]; simp [link,a]
  simp only [link,Vec.mk.injEq,add_eq_dark] at z
  rw [← show Vec.mk _ _ _ _=v from rfl,z.1,z.2.1,z.2.2.1,z.2.2.2]

end Xinghan.Marked.Listen
